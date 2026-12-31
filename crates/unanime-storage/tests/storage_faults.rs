//! Comprehensive 6-class storage fault-injection test suite for `unanime-storage`:
//! - RFC 3720 CRC32C vector,
//! - 4-copy serial write-verify superblock (copy-excluded CRC, misdirected dedup,
//!   1-copy repair, 2-copy quorum, 3-copy lost quorum, Fork, ParentMismatch),
//! - 2-ring WAL (strict write order, batch single-sync, proven torn tail truncation,
//!   non-linear 512 B torn write, silent bit-flip `.faulty` + repair, PR #2711
//!   misdirected view-mismatch `.faulty`, lost fdatasync rollback, EIO, in-place
//!   recycling, and real POSIX `OsFileDevice` durability).

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::indexing_slicing)]

use unanime_kernel::{
    ClockInterval, EntryKind, EntryMeta, Membership, NodeSet, PersistedState, SnapshotAnchor,
};
use unanime_storage::{
    BlockDevice, FaultyMemDevice, HEADER_SLOT_SIZE, OsFileDevice, PREPARE_PREFIX_SIZE, SECTOR_SIZE,
    SUPERBLOCK_COPIES, SUPERBLOCK_OPEN_QUORUM, SUPERBLOCK_OPEN_REPAIR_QUORUM,
    SUPERBLOCK_RECORD_BYTES, SUPERBLOCK_TOTAL_BYTES, SUPERBLOCK_WRITE_QUORUM, StorageError,
    SuperblockRecord, SuperblockStore, TwoRingWal, WalHeaderSlot, crc32c, decode_prepare_frame,
    encode_prepare_frame, payload_digest_128,
};

fn make_entry(index: u64, term: u64, parent_hash: u128, payload: &[u8]) -> EntryMeta {
    let payload_digest = payload_digest_128(payload);
    let ts = ClockInterval::bounded(100 + index, 102 + index);
    let entry_hash =
        EntryMeta::compute_hash(index, term, parent_hash, payload_digest, ts, 1, index);
    EntryMeta {
        index,
        term,
        parent_hash,
        entry_hash,
        payload_digest,
        payload_bytes: payload.len() as u32,
        ts,
        key_hint: 1,
        client_id: 1,
        seq_no: index,
        kind: EntryKind::Data,
    }
}

#[test]
fn crc32c_matches_rfc3720_standard_vector() {
    assert_eq!(crc32c(b"123456789"), 0xE306_9283);
}

#[test]
fn superblock_4copy_crc_excludes_copy_and_repairs_damaged_sector() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let dev = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
    let r0 = SuperblockRecord::bootstrap(voters);
    let mut sb = SuperblockStore::format(dev, r0).expect("format 4/4");

    // Verify `copy` is excluded from CRC32C (misdirected read dedup property!)
    let mut s0 = [0u8; SECTOR_SIZE];
    let mut s1 = [0u8; SECTOR_SIZE];
    r0.encode_sector(0, &mut s0);
    r0.encode_sector(1, &mut s1);
    assert_eq!(
        &s0[SUPERBLOCK_RECORD_BYTES - 4..SUPERBLOCK_RECORD_BYTES],
        &s1[SUPERBLOCK_RECORD_BYTES - 4..SUPERBLOCK_RECORD_BYTES],
        "CRC32C must exclude copy field"
    );

    // Commit chained sequence=1 update (term=3, voted_for=2)
    let mut r1 = r0.next_update();
    r1.term = 3;
    r1.voted_for = 2;
    sb.commit_update(r1).expect("commit 4/4");

    // Inject silent bit-flip on copy 2 + misdirected copy of sector 0 onto sector 1!
    let mut raw_dev = sb.device().clone();
    raw_dev.inject_bit_flip(2 * SECTOR_SIZE + 40, 0xFF);
    raw_dev.inject_misdirected_copy(0, SECTOR_SIZE, SECTOR_SIZE);

    let (mut reopened, plan) = SuperblockStore::open(raw_dev).expect("open on 3/4 intact copies");
    assert_eq!(reopened.current().sequence, 1);
    assert_eq!(reopened.current().term, 3);
    assert_eq!(reopened.current().voted_for, 2);
    assert!(
        plan.needs_repair(1),
        "misdirected copy tag must schedule repair"
    );
    assert!(
        plan.needs_repair(2),
        "bit-flipped copy must schedule repair"
    );
    assert!(!plan.needs_repair(0));
    assert!(!plan.needs_repair(3));
    assert!(!plan.needs_repair(4));

    reopened.repair(plan).expect("serial repair");
    let (_, clean_plan) = SuperblockStore::open(reopened.device().clone()).expect("reopen clean");
    assert!(clean_plan.is_clean());
}

#[test]
fn superblock_detects_fork_parent_mismatch_and_lost_quorum() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let dev = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
    let r0 = SuperblockRecord::bootstrap(voters);
    let sb = SuperblockStore::format(dev, r0).expect("format");

    // 1. Fork detection: genuine multi-copy fork at sequence=1 (2 copies of a vs 2 copies of b,
    //    and 3-way conflict a/b/c) MUST fail closed with SuperblockFork!
    let mut fork_dev = sb.device().clone();
    let mut a = r0.next_update();
    a.term = 1;
    let mut b = r0.next_update();
    b.term = 2;
    let mut sa = [0u8; SECTOR_SIZE];
    let mut sb_sec = [0u8; SECTOR_SIZE];
    for c in 0..2 {
        a.encode_sector(c as u16, &mut sa);
        fork_dev.write_at((c * SECTOR_SIZE) as u64, &sa).unwrap();
    }
    for c in 2..4 {
        b.encode_sector(c as u16, &mut sb_sec);
        fork_dev
            .write_at((c * SECTOR_SIZE) as u64, &sb_sec)
            .unwrap();
    }
    fork_dev.sync_data().unwrap();
    assert!(matches!(
        SuperblockStore::open(fork_dev),
        Err(StorageError::SuperblockFork { sequence: 1 })
    ));

    // 2. Write-verify 4/5 quorum loss when 2 copies suffer EIO
    let mut eio_dev = sb.device().clone();
    eio_dev.eio_write_range = Some(0..(2 * SECTOR_SIZE as u64));
    let mut sb_eio = SuperblockStore::open(eio_dev).expect("open still ok").0;
    assert!(matches!(
        sb_eio.commit_update(a),
        Err(StorageError::SuperblockWriteQuorumLost {
            verified: 3,
            required: SUPERBLOCK_WRITE_QUORUM
        })
    ));

    // 3. Open 2/5 quorum loss when 4 copies are corrupted
    let mut bad_dev = sb.device().clone();
    for copy in 0..4 {
        bad_dev.inject_bit_flip(copy * SECTOR_SIZE + 20, 0xAA);
    }
    assert!(matches!(
        SuperblockStore::open(bad_dev),
        Err(StorageError::SuperblockOpenQuorumLost {
            valid: 1,
            required: SUPERBLOCK_OPEN_QUORUM
        })
    ));
}

#[test]
fn wal_2ring_batch_write_recover_and_64kib_streaming_payloads() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let anchor = PersistedState::bootstrap(voters).log.anchor;
    let prep = FaultyMemDevice::new(1024 * 1024);
    let hdr = FaultyMemDevice::new(64 * HEADER_SLOT_SIZE);
    let mut wal = TwoRingWal::new(prep, hdr, 1);

    let p1 = vec![0xABu8; 64 * 1024];
    let p2 = vec![0xCDu8; 128 * 1024];
    let e1 = make_entry(1, 1, 0, &p1);
    let e2 = make_entry(2, 1, e1.entry_hash, &p2);

    wal.append_batch_and_sync(&[(e1, &p1), (e2, &p2)])
        .expect("batch append");
    // Single coalesced sync per ring for the entire batch!
    assert_eq!(wal.prepares_device().sync_count, 1);
    assert_eq!(wal.headers_device().sync_count, 1);

    let report = wal.recover(anchor, 4, 1000).expect("recover");
    assert!(report.faulty_indices.is_empty());
    assert!(report.truncated_torn_tail.is_empty());
    assert_eq!(report.log.last_index(), 2);
    assert_eq!(report.payloads.get(&1), Some(&p1));
    assert_eq!(report.payloads.get(&2), Some(&p2));
}

#[test]
fn wal_ctrl_truncates_proven_torn_tail_linear_and_nonlinear() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let anchor = PersistedState::bootstrap(voters).log.anchor;
    let prep = FaultyMemDevice::new(256 * 1024);
    let hdr = FaultyMemDevice::new(64 * HEADER_SLOT_SIZE);
    let mut wal = TwoRingWal::new(prep, hdr, 1);

    let p1 = vec![0x11u8; 4096];
    let e1 = make_entry(1, 1, 0, &p1);
    wal.append_and_sync(e1, &p1).expect("append e1");
    let e1_end = wal.recover(anchor, 4, 100).unwrap().next_prepare_offset as usize;

    // Simulate non-linear 512 B torn tail write for e2 landing in `wal_prepares`
    // BEFORE `wal_headers` was updated (only subsectors 0 and 3 hit NVMe before crash!).
    let p2 = vec![0x22u8; 4096];
    let e2 = make_entry(2, 1, e1.entry_hash, &p2);
    let frame2 = encode_prepare_frame(e2, &p2, 1);
    wal.prepares_device_mut()
        .inject_nonlinear_torn_write(e1_end, &frame2, 0b1001);

    let report = wal.recover(anchor, 4, 200).expect("recover torn tail");
    assert!(report.faulty_indices.is_empty());
    assert_eq!(report.truncated_torn_tail, vec![2]);
    assert_eq!(report.log.last_index(), 1);
}

#[test]
fn wal_ctrl_marks_corrupt_prefix_and_pr2711_view_mismatch_faulty_never_truncates() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let anchor = PersistedState::bootstrap(voters).log.anchor;
    let prep = FaultyMemDevice::new(256 * 1024);
    let hdr = FaultyMemDevice::new(64 * HEADER_SLOT_SIZE);
    let mut wal = TwoRingWal::new(prep, hdr, 1);

    let p1 = b"slot-1-payload".to_vec();
    let p2 = b"slot-2-committed-payload".to_vec();
    let p3 = b"slot-3-payload".to_vec();
    let e1 = make_entry(1, 1, 0, &p1);
    let e2 = make_entry(2, 1, e1.entry_hash, &p2);
    let e3 = make_entry(3, 1, e2.entry_hash, &p3);
    let off1 = wal.append_and_sync(e1, &p1).unwrap();
    let off2 = wal.append_and_sync(e2, &p2).unwrap();
    let _off3 = wal.append_and_sync(e3, &p3).unwrap();
    assert_eq!(off1, 0);

    // 1. Silent bit-flip inside slot 2's payload on disk (corrupt prefix!)
    wal.prepares_device_mut()
        .inject_bit_flip((off2 as usize) + 142, 0x01);

    let report = wal
        .recover(anchor, 4, 300)
        .expect("recover with corrupt slot 2");
    assert_eq!(
        report.log.last_index(),
        3,
        "MUST NOT truncate log on corrupt slot!"
    );
    assert_eq!(report.faulty_indices, vec![2]);
    assert!(report.log.is_faulty(2));
    assert!(!report.log.is_faulty(1));
    assert!(!report.log.is_faulty(3));

    // Repair slot 2 from peer -> cleanly recovers all 3 intact slots!
    wal.repair_slot(e2, &p2).expect("peer repair");
    let repaired = wal.recover(anchor, 4, 400).expect("reopen repaired");
    assert!(repaired.faulty_indices.is_empty());
    assert_eq!(repaired.log.last_index(), 3);
    assert_eq!(repaired.payloads.get(&2), Some(&p2));

    // 2. TigerBeetle PR #2711 misdirected view mismatch:
    //    `header.index == prepare.index (3)` BUT `header.term (2) != prepare.term (1)`!
    let mismatched_hdr = WalHeaderSlot {
        index: 3,
        term: 2, // WRONG VIEW/TERM!
        entry_hash: e3.entry_hash,
        parent_hash: e3.parent_hash,
        prepare_offset: _off3,
        prepare_len: encode_prepare_frame(e3, &p3, 1).len() as u32,
        payload_crc32c: crc32c(&p3),
        segment_gen: 1,
        flags: 1,
    };
    let h_off = wal.header_offset(3);
    wal.headers_device_mut()
        .write_at(h_off, &mismatched_hdr.encode())
        .unwrap();
    wal.headers_device_mut().sync_data().unwrap();

    let vm_report = wal.recover(anchor, 4, 500).expect("recover view mismatch");
    assert_eq!(
        vm_report.log.last_index(),
        3,
        "PR #2711 MUST mark .faulty, NEVER truncate!"
    );
    assert_eq!(vm_report.faulty_indices, vec![3]);
    assert!(vm_report.log.is_faulty(3));
}

#[test]
fn wal_lost_fdatasync_power_loss_and_real_os_file_device() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let anchor = PersistedState::bootstrap(voters).log.anchor;
    let prep = FaultyMemDevice::new(64 * 1024);
    let hdr = FaultyMemDevice::new(64 * HEADER_SLOT_SIZE);
    let mut wal = TwoRingWal::new(prep, hdr, 1);

    let p1 = b"durable-one".to_vec();
    let e1 = make_entry(1, 1, 0, &p1);
    wal.append_and_sync(e1, &p1).unwrap();

    // Fault Class 5: lost fdatasync on entry 2 followed by sudden power loss!
    wal.prepares_device_mut().drop_fdatasync = true;
    wal.headers_device_mut().drop_fdatasync = true;
    let p2 = b"lost-on-power-cut".to_vec();
    let e2 = make_entry(2, 1, e1.entry_hash, &p2);
    wal.append_and_sync(e2, &p2).unwrap();

    wal.prepares_device_mut().simulate_power_loss();
    wal.headers_device_mut().simulate_power_loss();

    let after_power_loss = wal.recover(anchor, 4, 600).unwrap();
    assert_eq!(after_power_loss.log.last_index(), 1);
    assert!(after_power_loss.faulty_indices.is_empty());

    // Real POSIX OsFileDevice round-trip + parent-dir fsync in unique temp directory
    let dir = std::env::temp_dir().join(format!("unanime_storage_test_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let sb_path = dir.join("superblock.bin");
    let prep_path = dir.join("wal_prepares.bin");
    let hdr_path = dir.join("wal_headers.bin");

    {
        let sb_dev = OsFileDevice::open_or_create(&sb_path, SUPERBLOCK_TOTAL_BYTES as u64).unwrap();
        let r0 = SuperblockRecord::bootstrap(voters);
        let mut sb = SuperblockStore::format(sb_dev, r0).unwrap();
        let mut r1 = r0.next_update();
        r1.term = 5;
        sb.commit_update(r1).unwrap();

        let p_dev = OsFileDevice::open_or_create(&prep_path, 64 * 1024).unwrap();
        let h_dev =
            OsFileDevice::open_or_create(&hdr_path, (32 * HEADER_SLOT_SIZE) as u64).unwrap();
        let mut os_wal = TwoRingWal::new(p_dev, h_dev, 1);
        os_wal.append_and_sync(e1, &p1).unwrap();
    }

    // Reopen fresh handles and verify durability
    let sb_dev = OsFileDevice::open_or_create(&sb_path, SUPERBLOCK_TOTAL_BYTES as u64).unwrap();
    let (sb_reopen, plan) = SuperblockStore::open(sb_dev).unwrap();
    assert!(plan.is_clean());
    assert_eq!(sb_reopen.current().term, 5);

    let p_dev = OsFileDevice::open_or_create(&prep_path, 64 * 1024).unwrap();
    let h_dev = OsFileDevice::open_or_create(&hdr_path, (32 * HEADER_SLOT_SIZE) as u64).unwrap();
    let mut os_wal = TwoRingWal::new(p_dev, h_dev, 1);
    let rec = os_wal.recover(anchor, 4, 700).unwrap();
    assert_eq!(rec.log.last_index(), 1);
    assert_eq!(rec.payloads.get(&1), Some(&p1));

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn stage0_defects_d2_corrupt_header_preserves_tail_and_d3_guards_chain_and_digest() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let anchor = PersistedState::bootstrap(voters).log.anchor;

    // D-3a: SuperblockStore::commit_update MUST reject unchained or skipped sequence updates!
    let dev = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
    let r0 = SuperblockRecord::bootstrap(voters);
    let mut sb = SuperblockStore::format(dev, r0).unwrap();
    let mut skipped = r0.next_update();
    skipped.sequence = 5;
    assert!(matches!(
        sb.commit_update(skipped),
        Err(StorageError::SuperblockParentMismatch { sequence: 5 })
    ));
    let mut bad_parent = r0.next_update();
    bad_parent.parent_hash ^= 1;
    assert!(matches!(
        sb.commit_update(bad_parent),
        Err(StorageError::SuperblockParentMismatch { sequence: 1 })
    ));

    // D-3b: TwoRingWal MUST reject payload length or digest mismatch before writing!
    let prep = FaultyMemDevice::new(256 * 1024);
    let hdr = FaultyMemDevice::new(64 * HEADER_SLOT_SIZE);
    let mut wal = TwoRingWal::new(prep, hdr, 1);
    let p1 = b"slot-1".to_vec();
    let e1 = make_entry(1, 1, 0, &p1);
    assert!(matches!(
        wal.append_and_sync(e1, b"wrong!"),
        Err(StorageError::MalformedRecord { .. })
    ));

    // D-2: Corrupt Ring 2 header at slot 1 (unknown hash = 0) MUST NOT drop intact slots 2 & 3!
    let p2 = b"slot-2-intact".to_vec();
    let p3 = b"slot-3-intact".to_vec();
    let e2 = make_entry(2, 1, e1.entry_hash, &p2);
    let e3 = make_entry(3, 1, e2.entry_hash, &p3);
    wal.append_and_sync(e1, &p1).unwrap();
    wal.append_and_sync(e2, &p2).unwrap();
    wal.append_and_sync(e3, &p3).unwrap();

    // Flip bytes inside slot 1's Ring 2 header -> HeaderScan::CorruptHeader!
    let h1_off = wal.header_offset(1) as usize;
    wal.headers_device_mut().inject_bit_flip(h1_off + 12, 0xFF);

    let rec = wal
        .recover(anchor, 4, 800)
        .expect("recover past corrupt header");
    assert_eq!(rec.faulty_indices, vec![1]);
    assert_eq!(
        rec.log.last_index(),
        3,
        "D-2: slots 2 & 3 MUST survive corrupt header at slot 1"
    );
    assert!(rec.log.is_faulty(1));
    assert!(!rec.log.is_faulty(2));
    assert!(!rec.log.is_faulty(3));
    assert_eq!(rec.payloads.get(&2), Some(&p2));
    assert_eq!(rec.payloads.get(&3), Some(&p3));
}

#[test]
fn regression_superblock_crash_one_new_three_old_recovers_old_and_poisons_on_fail() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let dev = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
    let r0 = SuperblockRecord::bootstrap(voters);
    let sb = SuperblockStore::format(dev, r0).expect("format r0");

    // S5-P0-11: Simulate crash after writing ONLY copy 0 of N+1 (copies 1, 2, 3 still hold N)!
    let mut crash_dev = sb.device().clone();
    let mut r1 = r0.next_update();
    r1.term = 9;
    let mut sec = [0u8; SECTOR_SIZE];
    r1.encode_sector(0, &mut sec);
    crash_dev.write_at(0, &sec).unwrap();
    crash_dev.sync_data().unwrap();

    let (reopened, plan) = SuperblockStore::open(crash_dev).expect("4 copies of N MUST win!");
    assert_eq!(reopened.current().sequence, 0);
    assert_eq!(reopened.current().term, 0);
    assert!(plan.needs_repair(0));
    assert!(!plan.needs_repair(1));
    assert!(!plan.needs_repair(2));
    assert!(!plan.needs_repair(3));
    assert!(!plan.needs_repair(4));

    // Distinct copy-tag dedup: copy 0 mirrored onto copy 1 while copies 2, 3, 4 are corrupt
    // has ONLY 1 distinct physical copy tag -> MUST NOT reach open quorum 2!
    let mut dup_dev = sb.device().clone();
    dup_dev.inject_misdirected_copy(0, SECTOR_SIZE, SECTOR_SIZE);
    dup_dev.inject_bit_flip(2 * SECTOR_SIZE + 20, 0xFF);
    dup_dev.inject_bit_flip(3 * SECTOR_SIZE + 20, 0xFF);
    dup_dev.inject_bit_flip(4 * SECTOR_SIZE + 20, 0xFF);
    assert!(matches!(
        SuperblockStore::open(dup_dev),
        Err(StorageError::SuperblockOpenQuorumLost {
            valid: 1,
            required: SUPERBLOCK_OPEN_QUORUM
        })
    ));

    // P1-1 / P1-2: Failed commit_update poisons handle so caller cannot retry a fork at same seq!
    let mut eio_dev = sb.device().clone();
    eio_dev.eio_write_range = Some(0..(2 * SECTOR_SIZE as u64));
    let (mut sb_eio, _) = SuperblockStore::open(eio_dev).unwrap();
    assert!(sb_eio.commit_update(r1).is_err());
    assert!(sb_eio.is_poisoned());
    // Even after clearing EIO on device, poisoned handle refuses commits until reopened!
    sb_eio.device_mut().eio_write_range = None;
    let mut r1_alt = r0.next_update();
    r1_alt.term = 10;
    assert!(sb_eio.commit_update(r1_alt).is_err());
}

#[test]
fn regression_wal_suffix_tombstones_empty_noop_lost_tail_header_and_eio() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let anchor = PersistedState::bootstrap(voters).log.anchor;

    // 1. S5-P0-9: Overwriting index 1 in term 2 MUST tombstone term-1 suffix (2, 3)!
    let mut wal = TwoRingWal::new(
        FaultyMemDevice::new(256 * 1024),
        FaultyMemDevice::new(64 * HEADER_SLOT_SIZE),
        1,
    );
    let p1 = b"term1-slot1".to_vec();
    let p2 = b"term1-slot2".to_vec();
    let p3 = b"term1-slot3".to_vec();
    let e1_t1 = make_entry(1, 1, 0, &p1);
    let e2_t1 = make_entry(2, 1, e1_t1.entry_hash, &p2);
    let e3_t1 = make_entry(3, 1, e2_t1.entry_hash, &p3);
    wal.append_and_sync(e1_t1, &p1).unwrap();
    wal.append_and_sync(e2_t1, &p2).unwrap();
    wal.append_and_sync(e3_t1, &p3).unwrap();

    // Term-2 leader overwrites slot 1 only:
    let p1_t2 = b"term2-slot1-new".to_vec();
    let e1_t2 = make_entry(1, 2, 0, &p1_t2);
    wal.append_and_sync(e1_t2, &p1_t2).unwrap();

    let rec = wal.recover(anchor, 4, 100).unwrap();
    assert!(rec.faulty_indices.is_empty());
    assert_eq!(
        rec.log.last_index(),
        1,
        "overwritten term-1 suffix (2..3) MUST NOT resurrect after restart!"
    );
    assert_eq!(rec.log.last_term(), 2);
    assert_eq!(rec.payloads.get(&1), Some(&p1_t2));

    // 2. Uncertainty #1: Empty-payload NoOp (payload_bytes=0, payload_digest=0) recovers intact!
    let noop = EntryMeta {
        index: 2,
        term: 2,
        parent_hash: e1_t2.entry_hash,
        entry_hash: EntryMeta::compute_hash(
            2,
            2,
            e1_t2.entry_hash,
            0,
            ClockInterval::exact(200),
            0,
            0,
        ),
        payload_digest: 0,
        payload_bytes: 0,
        ts: ClockInterval::exact(200),
        key_hint: 0,
        client_id: 0,
        seq_no: 0,
        kind: EntryKind::NoOp,
    };
    wal.append_and_sync(noop, &[]).unwrap();
    let rec_noop = wal.recover(anchor, 4, 200).unwrap();
    assert!(
        rec_noop.faulty_indices.is_empty(),
        "empty-payload NoOp MUST recover intact, not .faulty"
    );
    assert_eq!(rec_noop.log.last_index(), 2);

    // 3. Complete unique CRC+digest+hash-chained prepare frame at slot 3
    //    whose Ring 2 header was lost (inter-fsync crash window) MUST NEVER be silently dropped —
    //    recovery adopts it intact and materializes Ring 2 header 3!
    let p3_new = b"complete-prepare-lost-header".to_vec();
    let e3_new = make_entry(3, 2, noop.entry_hash, &p3_new);
    let frame3 = encode_prepare_frame(e3_new, &p3_new, 1);
    let write_off = rec_noop.next_prepare_offset;
    wal.prepares_device_mut()
        .write_at(write_off, &frame3)
        .unwrap();
    wal.prepares_device_mut().sync_data().unwrap();
    // Leave slot 3 header blank (clear tombstone from test 1 so slot 3 is blank!)
    let h3_off = wal.header_offset(3);
    wal.headers_device_mut()
        .write_at(h3_off, &[0u8; HEADER_SLOT_SIZE])
        .unwrap();
    wal.headers_device_mut().sync_data().unwrap();

    let rec_lost = wal.recover(anchor, 4, 300).unwrap();
    assert!(
        rec_lost.faulty_indices.is_empty(),
        "unique hash-chained tail prepare frame with lost Ring 2 header MUST be adopted intact!"
    );
    assert_eq!(rec_lost.log.last_index(), 3);
    assert!(!rec_lost.log.is_faulty(3));
    assert_eq!(rec_lost.payloads.get(&3), Some(&p3_new));

    // 4. S5-P0-10b: Misdirected header (slot 1's header copied to slot 3) is NOT PriorWrap
    //    (3 - 1 = 2 not divisible by 64) -> MUST be marked .faulty!
    let h1_off = wal.header_offset(1) as usize;
    wal.headers_device_mut()
        .inject_misdirected_copy(h1_off, h3_off as usize, HEADER_SLOT_SIZE);
    let rec_mis = wal.recover(anchor, 4, 400).unwrap();
    assert!(
        rec_mis.faulty_indices.contains(&3),
        "non-congruent misdirected header MUST be CorruptHeader (.faulty), not PriorWrap!"
    );

    // 5. P1-5: Single-sector EIO on wal_headers slot 1 isolates slot 1 as .faulty
    //    instead of aborting recovery!
    wal.headers_device_mut().eio_read_range =
        Some((h1_off as u64)..((h1_off + HEADER_SLOT_SIZE) as u64));
    let rec_eio = wal.recover(anchor, 4, 500).expect("EIO must isolate slot");
    assert!(rec_eio.faulty_indices.contains(&1));
    assert!(!rec_eio.log.is_faulty(2));
}

/// Wrapper capturing every durable `FaultyMemDevice` snapshot immediately after `sync_data()`.
struct RecordingSyncDevice {
    inner: FaultyMemDevice,
    snapshots: Vec<FaultyMemDevice>,
    fail_sync: bool,
    silent_drop_writes: bool,
}

impl RecordingSyncDevice {
    fn new(inner: FaultyMemDevice) -> Self {
        Self {
            inner,
            snapshots: Vec::new(),
            fail_sync: false,
            silent_drop_writes: false,
        }
    }
}

impl BlockDevice for RecordingSyncDevice {
    fn read_at(&self, offset: u64, buf: &mut [u8]) -> Result<(), StorageError> {
        self.inner.read_at(offset, buf)
    }

    fn write_at(&mut self, offset: u64, data: &[u8]) -> Result<(), StorageError> {
        if self.silent_drop_writes {
            return Ok(());
        }
        self.inner.write_at(offset, data)
    }

    fn sync_data(&mut self) -> Result<(), StorageError> {
        if self.fail_sync {
            return Err(StorageError::Io(std::io::Error::other(
                "injected sync failure",
            )));
        }
        self.inner.sync_data()?;
        self.snapshots.push(self.inner.clone());
        Ok(())
    }

    fn sync_parent_dir(&mut self) -> Result<(), StorageError> {
        self.inner.sync_parent_dir()
    }

    fn len(&self) -> u64 {
        self.inner.len()
    }
}

fn anchor_at(voters: NodeSet, entry: EntryMeta) -> SnapshotAnchor {
    SnapshotAnchor {
        index: entry.index,
        term: entry.term,
        entry_hash: entry.entry_hash,
        parent_hash: entry.parent_hash,
        state_checksum: 0,
        last_included_ts: entry.ts,
        max_compacted_ts_latest: entry.ts.latest,
        membership: Membership::simple(voters),
        dedup_ring: unanime_kernel::DedupRing::new(),
    }
}

#[test]
fn superblock_exhaustive_243_state_crash_prefix_and_torn_sector_matrix() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let r0 = SuperblockRecord::bootstrap(voters);
    let mut r_n = r0.next_update();
    r_n.term = 4;
    r_n.voted_for = 2;
    r_n.snapshot_anchor.index = 10;
    for seq in 1..=5u64 {
        r_n.snapshot_anchor.dedup_ring.record(42, seq, seq);
    }
    let mut r_n1 = r_n.next_update();
    r_n1.term = 5;
    r_n1.voted_for = 3;
    r_n1.snapshot_anchor.index = 70;
    for seq in 1..=70u64 {
        r_n1.snapshot_anchor.dedup_ring.record(99, seq, seq);
    }
    assert_eq!(r_n1.snapshot_anchor.dedup_ring.len(), 64);
    assert_eq!(r_n1.snapshot_anchor.dedup_ring.cursor(), (5 + 70) % 64);

    // Pre-encode all 5 copies for N, N+1, and mid-record torn sector (first 80 bytes of N+1
    // overlaid onto N -> fails CRC + self_hash).
    let mut old_secs = [[0u8; SECTOR_SIZE]; SUPERBLOCK_COPIES];
    let mut new_secs = [[0u8; SECTOR_SIZE]; SUPERBLOCK_COPIES];
    let mut torn_secs = [[0u8; SECTOR_SIZE]; SUPERBLOCK_COPIES];
    for c in 0..SUPERBLOCK_COPIES {
        r_n.encode_sector(c as u16, &mut old_secs[c]);
        r_n1.encode_sector(c as u16, &mut new_secs[c]);
        torn_secs[c] = old_secs[c];
        torn_secs[c][..80].copy_from_slice(&new_secs[c][..80]);
        assert!(
            SuperblockRecord::decode_sector(&torn_secs[c]).is_none(),
            "mid-record torn sector for copy {c} MUST fail decode"
        );
    }

    // 0 = Old(N), 1 = Torn/Corrupt, 2 = New(N+1); iterate all 3^5 = 243 combinations!
    let mut recovered_n = 0usize;
    let mut recovered_n1 = 0usize;
    let mut quorum_lost = 0usize;

    for mask in 0u32..243 {
        let mut states = [0u8; SUPERBLOCK_COPIES];
        let mut tmp = mask;
        for st in &mut states {
            *st = (tmp % 3) as u8;
            tmp /= 3;
        }

        let mut dev = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
        for (c, &st) in states.iter().enumerate() {
            let sec = match st {
                0 => &old_secs[c],
                1 => &torn_secs[c],
                _ => &new_secs[c],
            };
            dev.write_at((c * SECTOR_SIZE) as u64, sec).unwrap();
        }
        dev.sync_data().unwrap();

        let count_old = states.iter().filter(|&&s| s == 0).count();
        let count_new = states.iter().filter(|&&s| s == 2).count();

        let open_res = SuperblockStore::open(dev);
        if count_new >= 2 || count_old >= 2 {
            let (expected_rec, winner_state, initial_count) = if count_new >= 2 {
                recovered_n1 += 1;
                (r_n1, 2u8, count_new)
            } else {
                recovered_n += 1;
                (r_n, 0u8, count_old)
            };
            let (mut sb, plan) = open_res.expect("states with winner >= 2 MUST recover");
            assert_eq!(sb.current(), expected_rec, "states={states:?}");

            // Bug 11: When initial winner count == 2, `open()` automatically repairs the first
            // non-winner copy to guarantee >= 3 durable copies before returning!
            let auto_repaired_copy = if initial_count < SUPERBLOCK_OPEN_REPAIR_QUORUM {
                states.iter().position(|&st| st != winner_state)
            } else {
                None
            };
            for (c, &st) in states.iter().enumerate() {
                let expected_needs_repair = st != winner_state && auto_repaired_copy != Some(c);
                assert_eq!(
                    plan.needs_repair(c),
                    expected_needs_repair,
                    "repair mask mismatch at copy {c} for states={states:?}"
                );
            }

            // Bug 11 durability guarantee: even WITHOUT calling `sb.repair(plan)`, losing ANY
            // single durable copy + power loss + reopen MUST still recover `expected_rec`!
            let intact_after_open = (0..SUPERBLOCK_COPIES)
                .filter(|&c| !plan.needs_repair(c))
                .collect::<Vec<_>>();
            assert!(
                intact_after_open.len() >= SUPERBLOCK_OPEN_REPAIR_QUORUM,
                "open() MUST leave >= 3 durable copies for states={states:?}"
            );
            let mut single_loss_dev = sb.device().clone();
            single_loss_dev.simulate_power_loss();
            single_loss_dev.inject_bit_flip(intact_after_open[0] * SECTOR_SIZE + 20, 0xFF);
            let (reopened_after_loss, _) = SuperblockStore::open(single_loss_dev).expect(
                "Bug 11: single sector loss after open() MUST NOT lose quorum or roll back",
            );
            assert_eq!(
                reopened_after_loss.current(),
                expected_rec,
                "Bug 11 rollback detected for states={states:?}"
            );

            sb.repair(plan).expect("repair winner");
            sb.device_mut().simulate_power_loss();
            let (reopened, clean_plan) =
                SuperblockStore::open(sb.device().clone()).expect("reopen after repair");
            assert_eq!(reopened.current(), expected_rec);
            assert!(
                clean_plan.is_clean(),
                "states={states:?} not clean after repair"
            );
        } else {
            quorum_lost += 1;
            let expected_valid = count_old.max(count_new);
            assert!(
                matches!(
                    open_res,
                    Err(StorageError::SuperblockOpenQuorumLost {
                        valid,
                        required: SUPERBLOCK_OPEN_QUORUM,
                    }) if valid == expected_valid
                ),
                "states={states:?} MUST fail closed with SuperblockOpenQuorumLost(valid={expected_valid})"
            );
        }
    }

    assert_eq!(recovered_n1, 131);
    assert_eq!(recovered_n, 81);
    assert_eq!(quorum_lost, 31);
    assert_eq!(recovered_n1 + recovered_n + quorum_lost, 243);

    // Misdirected copy-tag dedup during N -> N+1 transition: copy 0 of N+1 mirrored onto
    // copy 1 has only 1 distinct copy tag, so 3 distinct copies of N (copies 2, 3, 4) win!
    let mut mis_dev = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
    mis_dev.write_at(0, &new_secs[0]).unwrap();
    mis_dev.write_at(SECTOR_SIZE as u64, &new_secs[0]).unwrap();
    for (c, old_sec) in old_secs.iter().enumerate().skip(2) {
        mis_dev.write_at((c * SECTOR_SIZE) as u64, old_sec).unwrap();
    }
    mis_dev.sync_data().unwrap();
    let (sb_mis, plan_mis) = SuperblockStore::open(mis_dev).expect("N must win over 1-tag N+1");
    assert_eq!(sb_mis.current(), r_n);
    assert!(plan_mis.needs_repair(0));
    assert!(plan_mis.needs_repair(1));
    assert!(!plan_mis.needs_repair(2));
    assert!(!plan_mis.needs_repair(3));
    assert!(!plan_mis.needs_repair(4));
}

#[test]
fn superblock_d17_d18_prevents_rollback_repairs_before_advance_and_verifies_repair() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let r0 = SuperblockRecord::bootstrap(voters);
    let mut r1 = r0.next_update();
    r1.term = 2;
    r1.voted_for = 1;
    let mut r2 = r1.next_update();
    r2.term = 3;
    r2.voted_for = 2;

    let make_2_3_disk = || {
        let mut dev = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
        let mut s = [0u8; SECTOR_SIZE];
        for c in 0..2 {
            r1.encode_sector(c as u16, &mut s);
            dev.write_at((c * SECTOR_SIZE) as u64, &s).unwrap();
        }
        for c in 2..SUPERBLOCK_COPIES {
            r0.encode_sector(c as u16, &mut s);
            dev.write_at((c * SECTOR_SIZE) as u64, &s).unwrap();
        }
        dev.sync_data().unwrap();
        dev
    };

    // D-17a: Open [r1, r1, r0, r0, r0], skip repair(), call commit_update(r2).
    // `open()` auto-repairs copy 2 (1 sync -> [r1, r1, r1, r0, r0]), then `commit_update(r2)`
    // repairs copies 3 & 4 (2 syncs) + writes copies 0..5 of r2 (5 syncs) = 8 snapshots!
    // Every single intermediate sync_data() snapshot MUST recover r1 or r2 — NEVER roll back to r0!
    let rec_dev = RecordingSyncDevice::new(make_2_3_disk());
    let (mut sb, plan) = SuperblockStore::open(rec_dev).expect("open 2/5 r1");
    assert_eq!(sb.current(), r1);
    assert_eq!(plan.damaged_mask, 0b11000);
    sb.commit_update(r2).expect("auto-repair then commit r2");
    assert_eq!(sb.current(), r2);
    assert_eq!(sb.device().snapshots.len(), 8);
    for (step, snap) in sb.device().snapshots.iter().enumerate() {
        let (reopened, _) =
            SuperblockStore::open(snap.clone()).expect("intermediate crash sync step MUST open");
        assert!(
            reopened.current() == r1 || reopened.current() == r2,
            "D-17 rollback detected at sync step {step}: got seq={}",
            reopened.current().sequence
        );
    }

    // D-17b: When 2 copies (2 & 3) suffer permanent EIO on [r1, r1, r0, r0, r0], `open()` repairs
    // copy 4 to reach 3 durable copies, and `commit_update(r2)` MUST fail closed (3 < 4) and
    // poison BEFORE touching copies 0, 1, 4 (which still hold r1)!
    let mut eio_2_3 = make_2_3_disk();
    eio_2_3.eio_write_range = Some((2 * SECTOR_SIZE as u64)..(4 * SECTOR_SIZE as u64));
    let (mut sb_eio, _) = SuperblockStore::open(eio_2_3).expect("open [r1,r1,r0,r0,r0]");
    assert!(matches!(
        sb_eio.commit_update(r2),
        Err(StorageError::SuperblockWriteQuorumLost {
            verified: 3,
            required: SUPERBLOCK_WRITE_QUORUM,
        })
    ));
    assert!(sb_eio.is_poisoned());
    let (reopened_still_r1, _) =
        SuperblockStore::open(sb_eio.device().clone()).expect("copies 0,1,4 must still hold r1");
    assert_eq!(reopened_still_r1.current(), r1);

    // D-17c: Defense-in-depth in open(): a crafted [r2, r1, r0, r0, r0] disk MUST fail closed
    // with SuperblockParentMismatch { sequence: 2 }, never silently roll back to r0!
    let mut rollback_disk = make_2_3_disk();
    let mut s2 = [0u8; SECTOR_SIZE];
    r2.encode_sector(0, &mut s2);
    rollback_disk.write_at(0, &s2).unwrap();
    rollback_disk.sync_data().unwrap();
    assert!(matches!(
        SuperblockStore::open(rollback_disk),
        Err(StorageError::SuperblockParentMismatch { sequence: 2 })
    ));

    // D-18a: Transient 1-copy EIO during format() OR commit_update(r1) heals copy 4 on next commit!
    let mut fmt_5of5 = SuperblockStore::format(
        RecordingSyncDevice::new(FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES)),
        r0,
    )
    .unwrap();
    fmt_5of5.device_mut().snapshots.clear();
    fmt_5of5.commit_update(r1).unwrap();
    assert_eq!(
        fmt_5of5.device().snapshots.len(),
        5,
        "5/5 format must leave unrepaired_mask == 0 (5 syncs on commit_update)"
    );

    let mut fmt_4of5_dev = RecordingSyncDevice::new(FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES));
    fmt_4of5_dev.inner.eio_write_range = Some((4 * SECTOR_SIZE as u64)..(5 * SECTOR_SIZE as u64));
    let mut fmt_4of5 = SuperblockStore::format(fmt_4of5_dev, r0).unwrap();
    fmt_4of5.device_mut().inner.eio_write_range = None;
    fmt_4of5.device_mut().snapshots.clear();
    fmt_4of5.commit_update(r1).unwrap();
    assert_eq!(
        fmt_4of5.device().snapshots.len(),
        6,
        "4/5 format must track copy 4 in unrepaired_mask (1 heal + 5 writes = 6 syncs)"
    );

    let mut base = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
    let mut sb_d18 = SuperblockStore::format(RecordingSyncDevice::new(base.clone()), r0).unwrap();
    sb_d18.device_mut().inner.eio_write_range =
        Some((4 * SECTOR_SIZE as u64)..(5 * SECTOR_SIZE as u64));
    sb_d18.commit_update(r1).expect("4/5 commit r1 succeeds");
    // Clear transient EIO on copy 4 and commit r2
    sb_d18.device_mut().inner.eio_write_range = None;
    sb_d18.device_mut().snapshots.clear();
    sb_d18
        .commit_update(r2)
        .expect("heal copy 4 then commit r2");
    // Snapshot 0 healed copy 4 to r1; Snapshot 1 wrote copy 0 of r2 -> [r2, r1, r1, r1, r1]!
    assert_eq!(sb_d18.device().snapshots.len(), 6);
    let mut crash_after_copy0_torn_copy1 = sb_d18.device().snapshots[1].clone();
    crash_after_copy0_torn_copy1.inject_bit_flip(SECTOR_SIZE + 20, 0xFF);
    let (recovered_after_tear, _) =
        SuperblockStore::open(crash_after_copy0_torn_copy1).expect("D-18: 3 copies of r1 survive!");
    assert_eq!(recovered_after_tear.current(), r1);

    // Permanent 1-copy EIO still permits 4/5 format and subsequent 4/5 commit_update!
    base.eio_write_range = Some((4 * SECTOR_SIZE as u64)..(5 * SECTOR_SIZE as u64));
    let mut sb_perm = SuperblockStore::format(base, r0).expect("4/5 format ok");
    sb_perm.commit_update(r1).expect("4/5 commit r1 ok");
    sb_perm.commit_update(r2).expect("4/5 commit r2 ok");
    assert_eq!(sb_perm.current(), r2);

    // D-18b: Explicit repair(plan) on a SINGLE damaged copy [r1, r1, r1, r1, r0] clears that bit
    // in unrepaired_mask (5 syncs on commit_update, not 6); and silent write drop across 2 damaged
    // copies [r1, r1, r1, r0, r0] fails closed with exact intact count `verified: 3 < required: 4`
    // and poisons handle!
    let make_4_1_disk = || {
        let mut dev = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
        let mut s = [0u8; SECTOR_SIZE];
        for c in 0..4 {
            r1.encode_sector(c as u16, &mut s);
            dev.write_at((c * SECTOR_SIZE) as u64, &s).unwrap();
        }
        r0.encode_sector(4, &mut s);
        dev.write_at((4 * SECTOR_SIZE) as u64, &s).unwrap();
        dev.sync_data().unwrap();
        dev
    };
    let (mut sb_clean, plan_clean) =
        SuperblockStore::open(RecordingSyncDevice::new(make_4_1_disk())).unwrap();
    sb_clean.repair(plan_clean).unwrap();
    sb_clean.device_mut().snapshots.clear();
    sb_clean.commit_update(r2).unwrap();
    assert_eq!(
        sb_clean.device().snapshots.len(),
        5,
        "explicit single-copy repair() must clear its unrepaired_mask bit"
    );

    let make_3_2_disk = || {
        let mut dev = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
        let mut s = [0u8; SECTOR_SIZE];
        for c in 0..3 {
            r1.encode_sector(c as u16, &mut s);
            dev.write_at((c * SECTOR_SIZE) as u64, &s).unwrap();
        }
        for c in 3..SUPERBLOCK_COPIES {
            r0.encode_sector(c as u16, &mut s);
            dev.write_at((c * SECTOR_SIZE) as u64, &s).unwrap();
        }
        dev.sync_data().unwrap();
        dev
    };
    let (mut sb_drop, plan_drop) =
        SuperblockStore::open(RecordingSyncDevice::new(make_3_2_disk())).unwrap();
    sb_drop.device_mut().silent_drop_writes = true;
    assert!(matches!(
        sb_drop.repair(plan_drop),
        Err(StorageError::SuperblockWriteQuorumLost {
            verified: 3,
            required: SUPERBLOCK_WRITE_QUORUM,
        })
    ));
    assert!(sb_drop.is_poisoned());

    // sync_data failure during auto-repair poisons handle!
    let (mut sb_sync_fail, _) =
        SuperblockStore::open(RecordingSyncDevice::new(make_2_3_disk())).unwrap();
    sb_sync_fail.device_mut().fail_sync = true;
    assert!(matches!(
        sb_sync_fail.commit_update(r2),
        Err(StorageError::Io(_))
    ));
    assert!(sb_sync_fail.is_poisoned());
}

#[test]
fn wal_circular_prepare_ring_wrap_sustained_load_boundaries_and_recovery() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let genesis_anchor = PersistedState::bootstrap(voters).log.anchor;

    // 1. Sustained steady load with variable-sized payloads across 30 entries (> 7 full ring
    //    wraps in a 1024-byte prepare ring!) while ALWAYS keeping 2..3 live uncompacted entries!
    let ring_cap = 1024usize;
    let mut wal = TwoRingWal::new(
        FaultyMemDevice::new(ring_cap),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    let sizes = [116usize, 76, 136, 56]; // frame sizes: 260, 220, 280, 200 (variable!)
    let mut all_entries: Vec<(EntryMeta, Vec<u8>)> = Vec::new();
    let mut prev_hash = 0u128;
    let mut recycled_upto: u64 = 0;
    let mut wrap_count = 0usize;
    let mut last_off = 0u64;

    for i in 1u64..=30 {
        let len = sizes[(i as usize) % sizes.len()];
        let payload = vec![(i as u8).wrapping_mul(17).wrapping_add(3); len];
        let entry = make_entry(i, 1, prev_hash, &payload);
        prev_hash = entry.entry_hash;
        all_entries.push((entry, payload.clone()));

        // Try appending; if ring is genuinely full, recycle the oldest live entry one at a time
        // while keeping >= 2 live entries spanning across the boundary!
        let off = loop {
            match wal.append_and_sync(entry, &payload) {
                Ok(off) => break off,
                Err(StorageError::WalCapacityExceeded) => {
                    assert!(
                        i > recycled_upto + 1,
                        "ring must never fail with <= 1 live entry"
                    );
                    recycled_upto += 1;
                    wal.recycle_upto(recycled_upto).expect("recycle prefix");
                }
                Err(e) => {
                    assert!(
                        matches!(e, StorageError::WalCapacityExceeded),
                        "unexpected WAL error at i={i}: {e}"
                    );
                }
            }
        };

        if i > 1 && off == 0 {
            wrap_count += 1;
            // Verify recovery immediately after a wrap with live pre-wrap AND post-wrap entries!
            let cur_anchor = if recycled_upto == 0 {
                genesis_anchor
            } else {
                anchor_at(voters, all_entries[(recycled_upto - 1) as usize].0)
            };
            let report = wal
                .recover(cur_anchor, 4, 1000 + i)
                .expect("recover wrapped WAL intact");
            assert!(
                report.faulty_indices.is_empty(),
                "wrap #{wrap_count} at i={i}: unexpected faulty {:?}",
                report.faulty_indices
            );
            assert!(
                report.truncated_torn_tail.is_empty(),
                "wrap #{wrap_count} at i={i}: stale pre-wrap bytes MUST NOT trigger phantom torn tail {:?}",
                report.truncated_torn_tail
            );
            assert_eq!(report.log.last_index(), i);
            let frame_len = encode_prepare_frame(entry, &payload, wal.segment_gen()).len() as u64;
            assert_eq!(
                report.next_prepare_offset, frame_len,
                "highest_prepare_end MUST reflect physical end of wrapped highest-index slot, not max(end)"
            );
            for live_idx in (recycled_upto + 1)..=i {
                let (_, ref expected_payload) = all_entries[(live_idx - 1) as usize];
                assert_eq!(
                    report.payloads.get(&live_idx),
                    Some(expected_payload),
                    "live wrapped payload mismatch at idx={live_idx}"
                );
            }
        }
        last_off = off;
    }
    assert!(
        wrap_count >= 6,
        "expected >= 6 circular wrap cycles, got {wrap_count} (last_off={last_off})"
    );

    // 2. Exact byte-boundary tests for `allocate_prepare_offset` and `overlaps_live_slot`:
    //    Frame overhead is PREPARE_PREFIX_SIZE + 4 = 144 bytes.
    //    Use a 600-byte ring with 200-byte frames (payload = 56 bytes)!
    let frame_overhead = PREPARE_PREFIX_SIZE + 4;
    let p56 = vec![0x5Au8; 200 - frame_overhead];
    let mut bwal = TwoRingWal::new(
        FaultyMemDevice::new(600),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    // Oversized frame (> cap) rejected cleanly
    let p_huge = vec![0x99u8; 601 - frame_overhead];
    let e_huge = make_entry(1, 1, 0, &p_huge);
    assert!(matches!(
        bwal.append_and_sync(e_huge, &p_huge),
        Err(StorageError::WalCapacityExceeded)
    ));

    // Exact fits: [0, 200), [200, 400), [400, 600) (exact tail fit `400 + 200 == 600`!)
    let b1 = make_entry(1, 1, 0, &p56);
    let b2 = make_entry(2, 1, b1.entry_hash, &p56);
    let b3 = make_entry(3, 1, b2.entry_hash, &p56);
    assert_eq!(bwal.append_and_sync(b1, &p56).unwrap(), 0);
    assert_eq!(bwal.append_and_sync(b2, &p56).unwrap(), 200);
    assert_eq!(bwal.append_and_sync(b3, &p56).unwrap(), 400);

    // Full ring (slot 1 at [0, 200) still live) -> WalCapacityExceeded
    let b4 = make_entry(4, 1, b3.entry_hash, &p56);
    assert!(matches!(
        bwal.append_and_sync(b4, &p56),
        Err(StorageError::WalCapacityExceeded)
    ));

    // Recycle slot 1 -> frees [0, 200). A 201-byte frame at 0 overlaps live slot 2 [200, 400)
    // by 1 byte -> MUST fail!
    bwal.recycle_upto(1).unwrap();
    let p57 = vec![0x5Bu8; 201 - frame_overhead];
    let b4_201 = make_entry(4, 1, b3.entry_hash, &p57);
    assert!(matches!(
        bwal.append_and_sync(b4_201, &p57),
        Err(StorageError::WalCapacityExceeded)
    ));

    // Exact adjacent wrap [0, 200) right before live slot 2 [200, 400) -> MUST succeed!
    assert_eq!(bwal.append_and_sync(b4, &p56).unwrap(), 0);

    // Cursor is now at 200, right against live slot 2 [200, 400) -> MUST reject without overwriting!
    let b5 = make_entry(5, 1, b4.entry_hash, &p56);
    assert!(matches!(
        bwal.append_and_sync(b5, &p56),
        Err(StorageError::WalCapacityExceeded)
    ));
    assert_eq!(bwal.read_payload(2).unwrap(), Some(p56.clone()));

    // Recycle slot 2 -> frees [200, 400). Exact adjacent fit at 200 right after live slot 4 [0, 200)
    // and right before live slot 3 [400, 600) -> MUST succeed!
    bwal.recycle_upto(2).unwrap();
    assert_eq!(bwal.append_and_sync(b5, &p56).unwrap(), 200);

    // Recover with live wrapped entries {3:[400,600), 4:[0,200), 5:[200,400)}!
    let rec_b = bwal.recover(anchor_at(voters, b2), 4, 2000).unwrap();
    assert!(rec_b.faulty_indices.is_empty());
    assert!(rec_b.truncated_torn_tail.is_empty());
    assert_eq!(rec_b.log.last_index(), 5);
    // The tail ends at 400, 112 bytes short of the next subsector boundary: less than a
    // frame prefix, so the next frame starts on that boundary.
    assert_eq!(rec_b.next_prepare_offset, 512);

    // Exact full-cap fit at offset 0 after recycling all but a small gap? Test frame_len == cap
    // after cursor > 0 (recycle all live slots is reset to 0, so test on fresh cursor > 0):
    let p_cap = vec![0x77u8; 600 - frame_overhead];
    let mut cap_wal = TwoRingWal::new(
        FaultyMemDevice::new(600),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    let c1 = make_entry(1, 1, 0, &p56);
    let c2 = make_entry(2, 1, c1.entry_hash, &p_cap);
    cap_wal.append_and_sync(c1, &p56).unwrap();
    cap_wal.recycle_upto(1).unwrap();
    assert_eq!(cap_wal.append_and_sync(c2, &p_cap).unwrap(), 0);

    // 3. Wrapped tail probing (`probe_tail_after_headers`):
    //    Live slots 2:[200,400) and 3:[400,600) in a 650-byte ring (tail [600,650) < min_frame!),
    //    with stale recycled slot 1 intact at [0,200).
    let mut pwal = TwoRingWal::new(
        FaultyMemDevice::new(650),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    pwal.append_and_sync(b1, &p56).unwrap();
    pwal.append_and_sync(b2, &p56).unwrap();
    pwal.append_and_sync(b3, &p56).unwrap();
    pwal.recycle_upto(1).unwrap();
    let a1 = anchor_at(voters, b1);

    // 3a. Clean recovery with stale slot 1 at [0,200) (both intact AND corrupted stale frame
    //     with MAGIC_PREP + index=1 != 4): MUST NOT report phantom torn tail or lost header!
    let clean_rec = pwal.recover(a1, 4, 3000).unwrap();
    assert!(clean_rec.faulty_indices.is_empty());
    assert!(clean_rec.truncated_torn_tail.is_empty());
    assert_eq!(clean_rec.next_prepare_offset, 600);

    pwal.prepares_device_mut().inject_bit_flip(180, 0xFF);
    let stale_corrupt_rec = pwal.recover(a1, 4, 3050).unwrap();
    assert!(stale_corrupt_rec.faulty_indices.is_empty());
    assert!(
        stale_corrupt_rec.truncated_torn_tail.is_empty(),
        "stale corrupt frame with MAGIC_PREP and index=1 != 4 MUST NOT trigger torn tail!"
    );

    // 3b. Complete prepare frame for slot 4 WRAPPED to offset 0 with lost Ring 2 header ->
    //     MUST be detected at offset 0, adopted intact with Ring 2 healed,
    //     and advance `next_prepare_offset` to 200!
    let frame_b4 = encode_prepare_frame(b4, &p56, pwal.segment_gen());
    pwal.prepares_device_mut().write_at(0, &frame_b4).unwrap();
    pwal.prepares_device_mut().sync_data().unwrap();
    let lost_wrap_rec = pwal.recover(a1, 4, 3100).unwrap();
    assert!(lost_wrap_rec.faulty_indices.is_empty());
    assert_eq!(lost_wrap_rec.log.last_index(), 4);
    assert_eq!(lost_wrap_rec.payloads.get(&4), Some(&p56));
    assert!(lost_wrap_rec.truncated_torn_tail.is_empty());
    assert_eq!(lost_wrap_rec.next_prepare_offset, 200);

    // 3c. Torn tail write for slot 4 WRAPPED to offset 0 (corrupt CRC, valid magic+index=4,
    //     blank Ring 2 header) -> MUST be detected at offset 0 as `truncated_torn_tail == vec![4]`!
    let h4_off = pwal.header_offset(4);
    pwal.headers_device_mut()
        .write_at(h4_off, &[0u8; HEADER_SLOT_SIZE])
        .unwrap();
    pwal.headers_device_mut().sync_data().unwrap();
    pwal.prepares_device_mut().inject_bit_flip(180, 0xFF);
    let torn_wrap_rec = pwal.recover(a1, 4, 3200).unwrap();
    assert!(torn_wrap_rec.faulty_indices.is_empty());
    assert_eq!(torn_wrap_rec.truncated_torn_tail, vec![4]);

    // 3d. Tail probe boundary & live-interval overlap guards:
    let mut exact_end_wal = TwoRingWal::new(
        FaultyMemDevice::new(600),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    exact_end_wal.append_and_sync(b1, &p56).unwrap();
    exact_end_wal.append_and_sync(b2, &p56).unwrap();
    let f_b3 = encode_prepare_frame(b3, &p56, 1);
    exact_end_wal
        .prepares_device_mut()
        .write_at(400, &f_b3)
        .unwrap();
    exact_end_wal.prepares_device_mut().sync_data().unwrap();
    let rec_exact_end = exact_end_wal.recover(genesis_anchor, 4, 3210).unwrap();
    assert!(rec_exact_end.faulty_indices.is_empty());
    assert_eq!(rec_exact_end.log.last_index(), 3);
    assert_eq!(rec_exact_end.payloads.get(&3), Some(&p56));
    assert_eq!(rec_exact_end.next_prepare_offset, 600);

    // Overlap guard in `read_complete_prepare_at`: live header 2 points to [200, 400); a 250-byte
    // complete frame for slot 4 starting at 0 extends into [200, 250) -> MUST be rejected!
    let p106 = vec![0x66u8; 250 - frame_overhead];
    let b4_overlap = make_entry(4, 1, b3.entry_hash, &p106);
    let f_b4_ov = encode_prepare_frame(b4_overlap, &p106, pwal.segment_gen());
    let mut ov_wal = TwoRingWal::new(
        FaultyMemDevice::new(650),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    ov_wal.append_and_sync(b1, &p56).unwrap();
    ov_wal.append_and_sync(b2, &p56).unwrap();
    ov_wal.append_and_sync(b3, &p56).unwrap();
    ov_wal.recycle_upto(1).unwrap();
    ov_wal.prepares_device_mut().write_at(0, &f_b4_ov).unwrap();
    ov_wal.prepares_device_mut().sync_data().unwrap();
    let rec_ov = ov_wal.recover(a1, 4, 3220).unwrap();
    assert_eq!(
        rec_ov.faulty_indices,
        vec![2],
        "frame overlapping live interval [200,400) MUST NOT be decoded as lost-header slot 4!"
    );
    assert_eq!(rec_ov.log.last_index(), 3);

    // Overlap guard in `probe_prepare_slot_at`: wrapped slot 4 occupies [0, 180), live slot 2
    // occupies [200, 400); fake MAGIC_PREP + index=5 in the 20-byte gap [180, 200) MUST NOT
    // trigger torn tail because [180, 180 + 144) overlaps live slot 2!
    let p36 = vec![0x44u8; 180 - frame_overhead];
    let b4_short = make_entry(4, 1, b3.entry_hash, &p36);
    let mut gap_wal = TwoRingWal::new(
        FaultyMemDevice::new(650),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    gap_wal.append_and_sync(b1, &p56).unwrap();
    gap_wal.append_and_sync(b2, &p56).unwrap();
    gap_wal.append_and_sync(b3, &p56).unwrap();
    gap_wal.recycle_upto(1).unwrap();
    assert_eq!(gap_wal.append_and_sync(b4_short, &p36).unwrap(), 0);
    let mut fake_magic = [0u8; 16];
    fake_magic[..8].copy_from_slice(b"UNANPRP1");
    fake_magic[8..16].copy_from_slice(&5u64.to_le_bytes());
    gap_wal
        .prepares_device_mut()
        .write_at(180, &fake_magic)
        .unwrap();
    gap_wal.prepares_device_mut().sync_data().unwrap();
    let rec_gap = gap_wal.recover(a1, 4, 3230).unwrap();
    assert!(rec_gap.faulty_indices.is_empty());
    assert!(rec_gap.truncated_torn_tail.is_empty());

    // Exact min_frame (144 B) torn-tail boundary at end of ring vs 142 B (< min_frame):
    let mut exact_torn_wal = TwoRingWal::new(
        FaultyMemDevice::new(200 + frame_overhead),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    exact_torn_wal.append_and_sync(b1, &p56).unwrap();
    let mut torn_hdr = [0u8; 16];
    torn_hdr[..8].copy_from_slice(b"UNANPRP1");
    torn_hdr[8..16].copy_from_slice(&2u64.to_le_bytes());
    exact_torn_wal
        .prepares_device_mut()
        .write_at(200, &torn_hdr)
        .unwrap();
    exact_torn_wal.prepares_device_mut().sync_data().unwrap();
    let rec_et = exact_torn_wal.recover(genesis_anchor, 4, 3240).unwrap();
    assert_eq!(rec_et.truncated_torn_tail, vec![2]);

    let mut short_tail_wal = TwoRingWal::new(
        FaultyMemDevice::new(200 + PREPARE_PREFIX_SIZE + 2),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    short_tail_wal.append_and_sync(b1, &p56).unwrap();
    short_tail_wal
        .prepares_device_mut()
        .write_at(200, &torn_hdr)
        .unwrap();
    short_tail_wal.prepares_device_mut().sync_data().unwrap();
    let rec_st = short_tail_wal.recover(genesis_anchor, 4, 3250).unwrap();
    assert!(rec_st.truncated_torn_tail.is_empty());

    // 4. `mark_header_faulty` on highest slot (`prepare_len == 0`) MUST NOT reset
    //    `next_prepare_offset` back to 0!
    let mut fwal = TwoRingWal::new(
        FaultyMemDevice::new(4096),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    fwal.append_and_sync(b1, &p56).unwrap();
    fwal.append_and_sync(b2, &p56).unwrap();
    fwal.mark_header_faulty(3, 1).unwrap();
    let frec = fwal.recover(genesis_anchor, 4, 3300).unwrap();
    assert_eq!(frec.faulty_indices, vec![3]);
    // The tail ends at 400, too close to the subsector boundary for another prefix.
    assert_eq!(frec.next_prepare_offset, 512);

    // 5. Mid-log `repair_slot(2)` -> `recover()` -> `append_and_sync(b4)` MUST advance past
    //    repaired slot 2 (unwrapped) instead of colliding with it!
    let mut rwal = TwoRingWal::new(
        FaultyMemDevice::new(4096),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    rwal.append_and_sync(b1, &p56).unwrap();
    rwal.append_and_sync(b2, &p56).unwrap();
    rwal.append_and_sync(b3, &p56).unwrap();
    rwal.prepares_device_mut().inject_bit_flip(200 + 142, 0x01);
    let r1 = rwal.recover(genesis_anchor, 4, 3400).unwrap();
    assert_eq!(r1.faulty_indices, vec![2]);
    rwal.repair_slot(b2, &p56).unwrap();
    let r2 = rwal.recover(genesis_anchor, 4, 3500).unwrap();
    assert!(r2.faulty_indices.is_empty());
    assert_eq!(r2.next_prepare_offset, 800);
    assert_eq!(rwal.append_and_sync(b4, &p56).unwrap(), 800);
}

#[test]
fn wal_recycle_upto_zeroes_evicted_headers_survives_bitflips_aliasing_and_poison() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let genesis_anchor = PersistedState::bootstrap(voters).log.anchor;

    // 1. Small 8-slot header ring: write 1..=5, inject bit-flip in evicted slot 1's header
    //    BEFORE recycle_upto(2), verify recycle_upto zeroes slots 1 & 2, syncs headers,
    //    survives power loss, and recover(anchor_2) does NOT inflate highest_seen_idx to 9!
    let mut wal = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(8 * HEADER_SLOT_SIZE),
        1,
    );
    let mut entries = Vec::new();
    let mut prev_hash = 0u128;
    for i in 1u64..=5 {
        let p = format!("payload-{i}").into_bytes();
        let e = make_entry(i, 1, prev_hash, &p);
        prev_hash = e.entry_hash;
        wal.append_and_sync(e, &p).unwrap();
        entries.push((e, p));
    }

    // Corrupt slot 1's header on disk BEFORE recycling!
    let h1_off = wal.header_offset(1) as usize;
    let h2_off = wal.header_offset(2) as usize;
    wal.headers_device_mut().inject_bit_flip(h1_off + 24, 0xFF);

    let syncs_before = wal.headers_device().sync_count;
    let new_gen = wal.recycle_upto(2).expect("recycle 1..=2");
    assert_eq!(new_gen, 2);
    assert_eq!(
        wal.headers_device().sync_count,
        syncs_before + 1,
        "recycle_upto MUST sync headers after zeroing evicted slots"
    );

    // Simulate power loss immediately after recycle_upto: zeroed slots MUST persist durably!
    wal.headers_device_mut().simulate_power_loss();
    assert_eq!(
        &wal.headers_device().durable_slice()[h1_off..h1_off + HEADER_SLOT_SIZE],
        &[0u8; HEADER_SLOT_SIZE]
    );
    assert_eq!(
        &wal.headers_device().durable_slice()[h2_off..h2_off + HEADER_SLOT_SIZE],
        &[0u8; HEADER_SLOT_SIZE]
    );

    // Recover from anchor=2: scan checks idx=3..=10 (idx=9 aliases slot 1, idx=10 aliases slot 2)
    let rec = wal
        .recover(anchor_at(voters, entries[1].0), 4, 1000)
        .expect("recover cleanly after zeroed recycled headers");
    assert!(rec.faulty_indices.is_empty());
    assert_eq!(rec.log.last_index(), 5);
    for i in 3u64..=5 {
        assert_eq!(rec.payloads.get(&i), Some(&entries[(i - 1) as usize].1));
    }

    // No-op recycle_upto (nothing evicted) MUST NOT issue an unnecessary sync!
    let syncs_noop = wal.headers_device().sync_count;
    wal.recycle_upto(2).unwrap();
    assert_eq!(wal.headers_device().sync_count, syncs_noop);

    // 2. Bit-flip discovered by recover() BEFORE recycle_upto (slot 3 in `faulty_headers`,
    //    NOT in `slot_locations`!): recycle_upto(3) MUST still zero slot 3's corrupt header!
    let h3_off = wal.header_offset(3) as usize;
    wal.headers_device_mut().inject_bit_flip(h3_off + 24, 0xFF);
    let rec_fault = wal
        .recover(anchor_at(voters, entries[1].0), 4, 1100)
        .unwrap();
    assert_eq!(rec_fault.faulty_indices, vec![3]);
    wal.recycle_upto(3).expect("recycle faulty slot 3");
    assert_eq!(
        &wal.headers_device().durable_slice()[h3_off..h3_off + HEADER_SLOT_SIZE],
        &[0u8; HEADER_SLOT_SIZE]
    );
    let rec_after_fault_recycle = wal
        .recover(anchor_at(voters, entries[2].0), 4, 1200)
        .unwrap();
    assert!(rec_after_fault_recycle.faulty_indices.is_empty());
    assert_eq!(rec_after_fault_recycle.log.last_index(), 5);

    // 3. `mark_header_faulty` removes index from `slot_locations` (D-33) and `recycle_upto`
    //    zeroes the `FLAG_FAULTY_INVALID` header on disk!
    assert!(wal.read_payload(4).unwrap().is_some());
    wal.mark_header_faulty(4, 1).unwrap();
    assert!(
        wal.read_payload(4).unwrap().is_none(),
        "D-33: mark_header_faulty MUST remove index from slot_locations"
    );
    let h4_off = wal.header_offset(4) as usize;
    wal.recycle_upto(4).unwrap();
    assert_eq!(
        &wal.headers_device().durable_slice()[h4_off..h4_off + HEADER_SLOT_SIZE],
        &[0u8; HEADER_SLOT_SIZE]
    );
    // Calling recycle_upto(4) again MUST NOT re-sync (proving faulty slot 4 was evicted from faulty_headers)
    let syncs_after_f4 = wal.headers_device().sync_count;
    wal.recycle_upto(4).unwrap();
    assert_eq!(wal.headers_device().sync_count, syncs_after_f4);

    // 4. Aliased live & faulty header protection: in a 4-slot header ring with slots 1..=5,
    //    slot 5 aliases slot 1 (offset 0). recycle_upto(2) MUST zero slot 2 while preserving slot 5!
    let mut alias_wal = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(4 * HEADER_SLOT_SIZE),
        1,
    );
    for (e, p) in &entries {
        alias_wal.append_and_sync(*e, p).unwrap();
    }
    alias_wal.recycle_upto(2).unwrap();
    let rec_alias = alias_wal
        .recover(anchor_at(voters, entries[1].0), 4, 1300)
        .unwrap();
    assert!(rec_alias.faulty_indices.is_empty());
    assert_eq!(rec_alias.log.last_index(), 5);
    assert_eq!(rec_alias.payloads.get(&5), Some(&entries[4].1));

    // Also protect an aliased `faulty_headers` entry (slot 5 marked faulty while evicting 1..=2),
    // AND verify slot 5 remains in `faulty_headers` so a subsequent `recycle_upto(5)` zeroes it!
    let mut alias_faulty = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(4 * HEADER_SLOT_SIZE),
        1,
    );
    for (e, p) in &entries[..4] {
        alias_faulty.append_and_sync(*e, p).unwrap();
    }
    alias_faulty.mark_header_faulty(5, 1).unwrap();
    alias_faulty.recycle_upto(2).unwrap();
    let h5_off = alias_faulty.header_offset(5) as usize;
    assert_ne!(
        &alias_faulty.headers_device().durable_slice()[h5_off..h5_off + HEADER_SLOT_SIZE],
        &[0u8; HEADER_SLOT_SIZE]
    );
    alias_faulty.recycle_upto(5).unwrap();
    assert_eq!(
        &alias_faulty.headers_device().durable_slice()[h5_off..h5_off + HEADER_SLOT_SIZE],
        &[0u8; HEADER_SLOT_SIZE]
    );

    // stage_suffix_tombstones retains `faulty_headers` <= keep_upto so later recycle_upto zeroes them!
    let mut sf_wal = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(8 * HEADER_SLOT_SIZE),
        1,
    );
    for (e, p) in &entries[..3] {
        sf_wal.append_and_sync(*e, p).unwrap();
    }
    sf_wal.mark_header_faulty(1, 1).unwrap();
    let e2_t2_sf = make_entry(2, 2, entries[0].0.entry_hash, b"sf-t2");
    sf_wal.append_and_sync(e2_t2_sf, b"sf-t2").unwrap();
    let h1_sf = sf_wal.header_offset(1) as usize;
    sf_wal.recycle_upto(1).unwrap();
    assert_eq!(
        &sf_wal.headers_device().durable_slice()[h1_sf..h1_sf + HEADER_SLOT_SIZE],
        &[0u8; HEADER_SLOT_SIZE]
    );

    // 5. D-37: write_at EIO on prepares OR headers, and sync_data EIO during recycle_upto,
    //    MUST poison WAL handle until recover()!
    let mut prep_eio = TwoRingWal::new(
        FaultyMemDevice::new(4096),
        FaultyMemDevice::new(8 * HEADER_SLOT_SIZE),
        1,
    );
    prep_eio.prepares_device_mut().read_only = true;
    assert!(
        prep_eio
            .append_and_sync(entries[0].0, &entries[0].1)
            .is_err()
    );
    assert!(prep_eio.is_sync_poisoned());
    prep_eio.prepares_device_mut().read_only = false;
    assert!(matches!(
        prep_eio.recycle_upto(1),
        Err(StorageError::MalformedRecord { .. })
    ));

    let mut hdr_eio = TwoRingWal::new(
        FaultyMemDevice::new(4096),
        FaultyMemDevice::new(8 * HEADER_SLOT_SIZE),
        1,
    );
    hdr_eio.headers_device_mut().read_only = true;
    assert!(
        hdr_eio
            .append_and_sync(entries[0].0, &entries[0].1)
            .is_err()
    );
    assert!(hdr_eio.is_sync_poisoned());
    hdr_eio.headers_device_mut().read_only = false;
    hdr_eio.recover(genesis_anchor, 4, 1500).unwrap();
    assert!(!hdr_eio.is_sync_poisoned());

    let mut sync_eio = TwoRingWal::new(
        FaultyMemDevice::new(4096),
        RecordingSyncDevice::new(FaultyMemDevice::new(8 * HEADER_SLOT_SIZE)),
        1,
    );
    sync_eio
        .append_and_sync(entries[0].0, &entries[0].1)
        .unwrap();
    sync_eio.headers_device_mut().fail_sync = true;
    assert!(matches!(sync_eio.recycle_upto(1), Err(StorageError::Io(_))));
    assert!(sync_eio.is_sync_poisoned());
    sync_eio.headers_device_mut().fail_sync = false;
    assert!(matches!(
        sync_eio.recycle_upto(1),
        Err(StorageError::MalformedRecord { .. })
    ));
}

#[test]
fn wal_p0_preserves_suffix_on_duplicate_append_and_ctrl_repair_and_tombstones_conflicts() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let anchor = PersistedState::bootstrap(voters).log.anchor;

    let p1 = b"committed-1".to_vec();
    let p2 = b"committed-2".to_vec();
    let p3 = b"committed-3".to_vec();
    let e1 = make_entry(1, 1, 0, &p1);
    let e2 = make_entry(2, 1, e1.entry_hash, &p2);
    let e3 = make_entry(3, 1, e2.entry_hash, &p3);

    // 1. P4 Rule 3: Duplicate append_and_sync(e1) MUST NOT tombstone committed slots 2..=3!
    let mut wal = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal.append_and_sync(e1, &p1).unwrap();
    wal.append_and_sync(e2, &p2).unwrap();
    wal.append_and_sync(e3, &p3).unwrap();
    wal.append_and_sync(e1, &p1).unwrap();
    let rec1 = wal.recover(anchor, 4, 100).unwrap();
    assert!(rec1.faulty_indices.is_empty());
    assert_eq!(rec1.log.last_index(), 3, "duplicate append wiped suffix!");
    assert_eq!(rec1.payloads.get(&2), Some(&p2));
    assert_eq!(rec1.payloads.get(&3), Some(&p3));

    // 2. P4 Rule 3: Duplicate append_batch_and_sync(&[(e1, p1), (e2, p2)]) MUST preserve slot 3!
    wal.append_batch_and_sync(&[(e1, &p1), (e2, &p2)]).unwrap();
    let rec2 = wal.recover(anchor, 4, 200).unwrap();
    assert!(rec2.faulty_indices.is_empty());
    assert_eq!(rec2.log.last_index(), 3, "duplicate batch wiped slot 3!");
    assert_eq!(rec2.payloads.get(&3), Some(&p3));

    // 3. P7 CTRL repair via append_and_sync(e1) after CorruptHeader on slot 1 MUST preserve 2..=3!
    let h1_off = wal.header_offset(1) as usize;
    wal.headers_device_mut().inject_bit_flip(h1_off + 12, 0xFF);
    let rec_corrupt = wal.recover(anchor, 4, 300).unwrap();
    assert_eq!(rec_corrupt.faulty_indices, vec![1]);
    wal.append_and_sync(e1, &p1).unwrap();
    let rec_repaired = wal.recover(anchor, 4, 400).unwrap();
    assert!(rec_repaired.faulty_indices.is_empty());
    assert_eq!(
        rec_repaired.log.last_index(),
        3,
        "CTRL repair via append_and_sync wiped intact slots 2..=3!"
    );
    assert_eq!(rec_repaired.payloads.get(&1), Some(&p1));
    assert_eq!(rec_repaired.payloads.get(&2), Some(&p2));
    assert_eq!(rec_repaired.payloads.get(&3), Some(&p3));

    // 4. Duplicate append_and_sync(e1) when slot 2 is corrupt MUST still preserve slot 3
    //    via the `existing_matches` fallback!
    let h2_off = wal.header_offset(2) as usize;
    wal.headers_device_mut().inject_bit_flip(h2_off + 12, 0xFF);
    let _ = wal.recover(anchor, 4, 500).unwrap();
    wal.append_and_sync(e1, &p1).unwrap();
    let rec_mid_corrupt = wal.recover(anchor, 4, 600).unwrap();
    assert_eq!(rec_mid_corrupt.log.last_index(), 3);
    assert_eq!(rec_mid_corrupt.faulty_indices, vec![2]);
    assert_eq!(rec_mid_corrupt.payloads.get(&3), Some(&p3));

    // 5. Same-term divergent hash & parent_hash overwrite when slot 2 is corrupt MUST tombstone 3!
    let mut e1_alt_hash = e1;
    e1_alt_hash.entry_hash ^= 1;
    wal.append_and_sync(e1_alt_hash, &p1).unwrap();
    let rec_alt_hash = wal.recover(anchor, 4, 650).unwrap();
    assert_eq!(rec_alt_hash.log.last_index(), 1);

    let mut wal_parent = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal_parent.append_and_sync(e1, &p1).unwrap();
    wal_parent.append_and_sync(e2, &p2).unwrap();
    wal_parent.append_and_sync(e3, &p3).unwrap();
    wal_parent
        .headers_device_mut()
        .inject_bit_flip(h2_off + 12, 0xFF);
    let _ = wal_parent.recover(anchor, 4, 660).unwrap();
    let mut e1_alt_parent = e1;
    e1_alt_parent.parent_hash ^= 1;
    wal_parent.append_and_sync(e1_alt_parent, &p1).unwrap();
    let rec_alt_parent = wal_parent.recover(anchor, 4, 670).unwrap();
    assert_eq!(rec_alt_parent.log.last_index(), 1);

    // 6. FLAG_FAULTY_INVALID fallback: matching term (!= 0) preserves suffix when slot 2 is
    //    corrupt, while term=0 or conflicting term=2 tombstones suffix!
    let mut wal_fi = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal_fi.append_and_sync(e1, &p1).unwrap();
    wal_fi.append_and_sync(e2, &p2).unwrap();
    wal_fi.append_and_sync(e3, &p3).unwrap();
    wal_fi.mark_header_faulty(1, 1).unwrap();
    wal_fi
        .headers_device_mut()
        .inject_bit_flip(h2_off + 12, 0xFF);
    wal_fi.append_and_sync(e1, &p1).unwrap();
    let rec_fi_ok = wal_fi.recover(anchor, 4, 700).unwrap();
    assert_eq!(rec_fi_ok.log.last_index(), 3);
    assert_eq!(rec_fi_ok.payloads.get(&3), Some(&p3));

    // Bug 4: FLAG_FAULTY_INVALID with term == 0 (unknown term) + corrupt slot 2:
    // - Non-conflicting repair/duplicate (`truncate_suffix = false` / `stage_repair`) MUST
    //   preserve intact slot 3 (NEVER tombstone when headers are unreadable!).
    // - Genuine conflicting overwrite (`truncate_suffix = true`) DOES tombstone slots 2..=3!
    wal_fi.mark_header_faulty(1, 0).unwrap();
    wal_fi.stage_append_with_truncate(e1, &p1, false).unwrap();
    wal_fi.sync_both_rings().unwrap();
    let rec_fi_preserved = wal_fi.recover(anchor, 4, 705).unwrap();
    assert_eq!(
        rec_fi_preserved.log.last_index(),
        3,
        "Bug 4: repair/duplicate with truncate_suffix=false MUST preserve intact slot 3!"
    );
    assert_eq!(rec_fi_preserved.faulty_indices, vec![2]);
    assert_eq!(rec_fi_preserved.payloads.get(&3), Some(&p3));

    wal_fi.mark_header_faulty(1, 0).unwrap();
    let e1_conflict_t2 = make_entry(1, 2, 0, &p1);
    wal_fi
        .stage_append_with_truncate(e1_conflict_t2, &p1, true)
        .unwrap();
    wal_fi.sync_both_rings().unwrap();
    let rec_fi_conflict = wal_fi.recover(anchor, 4, 710).unwrap();
    assert_eq!(rec_fi_conflict.log.last_index(), 1);
    assert!(rec_fi_conflict.faulty_indices.is_empty());

    // 7. Higher-term next entry (`next.term > entry.term`): CTRL repair of slot 1 (term 1)
    //    chains into slot 2 (term 2) and preserves slots 2..=3; whereas overwriting slot 1
    //    with term 3 > next.term (2) tombstones slots 2..=3!
    let e2_t2 = make_entry(2, 2, e1.entry_hash, &p2);
    let e3_t2 = make_entry(3, 2, e2_t2.entry_hash, &p3);
    let mut wal_ht = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal_ht.append_and_sync(e1, &p1).unwrap();
    wal_ht.append_and_sync(e2_t2, &p2).unwrap();
    wal_ht.append_and_sync(e3_t2, &p3).unwrap();
    wal_ht
        .headers_device_mut()
        .inject_bit_flip(h1_off + 12, 0xFF);
    let _ = wal_ht.recover(anchor, 4, 720).unwrap();
    wal_ht.append_and_sync(e1, &p1).unwrap();
    let rec_ht = wal_ht.recover(anchor, 4, 730).unwrap();
    assert!(rec_ht.faulty_indices.is_empty());
    assert_eq!(rec_ht.log.last_index(), 3);

    // Crafted term-3 entry sharing e1's entry_hash (testing `next.term >= entry.term` guard!)
    let mut e1_t3_same_hash = e1;
    e1_t3_same_hash.term = 3;
    wal_ht.append_and_sync(e1_t3_same_hash, &p1).unwrap();
    let rec_t3 = wal_ht.recover(anchor, 4, 740).unwrap();
    assert_eq!(rec_t3.log.last_index(), 1);

    // 8. Genuine conflicting batch overwrite [(e1_t2, p1), (e2_t2_new, p2)] over 1(t1)..=3(t1)
    //    MUST tombstone slot 3!
    let mut wal_bconf = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal_bconf
        .append_batch_and_sync(&[(e1, &p1), (e2, &p2), (e3, &p3)])
        .unwrap();
    let e1_t2 = make_entry(1, 2, 0, &p1);
    let e2_t2_c = make_entry(2, 2, e1_t2.entry_hash, &p2);
    wal_bconf
        .append_batch_and_sync(&[(e1_t2, &p1), (e2_t2_c, &p2)])
        .unwrap();
    let rec_bc = wal_bconf.recover(anchor, 4, 800).unwrap();
    assert!(rec_bc.faulty_indices.is_empty());
    assert_eq!(rec_bc.log.last_index(), 2);
    assert_eq!(rec_bc.log.last_term(), 2);

    // 9. D-32: Off-by-one tombstone aliasing in a 4-slot header ring!
    //    Write 1..=6 (highest_written_index=6), then truncate_suffix_above(1): MUST tombstone
    //    2..=4 (header_slots - 1 = 3 slots) without wrapping around onto slot 1's own header,
    //    and evict 5 & 6 from slot_locations!
    let mut wal_d32 = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(4 * HEADER_SLOT_SIZE),
        1,
    );
    let mut prev = 0u128;
    for i in 1u64..=6 {
        let p = format!("d32-{i}").into_bytes();
        let e = make_entry(i, 1, prev, &p);
        prev = e.entry_hash;
        wal_d32.append_and_sync(e, &p).unwrap();
    }
    // Re-write slot 1 in term 2 (conflicting overwrite of 1 when highest_written_index == 6!)
    wal_d32.append_and_sync(e1_t2, &p1).unwrap();
    assert!(wal_d32.read_payload(5).unwrap().is_none());
    assert!(wal_d32.read_payload(6).unwrap().is_none());
    let rec_d32 = wal_d32.recover(anchor, 4, 900).unwrap();
    assert!(
        rec_d32.faulty_indices.is_empty(),
        "D-32: tombstone loop MUST NOT wrap onto keep_upto's own header!"
    );
    assert_eq!(rec_d32.log.last_index(), 1);
    assert_eq!(rec_d32.log.last_term(), 2);
    assert_eq!(rec_d32.payloads.get(&1), Some(&p1));
}

#[test]
fn wal_d20_d21_d33_d34_term_monotonicity_unpinned_mismatch_tail_offset_and_tombstone_lost_header() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let anchor = PersistedState::bootstrap(voters).log.anchor;

    let p1 = b"slot-1-body".to_vec();
    let p2 = b"slot-2-body".to_vec();
    let p3 = b"slot-3-body".to_vec();
    let p4 = b"slot-4-body".to_vec();
    let e1 = make_entry(1, 1, 0, &p1);
    let e2 = make_entry(2, 1, e1.entry_hash, &p2);
    let e3 = make_entry(3, 1, e2.entry_hash, &p3);
    let e4 = make_entry(4, 1, e3.entry_hash, &p4);

    // 1. D-20 + Bug 15 (P1-3): Header-vs-tombstone crash split (slot 2 overwritten by term 2
    //    without tombstoning stale term-1 slots 3 & 4): recover() MUST truncate stale pre-overwrite
    //    slots 3 & 4 cleanly (never accepting term-1 slot 4 intact AND never trapping the node with
    //    ghost `.faulty(0, 0)` placeholders!).
    let mut wal_d20 = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal_d20.append_and_sync(e1, &p1).unwrap();
    wal_d20.append_and_sync(e2, &p2).unwrap();
    wal_d20.append_and_sync(e3, &p3).unwrap();
    wal_d20.append_and_sync(e4, &p4).unwrap();

    // Inject term-2 slot 2 directly into Ring 1 + Ring 2 WITHOUT tombstoning slots 3 & 4
    let e2_t2 = make_entry(2, 2, e1.entry_hash, b"slot-2-term-2");
    let p2_t2 = b"slot-2-term-2".to_vec();
    let f2_t2 = encode_prepare_frame(e2_t2, &p2_t2, 1);
    let off_new = wal_d20.recover(anchor, 4, 100).unwrap().next_prepare_offset;
    wal_d20
        .prepares_device_mut()
        .write_at(off_new, &f2_t2)
        .unwrap();
    wal_d20.prepares_device_mut().sync_data().unwrap();
    let h2_t2 = WalHeaderSlot {
        index: 2,
        term: 2,
        entry_hash: e2_t2.entry_hash,
        parent_hash: e2_t2.parent_hash,
        prepare_offset: off_new,
        prepare_len: f2_t2.len() as u32,
        payload_crc32c: crc32c(&p2_t2),
        segment_gen: 1,
        flags: 1,
    };
    let h2_off = wal_d20.header_offset(2);
    wal_d20
        .headers_device_mut()
        .write_at(h2_off, &h2_t2.encode())
        .unwrap();
    wal_d20.headers_device_mut().sync_data().unwrap();

    // Recovery finishes the truncation on disk, so the cases below start from this copy.
    let reopen_d20 = |wal: &TwoRingWal<FaultyMemDevice, FaultyMemDevice>| {
        TwoRingWal::new(
            wal.prepares_device().clone(),
            wal.headers_device().clone(),
            1,
        )
    };
    let mut wal_unfinished = reopen_d20(&wal_d20);
    let rec_d20 = wal_d20.recover(anchor, 4, 200).unwrap();
    assert!(
        rec_d20.faulty_indices.is_empty(),
        "Bug 15/P1-3: stale pre-overwrite slots 3..4 MUST be truncated cleanly, not ghost faulty"
    );
    assert_eq!(rec_d20.log.last_index(), 2);
    assert_eq!(rec_d20.log.get(2), Some(e2_t2));

    // Also test prep_res == None trust matrix (`hdr_trustworthy` in recover): corrupting stale
    // slot 3's prepare frame STILL truncates stale pre-overwrite suffix cleanly (P1-3)!
    let h3_off = wal_d20.header_offset(3);
    let mut h3_raw = [0u8; HEADER_SLOT_SIZE];
    wal_unfinished
        .headers_device()
        .read_at(h3_off, &mut h3_raw)
        .unwrap();
    let h3 = WalHeaderSlot::decode(&h3_raw).unwrap();
    wal_unfinished
        .prepares_device_mut()
        .inject_bit_flip(h3.prepare_offset as usize + 4, 0xFF);
    let mut wal_d20 = reopen_d20(&wal_unfinished);
    let rec_d20_none = wal_d20.recover(anchor, 4, 210).unwrap();
    assert!(rec_d20_none.faulty_indices.is_empty());
    assert_eq!(rec_d20_none.log.last_index(), 2);

    // D-20 across a corrupt-header gap (`prev_hash_known == false`): corrupting slot 3's header
    // leaves `max_intact_term = 2`, so stale term-1 slot 4 STILL fails `term_ok` and becomes
    // unpinned `(0, 0)` (NEVER accepted as intact!).
    let mut wal_d20 = wal_unfinished;
    wal_d20
        .headers_device_mut()
        .inject_bit_flip(h3_off as usize + 12, 0xFF);
    let mut rec_d20_gap = wal_d20.recover(anchor, 4, 211).unwrap();
    assert_eq!(rec_d20_gap.faulty_indices, vec![3, 4]);
    assert_eq!(rec_d20_gap.log.term_of(3), Some(0));
    assert_eq!(rec_d20_gap.log.term_of(4), Some(0));
    let e3_t2 = make_entry(3, 2, e2_t2.entry_hash, &p3);
    assert!(
        rec_d20_gap.log.repair_faulty_slot(e3_t2),
        "D-20: unpinned slot 3 MUST accept term-2 repair!"
    );

    let mut wal_trust = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal_trust.append_and_sync(e1, &p1).unwrap();
    let t_off2 = wal_trust.append_and_sync(e2, &p2).unwrap();
    wal_trust.append_and_sync(e3, &p3).unwrap();
    wal_trust
        .prepares_device_mut()
        .inject_bit_flip(t_off2 as usize + 4, 0xFF);
    let rec_trust_chain = wal_trust.recover(anchor, 4, 212).unwrap();
    assert_eq!(rec_trust_chain.log.term_of(2), Some(1));
    let t_h1 = wal_trust.header_offset(1) as usize;
    wal_trust
        .headers_device_mut()
        .inject_bit_flip(t_h1 + 12, 0xFF);
    let rec_trust_prev_faulty = wal_trust.recover(anchor, 4, 214).unwrap();
    assert_eq!(rec_trust_prev_faulty.log.term_of(2), Some(1));

    let mut wal_broken_p = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    let e1_t2_bp = make_entry(1, 2, 0, &p1);
    let e2_t2_bp = make_entry(2, 2, e1_t2_bp.entry_hash ^ 0xBEEF, &p2);
    wal_broken_p.append_and_sync(e1_t2_bp, &p1).unwrap();
    let bp_off2 = wal_broken_p.append_and_sync(e2_t2_bp, &p2).unwrap();
    wal_broken_p
        .prepares_device_mut()
        .inject_bit_flip(bp_off2 as usize + 4, 0xFF);
    let rec_bp = wal_broken_p.recover(anchor, 4, 216).unwrap();
    assert_eq!(rec_bp.log.term_of(2), Some(0));

    let mut wal_pf_low = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal_pf_low.append_and_sync(e1_t2_bp, &p1).unwrap();
    wal_pf_low.append_and_sync(e2_t2_bp, &p2).unwrap();
    let pf_off3 = wal_pf_low.append_and_sync(e3, &p3).unwrap();
    let pf_h2 = wal_pf_low.header_offset(2) as usize;
    wal_pf_low
        .headers_device_mut()
        .inject_bit_flip(pf_h2 + 12, 0xFF);
    wal_pf_low
        .prepares_device_mut()
        .inject_bit_flip(pf_off3 as usize + 4, 0xFF);
    let rec_pf_low = wal_pf_low.recover(anchor, 4, 218).unwrap();
    assert_eq!(rec_pf_low.log.term_of(3), Some(0));

    // 2. D-21: PR #2711 view mismatch MUST insert unpinned (term=0, entry_hash=0) placeholder
    //    so `LogWindow::repair_faulty_slot(true_entry)` succeeds instead of deadlocking!
    let mut wal_d21 = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal_d21.append_and_sync(e1, &p1).unwrap();
    let off2 = wal_d21.append_and_sync(e2, &p2).unwrap();
    wal_d21.append_and_sync(e3, &p3).unwrap();
    let bad_hdr2 = WalHeaderSlot {
        index: 2,
        term: 9, // Misdirected wrong term!
        entry_hash: e2.entry_hash ^ 0xDEAD,
        parent_hash: e2.parent_hash,
        prepare_offset: off2,
        prepare_len: encode_prepare_frame(e2, &p2, 1).len() as u32,
        payload_crc32c: crc32c(&p2),
        segment_gen: 1,
        flags: 1,
    };
    let h2_off_d21 = wal_d21.header_offset(2);
    wal_d21
        .headers_device_mut()
        .write_at(h2_off_d21, &bad_hdr2.encode())
        .unwrap();
    wal_d21.headers_device_mut().sync_data().unwrap();

    let mut rec_d21 = wal_d21.recover(anchor, 4, 300).unwrap();
    assert_eq!(rec_d21.faulty_indices, vec![2]);
    assert_eq!(rec_d21.log.term_of(2), Some(0));
    assert!(
        rec_d21.log.repair_faulty_slot(e2),
        "D-21: PR #2711 view mismatch MUST NOT pin untrusted header term and deadlock repair!"
    );
    assert!(!rec_d21.log.is_faulty(2));

    // 3. D-33: Tail CorruptHeader + subsequent lost_header_tail MUST both be discovered and
    //    advance `next_prepare_offset` past both frames so `repair_slot` does NOT overwrite them!
    let mut wal_d33 = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal_d33.append_and_sync(e1, &p1).unwrap();
    wal_d33.append_and_sync(e2, &p2).unwrap();
    let off3 = wal_d33.append_and_sync(e3, &p3).unwrap();
    let len3 = encode_prepare_frame(e3, &p3, 1).len() as u64;
    let off4 = off3 + len3;
    let f4 = encode_prepare_frame(e4, &p4, 1);
    wal_d33.prepares_device_mut().write_at(off4, &f4).unwrap();
    wal_d33.prepares_device_mut().sync_data().unwrap();
    // Corrupt slot 3's Ring 2 header (tail CorruptHeader!) while slot 4's header is blank!
    let h3_off_d33 = wal_d33.header_offset(3) as usize;
    wal_d33
        .headers_device_mut()
        .inject_bit_flip(h3_off_d33 + 12, 0xFF);

    let rec_d33 = wal_d33.recover(anchor, 4, 400).unwrap();
    assert_eq!(rec_d33.faulty_indices, vec![3, 4]);
    let expected_end = off4 + f4.len() as u64;
    assert_eq!(
        rec_d33.next_prepare_offset, expected_end,
        "D-33: next_prepare_offset MUST advance past tail CorruptHeader and lost_header_tail!"
    );
    // Repairing slot 3 writes at `expected_end`, leaving slot 4's prepare frame intact on disk!
    wal_d33.repair_slot(e3, &p3).unwrap();
    let mut verify_f4 = vec![0u8; f4.len()];
    wal_d33
        .prepares_device()
        .read_at(off4, &mut verify_f4)
        .unwrap();
    assert_eq!(
        decode_prepare_frame(&verify_f4).map(|(m, _, _)| m),
        Some(e4),
        "D-33: repair_slot MUST NOT overwrite lost_header_tail frame on disk!"
    );

    // Wrapped tail CorruptHeader (slot 3 wrapped to offset 0, header 3 corrupted):
    let frame_overhead = PREPARE_PREFIX_SIZE + 4;
    let pw = vec![0x33u8; 200 - frame_overhead];
    let w1 = make_entry(1, 1, 0, &pw);
    let w2 = make_entry(2, 1, w1.entry_hash, &pw);
    let w3 = make_entry(3, 1, w2.entry_hash, &pw);
    let mut wal_wcorrupt = TwoRingWal::new(
        FaultyMemDevice::new(450),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal_wcorrupt.append_and_sync(w1, &pw).unwrap();
    wal_wcorrupt.append_and_sync(w2, &pw).unwrap();
    wal_wcorrupt.recycle_upto(1).unwrap();
    assert_eq!(wal_wcorrupt.append_and_sync(w3, &pw).unwrap(), 0);
    let hw3_off = wal_wcorrupt.header_offset(3) as usize;
    wal_wcorrupt
        .headers_device_mut()
        .inject_bit_flip(hw3_off + 12, 0xFF);
    let rec_wc = wal_wcorrupt.recover(anchor_at(voters, w1), 4, 450).unwrap();
    assert_eq!(rec_wc.faulty_indices, vec![3]);
    assert_eq!(rec_wc.next_prepare_offset, 200);

    // 4. D-34: Complete prepare frame written over a prior `FLAG_TRUNCATED` tombstone MUST be
    //    marked `.faulty` (NEVER silently dropped!), while a stale lower-term frame is ignored!
    let mut wal_d34 = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal_d34.append_and_sync(e1, &p1).unwrap();
    wal_d34.append_and_sync(e2, &p2).unwrap();
    wal_d34.append_and_sync(e3, &p3).unwrap();
    // Term-2 overwrite of slot 1 writes FLAG_TRUNCATED tombstones onto slots 2 & 3!
    let e1_t2 = make_entry(1, 2, 0, b"t2-slot-1");
    let p1_t2 = b"t2-slot-1".to_vec();
    wal_d34.append_and_sync(e1_t2, &p1_t2).unwrap();
    let mut wal_d34 = TwoRingWal::new(
        wal_d34.prepares_device().clone(),
        wal_d34.headers_device().clone(),
        1,
    );
    let after_tomb = wal_d34.recover(anchor, 4, 500).unwrap();
    assert_eq!(after_tomb.log.last_index(), 1);
    assert!(after_tomb.faulty_indices.is_empty());

    // First verify BOTH a stale lower-term frame AND a same-term wrong-parent frame at
    // `next_prepare_offset` are NOT resurrected!
    let stale_f2 = encode_prepare_frame(e2, &p2, 1);
    wal_d34
        .prepares_device_mut()
        .write_at(after_tomb.next_prepare_offset, &stale_f2)
        .unwrap();
    wal_d34.prepares_device_mut().sync_data().unwrap();
    let rec_stale = wal_d34.recover(anchor, 4, 510).unwrap();
    assert!(rec_stale.faulty_indices.is_empty());
    assert_eq!(rec_stale.log.last_index(), 1);

    let bad_parent_e2 = make_entry(2, 2, e1_t2.entry_hash ^ 0x1234, b"wrong-parent-t2");
    let bad_parent_f2 = encode_prepare_frame(bad_parent_e2, b"wrong-parent-t2", 1);
    wal_d34
        .prepares_device_mut()
        .write_at(after_tomb.next_prepare_offset, &bad_parent_f2)
        .unwrap();
    wal_d34.prepares_device_mut().sync_data().unwrap();
    let rec_bad_p = wal_d34.recover(anchor, 4, 515).unwrap();
    assert!(rec_bad_p.faulty_indices.is_empty());
    assert_eq!(rec_bad_p.log.last_index(), 1);

    // Now write a valid chained term-2 prepare frame for slot 2 WITHOUT clearing slot 2's
    // FLAG_TRUNCATED tombstone in wal_headers!
    let e2_t2_new = make_entry(2, 2, e1_t2.entry_hash, b"t2-slot-2-lost-hdr");
    let p2_t2_new = b"t2-slot-2-lost-hdr".to_vec();
    let f2_t2_new = encode_prepare_frame(e2_t2_new, &p2_t2_new, 1);
    let old_headers = wal_d34.headers_device().clone();
    assert_eq!(
        wal_d34
            .stage_append_with_truncate(e2_t2_new, &p2_t2_new, false)
            .unwrap(),
        after_tomb.next_prepare_offset
    );
    wal_d34.prepares_device_mut().sync_data().unwrap();
    *wal_d34.headers_device_mut() = old_headers;

    let rec_d34 = wal_d34.recover(anchor, 4, 520).unwrap();
    assert!(
        rec_d34.faulty_indices.is_empty(),
        "unique chained term-2 prepare frame over FLAG_TRUNCATED MUST be adopted intact (never dropped and never halting inter-fsync crashes)!"
    );
    assert_eq!(rec_d34.log.last_index(), 2);
    assert_eq!(rec_d34.log.term_of(2), Some(2));
    assert_eq!(rec_d34.payloads.get(&2), Some(&p2_t2_new));
    assert_eq!(
        rec_d34.next_prepare_offset,
        after_tomb.next_prepare_offset + f2_t2_new.len() as u64
    );
}

#[test]
fn regression_bug4_wal_ctrl_repair_duplicate_and_stale_prepare_ring_variant() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let anchor = PersistedState::bootstrap(voters).log.anchor;

    let p1 = b"acked-entry-1".to_vec();
    let p2 = b"acked-entry-2".to_vec();
    let p3 = b"acked-entry-3".to_vec();
    let e1 = make_entry(1, 1, 0, &p1);
    let e2 = make_entry(2, 1, e1.entry_hash, &p2);
    let e3 = make_entry(3, 1, e2.entry_hash, &p3);

    // 1. Bug 4 (CTRL repair with TWO damaged headers: `s4_wal_ctrl.bfs.out` /
    //    `traces/wal_n5_repair_truncates.ndjson`):
    //    Entries 1..=3 durable -> headers 1 & 2 damaged -> recover marks [1, 2] faulty,
    //    slot 3 intact -> CTRL repairs slot 1 via `stage_repair` (and `stage_append_with_truncate(..., false)`).
    //    MUST NOT write tombstones over headers 2 & 3!
    let mut wal_ctrl = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal_ctrl.append_and_sync(e1, &p1).unwrap();
    wal_ctrl.append_and_sync(e2, &p2).unwrap();
    wal_ctrl.append_and_sync(e3, &p3).unwrap();

    let h1_off = wal_ctrl.header_offset(1) as usize;
    let h2_off = wal_ctrl.header_offset(2) as usize;
    wal_ctrl
        .headers_device_mut()
        .inject_bit_flip(h1_off + 12, 0xFF);
    wal_ctrl
        .headers_device_mut()
        .inject_bit_flip(h2_off + 12, 0xFF);

    let rec_damaged = wal_ctrl.recover(anchor, 4, 100).unwrap();
    assert_eq!(rec_damaged.log.last_index(), 3);
    assert_eq!(rec_damaged.faulty_indices, vec![1, 2]);
    assert_eq!(rec_damaged.payloads.get(&3), Some(&p3));

    // Repair slot 1 via `stage_repair` + `sync_both_rings`
    wal_ctrl.stage_repair(e1, &p1).unwrap();
    wal_ctrl.sync_both_rings().unwrap();

    let rec_after_repair = wal_ctrl.recover(anchor, 4, 200).unwrap();
    assert_eq!(
        rec_after_repair.log.last_index(),
        3,
        "Bug 4: CTRL repair MUST NOT tombstone slots 2..=3 when headers 1 & 2 were unreadable!"
    );
    assert_eq!(rec_after_repair.faulty_indices, vec![2]);
    assert_eq!(rec_after_repair.payloads.get(&1), Some(&p1));
    assert_eq!(rec_after_repair.payloads.get(&3), Some(&p3));

    // 2. Bug 4 (Duplicate AppendReq with TWO damaged headers + mid-write crash: `s4_wal.bfs.out`):
    let mut wal_dup = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal_dup.append_and_sync(e1, &p1).unwrap();
    wal_dup.append_and_sync(e2, &p2).unwrap();
    wal_dup.append_and_sync(e3, &p3).unwrap();
    wal_dup
        .headers_device_mut()
        .inject_bit_flip(h1_off + 12, 0xFF);
    wal_dup
        .headers_device_mut()
        .inject_bit_flip(h2_off + 12, 0xFF);

    // Kernel dispatches duplicate AppendReq(e1) with `truncate_suffix = false`
    let dup_off = wal_dup.stage_append_with_truncate(e1, &p1, false).unwrap();
    // Simulate crash where headers landed while the newly staged prepare frame was torn
    wal_dup.headers_device_mut().sync_data().unwrap();
    wal_dup
        .prepares_device_mut()
        .inject_bit_flip(dup_off as usize + 12, 0xFF);
    wal_dup.prepares_device_mut().sync_data().unwrap();

    let rec_dup = wal_dup.recover(anchor, 4, 300).unwrap();
    assert_eq!(
        rec_dup.log.last_index(),
        3,
        "Bug 4: duplicate AppendReq with truncate_suffix=false MUST preserve acked slots 2..=3!"
    );
    assert_eq!(rec_dup.faulty_indices, vec![1, 2]);
    assert_eq!(rec_dup.payloads.get(&3), Some(&p3));

    // 3. Bug 4 variant (`s4_wal_rest.bfs.out`): stale pre-overwrite version in `wal_prepares`
    //    MUST NOT fabricate a pinned `(term, entry_hash)` placeholder when Ring 2 headers are
    //    unreadable/tombstoned!
    let mut wal_var = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal_var.append_and_sync(e1, &p1).unwrap();
    wal_var.append_and_sync(e2, &p2).unwrap(); // stale e2 (term 1) sits at frm[2]!
    let p2_t2 = b"overwritten-entry-2-term-2".to_vec();
    let e2_t2 = make_entry(2, 2, e1.entry_hash, &p2_t2);
    wal_var.append_and_sync(e2_t2, &p2_t2).unwrap(); // newer e2 (term 2) sits at frm[3]!

    // Corrupt header 1 and place FLAG_TRUNCATED tombstone on header 2 (exact `s4_wal_rest` disk!)
    wal_var
        .headers_device_mut()
        .inject_bit_flip(h1_off + 12, 0xFF);
    let tomb_h2 = WalHeaderSlot {
        index: 2,
        term: 0,
        entry_hash: 0,
        parent_hash: 0,
        prepare_offset: 0,
        prepare_len: 0,
        payload_crc32c: 0,
        segment_gen: 1,
        flags: 0x0000_0004, // FLAG_TRUNCATED
    };
    wal_var
        .headers_device_mut()
        .write_at(h2_off as u64, &tomb_h2.encode())
        .unwrap();
    wal_var.headers_device_mut().sync_data().unwrap();

    let mut rec_var = wal_var.recover(anchor, 4, 400).unwrap();
    assert_eq!(rec_var.faulty_indices, vec![1, 2]);
    assert_eq!(
        rec_var.log.term_of(2),
        Some(0),
        "Bug 4 variant: MUST NOT pin stale term=1 from unreferenced prepare ring frame!"
    );
    assert_eq!(
        rec_var.log.hash_of(2),
        Some(0),
        "Bug 4 variant: MUST NOT pin stale entry_hash from unreferenced prepare ring frame!"
    );
    assert!(
        rec_var.log.repair_faulty_slot(e2_t2),
        "Bug 4 variant: unpinned slot 2 MUST accept true term-2 entry e2_t2!"
    );

    // Also verify Bug 4 variant with BLANK header 2 (no tombstone):
    // e1 synced -> e2_t1 prepare frame written with lost header -> recover -> e2_t2 prepare
    // frame written with lost header -> recover MUST leave slot 2 unpinned (0, 0) so e2_t2 fits!
    let mut wal_blank = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal_blank.append_and_sync(e1, &p1).unwrap();
    let off_after_e1 = wal_blank
        .recover(anchor, 4, 410)
        .unwrap()
        .next_prepare_offset;
    let f2_t1 = encode_prepare_frame(e2, &p2, 1);
    let f2_t2 = encode_prepare_frame(e2_t2, &p2_t2, 1);
    wal_blank
        .prepares_device_mut()
        .write_at(off_after_e1, &f2_t1)
        .unwrap();
    wal_blank
        .prepares_device_mut()
        .write_at(off_after_e1 + f2_t1.len() as u64, &f2_t2)
        .unwrap();
    wal_blank.prepares_device_mut().sync_data().unwrap();
    let mut rec_blank = wal_blank.recover(anchor, 4, 420).unwrap();
    assert_eq!(rec_blank.faulty_indices, vec![2]);
    assert_eq!(rec_blank.log.term_of(2), Some(0));
    assert_eq!(rec_blank.log.hash_of(2), Some(0));
    assert!(rec_blank.log.repair_faulty_slot(e2_t2));
}

#[test]
fn regression_bug15_interrupted_conflict_overwrite_truncates_stale_suffix_for_ctrl_repair() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let anchor = PersistedState::bootstrap(voters).log.anchor;

    let p1_t1 = b"term1-entry-1".to_vec();
    let p2_t1 = b"term1-entry-2".to_vec();
    let p3_t1 = b"term1-entry-3".to_vec();
    let e1_t1 = make_entry(1, 1, 0, &p1_t1);
    let e2_t1 = make_entry(2, 1, e1_t1.entry_hash, &p2_t1);
    let e3_t1 = make_entry(3, 1, e2_t1.entry_hash, &p3_t1);

    // 1. Exact reproduction of Bug 15 (`s4_wal_repair.bfs.out`):
    //    Slots 1..=3 hold term-1 entries. Term-2 leader overwrites slot 1 (`e1_t2`), crashing
    //    so ONLY `hdr[1]` (valid term-2 header) lands while `frm(e1_t2)` is torn/unreadable
    //    AND tombstones over `hdr[2..=3]` do NOT land!
    let mut wal = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal.append_and_sync(e1_t1, &p1_t1).unwrap();
    wal.append_and_sync(e2_t1, &p2_t1).unwrap();
    wal.append_and_sync(e3_t1, &p3_t1).unwrap();
    let next_off = wal.recover(anchor, 4, 100).unwrap().next_prepare_offset;

    let p1_t2 = b"term2-conflict-entry-1".to_vec();
    let e1_t2 = make_entry(1, 2, 0, &p1_t2);
    let f1_t2 = encode_prepare_frame(e1_t2, &p1_t2, 1);
    // Write a torn prepare frame for `e1_t2` (only first 64 bytes landed!)
    wal.prepares_device_mut()
        .inject_linear_torn_write(next_off as usize, &f1_t2, 64);
    // Write intact Ring 2 header for `e1_t2` (WITHOUT writing tombstones on slots 2 & 3!)
    let hdr1_t2 = WalHeaderSlot {
        index: 1,
        term: e1_t2.term,
        entry_hash: e1_t2.entry_hash,
        parent_hash: e1_t2.parent_hash,
        prepare_offset: next_off,
        prepare_len: f1_t2.len() as u32,
        payload_crc32c: crc32c(&p1_t2),
        segment_gen: 1,
        flags: 1, // FLAG_VALID
    };
    let h1_off = wal.header_offset(1);
    wal.headers_device_mut()
        .write_at(h1_off, &hdr1_t2.encode())
        .unwrap();
    wal.headers_device_mut().sync_data().unwrap();

    let mut rec = wal.recover(anchor, 4, 200).unwrap();
    assert_eq!(
        rec.log.last_index(),
        1,
        "Bug 15: stale pre-overwrite entries 2..=3 contradicting intact header 1 MUST be truncated!"
    );
    assert_eq!(rec.faulty_indices, vec![1]);
    assert_eq!(rec.log.term_of(1), Some(2));
    assert_eq!(rec.log.hash_of(1), Some(e1_t2.entry_hash));
    assert!(
        rec.log.can_repair_faulty_slot(e1_t2),
        "Bug 15: CTRL MUST be able to repair faulty slot 1 once stale suffix is truncated!"
    );
    assert!(rec.log.repair_faulty_slot(e1_t2));
    assert!(!rec.log.is_faulty(1));

    // Also verify when stale slot 2's prepare frame is ALSO corrupt while its header still names
    // old `e2_t1`: stale slot 2 MUST still be truncated!
    let h2_off = wal.header_offset(2);
    let mut h2_raw = [0u8; HEADER_SLOT_SIZE];
    wal.headers_device().read_at(h2_off, &mut h2_raw).unwrap();
    let h2 = WalHeaderSlot::decode(&h2_raw).unwrap();
    wal.prepares_device_mut()
        .inject_bit_flip(h2.prepare_offset as usize + 10, 0xFF);
    let mut rec_corrupt_stale = wal.recover(anchor, 4, 250).unwrap();
    assert_eq!(rec_corrupt_stale.log.last_index(), 1);
    assert_eq!(rec_corrupt_stale.faulty_indices, vec![1]);
    assert!(rec_corrupt_stale.log.repair_faulty_slot(e1_t2));

    // 2. Positive control: when slot 1 has a corrupt prepare frame + intact header `e1_t1`,
    //    and slots 2..=3 genuinely chain onto `e1_t1`, slots 2..=3 MUST be preserved intact!
    let mut wal_ok = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    let off1 = wal_ok.append_and_sync(e1_t1, &p1_t1).unwrap();
    wal_ok.append_and_sync(e2_t1, &p2_t1).unwrap();
    wal_ok.append_and_sync(e3_t1, &p3_t1).unwrap();
    wal_ok
        .prepares_device_mut()
        .inject_bit_flip(off1 as usize + 142, 0xFF);
    let mut rec_ok = wal_ok.recover(anchor, 4, 300).unwrap();
    assert_eq!(rec_ok.log.last_index(), 3);
    assert_eq!(rec_ok.faulty_indices, vec![1]);
    assert_eq!(rec_ok.payloads.get(&2), Some(&p2_t1));
    assert_eq!(rec_ok.payloads.get(&3), Some(&p3_t1));
    assert!(rec_ok.log.repair_faulty_slot(e1_t1));
}

#[test]
fn regression_bug11_superblock_open_auto_repairs_preventing_rollback_without_host_repair() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let r0 = SuperblockRecord::bootstrap(voters);
    let mut r1 = r0.next_update();
    r1.term = 2;
    r1.voted_for = 3;

    // 1. Exact reproduction of Bug 11 (`s4_superblock_sector.bfs.out`):
    //    Power fails mid-update leaving only 2 copies of r1 and 3 copies of r0: [r1, r1, r0, r0, r0].
    let make_split_disk = || {
        let mut dev = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
        let mut s = [0u8; SECTOR_SIZE];
        for c in 0..2 {
            r1.encode_sector(c as u16, &mut s);
            dev.write_at((c * SECTOR_SIZE) as u64, &s).unwrap();
        }
        for c in 2..SUPERBLOCK_COPIES {
            r0.encode_sector(c as u16, &mut s);
            dev.write_at((c * SECTOR_SIZE) as u64, &s).unwrap();
        }
        dev.sync_data().unwrap();
        dev
    };

    // Host calls `open()` and IGNORES `plan` (never calls `repair()`!).
    let (sb, plan) = SuperblockStore::open(make_split_disk()).expect("open 2/5 r1");
    assert_eq!(sb.current(), r1);
    assert!(
        !plan.needs_repair(2),
        "Bug 11: open() MUST auto-repair copy 2 to guarantee >= 3 durable copies before returning"
    );

    // Lose copy 0 + simulate power loss + restart -> MUST still recover r1 (NO rollback to r0!).
    let mut after_loss = sb.device().clone();
    after_loss.simulate_power_loss();
    after_loss.inject_bit_flip(20, 0xFF); // wipe copy 0
    let (reopened, _) =
        SuperblockStore::open(after_loss).expect("Bug 11: MUST open r1 after single-sector loss");
    assert_eq!(
        reopened.current(),
        r1,
        "Bug 11: superblock MUST NOT roll back to r0 after single-sector loss!"
    );

    // 2. With 1 dead sector (`copy 2` EIO during `open()`), `open()` skips dead copy 2 and
    //    repairs copy 3 to reach 3 durable copies -> still survives losing copy 0!
    let mut one_dead = make_split_disk();
    one_dead.eio_write_range = Some((2 * SECTOR_SIZE as u64)..(3 * SECTOR_SIZE as u64));
    let (sb_dead, plan_dead) = SuperblockStore::open(one_dead).expect("open skips dead copy 2");
    assert_eq!(sb_dead.current(), r1);
    assert!(plan_dead.needs_repair(2));
    assert!(!plan_dead.needs_repair(3));
    let mut loss_after_dead = sb_dead.device().clone();
    loss_after_dead.simulate_power_loss();
    loss_after_dead.inject_bit_flip(20, 0xFF); // wipe copy 0
    let (reopened_dead, _) = SuperblockStore::open(loss_after_dead)
        .expect("Bug 11: MUST still open r1 with 1 dead sector + 1 lost sector");
    assert_eq!(reopened_dead.current(), r1);

    // 3. Fail closed if ALL non-winner copies are unwritable (cannot reach 3 durable copies).
    let mut all_dead = make_split_disk();
    all_dead.eio_write_range =
        Some((2 * SECTOR_SIZE as u64)..((SUPERBLOCK_COPIES * SECTOR_SIZE) as u64));
    assert!(matches!(
        SuperblockStore::open(all_dead),
        Err(StorageError::SuperblockWriteQuorumLost {
            verified: 2,
            required: SUPERBLOCK_OPEN_REPAIR_QUORUM,
        })
    ));
}

#[test]
fn regression_bug14_superblock_survives_dead_sector_fork_parent_mismatch_and_mid_update_crash() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let r0 = SuperblockRecord::bootstrap(voters);
    let mut r1_a = r0.next_update();
    r1_a.term = 2;
    let mut r1_b = r0.next_update();
    r1_b.term = 3;
    let mut r2 = r1_b.next_update();
    r2.term = 4;

    // Headroom check with embedded `SnapshotAnchor.dedup_ring` (1,540 B) inside 4 KiB sector!
    let free_sector_bytes = SECTOR_SIZE - SUPERBLOCK_RECORD_BYTES;
    assert_eq!(SUPERBLOCK_RECORD_BYTES, 1724);
    assert!(
        free_sector_bytes >= 1800,
        "4 KiB sector must keep >= 1800 bytes headroom after dedup_ring (got {free_sector_bytes})"
    );

    // 1. Bug 14 Counterexample #1 (`s4_superblock_fork.bfs.out` / `traces/sb_brick_fork.ndjson`
    //    & `traces/sb_brick_parent.ndjson`):
    //    Power fails after writing copy 0 of r1_a -> copy 0 becomes permanently write-EIO!
    let base_sb =
        SuperblockStore::format(FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES), r0).unwrap();
    let mut dev = base_sb.device().clone();
    let mut sec = [0u8; SECTOR_SIZE];
    r1_a.encode_sector(0, &mut sec);
    dev.write_at(0, &sec).unwrap();
    dev.sync_data().unwrap();
    dev.eio_write_range = Some(0..(SECTOR_SIZE as u64)); // copy 0 permanently write-EIO!

    // `open()` selects r0 (4/5), and `repair(plan)` tolerates dead copy 0 without poisoning!
    let (mut sb, plan) = SuperblockStore::open(RecordingSyncDevice::new(dev)).expect("open r0");
    assert_eq!(sb.current(), r0);
    assert!(plan.needs_repair(0));
    sb.repair(plan)
        .expect("Bug 14: repair() MUST tolerate 1 dead sector when >= 4/5 copies are intact");
    assert!(!sb.is_poisoned());

    // Commit r1_b (same sequence=1 as stray r1_a on dead copy 0!) -> succeeds on copies 1..5!
    sb.commit_update(r1_b)
        .expect("Bug 14: commit_update(r1_b) succeeds on 4 working copies");
    assert_eq!(sb.current(), r1_b);

    // Restart & reopen `[r1_a, r1_b, r1_b, r1_b, r1_b]` -> 4 equal copies win over 1 stray!
    let (reopened_fork_4v1, _) = SuperblockStore::open(sb.device().inner.clone())
        .expect("Bug 14: 4 equal copies of r1_b MUST beat 1 stray r1_a at same sequence!");
    assert_eq!(reopened_fork_4v1.current(), r1_b);

    // Also verify 3 equal copies vs 1 stray + 1 torn: `[r1_a, r1_b, r1_b, r1_b, torn]`!
    let mut fork_3v1 = sb.device().inner.clone();
    fork_3v1.inject_bit_flip(4 * SECTOR_SIZE + 20, 0xFF);
    let (reopened_fork_3v1, _) = SuperblockStore::open(fork_3v1)
        .expect("Bug 14: 3 equal copies of r1_b MUST beat 1 stray r1_a!");
    assert_eq!(reopened_fork_3v1.current(), r1_b);

    // Now commit r2 (child of r1_b) with dead copy 0 still holding r1_a (`sb_brick_parent.ndjson`):
    sb.device_mut().snapshots.clear();
    sb.commit_update(r2)
        .expect("Bug 14: commit_update(r2) succeeds on 4 working copies");
    assert_eq!(sb.current(), r2);

    // Restart & reopen `[r1_a, r2, r2, r2, r2]` -> 4 equal copies win over 1 wrong-parent stray!
    let (reopened_parent_4v1, _) = SuperblockStore::open(sb.device().inner.clone())
        .expect("Bug 14: 4 equal copies of r2 MUST beat 1 stray wrong-parent r1_a!");
    assert_eq!(reopened_parent_4v1.current(), r2);

    // Verify 3 equal copies vs 1 wrong-parent stray + 1 torn: `[r1_a, r2, r2, r2, torn]`!
    let mut parent_3v1 = sb.device().inner.clone();
    parent_3v1.inject_bit_flip(4 * SECTOR_SIZE + 20, 0xFF);
    let (reopened_parent_3v1, _) = SuperblockStore::open(parent_3v1)
        .expect("Bug 14: 3 equal copies of r2 MUST beat 1 stray wrong-parent r1_a!");
    assert_eq!(reopened_parent_3v1.current(), r2);

    // Verify EVERY intermediate sync snapshot + torn-next-copy crash during commit_update(r2)
    // with stray r1_a on dead copy 0 opens cleanly as r1_b or r2!
    for (step, snap) in sb.device().snapshots.iter().enumerate() {
        let (reopened, _) = SuperblockStore::open(snap.clone())
            .expect("Bug 14: every sync snapshot during r2 with dead copy 0 MUST open");
        assert!(
            reopened.current() == r1_b || reopened.current() == r2,
            "unexpected record at step {step}"
        );
        // Tear the next working sector (copies 1..5) to model mid-write power loss!
        let next_copy = step + 2;
        if next_copy < SUPERBLOCK_COPIES {
            let mut torn = snap.clone();
            torn.inject_bit_flip(next_copy * SECTOR_SIZE + 20, 0xFF);
            let (reopened_torn, _) = SuperblockStore::open(torn).expect(
                "Bug 14: mid-write torn sector during r2 with stray dead copy 0 MUST open!",
            );
            assert!(reopened_torn.current() == r1_b || reopened_torn.current() == r2);
        }
    }

    // 2. Bug 14 Counterexample #2 (`s4_superblock_dead.bfs.out` / `traces/sb_brick_no_quorum.ndjson`):
    //    Copy 0 is permanently dead (unreadable + write-EIO), r1 committed on copies 1..5,
    //    then power fails mid-update of r2 tearing copy 2 -> `[dead, r2, torn, r1, r1]`!
    let mut dev_dead = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
    dev_dead.eio_write_range = Some(0..(SECTOR_SIZE as u64));
    dev_dead.eio_read_range = Some(0..(SECTOR_SIZE as u64));
    let mut sb_dead =
        SuperblockStore::format(RecordingSyncDevice::new(dev_dead), r0).expect("4/5 format");
    sb_dead.commit_update(r1_b).expect("4/5 commit r1_b");
    sb_dead.device_mut().snapshots.clear();
    sb_dead.commit_update(r2).expect("4/5 commit r2");
    // Snapshot 0 wrote copy 1 = r2 -> `[dead, r2, r1_b, r1_b, r1_b]`.
    // Tear copy 2 -> `[dead, r2, torn, r1_b, r1_b]` (exact Bug 14 Counterexample #2!).
    let mut mid_crash = sb_dead.device().snapshots[0].clone();
    mid_crash.inject_bit_flip(2 * SECTOR_SIZE + 20, 0xFF);
    let (recovered_ce2, _) = SuperblockStore::open(mid_crash)
        .expect("Bug 14 CE#2: [dead, r2, torn, r1_b, r1_b] MUST open cleanly as r1_b!");
    assert_eq!(recovered_ce2.current(), r1_b);

    // Exhaustively check tearing EVERY working sector (copies 1..5) at its write point with dead copy 0!
    for torn_copy in 1..SUPERBLOCK_COPIES {
        let mut disk = if torn_copy == 1 {
            // Before copy 1 finished: `[dead, torn, r1_b, r1_b, r1_b]`
            let mut d = sb_dead.device().snapshots[0].clone();
            let mut s1 = [0u8; SECTOR_SIZE];
            r1_b.encode_sector(1, &mut s1);
            d.write_at(SECTOR_SIZE as u64, &s1).unwrap();
            d.sync_data().unwrap();
            d
        } else {
            sb_dead.device().snapshots[torn_copy - 2].clone()
        };
        disk.inject_bit_flip(torn_copy * SECTOR_SIZE + 20, 0xFF);
        let (rec, _) = SuperblockStore::open(disk)
            .expect("Bug 14 CE#2: tearing ANY working copy with 1 dead sector MUST still open!");
        assert!(rec.current() == r1_b || rec.current() == r2);
    }

    // 3. Strict genuine-fork and double-stray rejection MUST remain enforced!
    //    [r1_a, r1_a, r1_b, r1_b, r1_b] (2 vs 3 at same seq) -> SuperblockFork!
    let mut real_fork = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
    for c in 0..2 {
        r1_a.encode_sector(c as u16, &mut sec);
        real_fork.write_at((c * SECTOR_SIZE) as u64, &sec).unwrap();
    }
    for c in 2..SUPERBLOCK_COPIES {
        r1_b.encode_sector(c as u16, &mut sec);
        real_fork.write_at((c * SECTOR_SIZE) as u64, &sec).unwrap();
    }
    real_fork.sync_data().unwrap();
    assert!(matches!(
        SuperblockStore::open(real_fork),
        Err(StorageError::SuperblockFork { sequence: 1 })
    ));

    //    [r1_a, r1_a, r2, r2, r2] (2 copies of wrong parent) -> SuperblockParentMismatch!
    let mut bad_parents = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
    for c in 0..2 {
        r1_a.encode_sector(c as u16, &mut sec);
        bad_parents
            .write_at((c * SECTOR_SIZE) as u64, &sec)
            .unwrap();
    }
    for c in 2..SUPERBLOCK_COPIES {
        r2.encode_sector(c as u16, &mut sec);
        bad_parents
            .write_at((c * SECTOR_SIZE) as u64, &sec)
            .unwrap();
    }
    bad_parents.sync_data().unwrap();
    assert!(matches!(
        SuperblockStore::open(bad_parents),
        Err(StorageError::SuperblockParentMismatch { sequence: 2 })
    ));
}

#[test]
fn regression_bug6_superblock_dedup_ring_roundtrip_and_invalid_bounds_rejected() {
    use unanime_kernel::{DedupRing, MAX_DEDUP_ENTRIES};

    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let r0 = SuperblockRecord::bootstrap(voters);
    let mut sb = SuperblockStore::format(FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES), r0).unwrap();

    // 1. Partial non-empty dedup_ring survives commit_update -> open -> repair.
    let mut r1 = r0.next_update();
    r1.snapshot_anchor.index = 12;
    r1.snapshot_anchor.dedup_ring.record(7, 1, 10);
    r1.snapshot_anchor.dedup_ring.record(7, 2, 11);
    r1.snapshot_anchor.dedup_ring.record(8, 1, 12);
    assert_ne!(
        r1.self_hash(),
        {
            let mut empty = r1;
            empty.snapshot_anchor.dedup_ring = DedupRing::new();
            empty.self_hash()
        },
        "self_hash MUST cover SnapshotAnchor.dedup_ring"
    );
    sb.commit_update(r1).unwrap();

    // 2. Full wrapped 64-entry dedup_ring (cursor = 9) survives commit_update + single-sector flip + reopen.
    let mut r2 = r1.next_update();
    r2.snapshot_anchor.index = 100;
    let mut ring = DedupRing::new();
    for seq in 1..=(MAX_DEDUP_ENTRIES as u64 + 9) {
        ring.record(500, seq, 20 + seq);
    }
    assert_eq!(ring.len(), MAX_DEDUP_ENTRIES);
    assert_eq!(ring.cursor(), 9);
    r2.snapshot_anchor.dedup_ring = ring;
    sb.commit_update(r2).unwrap();

    let mut dev = sb.device().clone();
    // Corrupt inside copy 2's dedup_ring area -> open recovers exact ring and schedules repair.
    dev.inject_bit_flip(2 * SECTOR_SIZE + 500, 0xFF);
    let (mut reopened, plan) = SuperblockStore::open(dev).unwrap();
    assert_eq!(reopened.current(), r2);
    assert_eq!(reopened.current().snapshot_anchor.dedup_ring, ring);
    assert!(plan.needs_repair(2));
    reopened.repair(plan).unwrap();

    // 3. Crafted sectors with validly recomputed self_hash + CRC32C but illegal dedup_ring
    //    bounds or dirty inactive trailing slots MUST fail closed on decode_sector!
    let resign_sector = |sec: &mut [u8; SECTOR_SIZE]| {
        let self_hash_off = SUPERBLOCK_RECORD_BYTES - 24;
        let saved_copy = [sec[10], sec[11]];
        sec[10] = 0;
        sec[11] = 0;
        let h = payload_digest_128(&sec[..self_hash_off]);
        sec[self_hash_off..self_hash_off + 16].copy_from_slice(&h.to_le_bytes());
        let crc = crc32c(&sec[..SUPERBLOCK_RECORD_BYTES - 4]);
        sec[10] = saved_copy[0];
        sec[11] = saved_copy[1];
        sec[SUPERBLOCK_RECORD_BYTES - 4..SUPERBLOCK_RECORD_BYTES]
            .copy_from_slice(&crc.to_le_bytes());
    };

    // (a) len = 65 > MAX_DEDUP_ENTRIES
    let mut bad_len = [0u8; SECTOR_SIZE];
    r1.encode_sector(0, &mut bad_len);
    bad_len[160] = (MAX_DEDUP_ENTRIES + 1) as u8;
    bad_len[161] = 0;
    resign_sector(&mut bad_len);
    assert!(
        SuperblockRecord::decode_sector(&bad_len).is_none(),
        "Bug 6: len > 64 MUST fail closed even with matching CRC/self_hash"
    );

    // (b) cursor = 64 >= MAX_DEDUP_ENTRIES
    let mut bad_cursor = [0u8; SECTOR_SIZE];
    r2.encode_sector(0, &mut bad_cursor);
    bad_cursor[160] = MAX_DEDUP_ENTRIES as u8;
    bad_cursor[161] = MAX_DEDUP_ENTRIES as u8;
    resign_sector(&mut bad_cursor);
    assert!(
        SuperblockRecord::decode_sector(&bad_cursor).is_none(),
        "Bug 6: cursor >= 64 MUST fail closed even with matching CRC/self_hash"
    );

    // (c) len < 64 && cursor != len
    let mut mismatch = [0u8; SECTOR_SIZE];
    r1.encode_sector(0, &mut mismatch);
    mismatch[160] = 3;
    mismatch[161] = 1;
    resign_sector(&mut mismatch);
    assert!(
        SuperblockRecord::decode_sector(&mismatch).is_none(),
        "Bug 6: len < 64 && cursor != len MUST fail closed even with matching CRC/self_hash"
    );

    // (d) non-zero byte inside inactive slot beyond `len`
    let mut dirty_inactive = [0u8; SECTOR_SIZE];
    r1.encode_sector(0, &mut dirty_inactive);
    dirty_inactive[164 + 3 * 24] = 1;
    resign_sector(&mut dirty_inactive);
    assert!(
        SuperblockRecord::decode_sector(&dirty_inactive).is_none(),
        "Bug 6: dirty inactive dedup slot MUST fail closed even with matching CRC/self_hash"
    );
}

#[test]
fn regression_p1_3_bug15_boot2_after_ctrl_repair_does_not_resurrect_stale_suffix() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let anchor = PersistedState::bootstrap(voters).log.anchor;

    let p1_t1 = b"old-slot-1-term1".to_vec();
    let p2_t1 = b"old-slot-2-term1".to_vec();
    let e1_t1 = make_entry(1, 1, 0, &p1_t1);
    let e2_t1 = make_entry(2, 1, e1_t1.entry_hash, &p2_t1);

    let p1_t2 = b"new-slot-1-term2".to_vec();
    let e1_t2 = make_entry(1, 2, 0, &p1_t2);

    let mut wal = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal.append_and_sync(e1_t1, &p1_t1).unwrap();
    wal.append_and_sync(e2_t1, &p2_t1).unwrap();

    // Crash during conflict overwrite at slot 1: Header 1 = e1_t2 written pointing to missing/corrupt
    // prepare, while stale Header 2 = e2_t1 remains untouched on disk!
    let bogus_off = 32 * 1024u64;
    let h1_t2 = WalHeaderSlot {
        index: 1,
        term: 2,
        entry_hash: e1_t2.entry_hash,
        parent_hash: 0,
        prepare_offset: bogus_off,
        prepare_len: (PREPARE_PREFIX_SIZE + p1_t2.len() + 4) as u32,
        payload_crc32c: crc32c(&p1_t2),
        segment_gen: 1,
        flags: 1,
    };
    let h1_off = wal.header_offset(1);
    wal.headers_device_mut()
        .write_at(h1_off, &h1_t2.encode())
        .unwrap();
    wal.headers_device_mut().sync_data().unwrap();

    // Boot 1: recover truncates stale slot 2 and marks slot 1 faulty with intact metadata e1_t2.
    let boot1 = wal.recover(anchor, 4, 100).unwrap();
    assert_eq!(boot1.faulty_indices, vec![1]);
    assert_eq!(boot1.log.last_index(), 1);
    assert_eq!(boot1.log.term_of(1), Some(2));

    // CTRL repairs slot 1 with `truncate_suffix = false` (Bug 4): Header 2 on disk still holds e2_t1!
    wal.append_and_sync_with_truncate(e1_t2, &p1_t2, false)
        .unwrap();

    // Boot 2 (before any new slot 2 is written): MUST NOT resurrect stale Header 2 as a ghost
    // `.faulty(0, 0)` placeholder!
    let mut wal_boot2 = TwoRingWal::new(
        wal.prepares_device().clone(),
        wal.headers_device().clone(),
        1,
    );
    let boot2 = wal_boot2.recover(anchor, 4, 200).unwrap();
    assert!(
        boot2.faulty_indices.is_empty(),
        "P1-3 / Bug 15: Boot 2 MUST NOT resurrect stale pre-overwrite slot 2 as ghost .faulty(0,0)!"
    );
    assert_eq!(boot2.log.last_index(), 1);
    assert_eq!(boot2.log.get(1), Some(e1_t2));
    assert_eq!(boot2.payloads.get(&1), Some(&p1_t2));
}

#[test]
fn regression_p1_4_bug14_dead_readonly_sector_plus_mid_update_power_loss_recovers() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let r0 = SuperblockRecord::bootstrap(voters);
    let mut r1 = r0.next_update();
    r1.term = 1;
    let mut r2_a = r1.next_update();
    r2_a.term = 2;
    let mut r2_b = r1.next_update();
    r2_b.term = 3;
    let mut r2_c = r1.next_update();
    r2_c.term = 4;

    // 1. `{0: 2(A), 1: 2(B), 2: 1, 3: 1, 4: 1}` (copy 0 permanently read-only holding aborted 2(A),
    //    copy 1 got 2(B) before power cut): MUST recover `r1` cleanly, NOT brick with SuperblockFork!
    let mut sec = [0u8; SECTOR_SIZE];
    let mut dev_3ok = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
    r2_a.encode_sector(0, &mut sec);
    dev_3ok.write_at(0, &sec).unwrap();
    r2_b.encode_sector(1, &mut sec);
    dev_3ok.write_at(SECTOR_SIZE as u64, &sec).unwrap();
    for c in 2..SUPERBLOCK_COPIES {
        r1.encode_sector(c as u16, &mut sec);
        dev_3ok.write_at((c * SECTOR_SIZE) as u64, &sec).unwrap();
    }
    dev_3ok.sync_data().unwrap();
    dev_3ok.eio_write_range = Some(0..(SECTOR_SIZE as u64)); // copy 0 permanently read-only!

    let (mut sb_3ok, plan_3ok) = SuperblockStore::open(dev_3ok.clone())
        .expect("P1-4: {0:2A, 1:2B, 2:1, 3:1, 4:1} MUST recover r1 under 1 dead read-only sector!");
    assert_eq!(sb_3ok.current(), r1);
    sb_3ok
        .repair(plan_3ok)
        .expect("repair succeeds on 4 working sectors");

    // 2. `{0: 2(A), 1: 2(B), 2: torn, 3: 1, 4: 1}` (same scenario + copy 2 torn mid-write):
    //    `open()` MUST recover `r1` AND Phase 4 auto-repairs to >= 3 durable copies of `r1`!
    let mut dev_torn = dev_3ok;
    dev_torn.inject_bit_flip(2 * SECTOR_SIZE + 32, 0xFF);
    let (sb_torn, _) = SuperblockStore::open(dev_torn).expect(
        "P1-4: {0:2A, 1:2B, 2:torn, 3:1, 4:1} MUST recover r1 and auto-repair >= 3 copies!",
    );
    assert_eq!(sb_torn.current(), r1);

    // 3. Genuine 3-way fork `{0: 2(A), 1: 2(B), 2: 2(C), 3: 1, 4: 1}` (2 anomalies > 1) MUST still
    //    fail closed with `SuperblockFork { sequence: 2 }`!
    let mut dev_3way = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
    r2_a.encode_sector(0, &mut sec);
    dev_3way.write_at(0, &sec).unwrap();
    r2_b.encode_sector(1, &mut sec);
    dev_3way.write_at(SECTOR_SIZE as u64, &sec).unwrap();
    r2_c.encode_sector(2, &mut sec);
    dev_3way.write_at((2 * SECTOR_SIZE) as u64, &sec).unwrap();
    for c in 3..SUPERBLOCK_COPIES {
        r1.encode_sector(c as u16, &mut sec);
        dev_3way.write_at((c * SECTOR_SIZE) as u64, &sec).unwrap();
    }
    dev_3way.sync_data().unwrap();
    assert!(matches!(
        SuperblockStore::open(dev_3way),
        Err(StorageError::SuperblockFork { sequence: 2 })
    ));
}

#[test]
fn regression_lower_term_conflict_overwrite_lost_tombstone_and_chain_break_propagation() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let anchor = PersistedState::bootstrap(voters).log.anchor;

    let p1 = b"conflict-slot-1".to_vec();
    let p2_old = b"conflict-slot-2-term3".to_vec();
    let p3_old = b"conflict-slot-3-term3".to_vec();
    let p4_old = b"conflict-slot-4-term3".to_vec();
    let e1 = make_entry(1, 1, 0, &p1);
    let e2_old = make_entry(2, 3, e1.entry_hash, &p2_old);
    let e3_old = make_entry(3, 3, e2_old.entry_hash, &p3_old);
    let e4_old = make_entry(4, 3, e3_old.entry_hash, &p4_old);

    // 1. Raft legally overwrites (2, term=3) with (2, term=2) from a higher-term leader,
    //    and power loss drops the FLAG_TRUNCATED tombstones on slots 3 & 4!
    let mut wal = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal.append_and_sync(e1, &p1).unwrap();
    wal.append_and_sync(e2_old, &p2_old).unwrap();
    wal.append_and_sync(e3_old, &p3_old).unwrap();
    wal.append_and_sync(e4_old, &p4_old).unwrap();

    // Snapshot pre-overwrite Ring 2 headers 3 & 4 so we can simulate lost tombstones.
    let h3_off = wal.header_offset(3);
    let h4_off = wal.header_offset(4);
    let mut saved_h3 = [0u8; HEADER_SLOT_SIZE];
    let mut saved_h4 = [0u8; HEADER_SLOT_SIZE];
    wal.headers_device().read_at(h3_off, &mut saved_h3).unwrap();
    wal.headers_device().read_at(h4_off, &mut saved_h4).unwrap();

    let p2_new = b"conflict-slot-2-term2-overwrite".to_vec();
    let e2_new = make_entry(2, 2, e1.entry_hash, &p2_new);
    let off2_new = wal
        .append_and_sync_with_truncate(e2_new, &p2_new, true)
        .unwrap();

    // Simulate lost tombstones on headers 3 & 4 (header 2 carries FLAG_CONFLICT_TRUNCATE_ABOVE).
    wal.headers_device_mut()
        .write_at(h3_off, &saved_h3)
        .unwrap();
    wal.headers_device_mut()
        .write_at(h4_off, &saved_h4)
        .unwrap();
    wal.headers_device_mut().sync_data().unwrap();

    let rec = wal.recover(anchor, 4, 100).unwrap();
    assert!(
        rec.faulty_indices.is_empty(),
        "lower-term conflict overwrite with lost tombstones MUST truncate stale 3..4 cleanly!"
    );
    assert_eq!(rec.log.last_index(), 2);
    assert_eq!(rec.log.get(2), Some(e2_new));
    assert_eq!(rec.payloads.get(&2), Some(&p2_new));

    // 1b. Boot 1 -> CTRL repair -> Boot 2 when e2_new's prepare frame was corrupted while
    //     stale e3_old/e4_old headers remained on disk: CTRL repair MUST preserve
    //     FLAG_CONFLICT_TRUNCATE_ABOVE so Boot 2 STILL drops stale e3_old/e4_old!
    let mut wal_b1 = TwoRingWal::new(
        wal.prepares_device().clone(),
        wal.headers_device().clone(),
        1,
    );
    wal_b1
        .prepares_device_mut()
        .inject_bit_flip(off2_new as usize + 4, 0xFF);
    let boot1 = wal_b1.recover(anchor, 4, 150).unwrap();
    assert_eq!(boot1.faulty_indices, vec![2]);
    assert_eq!(boot1.log.last_index(), 2);
    assert_eq!(boot1.log.term_of(2), Some(2));
    wal_b1
        .append_and_sync_with_truncate(e2_new, &p2_new, false)
        .unwrap();
    let mut wal_b2 = TwoRingWal::new(
        wal_b1.prepares_device().clone(),
        wal_b1.headers_device().clone(),
        1,
    );
    let boot2 = wal_b2.recover(anchor, 4, 200).unwrap();
    assert!(
        boot2.faulty_indices.is_empty(),
        "Boot 2: CTRL repair MUST preserve conflict-truncation flag so stale 3..4 never resurrect!"
    );
    assert_eq!(boot2.log.last_index(), 2);
    assert_eq!(boot2.log.get(2), Some(e2_new));

    // 2. Second defense layer (raw chain break WITHOUT FLAG_CONFLICT_TRUNCATE_ABOVE):
    //    `e1` intact, `e2_broken` has wrong parent_hash (term=3 >= 1), `e3_after_broken`
    //    chains to `e2_broken`. Recovery MUST mark BOTH 2 AND 3 as unpinned `.faulty(0, 0)` —
    //    slot 3 MUST NEVER be accepted as intact above a broken chain!
    let mut wal_raw = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    let e2_broken = make_entry(2, 3, e1.entry_hash ^ 0xDEAD, &p2_old);
    let e3_after_broken = make_entry(3, 3, e2_broken.entry_hash, &p3_old);
    wal_raw.append_and_sync(e1, &p1).unwrap();
    wal_raw.append_and_sync(e2_broken, &p2_old).unwrap();
    wal_raw.append_and_sync(e3_after_broken, &p3_old).unwrap();

    let rec_raw = wal_raw.recover(anchor, 4, 300).unwrap();
    assert_eq!(
        rec_raw.faulty_indices,
        vec![2, 3],
        "defense layer: slots above a proven chain break MUST NEVER be accepted as intact!"
    );
    assert_eq!(rec_raw.log.term_of(2), Some(0));
    assert_eq!(rec_raw.log.term_of(3), Some(0));
}

#[test]
fn regression_correlated_inter_fsync_crash_recovers_healthy_and_eio_fallback() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let anchor = PersistedState::bootstrap(voters).log.anchor;

    let p1 = b"slot-1-acked".to_vec();
    let p2 = b"slot-2-inter-fsync".to_vec();
    let p3 = b"slot-3-inter-fsync-batch".to_vec();
    let p4 = b"slot-4-post-reboot".to_vec();
    let e1 = make_entry(1, 1, 0, &p1);
    let e2 = make_entry(2, 1, e1.entry_hash, &p2);
    let e3 = make_entry(3, 1, e2.entry_hash, &p3);
    let e4 = make_entry(4, 1, e3.entry_hash, &p4);

    // 1. 2-node AND 3-node correlated crash between `prepares.sync_data()` and `headers.sync_data()`
    //    (including batched 2-entry tail write `e2, e3`!): ALL nodes MUST recover healthy with
    //    0 faulty slots, 0 RecoveringHead, 0 SafeHalt, and durable Ring 2 headers materialized!
    let mut wals: Vec<_> = (0..3)
        .map(|_| {
            let mut w = TwoRingWal::new(
                FaultyMemDevice::new(64 * 1024),
                FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
                1,
            );
            // Also exercise `stage_append` + `sync_both_rings` directly (kills wal.rs:256 mutant!).
            let off1 = w.stage_append(e1, &p1).unwrap();
            assert_eq!(off1, 0);
            w.sync_both_rings().unwrap();
            w
        })
        .collect();

    // Simulate correlated crash on ALL 3 nodes (superset of 2-node crash) right after
    // `prepares.sync_data()` completed for `e2` & `e3` while `headers.sync_data()` was lost!
    for w in &mut wals {
        let mut crashed_headers = w.headers_device().clone();
        crashed_headers.sync_data().unwrap();
        let _ = w.stage_append_with_truncate(e2, &p2, false).unwrap();
        let _ = w.stage_append_with_truncate(e3, &p3, false).unwrap();
        w.prepares_device_mut().sync_data().unwrap();
        // Roll headers back to pre-sync state (power cut between prepares sync and headers sync)!
        *w.headers_device_mut() = crashed_headers;
    }

    for (idx, w) in wals.iter_mut().enumerate() {
        let rep = w.recover(anchor, 4, 500 + idx as u64).unwrap();
        assert!(
            rep.faulty_indices.is_empty(),
            "node {} correlated inter-fsync crash MUST recover intact without .faulty!",
            idx + 1
        );
        assert_eq!(rep.log.last_index(), 3);
        assert_eq!(rep.payloads.get(&2), Some(&p2));
        assert_eq!(rep.payloads.get(&3), Some(&p3));

        let mut persisted = PersistedState::bootstrap(voters);
        persisted.term = 1;
        persisted.log = rep.log;
        let cfg = unanime_kernel::KernelConfig {
            self_id: (idx + 1) as u16,
            clock_mode: unanime_kernel::ClockMode::BoundedUncertainty,
            lease_delta: 40,
            drift_epsilon: 2,
            detect_ticks: 20,
            rank_stagger_ticks: 5,
            max_uncommitted_bytes: 1024 * 1024,
            max_inflight_msgs: 32,
            max_inflight_bytes: 1024 * 1024,
            liveness_fabric_enabled: false,
        };
        let state = unanime_kernel::crash_recover(cfg, persisted, ClockInterval::exact(600));
        assert_eq!(
            state.volatile.role,
            unanime_kernel::Role::Follower,
            "rebooted node MUST be Follower (zero RecoveringHead!)"
        );
        assert!(state.volatile.halted.is_none());
    }

    // 1b. Reboot 2 check: append e4 after Reboot 1 healed headers 2 & 3 -> fresh reopen sees
    //     [e1, e2, e3, e4] all intact with ZERO header gaps!
    wals[0].append_and_sync(e4, &p4).unwrap();
    let mut wal_reboot2 = TwoRingWal::new(
        wals[0].prepares_device().clone(),
        wals[0].headers_device().clone(),
        1,
    );
    let rep2 = wal_reboot2.recover(anchor, 4, 700).unwrap();
    assert!(rep2.faulty_indices.is_empty());
    assert_eq!(rep2.log.last_index(), 4);
    assert_eq!(rep2.payloads.get(&2), Some(&p2));
    assert_eq!(rep2.payloads.get(&4), Some(&p4));

    // 2. Write-EIO on `wal_headers` when attempting to materialize Ring 2 header falls back
    //    safely to `.faulty(0, 0)` instead of claiming intact without Ring 2 durability!
    let mut wal_eio = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal_eio.append_and_sync(e1, &p1).unwrap();
    let saved_hdrs = wal_eio.headers_device().clone();
    let _ = wal_eio.stage_append_with_truncate(e2, &p2, false).unwrap();
    wal_eio.prepares_device_mut().sync_data().unwrap();
    *wal_eio.headers_device_mut() = saved_hdrs;
    let h2_off = wal_eio.header_offset(2);
    wal_eio.headers_device_mut().eio_write_range = Some(h2_off..(h2_off + HEADER_SLOT_SIZE as u64));
    let rep_eio = wal_eio.recover(anchor, 4, 800).unwrap();
    assert_eq!(rep_eio.faulty_indices, vec![2]);
    assert_eq!(rep_eio.log.term_of(2), Some(0));

    // 3. `truncate_suffix_above(1)` without overwriting slot 1 MUST NOT resurrect truncated e2!
    let mut wal_tr = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal_tr.append_and_sync(e1, &p1).unwrap();
    wal_tr.append_and_sync(e2, &p2).unwrap();
    wal_tr.truncate_suffix_above(1).unwrap();
    let rep_tr = wal_tr.recover(anchor, 4, 900).unwrap();
    assert!(rep_tr.faulty_indices.is_empty());
    assert_eq!(rep_tr.log.last_index(), 1);
}

#[test]
fn mutants_superblock_self_hash_fork_stray_order_and_phase4_repair_priority() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let r0 = SuperblockRecord::bootstrap(voters);
    let mut r1 = r0.next_update();
    r1.term = 1;
    let mut r1_fork_a = r0.next_update();
    r1_fork_a.term = 10;
    let mut r1_fork_b = r0.next_update();
    r1_fork_b.term = 20;
    let mut r2_good = r1.next_update();
    r2_good.term = 2;
    let mut r2_bad_parent = r1.next_update();
    r2_bad_parent.term = 3;
    r2_bad_parent.parent_hash ^= 0x5555;

    // 1. Kill `superblock.rs:256` (`self_hash_without_embedded -> 0`) AND `:189` (reserved u16):
    let mut sec = [0u8; SECTOR_SIZE];
    r1.encode_sector(0, &mut sec);
    let self_hash_off = SUPERBLOCK_RECORD_BYTES - 24; // 1700
    let embedded = u128::from_le_bytes(sec[self_hash_off..self_hash_off + 16].try_into().unwrap());
    assert_ne!(embedded, 0);
    assert_eq!(embedded, payload_digest_128(&sec[..self_hash_off]));

    // Zero embedded self_hash and recompute valid trailing CRC32C -> MUST be rejected!
    let mut sec_zero_hash = sec;
    sec_zero_hash[self_hash_off..self_hash_off + 16].fill(0);
    let new_crc = crc32c(&sec_zero_hash[..SUPERBLOCK_RECORD_BYTES - 4]);
    sec_zero_hash[SUPERBLOCK_RECORD_BYTES - 4..SUPERBLOCK_RECORD_BYTES]
        .copy_from_slice(&new_crc.to_le_bytes());
    assert!(
        SuperblockRecord::decode_sector(&sec_zero_hash).is_none(),
        "superblock decode MUST reject tampered embedded self_hash even when CRC32C passes!"
    );

    // Set non-zero reserved u16 at `DEDUP_OFFSET + 2` (bytes 162..164), recompute self_hash + CRC -> MUST reject!
    let mut sec_bad_res = sec;
    sec_bad_res[162] = 1;
    let res_hash = payload_digest_128(&sec_bad_res[..self_hash_off]);
    sec_bad_res[self_hash_off..self_hash_off + 16].copy_from_slice(&res_hash.to_le_bytes());
    let res_crc = crc32c(&sec_bad_res[..SUPERBLOCK_RECORD_BYTES - 4]);
    sec_bad_res[SUPERBLOCK_RECORD_BYTES - 4..SUPERBLOCK_RECORD_BYTES]
        .copy_from_slice(&res_crc.to_le_bytes());
    assert!(
        SuperblockRecord::decode_sector(&sec_bad_res).is_none(),
        "superblock decode MUST reject non-zero reserved u16 at DEDUP_OFFSET + 2!"
    );

    // 2. Minor #5b: 1 stray bad-parent next-seq copy + 1 good next-seq copy counts as 1 anomaly
    //    (NOT 2) in BOTH sector orders!
    for stray_first in [false, true] {
        let mut dev = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
        let layout = if stray_first {
            [r2_bad_parent, r1, r1, r1, r2_good]
        } else {
            [r1, r1, r1, r2_good, r2_bad_parent]
        };
        for (c, rec) in layout.iter().enumerate() {
            rec.encode_sector(c as u16, &mut sec);
            dev.write_at((c * SECTOR_SIZE) as u64, &sec).unwrap();
        }
        dev.sync_data().unwrap();
        let (sb, _) = SuperblockStore::open(dev).expect(
            "Minor #5b: 1 stray next-seq copy must count as 1 anomaly regardless of order!",
        );
        assert_eq!(sb.current(), r1);
    }

    // 3. Kill `superblock.rs:463` (`&& -> ||` on same-seq fork) & `:481` (`+= -> *=`):
    //    3 copies of r1 + 2 conflicting same-seq forks (2 anomalies > 1) MUST reject with SuperblockFork!
    let mut dev_same_fork = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
    for (c, rec) in [r1, r1, r1, r1_fork_a, r1_fork_b].iter().enumerate() {
        rec.encode_sector(c as u16, &mut sec);
        dev_same_fork
            .write_at((c * SECTOR_SIZE) as u64, &sec)
            .unwrap();
    }
    dev_same_fork.sync_data().unwrap();
    assert!(matches!(
        SuperblockStore::open(dev_same_fork),
        Err(StorageError::SuperblockFork { sequence: 1 })
    ));

    // 4. Kill `superblock.rs:501` (`winner_distinct < 3`) & `:506`:
    //    Only 2 distinct copies of r1 + 1 bad-parent next-seq copy MUST reject with ParentMismatch!
    let mut dev_2w = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
    r1.encode_sector(0, &mut sec);
    dev_2w.write_at(0, &sec).unwrap();
    r1.encode_sector(1, &mut sec);
    dev_2w.write_at(SECTOR_SIZE as u64, &sec).unwrap();
    r2_bad_parent.encode_sector(4, &mut sec);
    dev_2w.write_at((4 * SECTOR_SIZE) as u64, &sec).unwrap();
    dev_2w.sync_data().unwrap();
    assert!(matches!(
        SuperblockStore::open(dev_2w),
        Err(StorageError::SuperblockParentMismatch { sequence: 2 })
    ));

    // 5. Kill `superblock.rs:562` (Phase 4 repair order: non-winner sector repaired BEFORE
    //    tag-misdirected winner copy!).
    //    Setup: copy 0 = r1(tag 0), copy 1 = r1(tag 1), copy 2 = r1(tag 1 — misdirected winner!),
    //    copy 3 = r0(tag 3 — stale non-winner), copy 4 = torn.
    //    `open()` needs 1 repair (2 -> 3) and MUST repair non-winner copy 3 BEFORE misdirected copy 2!
    let mut dev_prio = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
    r1.encode_sector(0, &mut sec);
    dev_prio.write_at(0, &sec).unwrap();
    r1.encode_sector(1, &mut sec);
    dev_prio.write_at(SECTOR_SIZE as u64, &sec).unwrap();
    r1.encode_sector(1, &mut sec); // tag-misdirected winner at copy 2!
    dev_prio.write_at((2 * SECTOR_SIZE) as u64, &sec).unwrap();
    r0.encode_sector(3, &mut sec); // stale non-winner at copy 3!
    dev_prio.write_at((3 * SECTOR_SIZE) as u64, &sec).unwrap();
    dev_prio.sync_data().unwrap();

    let (sb_prio, _) = SuperblockStore::open(dev_prio).expect("Phase 4 repair must succeed");
    assert_eq!(sb_prio.current(), r1);
    let mut s2 = [0u8; SECTOR_SIZE];
    let mut s3 = [0u8; SECTOR_SIZE];
    sb_prio
        .device()
        .read_at((2 * SECTOR_SIZE) as u64, &mut s2)
        .unwrap();
    sb_prio
        .device()
        .read_at((3 * SECTOR_SIZE) as u64, &mut s3)
        .unwrap();
    assert_eq!(
        SuperblockRecord::decode_sector(&s3),
        Some((r1, 3)),
        "Phase 4 MUST repair stale non-winner sector 3 BEFORE overwriting misdirected winner sector 2!"
    );
    assert_eq!(
        SuperblockRecord::decode_sector(&s2),
        Some((r1, 1)),
        "Misdirected winner sector 2 MUST remain untouched once non-winner sector 3 satisfies quorum 3/5!"
    );
}

#[test]
fn wal_overwritten_prepare_cannot_return_after_header_loss_or_truncation() {
    let anchor = PersistedState::bootstrap(NodeSet::EMPTY.insert(1))
        .log
        .anchor;
    let one = make_entry(1, 1, 0, b"one");
    let old_two = make_entry(2, 1, one.entry_hash, b"old two");
    let old_three = make_entry(3, 1, old_two.entry_hash, b"old three");
    let new_two = make_entry(2, 2, one.entry_hash, b"new two");
    let mut wal = TwoRingWal::new(
        FaultyMemDevice::new(4096),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal.append_and_sync(one, b"one").unwrap();
    let old_offset = wal.append_and_sync(old_two, b"old two").unwrap();
    let intervening_offset = wal.append_and_sync(old_three, b"old three").unwrap();
    let new_offset = wal.append_and_sync(new_two, b"new two").unwrap();
    assert!(old_offset < intervening_offset && intervening_offset < new_offset);

    let mut lost = TwoRingWal::new(
        wal.prepares_device().clone(),
        wal.headers_device().clone(),
        1,
    );
    let header_offset = lost.header_offset(2);
    lost.headers_device_mut()
        .write_at(header_offset, &[0; HEADER_SLOT_SIZE])
        .unwrap();
    lost.headers_device_mut().sync_data().unwrap();

    let report = lost.recover(anchor, 4, 100).unwrap();
    assert_eq!(report.log.get(1), Some(one));
    assert_eq!(report.log.last_index(), 2);
    assert_eq!(report.faulty_indices, [2]);
    assert_eq!(report.log.term_of(2), Some(0));
    assert_eq!(report.log.hash_of(2), Some(0));
    assert!(!report.payloads.contains_key(&2));
    let mut header = [0; HEADER_SLOT_SIZE];
    lost.headers_device()
        .read_at(header_offset, &mut header)
        .unwrap();
    assert!(WalHeaderSlot::is_all_zero(&header));

    wal.truncate_suffix_above(1).unwrap();
    let mut truncated = TwoRingWal::new(
        wal.prepares_device().clone(),
        wal.headers_device().clone(),
        1,
    );
    let report = truncated.recover(anchor, 4, 100).unwrap();
    assert_eq!(report.log.last_index(), 1);
    assert_eq!(report.log.get(1), Some(one));
    assert!(report.faulty_indices.is_empty());
    assert!(!report.payloads.contains_key(&2));
}

#[test]
fn wal_finds_lost_tail_header_past_compacted_prepare() {
    let voters = NodeSet::EMPTY.insert(1);
    let one = make_entry(1, 1, 0, b"one");
    let two = make_entry(2, 1, one.entry_hash, b"two");
    let mut wal = TwoRingWal::new(
        FaultyMemDevice::new(4096),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    assert_eq!(wal.append_and_sync(one, b"one").unwrap(), 0);
    wal.append_and_sync(two, b"two").unwrap();
    let generation = wal.recycle_upto(1).unwrap();
    let mut compacted = vec![0; encode_prepare_frame(one, b"one", 1).len()];
    wal.prepares_device().read_at(0, &mut compacted).unwrap();
    assert_eq!(decode_prepare_frame(&compacted).unwrap().0, one);

    let header_offset = wal.header_offset(2);
    wal.headers_device_mut()
        .write_at(header_offset, &[0; HEADER_SLOT_SIZE])
        .unwrap();
    wal.headers_device_mut().sync_data().unwrap();
    let mut reopened = TwoRingWal::new(
        wal.prepares_device().clone(),
        wal.headers_device().clone(),
        generation,
    );
    let report = reopened.recover(anchor_at(voters, one), 4, 100).unwrap();
    assert_eq!(report.log.last_index(), 2);
    assert_eq!(report.log.get(2), Some(two));
    assert_eq!(
        report.payloads.get(&2).map(Vec::as_slice),
        Some(&b"two"[..])
    );
    assert!(report.faulty_indices.is_empty());
}

#[test]
fn wal_stale_header_after_conflict_keeps_later_durable_append() {
    let anchor = PersistedState::bootstrap(NodeSet::EMPTY.insert(1))
        .log
        .anchor;
    let one = make_entry(1, 1, 0, b"one");
    let old_two = make_entry(2, 1, one.entry_hash, b"old two");
    // Its term is still admissible after the overwrite, so only the conflict fence
    // and reappearance of a later replacement distinguish it from the live lineage.
    let old_three = make_entry(3, 3, old_two.entry_hash, b"old three");
    let new_two = make_entry(2, 2, one.entry_hash, b"new two");
    let new_three = make_entry(3, 2, new_two.entry_hash, b"new three");
    let four = make_entry(4, 2, new_three.entry_hash, b"four");
    let mut wal = TwoRingWal::new(
        FaultyMemDevice::new(4096),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal.append_and_sync(one, b"one").unwrap();
    wal.append_and_sync(old_two, b"old two").unwrap();
    wal.append_and_sync(old_three, b"old three").unwrap();
    let header_offset = wal.header_offset(3);
    let mut stale_header = [0; HEADER_SLOT_SIZE];
    wal.headers_device()
        .read_at(header_offset, &mut stale_header)
        .unwrap();

    wal.append_and_sync(new_two, b"new two").unwrap();
    wal.append_and_sync(new_three, b"new three").unwrap();
    wal.append_and_sync(four, b"four").unwrap();

    // Also cover a rewrite of the conflict boundary after entries 3 and 4.
    for rewrite_boundary in [false, true] {
        if rewrite_boundary {
            wal.repair_slot(new_two, b"new two").unwrap();
        }
        let mut reopened = TwoRingWal::new(
            wal.prepares_device().clone(),
            wal.headers_device().clone(),
            1,
        );
        reopened
            .headers_device_mut()
            .write_at(header_offset, &stale_header)
            .unwrap();
        reopened.headers_device_mut().sync_data().unwrap();

        let report = reopened.recover(anchor, 4, 100).unwrap();
        assert_eq!(report.log.last_index(), 4);
        assert_eq!(report.log.get(2), Some(new_two));
        assert!(report.faulty_indices.is_empty());
        assert_eq!(report.log.get(3), Some(new_three));
        assert_eq!(
            report.payloads.get(&3).map(Vec::as_slice),
            Some(&b"new three"[..])
        );
        assert_eq!(report.log.get(4), Some(four));
        assert_eq!(
            report.payloads.get(&4).map(Vec::as_slice),
            Some(&b"four"[..])
        );
    }
}

#[test]
fn superblock_duplicate_child_tags_are_order_independent() {
    let winner = SuperblockRecord::bootstrap(NodeSet::EMPTY.insert(1));
    let mut a = winner.next_update();
    a.term = 1;
    let mut b = winner.next_update();
    b.term = 2;

    let mut opened = Vec::new();
    for children in [[(a, 0), (a, 0), (b, 1)], [(b, 1), (a, 0), (a, 0)]] {
        let mut dev = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
        let sectors = [(winner, 0), (winner, 1)].into_iter().chain(children);
        for (physical, (record, tag)) in sectors.enumerate() {
            let mut bytes = [0; SECTOR_SIZE];
            record.encode_sector(tag, &mut bytes);
            dev.write_at((physical * SECTOR_SIZE) as u64, &bytes)
                .unwrap();
        }
        dev.sync_data().unwrap();
        let (store, repair) = SuperblockStore::open(dev).unwrap();
        assert_eq!(store.current(), winner);
        opened.push((store.current(), repair.damaged_mask));
    }
    assert_eq!(opened[0], opened[1]);
}

#[test]
fn wal_explicit_truncation_survives_blank_tombstone() {
    let anchor = PersistedState::bootstrap(NodeSet::EMPTY.insert(1))
        .log
        .anchor;
    let one = make_entry(1, 1, 0, b"one");
    let two = make_entry(2, 1, one.entry_hash, b"two");

    for (keep, slots) in [(1, 16), (0, 2)] {
        let mut wal = TwoRingWal::new(
            FaultyMemDevice::new(4096),
            FaultyMemDevice::new(slots * HEADER_SLOT_SIZE),
            1,
        );
        wal.append_and_sync(one, b"one").unwrap();
        wal.append_and_sync(two, b"two").unwrap();
        wal.truncate_suffix_above(keep).unwrap();
        for index in keep + 1..=2 {
            let offset = wal.header_offset(index);
            wal.headers_device_mut()
                .write_at(offset, &[0; HEADER_SLOT_SIZE])
                .unwrap();
        }
        wal.headers_device_mut().sync_data().unwrap();

        let mut reopened = TwoRingWal::new(
            wal.prepares_device().clone(),
            wal.headers_device().clone(),
            1,
        );
        let report = reopened.recover(anchor, 4, 100).unwrap();
        assert_eq!(report.log.last_index(), keep);
        assert_eq!(report.log.get(1), (keep == 1).then_some(one));
        assert!(report.faulty_indices.is_empty());
        assert!(report.truncated_torn_tail.is_empty());
        assert!(!report.payloads.contains_key(&2));
    }
}

#[test]
fn wal_damaged_headerless_prepare_after_compaction_is_faulty() {
    let voters = NodeSet::EMPTY.insert(1);
    let one = make_entry(1, 1, 0, b"one");
    let two_payload = vec![0x22; SECTOR_SIZE];
    let two = make_entry(2, 1, one.entry_hash, &two_payload);
    let mut wal = TwoRingWal::new(
        FaultyMemDevice::new(2 * SECTOR_SIZE),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal.append_and_sync(one, b"one").unwrap();
    let prepare = wal.append_and_sync(two, &two_payload).unwrap();
    assert!(prepare > 0 && prepare + (PREPARE_PREFIX_SIZE as u64) < SECTOR_SIZE as u64);
    let generation = wal.recycle_upto(1).unwrap();
    let offset = wal.header_offset(2);
    wal.headers_device_mut()
        .write_at(offset, &[0; HEADER_SLOT_SIZE])
        .unwrap();
    wal.headers_device_mut().sync_data().unwrap();

    let mut prepares = wal.prepares_device().clone();
    prepares.eio_read_range = Some(SECTOR_SIZE as u64..2 * SECTOR_SIZE as u64);
    let mut prefix = [0; PREPARE_PREFIX_SIZE];
    prepares.read_at(prepare, &mut prefix).unwrap();
    assert!(
        prepares
            .read_at(
                prepare,
                &mut vec![0; PREPARE_PREFIX_SIZE + two_payload.len() + 4]
            )
            .is_err()
    );
    let mut reopened = TwoRingWal::new(prepares, wal.headers_device().clone(), generation);
    let report = reopened.recover(anchor_at(voters, one), 4, 100).unwrap();
    assert_eq!(report.log.last_index(), 2);
    assert_eq!(report.faulty_indices, [2]);
    assert_eq!(report.log.term_of(2), Some(0));
    assert_eq!(report.log.hash_of(2), Some(0));
    assert!(report.truncated_torn_tail.is_empty());
}

#[test]
fn wal_stale_successor_header_cannot_hide_new_conflict_lineage() {
    let anchor = PersistedState::bootstrap(NodeSet::EMPTY.insert(1))
        .log
        .anchor;
    let old_one = make_entry(1, 1, 0, b"old one");
    let old_two = make_entry(2, 1, old_one.entry_hash, b"old two");
    let new_one = make_entry(1, 2, 0, b"new one");
    let new_two = make_entry(2, 2, new_one.entry_hash, b"new two");
    let mut wal = TwoRingWal::new(
        FaultyMemDevice::new(4096),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal.append_and_sync(old_one, b"old one").unwrap();
    wal.append_and_sync(old_two, b"old two").unwrap();
    let offset = wal.header_offset(2);
    let mut stale = [0; HEADER_SLOT_SIZE];
    wal.headers_device().read_at(offset, &mut stale).unwrap();
    wal.append_and_sync(new_one, b"new one").unwrap();
    wal.append_and_sync(new_two, b"new two").unwrap();

    let mut headers = wal.headers_device().clone();
    headers.write_at(offset, &stale).unwrap();
    headers.sync_data().unwrap();
    let mut reopened = TwoRingWal::new(wal.prepares_device().clone(), headers, 1);
    let report = reopened.recover(anchor, 4, 100).unwrap();
    assert_eq!(report.log.get(1), Some(new_one));
    assert_eq!(report.log.get(2), Some(new_two));
    assert_eq!(
        report.payloads.get(&2).map(Vec::as_slice),
        Some(&b"new two"[..])
    );
    assert!(report.faulty_indices.is_empty());
    let mut healed = [0; HEADER_SLOT_SIZE];
    reopened
        .headers_device()
        .read_at(offset, &mut healed)
        .unwrap();
    assert_eq!(
        WalHeaderSlot::decode(&healed).unwrap().entry_hash,
        new_two.entry_hash
    );
}

#[test]
fn wal_stale_matching_head_header_cannot_hide_newer_prepare() {
    let anchor = PersistedState::bootstrap(NodeSet::EMPTY.insert(1))
        .log
        .anchor;
    let old = make_entry(1, 1, 0, b"old");
    let new = make_entry(1, 2, 0, b"new");
    let mut wal = TwoRingWal::new(
        FaultyMemDevice::new(4096),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal.append_and_sync(old, b"old").unwrap();
    let headers = wal.headers_device().clone();
    let new_offset = wal.append_and_sync(new, b"new").unwrap();

    let mut reopened = TwoRingWal::new(wal.prepares_device().clone(), headers.clone(), 1);
    let report = reopened.recover(anchor, 4, 100).unwrap();
    assert_eq!(report.log.last_index(), 1);
    assert_eq!(report.log.get(1), Some(new));
    assert_eq!(
        report.payloads.get(&1).map(Vec::as_slice),
        Some(&b"new"[..])
    );
    assert!(report.faulty_indices.is_empty());
    let mut healed = [0; HEADER_SLOT_SIZE];
    reopened
        .headers_device()
        .read_at(reopened.header_offset(1), &mut healed)
        .unwrap();
    assert_eq!(
        WalHeaderSlot::decode(&healed).unwrap().entry_hash,
        new.entry_hash
    );

    // Equally stamped candidates cannot establish a unique replacement.
    let mut duplicate = wal.prepares_device().clone();
    let mut frame = vec![0; PREPARE_PREFIX_SIZE + b"new".len() + 4];
    duplicate.read_at(new_offset, &mut frame).unwrap();
    duplicate
        .write_at(new_offset + frame.len() as u64, &frame)
        .unwrap();
    duplicate.sync_data().unwrap();
    let mut ambiguous = TwoRingWal::new(duplicate, headers.clone(), 1);
    let report = ambiguous.recover(anchor, 4, 100).unwrap();
    assert_eq!(report.faulty_indices, [1]);
    assert_eq!(report.log.term_of(1), Some(0));
    assert_eq!(report.log.hash_of(1), Some(0));

    // A later rewrite of the parent must not fence a valid, earlier successor.
    let two = make_entry(2, 2, new.entry_hash, b"two");
    wal.append_and_sync(two, b"two").unwrap();
    wal.repair_slot(new, b"new").unwrap();
    let mut reopened = TwoRingWal::new(wal.prepares_device().clone(), headers, 1);
    let report = reopened.recover(anchor, 4, 100).unwrap();
    assert_eq!(report.log.get(1), Some(new));
    assert_eq!(report.log.get(2), Some(two));
    assert!(report.faulty_indices.is_empty());
}

#[test]
fn superblock_duplicate_wrong_parent_is_one_anomaly() {
    let winner = SuperblockRecord::bootstrap(NodeSet::EMPTY.insert(1));
    let mut child = winner.next_update();
    child.term = 1;
    child.parent_hash ^= 1;
    let mut dev = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
    for (physical, (record, tag)) in [
        (winner, 0),
        (winner, 1),
        (winner, 2),
        (child, 3),
        (child, 3),
    ]
    .into_iter()
    .enumerate()
    {
        let mut bytes = [0; SECTOR_SIZE];
        record.encode_sector(tag, &mut bytes);
        dev.write_at((physical * SECTOR_SIZE) as u64, &bytes)
            .unwrap();
    }
    dev.sync_data().unwrap();

    let (store, repair) = SuperblockStore::open(dev).unwrap();
    assert_eq!(store.current(), winner);
    assert_eq!(repair.damaged_mask, 0b1_1000);
}

#[test]
fn audit_wal_truncate_suffix_order_and_batch_atomicity_and_ring1_conflict_healing() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let anchor = PersistedState::bootstrap(voters).log.anchor;
    let frame_overhead = PREPARE_PREFIX_SIZE + 4;

    // 1. Finding #1: `truncate_suffix_above` syncs Ring 2 tombstones BEFORE Ring 1 zeroing.
    //    Simulate crash between headers.sync_data() and prepares.sync_data() (prepares loses sync).
    let p1 = b"p1-body".to_vec();
    let p2 = b"p2-body".to_vec();
    let p3 = b"p3-body".to_vec();
    let p4 = b"p4-body".to_vec();
    let e1 = make_entry(1, 1, 0, &p1);
    let e2 = make_entry(2, 1, e1.entry_hash, &p2);
    let e3 = make_entry(3, 1, e2.entry_hash, &p3);
    let e4 = make_entry(4, 1, e3.entry_hash, &p4);
    let mut wal1 = TwoRingWal::new(
        FaultyMemDevice::new(4096),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal1.append_and_sync(e1, &p1).unwrap();
    wal1.append_and_sync(e2, &p2).unwrap();
    wal1.append_and_sync(e3, &p3).unwrap();
    wal1.append_and_sync(e4, &p4).unwrap();
    wal1.prepares_device_mut().drop_fdatasync = true;
    wal1.truncate_suffix_above(2).unwrap();
    wal1.prepares_device_mut().simulate_power_loss();
    wal1.headers_device_mut().simulate_power_loss();
    wal1.prepares_device_mut().drop_fdatasync = false;
    let rec1 = wal1.recover(anchor, 4, 100).unwrap();
    assert_eq!(rec1.log.last_index(), 2);
    assert!(
        rec1.faulty_indices.is_empty(),
        "crash between Ring 2 tombstones and Ring 1 zeroing MUST recover cleanly with zero faulty slots"
    );

    // 2. Finding #2A & #2B: Atomic batch pre-validation prevents partial mutation and intra-batch wrap overwrite!
    let p44 = vec![0x44u8; 200 - frame_overhead];
    let b1 = make_entry(1, 1, 0, &p44);
    let b2 = make_entry(2, 1, b1.entry_hash, &p44);
    let b3 = make_entry(3, 1, b2.entry_hash, &p44);
    let mut wal2 = TwoRingWal::new(
        FaultyMemDevice::new(800),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal2.append_and_sync(b1, &p44).unwrap(); // 0..200
    wal2.append_and_sync(b2, &p44).unwrap(); // 200..400
    wal2.append_and_sync(b3, &p44).unwrap(); // 400..600

    // 2A: Partial batch failure leaves disk & slot_locations untouched!
    let b2_alt = make_entry(2, 2, b1.entry_hash, &p44);
    let huge = vec![0x99u8; 900];
    let b3_huge = make_entry(3, 2, b2_alt.entry_hash, &huge);
    assert!(matches!(
        wal2.append_batch_and_sync_with_truncate(
            &[(b2_alt, p44.as_slice()), (b3_huge, huge.as_slice())],
            true
        ),
        Err(StorageError::WalCapacityExceeded)
    ));
    assert_eq!(wal2.read_payload(2).unwrap(), Some(p44.clone()));
    assert!(!wal2.is_sync_poisoned());

    // 2B: Intra-batch wrap cannot overwrite still-referenced committed b2 at 200..400 before Ring 2 syncs!
    wal2.recycle_upto(1).unwrap();
    let b2_new = make_entry(2, 2, b1.entry_hash, &p44);
    let b3_new = make_entry(3, 2, b2_new.entry_hash, &p44);
    let b4_new = make_entry(4, 2, b3_new.entry_hash, &p44);
    assert!(matches!(
        wal2.append_batch_and_sync_with_truncate(
            &[
                (b2_new, p44.as_slice()),
                (b3_new, p44.as_slice()),
                (b4_new, p44.as_slice()),
            ],
            false
        ),
        Err(StorageError::WalCapacityExceeded)
    ));
    let rec2 = wal2.recover(anchor_at(voters, b1), 4, 200).unwrap();
    assert!(rec2.faulty_indices.is_empty());
    assert_eq!(rec2.log.get(2), Some(b2));
    assert_eq!(rec2.log.get(3), Some(b3));

    // 3. Finding #3: Lower-term conflict overwrite crashing between prepares.sync and headers.sync
    //    persists `conflict: WriteStamp` in Ring 1, heals FLAG_CONFLICT_TRUNCATE_ABOVE, and truncates T5 suffix!
    let t5_2 = make_entry(2, 5, e1.entry_hash, b"t5-slot2");
    let t5_3 = make_entry(3, 5, t5_2.entry_hash, b"t5-slot3");
    let t5_4 = make_entry(4, 5, t5_3.entry_hash, b"t5-slot4");
    let t2_2 = make_entry(2, 2, e1.entry_hash, b"t2-conflict");
    let mut wal3 = TwoRingWal::new(
        FaultyMemDevice::new(8192),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal3.append_and_sync(e1, &p1).unwrap();
    wal3.append_and_sync(t5_2, b"t5-slot2").unwrap();
    wal3.append_and_sync(t5_3, b"t5-slot3").unwrap();
    wal3.append_and_sync(t5_4, b"t5-slot4").unwrap();
    wal3.headers_device_mut().drop_fdatasync = true;
    wal3.append_and_sync_with_truncate(t2_2, b"t2-conflict", true)
        .unwrap();
    wal3.headers_device_mut().simulate_power_loss();
    wal3.headers_device_mut().drop_fdatasync = false;
    let rec3 = wal3.recover(anchor, 4, 300).unwrap();
    assert_eq!(rec3.log.last_index(), 2);
    assert_eq!(rec3.log.get(2), Some(t2_2));
    assert!(
        rec3.faulty_indices.is_empty(),
        "healed lower-term conflict MUST carry FLAG_CONFLICT_TRUNCATE_ABOVE and drop stale T5 suffix"
    );
    // Boot 2 also stays clean without resurrecting T5 slots 3..4!
    let mut wal3_b2 = TwoRingWal::new(
        wal3.prepares_device().clone(),
        wal3.headers_device().clone(),
        1,
    );
    let rec3_b2 = wal3_b2.recover(anchor, 4, 310).unwrap();
    assert_eq!(rec3_b2.log.last_index(), 2);
    assert!(rec3_b2.faulty_indices.is_empty());

    // 4. Finding #4: CorruptHeader at slot 5 after a newer Valid header at slot 4 past a stale tombstone
    //    at slot 3 MUST be marked .faulty (NEVER silently dropped!).
    let mut wal4 = TwoRingWal::new(
        FaultyMemDevice::new(8192),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal4.append_and_sync(e1, &p1).unwrap();
    wal4.append_and_sync(e2, &p2).unwrap();
    wal4.append_and_sync(e3, &p3).unwrap();
    wal4.append_and_sync(e4, &p4).unwrap();
    let e2_c = make_entry(2, 2, e1.entry_hash, b"e2-c");
    wal4.append_and_sync_with_truncate(e2_c, b"e2-c", true)
        .unwrap();
    let h3_off = wal4.header_offset(3);
    let mut stale_tomb3 = [0u8; HEADER_SLOT_SIZE];
    wal4.headers_device()
        .read_at(h3_off, &mut stale_tomb3)
        .unwrap();
    let e3_c = make_entry(3, 2, e2_c.entry_hash, b"e3-c");
    let e4_c = make_entry(4, 2, e3_c.entry_hash, b"e4-c");
    let e5_c = make_entry(5, 2, e4_c.entry_hash, b"e5-c");
    wal4.append_and_sync(e3_c, b"e3-c").unwrap();
    wal4.append_and_sync(e4_c, b"e4-c").unwrap();
    wal4.append_and_sync(e5_c, b"e5-c").unwrap();
    // Stale sector read on h3 returns old tombstone, and h5 suffers bit-flip (CorruptHeader).
    wal4.headers_device_mut()
        .write_at(h3_off, &stale_tomb3)
        .unwrap();
    let h5_off = wal4.header_offset(5) as usize;
    wal4.headers_device_mut().inject_bit_flip(h5_off + 12, 0xFF);
    wal4.headers_device_mut().sync_data().unwrap();
    let rec4 = wal4.recover(anchor, 4, 400).unwrap();
    assert_eq!(
        rec4.log.last_index(),
        5,
        "CorruptHeader at slot 5 past superseded tombstone MUST NOT be silently truncated"
    );
    assert!(rec4.faulty_indices.contains(&5));

    // 5. Finding #5: Replaced stale header interval must NOT mask wrapped intact headerless tail prepare.
    let mut wal5 = TwoRingWal::new(
        FaultyMemDevice::new(1000),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal5.append_and_sync(b1, &p44).unwrap(); // 0..200
    wal5.append_and_sync(b2, &p44).unwrap(); // 200..400
    wal5.append_and_sync(b3, &p44).unwrap(); // 400..600
    let mut stale_h2 = [0u8; HEADER_SLOT_SIZE];
    wal5.headers_device()
        .read_at(wal5.header_offset(2), &mut stale_h2)
        .unwrap();
    wal5.recycle_upto(1).unwrap();
    wal5.append_and_sync(b2_new, &p44).unwrap(); // 600..800
    wal5.append_and_sync(b3_new, &p44).unwrap(); // 800..1000
    // Now b4_new wraps to 0..200, and b5_new wraps to 200..400 (reusing b2's OLD offset!).
    let b5_new = make_entry(5, 2, b4_new.entry_hash, &p44);
    wal5.append_and_sync(b4_new, &p44).unwrap(); // 0..200
    wal5.append_and_sync(b5_new, &p44).unwrap(); // 200..400
    // Inject stale h2 (pointing to 200..400!) and blank h5 -> recover MUST still adopt intact b5_new!
    let h2_off = wal5.header_offset(2);
    let h5_off = wal5.header_offset(5);
    wal5.headers_device_mut()
        .write_at(h2_off, &stale_h2)
        .unwrap();
    wal5.headers_device_mut()
        .write_at(h5_off, &[0u8; HEADER_SLOT_SIZE])
        .unwrap();
    wal5.headers_device_mut().sync_data().unwrap();
    let rec5 = wal5.recover(anchor_at(voters, b1), 4, 500).unwrap();
    assert!(rec5.faulty_indices.is_empty());
    assert_eq!(rec5.log.last_index(), 5);
    assert_eq!(rec5.log.get(5), Some(b5_new));
    assert_eq!(rec5.payloads.get(&5), Some(&p44));
}

#[test]
fn audit_wal_mark_faulty_snapshot_stale_read_payload_and_superblock_phase4_unique_tag() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let anchor = PersistedState::bootstrap(voters).log.anchor;

    // 1. Finding #8: `mark_header_faulty` stamps sequence, preserves term, and truncates cleanly.
    let p1 = b"slot1-same-len!".to_vec();
    let p2 = b"slot2-same-len!".to_vec();
    let e1 = make_entry(1, 1, 0, &p1);
    let e2 = make_entry(2, 1, e1.entry_hash, &p2);
    let mut wal = TwoRingWal::new(
        FaultyMemDevice::new(4096),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal.append_and_sync(e1, &p1).unwrap();
    wal.append_and_sync(e2, &p2).unwrap();
    wal.truncate_suffix_above(1).unwrap(); // writes tombstone at slot 2
    wal.mark_header_faulty(2, 5).unwrap(); // must beat tombstone & preserve term=5
    let rec = wal.recover(anchor, 4, 100).unwrap();
    assert_eq!(rec.faulty_indices, vec![2]);
    assert_eq!(
        rec.log.term_of(2),
        Some(5),
        "mark_header_faulty MUST preserve term=5 across recover()"
    );
    // Truncating above 1 MUST remove slot 2 because highest_written_index tracked mark_header_faulty!
    wal.truncate_suffix_above(1).unwrap();
    let rec_after_trunc = wal.recover(anchor, 4, 110).unwrap();
    assert_eq!(rec_after_trunc.log.last_index(), 1);
    assert!(rec_after_trunc.faulty_indices.is_empty());

    // 2. Finding #9: Crash between InstallSnapshot(index=2, term=5) superblock commit and WAL
    //    truncation leaving lower-term slot 3 (at anchor.index + 1) cleanly truncates slot 3!
    let mut wal_snap = TwoRingWal::new(
        FaultyMemDevice::new(4096),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    let e3 = make_entry(3, 1, e2.entry_hash, b"old-slot-3");
    wal_snap.append_and_sync(e1, &p1).unwrap();
    wal_snap.append_and_sync(e2, &p2).unwrap();
    wal_snap.append_and_sync(e3, b"old-slot-3").unwrap();
    let snap2_t5 = SnapshotAnchor {
        index: 2,
        term: 5,
        entry_hash: 0xDEAD_BEEF,
        parent_hash: 0x1111,
        state_checksum: 0x2222,
        last_included_ts: ClockInterval::exact(50),
        max_compacted_ts_latest: 50,
        membership: Membership::simple(voters),
        dedup_ring: unanime_kernel::DedupRing::new(),
    };
    let rec_snap = wal_snap.recover(snap2_t5, 4, 200).unwrap();
    assert_eq!(rec_snap.log.last_index(), 2);
    assert!(
        rec_snap.faulty_indices.is_empty(),
        "lower-term pre-snapshot entry at anchor.index + 1 MUST be truncated cleanly"
    );

    // 3. Finding #11: `read_payload(2)` rejects misdirected read returning slot 1's valid frame!
    let mut wal_mis = TwoRingWal::new(
        FaultyMemDevice::new(4096),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    let off1 = wal_mis.append_and_sync(e1, &p1).unwrap();
    let off2 = wal_mis.append_and_sync(e2, &p2).unwrap();
    let len = PREPARE_PREFIX_SIZE + p1.len() + 4;
    let mut f1_bytes = vec![0u8; len];
    wal_mis
        .prepares_device()
        .read_at(off1, &mut f1_bytes)
        .unwrap();
    wal_mis
        .prepares_device_mut()
        .write_at(off2, &f1_bytes)
        .unwrap();
    assert!(
        wal_mis.read_payload(2).is_err(),
        "read_payload(2) MUST reject misdirected read returning slot 1's frame"
    );

    // 4. Finding #7: Superblock Phase 4 MUST preserve sole copy of unique tag (copy 0 with tag=1)
    //    while repairing duplicate-tag copies (1, 2, 3 with tag=0) first!
    let r0 = SuperblockRecord::bootstrap(voters);
    let mut r1 = r0.next_update();
    r1.term = 3;
    let mut dev = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
    for (phys, tag) in [(0usize, 1u16), (1, 0), (2, 0), (3, 0), (4, 0)] {
        let mut sec = [0u8; SECTOR_SIZE];
        r1.encode_sector(tag, &mut sec);
        dev.write_at((phys * SECTOR_SIZE) as u64, &sec).unwrap();
    }
    dev.sync_data().unwrap();
    let (sb, plan) = SuperblockStore::open(dev).unwrap();
    assert_eq!(sb.current(), r1);
    // Copy 0 (sole holder of tag=1) MUST remain untouched while copies 1, 2, 3 were repaired!
    assert_ne!(
        plan.damaged_mask & (1 << 0),
        0,
        "sole unique-tag copy 0 must not be overwritten before duplicate-tag copies reach quorum 3/5"
    );
    assert_eq!(plan.damaged_mask & 0b0_1110, 0);

    // 5. Finding #13: Superblock sequence u64::MAX rollover fails closed with SuperblockParentMismatch!
    let mut r_max = r0;
    r_max.sequence = u64::MAX;
    let dev_max = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
    let mut sb_max = SuperblockStore::format(dev_max, r_max).unwrap();
    let mut next_max = sb_max.current().next_update();
    next_max.term = 99;
    assert!(matches!(
        sb_max.commit_update(next_max),
        Err(StorageError::SuperblockParentMismatch { sequence: u64::MAX })
    ));

    // 6. Finding #15: Overflow & oversized OsFileDevice rejection.
    let mut mem = FaultyMemDevice::new(SECTOR_SIZE);
    let mut buf = [0u8; 8];
    assert!(matches!(
        mem.read_at(u64::MAX, &mut buf),
        Err(StorageError::OutOfBounds { .. })
    ));
    assert!(matches!(
        mem.write_at(u64::MAX, &buf),
        Err(StorageError::OutOfBounds { .. })
    ));
    assert!(matches!(
        mem.prezero_range(u64::MAX, 16, SECTOR_SIZE),
        Err(StorageError::OutOfBounds { .. })
    ));
    let tmp = std::env::temp_dir().join(format!("unanime_oversized_{}.bin", std::process::id()));
    std::fs::write(&tmp, vec![0u8; 8192]).unwrap();
    let open_res = OsFileDevice::open_or_create(&tmp, 4096);
    let _ = std::fs::remove_file(&tmp);
    assert!(
        matches!(open_res, Err(StorageError::MalformedRecord { .. })),
        "OsFileDevice::open_or_create MUST reject existing files larger than exact size_bytes"
    );
}

#[test]
fn audit_storage_mutant_killers() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);

    // 1. `prezero_range` exact non-zero offset + sub-chunk length (kills `end - cursor` -> `+`).
    let mut mem = FaultyMemDevice::new(1024);
    mem.write_at(0, &[0xAAu8; 1024]).unwrap();
    mem.prezero_range(512, 512, SECTOR_SIZE).unwrap();
    assert_eq!(&mem.durable_slice()[..512], &[0xAAu8; 512]);
    assert_eq!(&mem.durable_slice()[512..], &[0u8; 512]);

    // 2. Superblock Phase 4 Tier 1 dynamic re-loop with 2 dead sectors `[r1(1), r1(0), dead, dead, r1(0)]`:
    //    Pass 1 repairs copy 1 (`tag 0->1`), raising `tag_counts[1]` to 2 so next Tier-1 pass safely
    //    repairs copy 0 (`tag 1->0`) and copy 4 (`tag 0->4`), reaching 3/5 without dropping below 2 distinct tags!
    let r0 = SuperblockRecord::bootstrap(voters);
    let mut r1 = r0.next_update();
    r1.term = 7;
    let mut dev = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
    for (phys, tag) in [(0usize, 1u16), (1, 0), (4, 0)] {
        let mut sec = [0u8; SECTOR_SIZE];
        r1.encode_sector(tag, &mut sec);
        dev.write_at((phys * SECTOR_SIZE) as u64, &sec).unwrap();
    }
    dev.sync_data().unwrap();
    dev.eio_write_range = Some((2 * SECTOR_SIZE) as u64..(4 * SECTOR_SIZE) as u64);
    let (sb, plan) = SuperblockStore::open(dev).unwrap();
    assert_eq!(sb.current(), r1);
    assert_eq!(plan.damaged_mask, 0b0_1100);

    // 3. `truncate_suffix_above` retains `slot_locations <= keep_upto` and drops `> keep_upto`,
    //    and `read_payload` rejects single-field header mismatches (`term`, `entry_hash`, `parent_hash`, `crc32c`).
    let p1 = b"slot1-payload".to_vec();
    let p2 = b"slot2-payload".to_vec();
    let e1 = make_entry(1, 1, 0, &p1);
    let e2 = make_entry(2, 1, e1.entry_hash, &p2);
    let mut wal = TwoRingWal::new(
        FaultyMemDevice::new(4096),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal.append_and_sync(e1, &p1).unwrap();
    wal.append_and_sync(e2, &p2).unwrap();
    wal.truncate_suffix_above(1).unwrap();
    assert_eq!(wal.read_payload(1).unwrap(), Some(p1.clone()));
    assert_eq!(wal.read_payload(2).unwrap(), None);

    // Mutate one header field at a time in Ring 2 (valid CRC) -> read_payload(1) MUST fail!
    let h1_off = wal.header_offset(1);
    let mut orig_raw = [0u8; HEADER_SLOT_SIZE];
    wal.headers_device().read_at(h1_off, &mut orig_raw).unwrap();
    let orig_hdr = WalHeaderSlot::decode(&orig_raw).unwrap();
    for field in 0..4u8 {
        let mut bad = orig_hdr;
        match field {
            0 => bad.term += 1,
            1 => bad.entry_hash ^= 1,
            2 => bad.parent_hash ^= 1,
            _ => bad.payload_crc32c ^= 1,
        }
        wal.headers_device_mut()
            .write_at(h1_off, &bad.encode())
            .unwrap();
        assert!(
            wal.read_payload(1).is_err(),
            "read_payload MUST reject header mismatch field={field}"
        );
    }
    wal.headers_device_mut()
        .write_at(h1_off, &orig_raw)
        .unwrap();
    assert_eq!(wal.read_payload(1).unwrap(), Some(p1));
}

#[test]
fn stage5_wal_staged_ring1_before_ring2_live_pinning_and_conflict_fence() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let anchor = PersistedState::bootstrap(voters).log.anchor;

    // 1. Stage 5 F1a: `stage_append*` MUST NOT write Ring 2 (`wal_headers`) or mutate
    //    `slot_locations` before `sync_both_rings()` syncs Ring 1 first!
    let p1 = b"staged-entry-1".to_vec();
    let e1 = make_entry(1, 1, 0, &p1);
    let mut wal_order = TwoRingWal::new(
        FaultyMemDevice::new(4096),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    let _ = wal_order
        .stage_append_with_truncate(e1, &p1, false)
        .unwrap();
    // Before sync_both_rings(): Ring 2 header slot 1 MUST still be all zeroes, and
    // slot_locations MUST NOT expose the uncommitted staged entry!
    let mut h1_raw = [0u8; HEADER_SLOT_SIZE];
    wal_order
        .headers_device()
        .read_at(wal_order.header_offset(1), &mut h1_raw)
        .unwrap();
    assert!(
        WalHeaderSlot::is_all_zero(&h1_raw),
        "F1a: stage_append MUST NOT write Ring 2 header before Ring 1 sync_data()"
    );
    assert_eq!(wal_order.read_payload(1).unwrap(), None);
    // Simulate Ring 2 flushing while Ring 1 loses uncommitted writes -> recovery MUST NOT
    // see a phantom `.faulty` header for an entry that never synced Ring 1!
    wal_order.headers_device_mut().sync_data().unwrap();
    wal_order.prepares_device_mut().simulate_power_loss();
    wal_order.headers_device_mut().simulate_power_loss();
    let rec_a = wal_order.recover(anchor, 4, 100).unwrap();
    assert!(rec_a.faulty_indices.is_empty());
    assert_eq!(rec_a.log.last_index(), 0);

    // 2. Stage 5 F1b: `stage_repair(1)` followed by another staged append MUST keep the old
    //    durable frame for slot 1 pinned until `sync_both_rings()` completes!
    let p_big = vec![0xABu8; 256];
    let e1_live = make_entry(1, 1, 0, &p_big);
    let frame_len = encode_prepare_frame(e1_live, &p_big, 1).len();
    // Prepare ring has room for exactly 2 frames: existing live slot 1 + one staged repair.
    // A second staged append wrapping to offset 0 MUST fail with WalCapacityExceeded rather
    // than overwriting slot 1's still-durable Ring 1 frame!
    let mut wal_pin = TwoRingWal::new(
        FaultyMemDevice::new(frame_len * 2),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal_pin.append_and_sync(e1_live, &p_big).unwrap();
    let _ = wal_pin.stage_repair(e1_live, &p_big).unwrap();
    let e2_wrap = make_entry(2, 1, e1_live.entry_hash, &p_big);
    assert!(
        matches!(
            wal_pin.stage_append_with_truncate(e2_wrap, &p_big, false),
            Err(StorageError::WalCapacityExceeded)
        ),
        "F1b: wrapping staged append MUST NOT overwrite still-live frame of slot 1 before sync"
    );
    wal_pin.prepares_device_mut().simulate_power_loss();
    wal_pin.headers_device_mut().simulate_power_loss();
    let rec_pin = wal_pin.recover(anchor, 4, 200).unwrap();
    assert!(rec_pin.faulty_indices.is_empty());
    assert_eq!(rec_pin.log.last_index(), 1);
    assert_eq!(rec_pin.payloads.get(&1), Some(&p_big));

    // 3. Stage 5 F3: Single-entry conflict append at `k=1` loses Ring 2 tombstones for old `2, 3`.
    //    Recovery 1 drops stale `2, 3`; host appends new `2` (same term, truncate_suffix=false)
    //    and crashes -> Recovery 2 MUST drop old stale `3` cleanly (zero ghost `.faulty`!).
    let mut wal_f3 = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    let a1 = b"old-1".to_vec();
    let a2 = b"old-2".to_vec();
    let a3 = b"old-3".to_vec();
    let oe1 = make_entry(1, 2, 0, &a1);
    let oe2 = make_entry(2, 2, oe1.entry_hash, &a2);
    let oe3 = make_entry(3, 2, oe2.entry_hash, &a3);
    wal_f3.append_and_sync(oe1, &a1).unwrap();
    wal_f3.append_and_sync(oe2, &a2).unwrap();
    wal_f3.append_and_sync(oe3, &a3).unwrap();

    // Save old headers for slots 2 & 3 to simulate lost tombstones after conflict overwrite at 1.
    let mut old_h2 = [0u8; HEADER_SLOT_SIZE];
    let mut old_h3 = [0u8; HEADER_SLOT_SIZE];
    wal_f3
        .headers_device()
        .read_at(wal_f3.header_offset(2), &mut old_h2)
        .unwrap();
    wal_f3
        .headers_device()
        .read_at(wal_f3.header_offset(3), &mut old_h3)
        .unwrap();

    let b1 = b"new-conflict-1".to_vec();
    let ne1 = make_entry(1, 2, 0, &b1);
    wal_f3
        .append_and_sync_with_truncate(ne1, &b1, true)
        .unwrap();
    // Restore old valid headers 2 & 3 as if crash lost the suffix tombstones in Ring 2!
    let h2_off = wal_f3.header_offset(2);
    let h3_off = wal_f3.header_offset(3);
    wal_f3
        .headers_device_mut()
        .write_at(h2_off, &old_h2)
        .unwrap();
    wal_f3
        .headers_device_mut()
        .write_at(h3_off, &old_h3)
        .unwrap();
    wal_f3.headers_device_mut().sync_data().unwrap();

    // Recovery 1 drops stale old_2 and old_3.
    let rec1 = wal_f3.recover(anchor, 4, 300).unwrap();
    assert!(rec1.faulty_indices.is_empty());
    assert_eq!(rec1.log.last_index(), 1);

    // Host appends new slot 2 in the SAME term with truncate_suffix = false (normal append).
    let b2 = b"new-after-conflict-2".to_vec();
    let ne2 = make_entry(2, 2, ne1.entry_hash, &b2);
    wal_f3
        .append_and_sync_with_truncate(ne2, &b2, false)
        .unwrap();

    // Crash & Recovery 2: old stale header 3 (written before conflict at 1) MUST be dropped
    // as stale, NOT reported as a ghost `.faulty` slot!
    let rec2 = wal_f3.recover(anchor, 4, 400).unwrap();
    assert!(
        rec2.faulty_indices.is_empty(),
        "F3: stale pre-conflict slot 3 MUST NOT become a ghost .faulty slot: {:?}",
        rec2.faulty_indices
    );
    assert_eq!(rec2.log.last_index(), 2);
    assert_eq!(rec2.payloads.get(&1), Some(&b1));
    assert_eq!(rec2.payloads.get(&2), Some(&b2));
}

/// Staged entries count as the suffix, although Ring 2 does not show them before the sync.
#[test]
fn wal_staged_entries_decide_what_a_later_staged_write_removes() {
    let old_1 = make_entry(1, 1, 0, b"one");
    let old_2 = make_entry(2, 1, old_1.entry_hash, b"old two");
    let old_3 = make_entry(3, 1, old_2.entry_hash, b"old three");
    let new_2 = make_entry(2, 2, old_1.entry_hash, b"new two");
    let new_3 = make_entry(3, 2, new_2.entry_hash, b"new three");
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let anchor = PersistedState::bootstrap(voters).log.anchor;
    // The last staged write is a repeat of new_2 or goes back to old_2.
    for (last, body, expected) in [
        (new_2, &b"new two"[..], vec![old_1, new_2, new_3]),
        (old_2, &b"old two"[..], vec![old_1, old_2]),
    ] {
        let mut wal = TwoRingWal::new(
            FaultyMemDevice::new(16 * 1024),
            FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
            1,
        );
        for (entry, body) in [
            (old_1, &b"one"[..]),
            (old_2, &b"old two"[..]),
            (old_3, &b"old three"[..]),
        ] {
            wal.append_and_sync(entry, body).unwrap();
        }
        wal.stage_append_with_truncate(new_2, b"new two", true)
            .unwrap();
        wal.stage_append_with_truncate(new_3, b"new three", true)
            .unwrap();
        wal.stage_append_with_truncate(last, body, true).unwrap();
        wal.sync_both_rings().unwrap();
        let after = wal.recover(anchor, 8, 100).unwrap();
        let last = after.log.last_index();
        let found: Vec<_> = (1..=last).filter_map(|i| after.log.get(i)).collect();
        assert_eq!(found, expected);
        assert!(after.faulty_indices.is_empty());
    }
}

/// The frame of the first payload of `len` bytes for which it ends with the first byte of the
/// frame magic. The next frame can then start in that byte, and this one still looks intact.
fn frame_ending_like_the_next(index: u64, len: usize) -> (EntryMeta, Vec<u8>, Vec<u8>) {
    (0..u64::MAX)
        .find_map(|seed| {
            let mut payload = seed.to_le_bytes().to_vec();
            payload.resize(len, 0);
            let entry = make_entry(index, 1, 0, &payload);
            let mut wal = TwoRingWal::new(
                FaultyMemDevice::new(1024),
                FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
                1,
            );
            wal.append_and_sync(entry, &payload).unwrap();
            let mut frame = vec![0; PREPARE_PREFIX_SIZE + len + 4];
            wal.prepares_device().read_at(0, &mut frame).unwrap();
            (frame.last() == Some(&b'U')).then_some((entry, payload, frame))
        })
        .unwrap()
}

#[test]
fn wal_finds_a_frame_that_starts_in_the_last_byte_of_an_old_one() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let (e1, p1, old_frame) = frame_ending_like_the_next(1, 41);
    let p2 = vec![2; 41];
    let e2 = make_entry(2, 1, e1.entry_hash, &p2);
    // The ring has room for two frames, so entry 3 goes to its start.
    let ring = 2 * old_frame.len() + 20;
    let mut wal = TwoRingWal::new(
        FaultyMemDevice::new(ring),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal.append_and_sync(e1, &p1).unwrap();
    wal.append_and_sync(e2, &p2).unwrap();
    wal.recycle_upto(2).unwrap();
    // Its frame is one byte shorter than the one of entry 1.
    let p3 = vec![3; 40];
    let e3 = make_entry(3, 1, e2.entry_hash, &p3);
    let p4 = vec![4; 20];
    let e4 = make_entry(4, 1, e3.entry_hash, &p4);
    assert_eq!(wal.append_and_sync(e3, &p3).unwrap(), 0);
    let start = wal.append_and_sync(e4, &p4).unwrap();
    assert_eq!(start as usize, old_frame.len() - 1);

    // The disk lost the frame write of slot 3 and the header write of slot 4.
    let kept = &old_frame[..old_frame.len() - 1];
    wal.prepares_device_mut().write_at(0, kept).unwrap();
    let header_4 = wal.header_offset(4);
    let blank = [0; HEADER_SLOT_SIZE];
    wal.headers_device_mut().write_at(header_4, &blank).unwrap();
    let mut anchor = PersistedState::bootstrap(voters).log.anchor;
    anchor.index = 2;
    anchor.term = 1;
    anchor.entry_hash = e2.entry_hash;
    anchor.parent_hash = e2.parent_hash;
    let after = wal.recover(anchor, 8, 100).unwrap();
    assert_eq!(after.log.last_index(), 4, "entry 4 was acknowledged");
    assert!(after.faulty_indices.contains(&3));
}

#[test]
fn wal_truncates_although_an_old_frame_shares_a_byte_with_a_kept_one() {
    let (e9, p9, old_frame) = frame_ending_like_the_next(9, 41);
    let mut wal = TwoRingWal::new(
        FaultyMemDevice::new(4096),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    let mut parent = 0;
    for index in 1..=3 {
        let payload = vec![index as u8; 40];
        let entry = make_entry(index, 1, parent, &payload);
        parent = entry.entry_hash;
        wal.append_and_sync(entry, &payload).unwrap();
    }
    wal.recycle_upto(1).unwrap();
    // A dead frame of slot 9 ends in the first byte of the frame of slot 2.
    assert_eq!((e9.index, p9.len()), (9, 41));
    wal.prepares_device_mut().write_at(0, &old_frame).unwrap();
    wal.truncate_suffix_above(2).unwrap();
    assert_eq!(wal.read_payload(2).unwrap(), Some(vec![2; 40]));
    let mut start = [0; 8];
    wal.prepares_device().read_at(0, &mut start).unwrap();
    assert_ne!(&start, b"UNANPRP1", "the dead frame is erased");
}

/// Entry 4 ends in the first byte of an old frame of entry 3. Erasing that old frame must not
/// damage it, also while its slot counts as damaged because its header was lost.
#[test]
fn wal_erases_old_frames_without_the_bytes_that_they_share() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let new_wal = |prepares: &[u8], headers: &[u8]| {
        let device = |bytes: &[u8]| {
            let mut device = FaultyMemDevice::new(bytes.len());
            device.write_at(0, bytes).unwrap();
            device.sync_data().unwrap();
            device
        };
        TwoRingWal::new(device(prepares), device(headers), 1)
    };
    let disk = |wal: &TwoRingWal<FaultyMemDevice, FaultyMemDevice>| {
        let (prepares, headers) = (wal.prepares_device(), wal.headers_device());
        (
            prepares.durable_slice().to_vec(),
            headers.durable_slice().to_vec(),
        )
    };
    // Finds a payload of entry 4 whose frame ends like the magic starts.
    let shared = (0..=u16::MAX).find_map(|seed| {
        let mut wal = new_wal(&[0; 16 * 1024], &[0; 16 * HEADER_SLOT_SIZE]);
        let mut parent = 0;
        let mut first = 0;
        for (index, len) in [(1, 40), (2, 47), (3, 20), (4, 20)] {
            let payload = vec![index as u8; len];
            let entry = make_entry(index, 1, parent, &payload);
            wal.append_and_sync(entry, &payload).unwrap();
            parent = entry.entry_hash;
            first = if index == 1 { parent } else { first };
        }
        let e2 = make_entry(2, 2, first, b"new two");
        wal.append_and_sync(e2, b"new two").unwrap();
        wal.recycle_upto(2).unwrap();
        let e3 = make_entry(3, 2, e2.entry_hash, &[6; 24]);
        wal.append_and_sync(e3, &[6; 24]).unwrap();
        let (_, before_4) = disk(&wal);
        let mut payload = vec![7; 64];
        payload[..2].copy_from_slice(&seed.to_le_bytes());
        let e4 = make_entry(4, 2, e3.entry_hash, &payload);
        assert_eq!(wal.append_and_sync(e4, &payload).unwrap(), 180);
        (disk(&wal).0[399..407] == *b"UNANPRP1").then_some((wal, e2, e4, before_4))
    });
    let (wal, e2, e4, before_4) = shared.unwrap();
    let mut anchor = PersistedState::bootstrap(voters).log.anchor;
    anchor.index = 2;
    anchor.term = 2;
    anchor.entry_hash = e2.entry_hash;
    anchor.parent_hash = e2.parent_hash;

    // Power loss before the header of entry 4. Recovery finds the entry and acknowledges it.
    let mut wal = new_wal(&disk(&wal).0, &before_4);
    let after = wal.recover(anchor, 8, 100).unwrap();
    assert_eq!((after.log.last_index(), after.faulty_indices), (4, vec![]));
    // Power loss before the header of entry 5. The headers of entries 3 and 4 have a fault each.
    let (_, mut headers) = disk(&wal);
    let e5 = make_entry(5, 2, e4.entry_hash, b"five");
    wal.append_and_sync(e5, b"five").unwrap();
    let (prepares, _) = disk(&wal);
    let slot = |index| {
        let start = wal.header_offset(index) as usize;
        start..start + HEADER_SLOT_SIZE
    };
    headers[slot(3)][40] ^= 0xFF;
    headers[slot(4)].copy_from_slice(&before_4[slot(4)]);
    for truncate in [false, true] {
        let mut wal = new_wal(&prepares, &headers);
        let after = wal.recover(anchor, 8, 200).unwrap();
        assert_eq!(after.faulty_indices.first(), Some(&3));
        if truncate {
            wal.truncate_suffix_above(4).unwrap();
        }
        let (prepares, headers) = disk(&wal);
        let after = new_wal(&prepares, &headers)
            .recover(anchor, 8, 300)
            .unwrap();
        assert!(
            after.log.last_index() >= 4,
            "truncate {truncate}: entry 4 is forgotten"
        );
    }
}
