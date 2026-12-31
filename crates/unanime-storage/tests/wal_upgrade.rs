//! Journals written by 0.1.1 must reopen without damage.
//!
//! 0.1.1 wrote a 140-byte prepare prefix. 0.1.2 added a 12-byte conflict stamp
//! (152 bytes) under the same magic, and until 0.1.5 every older entry was read as
//! corrupt. The fixture was written by the published 0.1.1 crate.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::indexing_slicing)]

use unanime_kernel::{
    ClockInterval, EntryKind, EntryMeta, NodeSet, PersistedState, SnapshotAnchor,
};
use unanime_storage::{
    BlockDevice, FaultyMemDevice, HEADER_SLOT_SIZE, PREPARE_PREFIX_SIZE, TwoRingWal, WalHeaderSlot,
    crc32c, decode_prepare_frame, encode_prepare_frame, payload_digest_128,
};

const PREPARES: &[u8] = include_bytes!("fixtures/wal-0.1.1/prepares.bin");
const HEADERS: &[u8] = include_bytes!("fixtures/wal-0.1.1/headers.bin");
const STAMP_BYTES: usize = 12;
const LEGACY_PREFIX: usize = 140;

type Wal = TwoRingWal<FaultyMemDevice, FaultyMemDevice>;

fn anchor() -> SnapshotAnchor {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    PersistedState::bootstrap(voters).log.anchor
}

fn device(bytes: &[u8]) -> FaultyMemDevice {
    let mut dev = FaultyMemDevice::new(bytes.len());
    dev.write_at(0, bytes).unwrap();
    dev.sync_data().unwrap();
    dev
}

fn reopen(prepares: &[u8], headers: &[u8]) -> Wal {
    TwoRingWal::new(device(prepares), device(headers), 1)
}

fn snapshot(wal: &Wal) -> (Vec<u8>, Vec<u8>) {
    let mut p = vec![0; wal.prepares_device().len() as usize];
    let mut h = vec![0; wal.headers_device().len() as usize];
    wal.prepares_device().read_at(0, &mut p).unwrap();
    wal.headers_device().read_at(0, &mut h).unwrap();
    (p, h)
}

fn header(headers: &[u8], index: u64) -> WalHeaderSlot {
    let at = (index as usize - 1) * HEADER_SLOT_SIZE;
    WalHeaderSlot::decode(headers[at..at + HEADER_SLOT_SIZE].try_into().unwrap()).unwrap()
}

fn entry(index: u64, term: u64, parent_hash: u128, payload: &[u8]) -> EntryMeta {
    let payload_digest = payload_digest_128(payload);
    let ts = ClockInterval::bounded(100 + index, 102 + index);
    EntryMeta {
        index,
        term,
        parent_hash,
        entry_hash: EntryMeta::compute_hash(index, term, parent_hash, payload_digest, ts, 1, index),
        payload_digest,
        payload_bytes: payload.len() as u32,
        ts,
        key_hint: 1,
        client_id: 1,
        seq_no: index,
        kind: EntryKind::Data,
    }
}

fn expected_payloads() -> Vec<(u64, Vec<u8>)> {
    let mut zeros = vec![0u8; 12];
    zeros.extend_from_slice(b"after-zeros");
    let mut magic = b"xxUNANPRP1".to_vec();
    magic.extend_from_slice(&[7u8; 300]);
    vec![
        (1, vec![]),
        (2, b"abc".to_vec()),
        (3, zeros),
        (4, magic),
        (5, b"new-5".to_vec()),
        (6, vec![]),
    ]
}

#[test]
fn journal_from_0_1_1_reopens_without_damage() {
    assert_eq!(header(HEADERS, 1).prepare_len as usize, LEGACY_PREFIX + 4);
    let mut wal = reopen(PREPARES, HEADERS);
    let report = wal.recover(anchor(), 4, 1_000).unwrap();
    assert_eq!(report.faulty_indices, Vec::<u64>::new());
    assert_eq!(report.truncated_torn_tail, Vec::<u64>::new());
    assert_eq!(report.log.last_index(), 6);
    assert_eq!(report.log.last_term(), 2);
    assert_eq!(
        report.payloads.into_iter().collect::<Vec<_>>(),
        expected_payloads()
    );
    for (index, payload) in expected_payloads() {
        assert_eq!(wal.read_payload(index).unwrap(), Some(payload));
    }
}

#[test]
fn appends_after_upgrade_leave_a_readable_mixed_journal() {
    let mut wal = reopen(PREPARES, HEADERS);
    let mut parent = wal.recover(anchor(), 4, 1_000).unwrap().log.last_hash();
    for index in 7..=10u64 {
        let payload = format!("after-upgrade-{index}").into_bytes();
        let e = entry(index, 3, parent, &payload);
        wal.append_and_sync(e, &payload).unwrap();
        parent = e.entry_hash;
    }
    let (p, h) = snapshot(&wal);
    assert_eq!(
        header(&h, 7).prepare_len as usize,
        PREPARE_PREFIX_SIZE + b"after-upgrade-7".len() + 4,
        "new frames keep the 0.1.4 layout"
    );
    let report = reopen(&p, &h).recover(anchor(), 4, 2_000).unwrap();
    assert_eq!(report.faulty_indices, Vec::<u64>::new());
    assert_eq!(report.log.last_index(), 10);
    assert_eq!(report.payloads.len(), 10);
}

#[test]
fn legacy_tail_with_a_lost_header_is_recovered_from_its_prepare() {
    let mut headers = HEADERS.to_vec();
    headers[5 * HEADER_SLOT_SIZE..6 * HEADER_SLOT_SIZE].fill(0);
    let report = reopen(PREPARES, &headers)
        .recover(anchor(), 4, 1_000)
        .unwrap();
    assert_eq!(report.faulty_indices, Vec::<u64>::new());
    assert_eq!(report.log.last_index(), 6);
}

#[test]
fn damaged_legacy_prepare_stays_faulty_and_keeps_its_identity() {
    for index in 1..=6u64 {
        let h = header(HEADERS, index);
        let mut prepares = PREPARES.to_vec();
        prepares[h.prepare_offset as usize + 100] ^= 0xFF;
        let report = reopen(&prepares, HEADERS)
            .recover(anchor(), 4, 1_000)
            .unwrap();
        assert_eq!(report.faulty_indices, vec![index]);
        assert_eq!(report.log.last_index(), 6);
        let slot = report.log.get(index).unwrap();
        assert_eq!((slot.term, slot.entry_hash), (h.term, h.entry_hash));
    }
}

#[test]
fn damaged_headerless_legacy_tail_next_to_a_live_frame_is_not_dropped() {
    // Put a repaired entry 1 directly after the tail, then lose the tail's header and damage
    // its prepare. The tail was acknowledged, so it must be reported.
    let mut wal = reopen(PREPARES, HEADERS);
    let report = wal.recover(anchor(), 0, 1_000).unwrap();
    let first = report.log.get(1).unwrap();
    wal.stage_repair(first, b"").unwrap();
    wal.sync_both_rings().unwrap();
    let (mut p, mut h) = snapshot(&wal);
    let tail = header(HEADERS, 6);
    let end = tail.prepare_offset as usize + tail.prepare_len as usize;
    let first = header(&h, 1);
    let from = first.prepare_offset as usize;
    p.copy_within(from..from + first.prepare_len as usize, end);
    p[end + first.prepare_len as usize..].fill(0);
    h[56..64].copy_from_slice(&(end as u64).to_le_bytes());
    let crc = crc32c(&h[..HEADER_SLOT_SIZE - 4]);
    h[HEADER_SLOT_SIZE - 4..HEADER_SLOT_SIZE].copy_from_slice(&crc.to_le_bytes());
    assert_eq!(header(&h, 1).prepare_offset, end as u64);
    p[tail.prepare_offset as usize + 100] ^= 0xFF;
    h[5 * HEADER_SLOT_SIZE..6 * HEADER_SLOT_SIZE].fill(0);
    let report = reopen(&p, &h).recover(anchor(), 0, 2_000).unwrap();
    assert_eq!(report.log.last_index(), 6);
    assert_eq!(report.faulty_indices, vec![6]);
}

/// An empty 0.1.1 frame plus the right 12 bytes behind it has a valid checksum as a current
/// frame. A client could place such bytes in a payload whose space is reused later.
#[test]
fn bytes_behind_an_empty_legacy_frame_do_not_change_it() {
    let tail = header(HEADERS, 6);
    assert_eq!(tail.prepare_len as usize, LEGACY_PREFIX + 4);
    let start = tail.prepare_offset as usize;
    let end = start + tail.prepare_len as usize;
    let mut p = PREPARES.to_vec();
    p[end..end + 8].copy_from_slice(b"leftover");
    let checksum = crc32c(&p[start..end + 8]);
    p[end + 8..end + 12].copy_from_slice(&checksum.to_le_bytes());
    let mut h = HEADERS.to_vec();
    h[5 * HEADER_SLOT_SIZE..6 * HEADER_SLOT_SIZE].fill(0);

    let mut clean = reopen(PREPARES, &h);
    clean.recover(anchor(), 4, 1_000).unwrap();
    let mut wal = reopen(&p, &h);
    wal.recover(anchor(), 4, 1_000).unwrap();
    assert_eq!(header(&snapshot(&wal).1, 6), header(&snapshot(&clean).1, 6));
}

/// 0.1.1 marked damaged slots without a write stamp. Such a mark can be older than the entries
/// above it, so its term must not make them look replaced.
#[test]
fn a_damage_mark_from_0_1_1_does_not_hide_newer_entries() {
    let mark = WalHeaderSlot {
        index: 5,
        term: 9,
        entry_hash: 0,
        parent_hash: 0,
        prepare_offset: 0,
        prepare_len: 0,
        payload_crc32c: 0,
        segment_gen: 1,
        flags: 2,
    };
    // The entries 5 and 6 of term 2 replaced the marked one, but their header writes were lost.
    let mut headers = HEADERS.to_vec();
    headers[4 * HEADER_SLOT_SIZE..5 * HEADER_SLOT_SIZE].copy_from_slice(&mark.encode());
    headers[5 * HEADER_SLOT_SIZE..6 * HEADER_SLOT_SIZE].fill(0);
    let report = reopen(PREPARES, &headers)
        .recover(anchor(), 4, 1_000)
        .unwrap();
    assert_eq!(report.log.last_index(), 6);
    assert_eq!(report.faulty_indices, vec![5, 6]);
}

#[test]
fn truncating_legacy_entries_erases_only_those_entries() {
    let mut wal = reopen(PREPARES, HEADERS);
    wal.recover(anchor(), 4, 1_000).unwrap();
    wal.truncate_suffix_above(3).unwrap();
    let (p, h) = snapshot(&wal);
    let report = reopen(&p, &h).recover(anchor(), 4, 2_000).unwrap();
    assert_eq!(report.log.last_index(), 3);
    assert_eq!(report.faulty_indices, Vec::<u64>::new());
    assert_eq!(
        report.payloads.into_iter().collect::<Vec<_>>(),
        expected_payloads()[..3]
    );
}

#[test]
fn both_layouts_decode_only_at_their_exact_length() {
    let payload = b"twelve bytes and more";
    let e = entry(1, 1, anchor().entry_hash, payload);
    let current = encode_prepare_frame(e, payload, 1);
    let mut legacy = current[..LEGACY_PREFIX].to_vec();
    legacy.extend_from_slice(payload);
    legacy.extend_from_slice(&crc32c(&legacy).to_le_bytes());
    assert_eq!(current.len(), legacy.len() + STAMP_BYTES);
    for frame in [&current, &legacy] {
        assert_eq!(decode_prepare_frame(frame), Some((e, payload.to_vec(), 1)));
        assert_eq!(decode_prepare_frame(&frame[..frame.len() - 1]), None);
        let mut longer = (*frame).clone();
        longer.push(0);
        assert_eq!(decode_prepare_frame(&longer), None);
    }
}
