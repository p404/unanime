//! Writing must go on, and nothing may be forgotten, after header writes were lost.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::indexing_slicing)]

use std::ops::RangeInclusive;

use unanime_kernel::{
    ClockInterval, EntryKind, EntryMeta, NodeSet, PersistedState, SnapshotAnchor,
};
use unanime_storage::{
    BlockDevice, FaultyMemDevice, HEADER_SLOT_SIZE, PREPARE_PREFIX_SIZE, TwoRingWal, WalHeaderSlot,
    WalRecoveryReport, payload_digest_128,
};

type Wal = TwoRingWal<FaultyMemDevice, FaultyMemDevice>;

fn anchor() -> SnapshotAnchor {
    PersistedState::bootstrap(NodeSet::EMPTY.insert(1).insert(2).insert(3))
        .log
        .anchor
}

fn entry(index: u64, term: u64, parent_hash: u128) -> (EntryMeta, Vec<u8>) {
    let payload = format!("entry {index:02} of term {term}").into_bytes();
    let payload_digest = payload_digest_128(&payload);
    let payload_bytes = payload.len() as u32;
    let ts = ClockInterval::bounded(100 + index, 102 + index);
    let kind = EntryKind::Data;
    let entry_hash = EntryMeta::compute_full_hash(
        index,
        term,
        parent_hash,
        payload_digest,
        payload_bytes,
        ts,
        1,
        1,
        index,
        kind,
    );
    let meta = EntryMeta {
        index,
        term,
        parent_hash,
        entry_hash,
        payload_digest,
        payload_bytes,
        ts,
        key_hint: 1,
        client_id: 1,
        seq_no: index,
        kind,
    };
    (meta, payload)
}

/// Writes `indices` in `term`, replacing them and everything after them.
fn write(
    wal: &mut Wal,
    log: &mut Vec<(EntryMeta, Vec<u8>)>,
    indices: RangeInclusive<u64>,
    term: u64,
) {
    log.truncate(*indices.start() as usize - 1);
    for index in indices {
        let parent = log.last().map_or(anchor().entry_hash, |e| e.0.entry_hash);
        let (meta, payload) = entry(index, term, parent);
        wal.append_and_sync(meta, &payload).unwrap();
        log.push((meta, payload));
    }
}

fn header(wal: &Wal, index: u64) -> [u8; HEADER_SLOT_SIZE] {
    let mut raw = [0; HEADER_SLOT_SIZE];
    let at = (index - 1) * HEADER_SLOT_SIZE as u64;
    wal.headers_device().read_at(at, &mut raw).unwrap();
    raw
}

fn set_header(wal: &mut Wal, index: u64, raw: &[u8]) {
    let at = (index - 1) * HEADER_SLOT_SIZE as u64;
    wal.headers_device_mut().write_at(at, raw).unwrap();
    wal.headers_device_mut().sync_data().unwrap();
}

fn new_wal(prepare_bytes: usize) -> Wal {
    TwoRingWal::new(
        FaultyMemDevice::new(prepare_bytes),
        FaultyMemDevice::new(64 * HEADER_SLOT_SIZE),
        1,
    )
}

/// Snapshot anchor after compacting up to `entry`.
fn anchor_at(entry: EntryMeta) -> SnapshotAnchor {
    SnapshotAnchor {
        index: entry.index,
        term: entry.term,
        entry_hash: entry.entry_hash,
        parent_hash: entry.parent_hash,
        ..anchor()
    }
}

fn restart(wal: &Wal) -> (Wal, WalRecoveryReport) {
    restart_from(wal, anchor())
}

fn restart_from(wal: &Wal, anchor: SnapshotAnchor) -> (Wal, WalRecoveryReport) {
    let mut wal = TwoRingWal::new(
        wal.prepares_device().clone(),
        wal.headers_device().clone(),
        wal.segment_gen(),
    );
    let report = wal.recover(anchor, 16, 1_000).unwrap();
    (wal, report)
}

/// Entries 3 to 5 were replaced in term 2. Then the new header 5 was lost, so the old one is
/// back, and header 4 is corrupt. The newest entry that a header still names is entry 3.
#[test]
fn repair_after_lost_headers_keeps_the_newer_entries() {
    let mut wal = new_wal(64 * 1024);
    let mut log = Vec::new();
    write(&mut wal, &mut log, 1..=5, 1);
    let old_header_5 = header(&wal, 5);
    write(&mut wal, &mut log, 3..=5, 2);
    let tail = restart(&wal).1.next_prepare_offset;

    set_header(&mut wal, 5, &old_header_5);
    let mut corrupt = header(&wal, 4);
    corrupt[40] ^= 0xFF;
    set_header(&mut wal, 4, &corrupt);

    let (mut wal, report) = restart(&wal);
    assert_eq!(report.faulty_indices, [4, 5]);
    assert_eq!(report.next_prepare_offset, tail, "same place as before");
    // Nothing may overwrite entry 5, which only its payload record still proves.
    wal.repair_slot(log[3].0, &log[3].1).unwrap();
    let (mut wal, report) = restart(&wal);
    assert_eq!(report.log.get(5), Some(log[4].0));

    let (next, payload) = entry(6, 2, log[4].0.entry_hash);
    wal.append_and_sync(next, &payload).unwrap();
    let report = restart(&wal).1;
    assert_eq!(report.faulty_indices, [0u64; 0]);
    assert_eq!(report.log.last_index(), 6);
}

/// Bytes that one entry of these tests takes in the prepare ring.
const FRAME: usize = PREPARE_PREFIX_SIZE + "entry 01 of term 1".len() + 4;

/// Truncates everything above `keep`, but crashes after the headers were marked and before
/// the dead entries were erased.
fn crash_during_truncation(wal: &mut Wal, keep: u64) {
    let before = wal.prepares_device().clone();
    wal.truncate_suffix_above(keep).unwrap();
    *wal.prepares_device_mut() = before;
}

/// The prepare ring holds exactly five entries. Entry 6 wrapped to its start, and the dead
/// entries 7 to 10 fill the rest.
#[test]
fn dead_entries_do_not_block_writes_in_a_full_ring() {
    let mut wal = new_wal(5 * FRAME);
    let mut log = Vec::new();
    write(&mut wal, &mut log, 1..=5, 1);
    wal.recycle_upto(5).unwrap();
    let compacted = anchor_at(log[4].0);
    write(&mut wal, &mut log, 6..=10, 1);
    crash_during_truncation(&mut wal, 6);

    let (mut wal, report) = restart_from(&wal, compacted);
    assert_eq!(report.log.last_index(), 6);
    write(&mut wal, &mut log, 7..=8, 2);
    let report = restart_from(&wal, compacted).1;
    assert_eq!(report.log.last_index(), 8);
}

/// Entry 3 survives only in the prepare ring. The next write must not land on it.
#[test]
fn dead_entries_do_not_push_writes_onto_a_damaged_slot() {
    let mut wal = new_wal(5 * FRAME);
    let mut log = Vec::new();
    write(&mut wal, &mut log, 1..=5, 1);
    wal.recycle_upto(2).unwrap();
    let compacted = anchor_at(log[1].0);
    write(&mut wal, &mut log, 6..=7, 1);
    crash_during_truncation(&mut wal, 6);
    let mut corrupt = header(&wal, 3);
    corrupt[40] ^= 0xFF;
    set_header(&mut wal, 3, &corrupt);
    let entry_3 = |wal: &Wal| {
        let mut raw = [0; FRAME];
        let at = 2 * FRAME as u64;
        wal.prepares_device().read_at(at, &mut raw).unwrap();
        raw
    };
    let before = entry_3(&wal);

    let (mut wal, report) = restart_from(&wal, compacted);
    assert_eq!(report.faulty_indices, [3]);
    write(&mut wal, &mut log, 7..=7, 2);
    assert_eq!(entry_3(&wal), before);
}

/// A crash in the middle of a write must not count as damage to an acknowledged entry, or a
/// group with one replica could not start again.
#[test]
fn torn_write_after_a_compaction_and_restart_is_dropped() {
    let mut wal = new_wal(64 * 1024);
    let mut log = Vec::new();
    write(&mut wal, &mut log, 1..=5, 1);
    wal.recycle_upto(5).unwrap();
    let compacted = anchor_at(log[4].0);
    let mut wal = restart_from(&wal, compacted).0;
    write(&mut wal, &mut log, 6..=6, 1);

    let slot = WalHeaderSlot::decode(&header(&wal, 6)).unwrap();
    set_header(&mut wal, 6, &[0; HEADER_SLOT_SIZE]);
    let payload_at = slot.prepare_offset + PREPARE_PREFIX_SIZE as u64;
    let device = wal.prepares_device_mut();
    device.write_at(payload_at, &[0; 22]).unwrap();
    device.sync_data().unwrap();

    let report = restart_from(&wal, compacted).1;
    assert_eq!(report.truncated_torn_tail, [6]);
    assert_eq!(report.faulty_indices, [0u64; 0]);
}

/// Entries 5 and 6 are intact, but header 5 is corrupt and header 6 was never written. The
/// ring is full, so the repair of entry 5 overwrites entry 6.
#[test]
fn repair_over_another_damaged_slot_does_not_forget_it() {
    let mut wal = new_wal(5 * FRAME);
    let mut log = Vec::new();
    write(&mut wal, &mut log, 1..=5, 1);
    wal.recycle_upto(1).unwrap();
    let compacted = anchor_at(log[0].0);
    write(&mut wal, &mut log, 6..=6, 1);
    let mut corrupt = header(&wal, 5);
    corrupt[40] ^= 0xFF;
    set_header(&mut wal, 5, &corrupt);
    set_header(&mut wal, 6, &[0; HEADER_SLOT_SIZE]);

    let (entry_5, payload_5) = &log[4];
    for staged in [false, true] {
        let (mut wal, report) = restart_from(&wal, compacted);
        assert_eq!(report.faulty_indices, [5, 6]);
        if staged {
            wal.stage_repair(*entry_5, payload_5).unwrap();
            wal.sync_both_rings().unwrap();
        } else {
            wal.repair_slot(*entry_5, payload_5).unwrap();
        }

        let report = restart_from(&wal, compacted).1;
        assert_eq!(report.log.get(5), Some(*entry_5));
        assert_eq!(report.faulty_indices, [6]);
    }
}

/// Header 2 is damaged, and the headers of 3 and 4 were lost. The repairs share one sync, and the
/// new frame of 4 goes over the only frame of 3. The mark that records this is lost, and so is the
/// new frame of 3. Nothing leads to slot 4 then, but both of its frames are intact.
#[test]
fn lost_mark_in_a_batch_of_repairs_does_not_forget_the_next_entry() {
    let mut log = Vec::new();
    write(&mut new_wal(4096), &mut log, 1..=1, 1);
    let frame = PREPARE_PREFIX_SIZE + log[0].1.len() + 4;
    let mut wal = new_wal(4 * frame + 100);
    write(&mut wal, &mut log, 1..=4, 1);
    wal.recycle_upto(1).unwrap();
    let anchor = anchor_at(log[0].0);
    let mut damaged = header(&wal, 2);
    damaged[40] ^= 0xFF;
    set_header(&mut wal, 2, &damaged);
    set_header(&mut wal, 3, &[0; HEADER_SLOT_SIZE]);
    set_header(&mut wal, 4, &[0; HEADER_SLOT_SIZE]);
    let (mut wal, report) = restart_from(&wal, anchor);
    assert_eq!(report.faulty_indices, [2, 3, 4]);

    let unmarked = header(&wal, 3);
    let mut offsets = Vec::new();
    let mut second_frame = vec![0; frame];
    let read = wal
        .prepares_device()
        .read_at(frame as u64, &mut second_frame);
    read.unwrap();
    for (meta, payload) in &log[1..] {
        offsets.push(wal.stage_repair(*meta, payload).unwrap());
    }
    assert_eq!(offsets, [0, frame as u64, 2 * frame as u64]);
    assert_ne!(header(&wal, 3), unmarked, "slot 3 is marked first");
    wal.sync_both_rings().unwrap();
    set_header(&mut wal, 2, &damaged);
    set_header(&mut wal, 3, &unmarked);
    set_header(&mut wal, 4, &[0; HEADER_SLOT_SIZE]);
    let prepares = wal.prepares_device_mut();
    prepares.write_at(frame as u64, &second_frame).unwrap();
    prepares.sync_data().unwrap();

    let (mut wal, report) = restart_from(&wal, anchor);
    assert_eq!(report.log.last_index(), 4, "entry 4 was acknowledged");
    assert_eq!(report.faulty_indices, [2, 3, 4]);
    for (meta, payload) in &log[1..] {
        wal.repair_slot(*meta, payload).unwrap();
    }
    let report = restart_from(&wal, anchor).1;
    assert!(report.faulty_indices.is_empty());
    assert_eq!(report.log.last_index(), 4);
    assert_eq!(report.log.hash_of(4), Some(log[3].0.entry_hash));
}
