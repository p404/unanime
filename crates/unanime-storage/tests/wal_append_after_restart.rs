//! The recovery report must say where the next frame starts, not where the last one ends.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::indexing_slicing)]

use unanime_kernel::{
    ClockInterval, EntryKind, EntryMeta, NodeSet, PersistedState, SnapshotAnchor,
};
use unanime_storage::{
    BlockDevice, FaultyMemDevice, HEADER_SLOT_SIZE, TwoRingWal, WalHeaderSlot, payload_digest_128,
};

type Wal = TwoRingWal<FaultyMemDevice, FaultyMemDevice>;

fn anchor() -> SnapshotAnchor {
    PersistedState::bootstrap(NodeSet::EMPTY.insert(1).insert(2).insert(3))
        .log
        .anchor
}

fn entry(index: u64, term: u64, parent_hash: u128, payload: &[u8]) -> (EntryMeta, Vec<u8>) {
    let payload = payload.to_vec();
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

fn restart(wal: &Wal) -> (Wal, unanime_storage::WalRecoveryReport) {
    let mut wal = TwoRingWal::new(
        wal.prepares_device().clone(),
        wal.headers_device().clone(),
        wal.segment_gen(),
    );
    let report = wal.recover(anchor(), 16, 1_000).unwrap();
    (wal, report)
}

/// The first frame ends 112 bytes before the next 512-byte subsector boundary. That is
/// less than a 152-byte frame prefix, so the next write must start on the boundary.
#[test]
fn report_names_the_offset_where_the_next_frame_really_starts() {
    let payload = vec![9u8; 244]; // frame: 152 prefix + 244 payload + 4 crc = 400 bytes
    let mut wal = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(64 * HEADER_SLOT_SIZE),
        1,
    );
    let (first, body) = entry(1, 1, anchor().entry_hash, &payload);
    wal.append_and_sync(first, &body).unwrap();

    let (mut wal, report) = restart(&wal);
    assert_eq!(report.log.last_index(), 1);
    assert_eq!(
        report.next_prepare_offset, 512,
        "the next frame starts on the subsector boundary"
    );

    let (second, body) = entry(2, 1, first.entry_hash, b"second");
    wal.append_and_sync(second, &body).unwrap();
    let mut raw = [0u8; HEADER_SLOT_SIZE];
    wal.headers_device()
        .read_at(HEADER_SLOT_SIZE as u64, &mut raw)
        .unwrap();
    let header = WalHeaderSlot::decode(&raw).unwrap();
    assert_eq!(
        header.prepare_offset, report.next_prepare_offset,
        "the append after the restart lands where the report says"
    );

    let (_, report) = restart(&wal);
    assert_eq!(report.faulty_indices, Vec::<u64>::new());
    assert_eq!(report.log.last_index(), 2);
}
