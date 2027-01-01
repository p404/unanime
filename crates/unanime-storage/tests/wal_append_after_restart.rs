//! The recovery report must say where the next frame starts, not where the last one ends.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::indexing_slicing)]

use unanime_kernel::{
    ClockInterval, EntryKind, EntryMeta, NodeSet, PersistedState, SnapshotAnchor,
};
use unanime_storage::{
    BlockDevice, FaultyMemDevice, HEADER_SLOT_SIZE, StorageError, TwoRingWal, WalHeaderSlot,
    payload_digest_128,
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
    restart_at(wal, anchor())
}

fn restart_at(wal: &Wal, anchor: SnapshotAnchor) -> (Wal, unanime_storage::WalRecoveryReport) {
    let mut wal = TwoRingWal::new(
        wal.prepares_device().clone(),
        wal.headers_device().clone(),
        wal.segment_gen(),
    );
    let report = wal.recover(anchor, 16, 1_000).unwrap();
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

/// Entry 3 is damaged and the header of entry 4 was never written. A snapshot then replaces the
/// intact entries, and a peer repairs entry 3. After that, entry 4 turns out to be intact. It must
/// not be in the way of the next writes while most of the ring is free.
#[test]
fn damaged_entry_that_turns_out_intact_does_not_fill_the_ring() {
    let ring = FaultyMemDevice::new(256 * 1024);
    let headers = FaultyMemDevice::new(64 * HEADER_SLOT_SIZE);
    let mut wal = TwoRingWal::new(ring, headers, 1);
    let mut entries = Vec::new();
    let mut parent = anchor().entry_hash;
    for index in 1..=40 {
        let (meta, payload) = entry(index, 1, parent, &[7; 300]);
        parent = meta.entry_hash;
        entries.push((meta, payload));
    }
    for (meta, payload) in &entries[..4] {
        wal.append_and_sync(*meta, payload).unwrap();
    }
    let header_of = |index: u64| (index - 1) * HEADER_SLOT_SIZE as u64;
    let mut raw = [0; HEADER_SLOT_SIZE];
    wal.headers_device()
        .read_at(header_of(3), &mut raw)
        .unwrap();
    let damaged = WalHeaderSlot::decode(&raw).unwrap().prepare_offset;
    let ring = wal.prepares_device_mut();
    ring.write_at(damaged, &[0; 16]).unwrap();
    ring.sync_data().unwrap();
    let headers = wal.headers_device_mut();
    headers
        .write_at(header_of(3), &[0xAA; HEADER_SLOT_SIZE])
        .unwrap();
    headers
        .write_at(header_of(4), &[0; HEADER_SLOT_SIZE])
        .unwrap();
    headers.sync_data().unwrap();

    let (mut wal, report) = restart_at(&wal, anchor());
    assert_eq!(report.faulty_indices, [3, 4]);
    let mut snapshot = anchor();
    let last = entries[1].0;
    (snapshot.index, snapshot.term) = (last.index, last.term);
    (snapshot.entry_hash, snapshot.parent_hash) = (last.entry_hash, last.parent_hash);
    wal.recycle_upto(2).unwrap();
    wal.repair_slot(entries[2].0, &entries[2].1).unwrap();

    let (mut wal, report) = restart_at(&wal, snapshot);
    assert_eq!(report.faulty_indices, []);
    assert_eq!(report.log.last_index(), 4);
    for (meta, payload) in &entries[4..] {
        wal.append_and_sync(*meta, payload).unwrap();
    }
    let (_, report) = restart_at(&wal, snapshot);
    assert_eq!(report.faulty_indices, []);
    assert_eq!(report.log.last_index(), 40);
}

/// Entries 1 to 3, all synced. The header of `damaged` is corrupt, and the WAL was restarted.
fn wal_with_a_corrupt_header(damaged: u64) -> (Wal, Vec<(EntryMeta, Vec<u8>)>) {
    wal_with_corrupt_headers(&[damaged], 300)
}

fn wal_with_corrupt_headers(damaged: &[u64], size: usize) -> (Wal, Vec<(EntryMeta, Vec<u8>)>) {
    let ring = FaultyMemDevice::new(64 * 1024);
    let headers = FaultyMemDevice::new(64 * HEADER_SLOT_SIZE);
    let mut wal = TwoRingWal::new(ring, headers, 1);
    let mut entries: Vec<(EntryMeta, Vec<u8>)> = Vec::new();
    for index in 1..=3 {
        let parent = entries
            .last()
            .map_or(anchor().entry_hash, |e| e.0.entry_hash);
        let (meta, payload) = entry(index, 1, parent, &vec![7; size]);
        wal.append_and_sync(meta, &payload).unwrap();
        entries.push((meta, payload));
    }
    for &index in damaged {
        corrupt_header(&mut wal, index, 40);
    }
    let (wal, report) = restart(&wal);
    assert_eq!(report.faulty_indices, damaged);
    (wal, entries)
}

fn snapshot_at(last: &EntryMeta) -> SnapshotAnchor {
    let mut snapshot = anchor();
    snapshot.index = last.index;
    snapshot.term = last.term;
    snapshot.entry_hash = last.entry_hash;
    snapshot.parent_hash = last.parent_hash;
    snapshot
}

/// The power fails in the middle of the next append, and only the start of its frame is on the disk.
/// Nobody was told that this entry is stored, so it must not count as a lost one.
fn assert_torn_append_is_harmless(
    wal: Wal,
    next: (EntryMeta, Vec<u8>),
    snapshot: SnapshotAnchor,
) -> Wal {
    let last = next.0.index - 1;
    let (wal, report) = restart_at(&with_torn_append(wal, next), snapshot);
    assert_eq!(report.faulty_indices, []);
    assert_eq!(report.log.last_index(), last);
    wal
}

fn with_torn_append(mut wal: Wal, (next, payload): (EntryMeta, Vec<u8>)) -> Wal {
    let offset = wal
        .stage_append_with_truncate(next, &payload, false)
        .unwrap();
    let mut frame = vec![0; 156 + payload.len()];
    let ring = wal.prepares_device_mut();
    ring.read_at(offset, &mut frame).unwrap();
    ring.simulate_power_loss();
    let to_boundary = 512 - offset as usize % 512;
    let written = to_boundary + if to_boundary < 152 { 512 } else { 0 };
    ring.inject_linear_torn_write(offset as usize, &frame, written);
    wal
}

/// The group never had entry 3, damaged or not, so it goes. After that, the next write can start at
/// many places. With 136 bytes, the old frame 3 ends where no prefix fits into the rest of the sector.
#[test]
fn torn_append_after_a_dropped_damaged_entry_is_no_lost_entry() {
    for size in [136, 300] {
        for (damaged, compacted) in [
            (&[][..], 0),
            (&[3], 0),
            (&[3], 2),
            (&[1, 3], 0),
            (&[1, 3], 1),
            (&[1, 3], 2),
        ] {
            let (mut wal, entries) = wal_with_corrupt_headers(damaged, size);
            if damaged.contains(&1) {
                // This frame is behind frame 3, and after a compaction no header points to it.
                wal.repair_slot(entries[0].0, &entries[0].1).unwrap();
            }
            let mut snapshot = anchor();
            if compacted != 0 {
                snapshot = snapshot_at(&entries[compacted - 1].0);
                wal.recycle_upto(compacted as u64).unwrap();
            }
            wal.truncate_suffix_above(2).unwrap();
            let next = entry(3, 2, entries[1].0.entry_hash, &[8; 900]);
            assert_torn_append_is_harmless(wal, next, snapshot);
        }
    }
}

/// A restart drops a torn append. Then a snapshot replaces the whole log, and no header is left that
/// shows where the append started. It must not come back as a lost entry.
#[test]
fn dropped_append_stays_dropped_after_a_compaction() {
    let (mut wal, entries) = wal_with_a_corrupt_header(3);
    wal.repair_slot(entries[2].0, &entries[2].1).unwrap();
    let next = entry(4, 1, entries[2].0.entry_hash, &[8; 900]);
    let mut wal = assert_torn_append_is_harmless(wal, next, anchor());
    wal.recycle_upto(3).unwrap();
    let (_, report) = restart_at(&wal, snapshot_at(&entries[2].0));
    assert_eq!(report.faulty_indices, []);
    assert_eq!(report.log.last_index(), 3);
}

/// The power fails while the host stores entries 3 and 4 together, and only the start of frame 4 is on
/// the disk. An older frame 3 is still there, so the restart does not look at slot 4. Entry 4 must not
/// count once another entry 3 is stored.
#[test]
fn second_append_of_a_torn_batch_is_no_lost_entry() {
    let (mut wal, entries) = wal_with_corrupt_headers(&[], 300);
    let (two, payload) = entry(2, 2, entries[0].0.entry_hash, &[7; 300]);
    wal.append_and_sync(two, &payload).unwrap();
    let (three, payload) = entry(3, 2, two.entry_hash, &[8; 900]);
    wal.stage_append_with_truncate(three, &payload, false)
        .unwrap();
    let wal = with_torn_append(wal, entry(4, 2, three.entry_hash, &[8; 900]));
    let (mut wal, report) = restart(&wal);
    assert_eq!(report.faulty_indices, []);
    assert_eq!(report.log.last_index(), 2);

    let (three, payload) = entry(3, 3, two.entry_hash, &[9; 100]);
    wal.append_and_sync(three, &payload).unwrap();
    let (_, report) = restart(&wal);
    assert_eq!(report.faulty_indices, []);
    assert_eq!(report.log.last_index(), 3);
}

/// The ring is full, and frame 6 is the only readable trace of entry 6. The repair of entry 5 needs
/// that place, so it must not go on if the mark for slot 6 cannot be read.
#[test]
fn repair_keeps_the_last_trace_of_another_entry() {
    let size = 356;
    let ring = FaultyMemDevice::new(5 * (size + 156));
    let headers = FaultyMemDevice::new(64 * HEADER_SLOT_SIZE);
    let mut wal = TwoRingWal::new(ring, headers, 1);
    let mut entries: Vec<(EntryMeta, Vec<u8>)> = Vec::new();
    for index in 1..=6 {
        let parent = entries
            .last()
            .map_or(anchor().entry_hash, |e| e.0.entry_hash);
        let (meta, payload) = entry(index, 1, parent, &vec![7; size]);
        if index == 6 {
            wal.recycle_upto(1).unwrap();
        }
        wal.append_and_sync(meta, &payload).unwrap();
        entries.push((meta, payload));
    }
    let snapshot = snapshot_at(&entries[0].0);
    corrupt_header(&mut wal, 5, 40);
    let header_6 = 5 * HEADER_SLOT_SIZE as u64;
    wal.headers_device_mut().eio_read_range = Some(header_6..header_6 + HEADER_SLOT_SIZE as u64);
    let (mut wal, report) = restart_at(&wal, snapshot);
    assert_eq!(report.faulty_indices, [5, 6]);
    assert!(wal.repair_slot(entries[4].0, &entries[4].1).is_err());
    let (_, report) = restart_at(&wal, snapshot);
    assert_eq!(report.faulty_indices, [5, 6]);
}

/// The repair of entry 1 was the last write, and a snapshot then replaced the entry.
#[test]
fn torn_append_after_a_compacted_repair_is_no_lost_entry() {
    let (mut wal, entries) = wal_with_a_corrupt_header(1);
    wal.repair_slot(entries[0].0, &entries[0].1).unwrap();
    wal.recycle_upto(1).unwrap();
    let next = entry(4, 1, entries[2].0.entry_hash, &[8; 900]);
    assert_torn_append_is_harmless(wal, next, snapshot_at(&entries[0].0));
}

/// Where the frame of entry `index` starts in Ring 1.
fn frame_of(wal: &Wal, index: u64) -> u64 {
    let mut raw = [0; HEADER_SLOT_SIZE];
    let header = (index - 1) * HEADER_SLOT_SIZE as u64;
    wal.headers_device().read_at(header, &mut raw).unwrap();
    WalHeaderSlot::decode(&raw).unwrap().prepare_offset
}

/// Flips bits of the header of entry `index`, `offset` bytes after its start.
fn corrupt_header(wal: &mut Wal, index: u64, offset: usize) {
    let header = (index as usize - 1) * HEADER_SLOT_SIZE;
    wal.headers_device_mut()
        .inject_bit_flip(header + offset, 0xFF);
}

/// A header slot goes bad that holds no entry, directly above the log or further on. That is no sign
/// of a lost entry. Entry 3 was repaired, so the group needs nothing from its peers.
#[test]
fn corrupt_header_of_an_unused_slot_is_no_lost_entry() {
    let (mut wal, entries) = wal_with_a_corrupt_header(3);
    wal.repair_slot(entries[2].0, &entries[2].1).unwrap();
    for index in [4, 10, 64] {
        let mut wal = restart(&wal).0;
        corrupt_header(&mut wal, index, 40);
        let (_, report) = restart(&wal);
        assert_eq!(report.faulty_indices, [], "header {index}");
        assert_eq!(report.log.last_index(), 3);
    }
}

/// Entries 4 and 5 were stored, then the disk lost header 4 and damaged header 5. Entry 5 counts as
/// long as one trace of it is left: its frame, a damaged frame, or a header that still names it.
#[test]
fn corrupt_header_behind_a_lost_one_counts_if_its_entry_left_a_trace() {
    // Byte 8 of a header is in its index, and byte 40 is behind it. Byte 0 of a frame is in its magic
    // number: without that, nothing shows that this was a frame. Byte 200 is in the payload.
    let cases = [
        (0, None),
        (8, None),
        (40, None),
        (40, Some(0)),
        (0, Some(200)),
        (8, Some(200)),
    ];
    for (header_byte, frame_byte) in cases {
        let (mut wal, entries) = wal_with_a_corrupt_header(3);
        wal.repair_slot(entries[2].0, &entries[2].1).unwrap();
        append_up_to(&mut wal, &entries, 5);
        let frame_5 = frame_of(&wal, 5);
        let headers = wal.headers_device_mut();
        let header_4 = 3 * HEADER_SLOT_SIZE as u64;
        headers.write_at(header_4, &[0; HEADER_SLOT_SIZE]).unwrap();
        headers.sync_data().unwrap();
        corrupt_header(&mut wal, 5, header_byte);
        if let Some(byte) = frame_byte {
            let ring = wal.prepares_device_mut();
            ring.inject_bit_flip(frame_5 as usize + byte, 0xFF);
        }
        let (_, report) = restart(&wal);
        let case = format!("header byte {header_byte}, frame byte {frame_byte:?}");
        assert_eq!(report.log.last_index(), 5, "{case}");
        assert!(report.faulty_indices.contains(&5), "{case}");
    }
}

/// One bit gives an unused slot its own index. Without the magic number this is still no header.
#[test]
fn index_without_a_magic_number_is_no_lost_entry() {
    let (mut wal, entries) = wal_with_a_corrupt_header(3);
    wal.repair_slot(entries[2].0, &entries[2].1).unwrap();
    for index in [4, 8, 16, 32, 64] {
        let mut wal = restart(&wal).0;
        let header = (index as usize - 1) * HEADER_SLOT_SIZE;
        wal.headers_device_mut().inject_bit_flip(header + 8, index);
        let (_, report) = restart(&wal);
        assert_eq!(report.faulty_indices, [], "header {index}");
        assert_eq!(report.log.last_index(), 3);
    }
}

/// Headers 4 and 5 do not name their slots any more, and both frames are damaged. Both entries count.
#[test]
fn last_of_two_headers_without_a_name_counts() {
    let (mut wal, entries) = wal_with_a_corrupt_header(3);
    wal.repair_slot(entries[2].0, &entries[2].1).unwrap();
    append_up_to(&mut wal, &entries, 5);
    for index in 4..=5 {
        let frame = frame_of(&wal, index) as usize;
        corrupt_header(&mut wal, index, 8);
        wal.prepares_device_mut().inject_bit_flip(frame + 200, 0xFF);
    }
    let (_, report) = restart(&wal);
    assert_eq!(report.faulty_indices, [4, 5]);
}

/// Entries 4 to 6 were truncated, and the disk then damages the second of their tombstones.
#[test]
fn corrupt_tombstone_behind_another_is_no_lost_entry() {
    let (mut wal, entries) = wal_with_a_corrupt_header(3);
    wal.repair_slot(entries[2].0, &entries[2].1).unwrap();
    append_up_to(&mut wal, &entries, 6);
    wal.truncate_suffix_above(3).unwrap();
    corrupt_header(&mut wal, 5, 40);
    let (_, report) = restart(&wal);
    assert_eq!(report.faulty_indices, []);
    assert_eq!(report.log.last_index(), 3);
}

/// The disk brings back an old tombstone in slot 4. Entry 5 is newer and intact, so the tombstone does
/// not hide the corrupt header 6, which still names its slot.
#[test]
fn corrupt_header_behind_an_old_tombstone_counts() {
    let (mut wal, entries) = wal_with_a_corrupt_header(3);
    wal.repair_slot(entries[2].0, &entries[2].1).unwrap();
    append_up_to(&mut wal, &entries, 4);
    wal.truncate_suffix_above(3).unwrap();
    let header_4 = 3 * HEADER_SLOT_SIZE as u64;
    let mut tombstone = [0; HEADER_SLOT_SIZE];
    let headers = wal.headers_device();
    headers.read_at(header_4, &mut tombstone).unwrap();
    append_up_to(&mut wal, &entries, 6);
    let frame_6 = frame_of(&wal, 6) as usize;
    let headers = wal.headers_device_mut();
    headers.write_at(header_4, &tombstone).unwrap();
    headers.sync_data().unwrap();
    corrupt_header(&mut wal, 6, 40);
    wal.prepares_device_mut().inject_bit_flip(frame_6, 0xFF);
    let (_, report) = restart(&wal);
    assert_eq!(report.log.last_index(), 6);
    assert!(report.faulty_indices.contains(&6));
}

/// The same slots were used for entries 1 to 3, which a snapshot contains now. The host stopped before
/// it recycled the WAL, and one of the old headers went bad. It names an entry of the last round.
#[test]
fn corrupt_header_of_a_compacted_entry_is_no_lost_entry() {
    let (mut wal, entries) = wal_with_a_corrupt_header(3);
    wal.repair_slot(entries[2].0, &entries[2].1).unwrap();
    corrupt_header(&mut wal, 2, 40);
    let (_, report) = restart_at(&wal, snapshot_at(&entries[2].0));
    assert_eq!(report.faulty_indices, []);
    assert_eq!(report.log.last_index(), 3);
}

/// A device with one sector that cannot be read.
struct BadSector {
    device: FaultyMemDevice,
    sector: u64,
}

impl BlockDevice for BadSector {
    fn read_at(&self, offset: u64, buf: &mut [u8]) -> Result<(), StorageError> {
        let end = offset + buf.len() as u64;
        if offset < (self.sector + 1) * 512 && end > self.sector * 512 {
            return Err(StorageError::Io(std::io::Error::other("bad sector")));
        }
        self.device.read_at(offset, buf)
    }
    fn write_at(&mut self, offset: u64, data: &[u8]) -> Result<(), StorageError> {
        self.device.write_at(offset, data)
    }
    fn sync_data(&mut self) -> Result<(), StorageError> {
        self.device.sync_data()
    }
    fn sync_parent_dir(&mut self) -> Result<(), StorageError> {
        self.device.sync_parent_dir()
    }
    fn len(&self) -> u64 {
        self.device.len()
    }
}

/// Header 3 is corrupt and does not name its slot, and the sector with the start of its frame cannot
/// be read. So nobody can say that there was no entry 3.
#[test]
fn corrupt_header_counts_if_a_part_of_the_ring_is_unreadable() {
    let (mut wal, entries) = wal_with_a_corrupt_header(3);
    wal.repair_slot(entries[2].0, &entries[2].1).unwrap();
    let sector = frame_of(&wal, 3) / 512;
    corrupt_header(&mut wal, 3, 8);
    let device = wal.prepares_device().clone();
    let headers = wal.headers_device().clone();
    let mut wal = TwoRingWal::new(BadSector { device, sector }, headers, wal.segment_gen());
    let report = wal.recover(anchor(), 16, 1_000).unwrap();
    assert_eq!(report.log.last_index(), 3);
    assert!(report.faulty_indices.contains(&3));
}

/// Stores the entries that follow `entries`, up to `last`.
fn append_up_to(wal: &mut Wal, entries: &[(EntryMeta, Vec<u8>)], last: u64) {
    let mut parent = entries[entries.len() - 1].0;
    while parent.index < last {
        let (meta, payload) = entry(parent.index + 1, 1, parent.entry_hash, &[7; 300]);
        wal.append_and_sync(meta, &payload).unwrap();
        parent = meta;
    }
}
