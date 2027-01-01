//! 2-ring physically separated WAL (`wal_prepares` + `wal_headers`),
//! in-place segment recycling, proven torn-tail truncation, and view-mismatch
//! CTRL `.faulty` classification.
//!
//! Write order (strict):
//! 1. Write hash-chained frame (`EntryMeta` + payload + CRC32C) to `wal_prepares` and sync Ring 1.
//! 2. Write 128-byte redundant header to `wal_headers` and sync Ring 2.
//!    (Two-step `stage_append*` callers flush via `sync_both_rings` (`sync_data()` per ring).)

use std::collections::{BTreeMap, BTreeSet};

use unanime_kernel::{
    ClockInterval, Digest, EntryKind, EntryMeta, LogIndex, LogWindow, MAX_LOG_WINDOW, Membership,
    SnapshotAnchor, Term,
};

use crate::block_io::{BlockDevice, SECTOR_SIZE, SUBSECTOR_SIZE, StorageError};
use crate::checksum::{crc32c, payload_digest_128};

/// Fixed size of each redundant header slot in `wal_headers` (128 bytes).
pub const HEADER_SLOT_SIZE: usize = 128;

/// Fixed size of the prepare record envelope prefix in `wal_prepares` (152 bytes + payload + 4-byte CRC).
pub const PREPARE_PREFIX_SIZE: usize = 152;

/// Prefix size written by 0.1.1: the current layout without the trailing 12-byte conflict
/// stamp, under the same magic. It is still read, but never written.
const LEGACY_PREPARE_PREFIX_SIZE: usize = 140;

/// Prefix sizes to try when no header gives the frame length. The shorter one comes first: an
/// empty old frame can decode as a current one if the 12 bytes behind it happen to fit, and a
/// client can choose such bytes. The reverse needs a checksum equal to our own stamp.
const PREPARE_PREFIX_SIZES: [usize; 2] = [LEGACY_PREPARE_PREFIX_SIZE, PREPARE_PREFIX_SIZE];

const MAGIC_HDR: [u8; 8] = *b"UNANHDR1";
const MAGIC_PREP: [u8; 8] = *b"UNANPRP1";

const FLAG_VALID: u32 = 0x0000_0001;
const FLAG_FAULTY_INVALID: u32 = 0x0000_0002;
/// Durable suffix-truncation tombstone preventing overwritten conflicting suffixes
/// from resurrecting after crash-restart.
const FLAG_TRUNCATED: u32 = 0x0000_0004;
/// Marks a conflict-overwriting Ring 2 header that authorized suffix truncation above its
/// index: even if the overwriting entry has a lower term than the
/// overwritten suffix and the `FLAG_TRUNCATED` tombstone at `index + 1` was lost before crash,
/// recovery recognizes the atomic conflict-truncation boundary and drops the stale old-lineage
/// suffix instead of resurrecting ghost `.faulty` or intact entries.
const FLAG_CONFLICT_TRUNCATE_ABOVE: u32 = 0x0000_0008;

/// Sequence zero denotes legacy records. The generation advances when recycling or when
/// the sequence runs out, so ordering survives both ring wrap and reopen.
#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
struct WriteStamp {
    generation: u64,
    sequence: u32,
}

impl WriteStamp {
    fn is_after(self, fence: Self) -> bool {
        self.sequence != 0 && self > fence
    }
}

#[inline]
const fn is_valid_header_flags(flags: u32) -> bool {
    (flags & FLAG_VALID) != 0 && (flags & (FLAG_FAULTY_INVALID | FLAG_TRUNCATED)) == 0
}

/// Outcome of CTRL WAL recovery on startup.
#[derive(Clone, Debug)]
pub struct WalRecoveryReport {
    /// Reconstructed durable `LogWindow` (with `.faulty` bits set on damaged slots).
    pub log: LogWindow,
    /// Intact entry payloads keyed by `LogIndex`.
    pub payloads: BTreeMap<LogIndex, Vec<u8>>,
    /// Tail indices safely truncated under TigerBeetle's 5-condition `@TruncateTorn` proof.
    pub truncated_torn_tail: Vec<LogIndex>,
    /// Indices marked CTRL `.faulty` (NOT truncated; require peer repair or `quorum_nack_prepare`).
    pub faulty_indices: Vec<LogIndex>,
    /// Offset in `wal_prepares` where the next write starts, unless it has to wrap.
    pub next_prepare_offset: u64,
}

/// Redundant 128-byte header stored in Ring 2 (`wal_headers`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WalHeaderSlot {
    /// Log index of the entry.
    pub index: LogIndex,
    /// Raft term of the entry.
    pub term: Term,
    /// Hash-chain digest of the entry.
    pub entry_hash: Digest,
    /// Hash-chain digest of the preceding entry.
    pub parent_hash: Digest,
    /// Byte offset of the corresponding prepare frame in `wal_prepares`.
    pub prepare_offset: u64,
    /// Byte length of the prepare frame in `wal_prepares`.
    pub prepare_len: u32,
    /// CRC32C checksum over the entry payload bytes.
    pub payload_crc32c: u32,
    /// Monotonic WAL segment generation at write time.
    pub segment_gen: u64,
    /// Slot status and conflict-truncation flags.
    pub flags: u32,
}

impl WalHeaderSlot {
    /// Encodes a 128-byte header slot with trailing CRC32C.
    pub fn encode(&self) -> [u8; HEADER_SLOT_SIZE] {
        self.encode_with_stamps(0, WriteStamp::default())
    }

    fn encode_with_stamps(&self, sequence: u32, conflict: WriteStamp) -> [u8; HEADER_SLOT_SIZE] {
        let mut buf = [0u8; HEADER_SLOT_SIZE];
        if let Some(m) = buf.get_mut(..8) {
            m.copy_from_slice(&MAGIC_HDR);
        }
        write_u64(&mut buf, 8, self.index);
        write_u64(&mut buf, 16, self.term);
        write_u128(&mut buf, 24, self.entry_hash);
        write_u128(&mut buf, 40, self.parent_hash);
        write_u64(&mut buf, 56, self.prepare_offset);
        write_u32(&mut buf, 64, self.prepare_len);
        write_u32(&mut buf, 68, self.payload_crc32c);
        write_u64(&mut buf, 72, self.segment_gen);
        write_u32(&mut buf, 80, self.flags);
        write_u32(&mut buf, 84, sequence);
        write_u64(&mut buf, 88, conflict.generation);
        write_u32(&mut buf, 96, conflict.sequence);
        let crc = match buf.get(..HEADER_SLOT_SIZE - 4) {
            Some(body) => crc32c(body),
            None => 0,
        };
        write_u32(&mut buf, HEADER_SLOT_SIZE - 4, crc);
        buf
    }

    /// Decodes a 128-byte header slot, returning `None` if blank/zero or CRC mismatch.
    pub fn decode(buf: &[u8; HEADER_SLOT_SIZE]) -> Option<Self> {
        if buf.get(..8) != Some(&MAGIC_HDR[..]) {
            return None;
        }
        let stored_crc = read_u32(buf, HEADER_SLOT_SIZE - 4)?;
        let expected_crc = crc32c(buf.get(..HEADER_SLOT_SIZE - 4)?);
        if stored_crc != expected_crc {
            return None;
        }
        Some(Self {
            index: read_u64(buf, 8)?,
            term: read_u64(buf, 16)?,
            entry_hash: read_u128(buf, 24)?,
            parent_hash: read_u128(buf, 40)?,
            prepare_offset: read_u64(buf, 56)?,
            prepare_len: read_u32(buf, 64)?,
            payload_crc32c: read_u32(buf, 68)?,
            segment_gen: read_u64(buf, 72)?,
            flags: read_u32(buf, 80)?,
        })
    }

    /// True if all bytes are zero (freshly pre-zeroed unwritten slot).
    pub fn is_all_zero(buf: &[u8; HEADER_SLOT_SIZE]) -> bool {
        buf.iter().all(|&b| b == 0)
    }
}

#[derive(Clone, Copy)]
struct HeaderRecord {
    slot: WalHeaderSlot,
    stamp: WriteStamp,
    conflict: WriteStamp,
}

impl HeaderRecord {
    fn decode(buf: &[u8; HEADER_SLOT_SIZE]) -> Option<Self> {
        let slot = WalHeaderSlot::decode(buf)?;
        Some(Self {
            slot,
            stamp: WriteStamp {
                generation: slot.segment_gen,
                sequence: read_u32(buf, 84)?,
            },
            conflict: WriteStamp {
                generation: read_u64(buf, 88)?,
                sequence: read_u32(buf, 96)?,
            },
        })
    }
}

#[derive(Clone)]
struct StagedWalBatch {
    segment_gen: u64,
    write_sequence: u32,
    next_prepare_offset: u64,
    highest_written_index: LogIndex,
    ops: Vec<(HeaderRecord, Option<LogIndex>)>,
}

/// 2-ring physically separated WAL supporting variable-size payloads,
/// in-place segment recycling, and CTRL storage-fault recovery.
pub struct TwoRingWal<P: BlockDevice, H: BlockDevice> {
    prepares: P,
    headers: H,
    segment_gen: u64,
    write_sequence: u32,
    header_slots: usize,
    next_prepare_offset: u64,
    /// Tracks byte offsets per active slot index for reads and in-place repairs.
    slot_locations: BTreeMap<LogIndex, (u64, u32)>,
    /// Tracks indices with faulty/corrupt headers so `recycle_upto` zeroes them too.
    faulty_headers: BTreeSet<LogIndex>,
    /// Prepares of slots whose headers the last recovery could not use.
    lost_prepares: Vec<LostPrepare>,
    /// Highest log index written in the current generation (used to tombstone overwritten suffixes).
    highest_written_index: LogIndex,
    /// Pending Ring 1 frames written by `stage_append*`/`stage_repair` awaiting `sync_both_rings()`.
    /// Ring 2 headers and in-memory slot state are NOT mutated until Ring 1 `sync_data()` completes.
    staged: Option<StagedWalBatch>,
    /// Sticky poison set on `sync_data()` error: blocks further writes until reopened/recovered.
    sync_poisoned: bool,
}

impl<P: BlockDevice, H: BlockDevice> TwoRingWal<P, H> {
    /// Opens a 2-ring WAL over physically distinct `prepares` and `headers` block devices.
    /// Size the prepare ring with spare capacity beyond peak live payloads for empty
    /// control frames (`PREPARE_PREFIX_SIZE + 4` bytes each) so a restarted leader can
    /// persist a recovery no-op before compaction.
    pub fn new(prepares: P, headers: H, segment_gen: u64) -> Self {
        let header_slots = (headers.len() as usize) / HEADER_SLOT_SIZE;
        Self {
            prepares,
            headers,
            segment_gen: segment_gen.max(1),
            write_sequence: 0,
            header_slots: header_slots.max(1),
            next_prepare_offset: 0,
            slot_locations: BTreeMap::new(),
            faulty_headers: BTreeSet::new(),
            lost_prepares: Vec::new(),
            highest_written_index: 0,
            staged: None,
            sync_poisoned: false,
        }
    }

    /// True if a prior `sync_data()` failed (reopen/recover required before new appends).
    pub const fn is_sync_poisoned(&self) -> bool {
        self.sync_poisoned
    }

    /// Active monotonic recycling generation.
    pub const fn segment_gen(&self) -> u64 {
        self.segment_gen
    }

    fn allocate_write_stamp(&mut self) -> Result<WriteStamp, StorageError> {
        next_write_stamp(&mut self.segment_gen, &mut self.write_sequence)
    }

    fn observe_write_stamp(&mut self, stamp: WriteStamp) {
        if stamp.generation > self.segment_gen {
            self.segment_gen = stamp.generation;
            self.write_sequence = stamp.sequence;
        } else if stamp.generation == self.segment_gen {
            self.write_sequence = self.write_sequence.max(stamp.sequence);
        }
    }

    /// Physical byte offset in `wal_headers` for `index`.
    #[inline]
    pub fn header_offset(&self, index: LogIndex) -> u64 {
        let slot = ((index.saturating_sub(1)) as usize) % self.header_slots;
        (slot * HEADER_SLOT_SIZE) as u64
    }

    /// Appends a single entry + payload in strict 2-ring order (`wal_prepares` first,
    /// `wal_headers` second), followed by `sync_both_rings` (`sync_data()` per ring).
    /// Delegates to `append_and_sync_with_truncate(..., true)` for backwards compatibility.
    pub fn append_and_sync(
        &mut self,
        entry: EntryMeta,
        payload: &[u8],
    ) -> Result<u64, StorageError> {
        self.append_and_sync_with_truncate(entry, payload, true)
    }

    /// Appends a single entry + payload in strict 2-ring order (`wal_prepares` written & synced
    /// BEFORE `wal_headers` is written & synced) with explicit suffix-truncation control.
    pub fn append_and_sync_with_truncate(
        &mut self,
        entry: EntryMeta,
        payload: &[u8],
        truncate_suffix: bool,
    ) -> Result<u64, StorageError> {
        let off = self.append_batch_inner(&[(entry, payload)], truncate_suffix)?;
        Ok(off)
    }

    /// Stages a batch of entries into `wal_prepares` first (synced) and `wal_headers` second
    /// (synced), tombstoning any genuinely conflicting overwritten suffix above the batch tail.
    pub fn append_batch_and_sync(
        &mut self,
        batch: &[(EntryMeta, &[u8])],
    ) -> Result<(), StorageError> {
        self.append_batch_and_sync_with_truncate(batch, true)
    }

    /// Atomically validates, writes, and syncs a batch of entries in strict 2-ring order
    /// (`wal_prepares` written + synced BEFORE `wal_headers` is written + synced) with explicit
    /// `truncate_suffix` control.
    ///
    /// Pre-validates all payloads and ring offsets against BOTH existing live `slot_locations`
    /// and intra-batch allocations before mutating disk or in-memory state, so a partial batch
    /// failure or ring wrap can never corrupt or overwrite a still-referenced committed frame.
    /**
     * @cc [owner:p404,label:durability] wal-atomic-batch-ring1-before-ring2
     * `append_batch_and_sync_with_truncate` pre-validates all payload lengths, digests, stamps,
     * and non-overlapping Ring 1 offsets against both existing live `slot_locations` and
     * intra-batch allocations before mutating disk or state, writes and syncs Ring 1
     * (`wal_prepares`) strictly before writing and syncing Ring 2 (`wal_headers`), and persists
     * conflict-truncation stamps in Ring 1 so crash recovery heals `FLAG_CONFLICT_TRUNCATE_ABOVE`.
     */
    #[allow(rustdoc::broken_intra_doc_links)]
    pub fn append_batch_and_sync_with_truncate(
        &mut self,
        batch: &[(EntryMeta, &[u8])],
        truncate_suffix: bool,
    ) -> Result<(), StorageError> {
        let _ = self.append_batch_inner(batch, truncate_suffix)?;
        Ok(())
    }

    fn append_batch_inner(
        &mut self,
        batch: &[(EntryMeta, &[u8])],
        truncate_suffix: bool,
    ) -> Result<u64, StorageError> {
        self.check_not_poisoned()?;
        self.check_no_unflushed_staged()?;
        let Some(batch_max_entry) = batch.iter().map(|&(e, _)| e).max_by_key(|e| e.index) else {
            return Ok(0);
        };
        let should_tombstone = truncate_suffix && self.needs_suffix_tombstone(batch_max_entry);

        // Pre-validate payloads, stamps, and non-overlapping prepare offsets BEFORE touching disk
        // or mutating `slot_locations` (existing live slots remain pinned until Ring 2 syncs!).
        let mut sim_gen = self.segment_gen;
        let mut sim_seq = self.write_sequence;
        let mut sim_off = self.next_prepare_offset;
        let cap = self.prepares.len();
        let mut batch_pinned: Vec<(u64, u32)> = Vec::with_capacity(batch.len());
        let mut planned: Vec<(HeaderRecord, Vec<u8>)> = Vec::with_capacity(batch.len());

        for &(entry, payload) in batch {
            validate_prepare_payload(entry, payload)?;
            let stamp = next_write_stamp(&mut sim_gen, &mut sim_seq)?;
            // Each replacing entry says so itself: after a crash, it can be the only one on disk.
            let item_trunc = truncate_suffix && self.needs_suffix_tombstone(entry);
            let previous_conflict = self.read_header_record_at(entry.index).filter(|h| {
                (h.slot.flags & FLAG_CONFLICT_TRUNCATE_ABOVE) != 0
                    && h.slot.term == entry.term
                    && h.slot.entry_hash == entry.entry_hash
            });
            let mut flags = FLAG_VALID;
            let mut conflict = WriteStamp::default();
            if item_trunc {
                flags |= FLAG_CONFLICT_TRUNCATE_ABOVE;
                conflict = stamp;
            } else if let Some(previous) = previous_conflict {
                flags |= FLAG_CONFLICT_TRUNCATE_ABOVE;
                conflict = previous.conflict;
            }
            let frame = encode_prepare_frame_with_stamp(entry, payload, stamp, conflict);
            let frame_len = frame.len() as u64;
            let off = self
                .allocate_prepare_offset_at(sim_off, frame_len, cap, &batch_pinned)
                .ok_or(StorageError::WalCapacityExceeded)?;
            sim_off = off.saturating_add(frame_len);
            let frame_len_u32 = frame.len() as u32;
            batch_pinned.push((off, frame_len_u32));
            let record = HeaderRecord {
                slot: WalHeaderSlot {
                    index: entry.index,
                    term: entry.term,
                    entry_hash: entry.entry_hash,
                    parent_hash: entry.parent_hash,
                    prepare_offset: off,
                    prepare_len: frame_len_u32,
                    payload_crc32c: crc32c(payload),
                    segment_gen: stamp.generation,
                    flags,
                },
                stamp,
                conflict,
            };
            planned.push((record, frame));
        }

        for &(offset, len) in &batch_pinned {
            self.mark_lost_slots_in(offset, u64::from(len))?;
        }

        // Pass 1: Write ALL prepare frames to Ring 1 and sync Ring 1 BEFORE writing Ring 2!
        for (rec, frame) in &planned {
            self.write_prepares_checked(rec.slot.prepare_offset, frame)?;
        }
        if let Err(e) = self.prepares.sync_data() {
            self.sync_poisoned = true;
            return Err(e);
        }

        // Pass 2: Write ALL redundant headers (and optional suffix tombstones) to Ring 2 and sync!
        for (rec, _) in &planned {
            self.stage_header(*rec)?;
            if should_tombstone && rec.slot.index == batch_max_entry.index {
                self.write_suffix_tombstones_with_stamp(rec.slot.index, rec.stamp)?;
            }
        }
        if let Err(e) = self.headers.sync_data() {
            self.sync_poisoned = true;
            return Err(e);
        }

        // Commit in-memory cursor and live-slot map ONLY after both rings are durable.
        self.segment_gen = sim_gen;
        self.write_sequence = sim_seq;
        self.next_prepare_offset = sim_off;
        for (rec, _) in &planned {
            self.slot_locations.insert(
                rec.slot.index,
                (rec.slot.prepare_offset, rec.slot.prepare_len),
            );
        }
        if should_tombstone {
            self.slot_locations
                .retain(|&i, _| i <= batch_max_entry.index);
            self.faulty_headers.retain(|&i| i <= batch_max_entry.index);
            self.highest_written_index = batch_max_entry.index;
        } else {
            self.highest_written_index = self.highest_written_index.max(batch_max_entry.index);
        }

        Ok(planned.last().map_or(0, |(rec, _)| rec.slot.prepare_offset))
    }

    /// Writes Ring 1 (`wal_prepares`) only and buffers the Ring 2 (`wal_headers`) update until
    /// `sync_both_rings()` syncs Ring 1 first.
    /// Delegates to `stage_append_with_truncate(entry, payload, true)` for backwards compatibility.
    pub fn stage_append(&mut self, entry: EntryMeta, payload: &[u8]) -> Result<u64, StorageError> {
        self.stage_append_with_truncate(entry, payload, true)
    }

    /// Writes Ring 1 (`wal_prepares`) only without mutating Ring 2 (`wal_headers`) or live
    /// `slot_locations` until `sync_both_rings()` syncs Ring 1 first, then writes and syncs Ring 2.
    ///
    /// When `truncate_suffix == false` (CTRL repair, idempotent duplicate `AppendReq`, or
    /// non-conflicting append), this never writes `FLAG_TRUNCATED` suffix tombstones even if
    /// headers above `entry.index` are unreadable. When `truncate_suffix == true`,
    /// schedules `FLAG_TRUNCATED` tombstones if overwriting a conflicting prior suffix.
    pub fn stage_append_with_truncate(
        &mut self,
        entry: EntryMeta,
        payload: &[u8],
        truncate_suffix: bool,
    ) -> Result<u64, StorageError> {
        self.check_not_poisoned()?;
        validate_prepare_payload(entry, payload)?;

        let (mut sim_gen, mut sim_seq, sim_off, cur_highest, staged_pinned) =
            if let Some(ref s) = self.staged {
                let pinned: Vec<(u64, u32)> = s
                    .ops
                    .iter()
                    .map(|(rec, _)| (rec.slot.prepare_offset, rec.slot.prepare_len))
                    .collect();
                (
                    s.segment_gen,
                    s.write_sequence,
                    s.next_prepare_offset,
                    s.highest_written_index,
                    pinned,
                )
            } else {
                (
                    self.segment_gen,
                    self.write_sequence,
                    self.next_prepare_offset,
                    self.highest_written_index,
                    Vec::new(),
                )
            };

        let should_tombstone =
            truncate_suffix && entry.index < cur_highest && !self.preserves_existing_suffix(entry);
        let previous_conflict = self
            .staged
            .as_ref()
            .and_then(|s| {
                s.ops
                    .iter()
                    .rev()
                    .find(|(r, _)| r.slot.index == entry.index)
                    .map(|(r, _)| *r)
            })
            .or_else(|| self.read_header_record_at(entry.index))
            .filter(|h| {
                (h.slot.flags & FLAG_CONFLICT_TRUNCATE_ABOVE) != 0
                    && h.slot.term == entry.term
                    && h.slot.entry_hash == entry.entry_hash
            });

        let stamp = next_write_stamp(&mut sim_gen, &mut sim_seq)?;
        let mut flags = FLAG_VALID;
        let mut conflict = WriteStamp::default();
        if should_tombstone {
            flags |= FLAG_CONFLICT_TRUNCATE_ABOVE;
            conflict = stamp;
        } else if let Some(previous) = previous_conflict {
            flags |= FLAG_CONFLICT_TRUNCATE_ABOVE;
            conflict = previous.conflict;
        }

        let frame = encode_prepare_frame_with_stamp(entry, payload, stamp, conflict);
        let frame_len = frame.len() as u64;
        let off = self
            .allocate_prepare_offset_at(sim_off, frame_len, self.prepares.len(), &staged_pinned)
            .ok_or(StorageError::WalCapacityExceeded)?;
        self.mark_lost_slots_in(off, frame_len)?;
        // Write ONLY Ring 1 here; Ring 2 headers and `slot_locations` wait until
        // `sync_both_rings()` has durably synced Ring 1!
        self.write_prepares_checked(off, &frame)?;

        let frame_len_u32 = frame.len() as u32;
        let record = HeaderRecord {
            slot: WalHeaderSlot {
                index: entry.index,
                term: entry.term,
                entry_hash: entry.entry_hash,
                parent_hash: entry.parent_hash,
                prepare_offset: off,
                prepare_len: frame_len_u32,
                payload_crc32c: crc32c(payload),
                segment_gen: stamp.generation,
                flags,
            },
            stamp,
            conflict,
        };
        let tomb_limit = should_tombstone.then_some(cur_highest);
        let next_highest = if should_tombstone {
            entry.index
        } else {
            cur_highest.max(entry.index)
        };
        let next_off = off.saturating_add(frame_len);

        let batch = self.staged.get_or_insert_with(|| StagedWalBatch {
            segment_gen: sim_gen,
            write_sequence: sim_seq,
            next_prepare_offset: next_off,
            highest_written_index: next_highest,
            ops: Vec::new(),
        });
        batch.segment_gen = sim_gen;
        batch.write_sequence = sim_seq;
        batch.next_prepare_offset = next_off;
        batch.highest_written_index = next_highest;
        batch.ops.push((record, tomb_limit));
        Ok(off)
    }

    /// Marks the damaged slots that have a prepare in `offset..offset + len`, which the next
    /// write destroys. That prepare can be the only sign that the slot was ever written, and
    /// without it the next recovery would forget an acknowledged entry.
    ///
    /// The mark takes the stamp of the lost prepare, so newer prepares can still replace it.
    fn mark_lost_slots_in(&mut self, offset: u64, len: u64) -> Result<(), StorageError> {
        let end = offset.saturating_add(len);
        let (hit, rest): (Vec<_>, Vec<_>) = std::mem::take(&mut self.lost_prepares)
            .into_iter()
            .filter(|p| self.faulty_headers.contains(&p.index))
            .partition(|p| p.offset < end && offset < p.offset.saturating_add(p.len));
        self.lost_prepares = rest;
        if hit.is_empty() {
            return Ok(());
        }
        let mut marked = Vec::new();
        for lost in hit {
            // A header that is not older says more than the mark, and it stays. With the older
            // stamp of the mark, the slot could look like one that a conflict removed.
            let on_disk = self.read_header_record_at(lost.index);
            if on_disk.is_some_and(|h| !lost.stamp.is_after(h.stamp)) {
                continue;
            }
            let mark = WalHeaderSlot {
                index: lost.index,
                term: 0,
                entry_hash: 0,
                parent_hash: 0,
                prepare_offset: 0,
                prepare_len: 0,
                payload_crc32c: 0,
                segment_gen: lost.stamp.generation,
                flags: FLAG_FAULTY_INVALID,
            };
            let raw = mark.encode_with_stamps(lost.stamp.sequence, WriteStamp::default());
            self.write_headers_checked(self.header_offset(lost.index), &raw)?;
            marked.push(lost.index);
        }
        if let Err(e) = self.headers.sync_data() {
            self.sync_poisoned = true;
            return Err(e);
        }
        // The mark will be the only trace of the entry.
        if marked
            .iter()
            .any(|&idx| self.read_header_record_at(idx).is_none())
        {
            self.sync_poisoned = true;
            return Err(StorageError::MalformedRecord {
                reason: "mark of a damaged WAL slot cannot be read back",
            });
        }
        Ok(())
    }

    fn stage_header(&mut self, record: HeaderRecord) -> Result<(), StorageError> {
        let index = record.slot.index;
        let encoded = record
            .slot
            .encode_with_stamps(record.stamp.sequence, record.conflict);
        self.write_headers_checked(self.header_offset(index), &encoded)?;
        self.faulty_headers.remove(&index);
        Ok(())
    }

    /// Stages a CTRL `.faulty` slot repair into Ring 1 without touching Ring 2 until
    /// `sync_both_rings()` syncs Ring 1 first. Never writes suffix tombstones.
    pub fn stage_repair(&mut self, entry: EntryMeta, payload: &[u8]) -> Result<u64, StorageError> {
        self.stage_append_with_truncate(entry, payload, false)
    }

    fn needs_suffix_tombstone(&self, entry: EntryMeta) -> bool {
        matches!(
            entry.index.cmp(&self.highest_written_index),
            std::cmp::Ordering::Less
        ) && !self.preserves_existing_suffix(entry)
    }

    fn read_header_at(&self, index: LogIndex) -> Option<WalHeaderSlot> {
        self.read_header_record_at(index).map(|h| h.slot)
    }

    fn read_header_record_at(&self, index: LogIndex) -> Option<HeaderRecord> {
        let off = self.header_offset(index);
        let mut hbuf = [0u8; HEADER_SLOT_SIZE];
        self.headers.read_at(off, &mut hbuf).ok()?;
        HeaderRecord::decode(&hbuf).filter(|h| h.slot.index == index)
    }

    /// Returns `true` when writing `entry` below `highest_written_index` is compatible with
    /// the existing suffix (duplicate `AppendReq` or CTRL repair) so tail slots MUST NOT be
    /// tombstoned.
    fn preserves_existing_suffix(&self, entry: EntryMeta) -> bool {
        // Ring 2 does not show staged entries yet, and they replace what it shows.
        let staged = |index| {
            let ops = self.staged.iter().flat_map(|s| s.ops.iter().rev());
            ops.map(|(r, _)| r.slot).find(|h| h.index == index)
        };
        let above = entry.index.saturating_add(1);
        if let Some(next) = staged(above)
            .or_else(|| self.read_header_at(above))
            .filter(|n| is_valid_header_flags(n.flags))
        {
            return next.parent_hash == entry.entry_hash && next.term >= entry.term;
        }
        self.read_header_at(entry.index).is_some_and(|h| {
            (is_valid_header_flags(h.flags)
                && h.term == entry.term
                && h.entry_hash == entry.entry_hash
                && h.parent_hash == entry.parent_hash)
                || (h.flags == FLAG_FAULTY_INVALID && h.term != 0 && h.term == entry.term)
        })
    }

    /// Durably truncates the suffix in both rings so a stale blank header cannot
    /// bring back a retired prepare, including when the truncation keeps no entry.
    /**
     * @cc [owner:p404,label:durability] wal-tombstone-before-zero
     * `truncate_suffix_above` verifies `retired.complete` and non-overlap with retained slots,
     * writes and syncs Ring 2 `FLAG_TRUNCATED` tombstones first, and zeroes/syncs retired Ring 1
     * prepare frames second so a crash between syncs never exposes valid headers pointing to
     * zeroed prepares.
     */
    #[allow(rustdoc::broken_intra_doc_links)]
    pub fn truncate_suffix_above(&mut self, keep_upto: LogIndex) -> Result<(), StorageError> {
        self.check_not_poisoned()?;
        self.check_no_unflushed_staged()?;
        if keep_upto < self.highest_written_index {
            let retired = self.scan_prepares(keep_upto, LogIndex::MAX);
            if !retired.complete {
                return Err(StorageError::MalformedRecord {
                    reason: "cannot truncate WAL with an unreadable prepare prefix",
                });
            }
            // Retire every version, including overwritten prepares that no current
            // header references. Erase intact frame bodies too: their payloads were
            // skipped during the scan and may themselves contain encoded frames.
            let retired_ranges = retired
                .by_index
                .values()
                .flatten()
                .map(|p| own_bytes(p.offset, p.len))
                .chain(
                    retired
                        .damaged
                        .values()
                        .flatten()
                        .map(|p| own_bytes(p.offset, p.erase_len)),
                );
            let retained: Vec<_> = self
                .slot_locations
                .range(..=keep_upto)
                .map(|(_, &loc)| loc)
                .collect();
            if retired_ranges
                .clone()
                .any(|(offset, len)| interval_overlaps_any(&retained, offset, len))
            {
                return Err(StorageError::MalformedRecord {
                    reason: "retired WAL prepare overlaps a retained entry",
                });
            }
            // Crash-atomic suffix truncation order:
            // 1. Write and sync Ring 2 `FLAG_TRUNCATED` tombstones FIRST so a crash before
            //    Ring 1 zeroing never leaves `FLAG_VALID` headers pointing to zeroed prepares.
            // 2. Zero retired Ring 1 prepare ranges and sync Ring 1 SECOND so a later blank
            //    tombstone cannot resurrect retired prepares.
            // The header of a damaged slot can be unreadable. The next write follows its prepare all
            // the same, and recovery looks for a torn write only where a header points to.
            let lost_places: BTreeMap<LogIndex, (u64, u32)> = self
                .faulty_headers
                .iter()
                .filter_map(|&idx| {
                    let intact = retired.by_index.get(&idx).into_iter().flatten();
                    let intact = intact.map(|p| (p.stamp, p.offset, p.len));
                    let damaged = retired.damaged_at(idx).map(|p| (p.stamp, p.offset, p.len));
                    let (_, offset, len) = intact.chain(damaged).max()?;
                    Some((idx, (offset, u32::try_from(len).ok()?)))
                })
                .collect();
            let stamp = self.allocate_write_stamp()?;
            if let Err(e) = self.write_suffix_tombstones_up_to(
                keep_upto,
                self.highest_written_index,
                stamp,
                &lost_places,
            ) {
                self.sync_poisoned = true;
                return Err(e);
            }
            if let Err(e) = self.headers.sync_data() {
                self.sync_poisoned = true;
                return Err(e);
            }
            self.slot_locations.retain(|&i, _| i <= keep_upto);
            let had_damaged = self.faulty_headers.len();
            self.faulty_headers.retain(|&i| i <= keep_upto);
            let drops_damaged = self.faulty_headers.len() < had_damaged;
            let zeros = [0; SECTOR_SIZE];
            for (mut offset, mut len) in retired_ranges {
                while len != 0 {
                    let count = len.min(zeros.len() as u64);
                    let (chunk, _) = zeros.split_at(count as usize);
                    self.write_prepares_checked(offset, chunk)?;
                    offset += count;
                    len -= count;
                }
            }
            if let Err(e) = self.prepares.sync_data() {
                self.sync_poisoned = true;
                return Err(e);
            }
            self.highest_written_index = keep_upto;
            if drops_damaged {
                // `recycle_upto` leaves the write position alone while a slot is damaged.
                self.go_on_where_recovery_would();
            }
        }
        Ok(())
    }

    fn write_suffix_tombstones_with_stamp(
        &mut self,
        keep_upto: LogIndex,
        stamp: WriteStamp,
    ) -> Result<(), StorageError> {
        let highest = self.highest_written_index;
        self.write_suffix_tombstones_up_to(keep_upto, highest, stamp, &BTreeMap::new())
    }

    fn write_suffix_tombstones_up_to(
        &mut self,
        keep_upto: LogIndex,
        highest: LogIndex,
        stamp: WriteStamp,
        lost_places: &BTreeMap<LogIndex, (u64, u32)>,
    ) -> Result<(), StorageError> {
        // D-32: Bound tombstones strictly to `header_slots - 1` slots above `keep_upto` so
        // modulo header addressing NEVER wraps back onto and overwrites `keep_upto` itself!
        let max_tombstones = (self.header_slots as u64).saturating_sub(u64::from(keep_upto != 0));
        let limit = highest.min(keep_upto.saturating_add(max_tombstones));
        let mut idx = keep_upto.saturating_add(1);
        while idx <= limit {
            let prev_hdr = self.read_header_at(idx);
            let (prepare_offset, prepare_len) = prev_hdr
                .filter(|h| h.prepare_len != 0)
                .map(|h| (h.prepare_offset, h.prepare_len))
                .or_else(|| lost_places.get(&idx).copied())
                .unwrap_or_default();
            let tomb = WalHeaderSlot {
                index: idx,
                term: 0,
                entry_hash: prev_hdr.map_or(0, |h| h.entry_hash),
                parent_hash: 0,
                prepare_offset,
                prepare_len,
                payload_crc32c: 0,
                segment_gen: stamp.generation,
                flags: FLAG_TRUNCATED,
            };
            let hdr_off = self.header_offset(idx);
            self.write_headers_checked(
                hdr_off,
                &tomb.encode_with_stamps(stamp.sequence, WriteStamp::default()),
            )?;
            if idx == limit {
                break;
            }
            idx += 1;
        }
        Ok(())
    }

    fn write_prepares_checked(&mut self, offset: u64, data: &[u8]) -> Result<(), StorageError> {
        if let Err(e) = self.prepares.write_at(offset, data) {
            self.sync_poisoned = true;
            return Err(e);
        }
        Ok(())
    }

    fn write_headers_checked(&mut self, offset: u64, data: &[u8]) -> Result<(), StorageError> {
        if let Err(e) = self.headers.write_at(offset, data) {
            self.sync_poisoned = true;
            return Err(e);
        }
        Ok(())
    }

    fn check_not_poisoned(&self) -> Result<(), StorageError> {
        if self.sync_poisoned {
            return Err(StorageError::MalformedRecord {
                reason: "WAL handle poisoned after sync failure; reopen and recover required",
            });
        }
        Ok(())
    }

    fn check_no_unflushed_staged(&self) -> Result<(), StorageError> {
        if self.staged.is_some() {
            return Err(StorageError::MalformedRecord {
                reason: "unflushed staged WAL entries; call sync_both_rings() first",
            });
        }
        Ok(())
    }

    /// Syncs Ring 1 (`wal_prepares`) first, then writes any staged Ring 2 (`wal_headers`)
    /// headers/tombstones and syncs Ring 2 via `sync_data()`.
    /// Commits in-memory slot state only after both rings succeed; poisons the WAL handle on error.
    pub fn sync_both_rings(&mut self) -> Result<(), StorageError> {
        self.check_not_poisoned()?;

        let staged = self.staged.take();

        // Pass 1: Sync Ring 1 (`wal_prepares`) strictly BEFORE touching Ring 2 (`wal_headers`)!
        if let Err(e) = self.prepares.sync_data() {
            self.sync_poisoned = true;
            return Err(e);
        }

        // Pass 2: Write staged Ring 2 headers + optional suffix tombstones and sync Ring 2!
        if let Some(ref s) = staged {
            // A tombstone carries the stamp of the write that removed the suffix. Later entries
            // of this batch have newer stamps, so they outlive it even if their headers are lost.
            for (rec, tomb_limit) in &s.ops {
                self.stage_header(*rec)?;
                if let Some(limit) = *tomb_limit {
                    let index = rec.slot.index;
                    self.write_suffix_tombstones_up_to(index, limit, rec.stamp, &BTreeMap::new())?;
                }
            }
        }
        if let Err(e) = self.headers.sync_data() {
            self.sync_poisoned = true;
            return Err(e);
        }

        // Pass 3: Commit in-memory state ONLY after both rings are durable.
        if let Some(s) = staged {
            self.segment_gen = s.segment_gen;
            self.write_sequence = s.write_sequence;
            self.next_prepare_offset = s.next_prepare_offset;
            for (rec, tomb_limit) in s.ops {
                self.slot_locations.insert(
                    rec.slot.index,
                    (rec.slot.prepare_offset, rec.slot.prepare_len),
                );
                self.faulty_headers.remove(&rec.slot.index);
                if tomb_limit.is_some() {
                    self.slot_locations.retain(|&i, _| i <= rec.slot.index);
                    self.faulty_headers.retain(|&i| i <= rec.slot.index);
                }
            }
            self.highest_written_index = s.highest_written_index;
        }
        Ok(())
    }

    /// Repairs a CTRL `.faulty` slot with a peer-supplied hash-verified entry + payload,
    /// clearing `FLAG_FAULTY_INVALID` without truncating intact suffix entries above `entry.index`,
    /// syncing Ring 1 before writing and syncing Ring 2.
    pub fn repair_slot(&mut self, entry: EntryMeta, payload: &[u8]) -> Result<(), StorageError> {
        let _ = self.append_and_sync_with_truncate(entry, payload, false)?;
        Ok(())
    }

    /// Writes an explicit CTRL `FLAG_FAULTY_INVALID` marker into `wal_headers` for `index`
    /// with a fresh monotonic `WriteStamp` so a reboot never misclassifies the corrupt slot
    /// as a clean torn tail or `PriorWrap` behind an earlier tombstone.
    pub fn mark_header_faulty(&mut self, index: LogIndex, term: Term) -> Result<(), StorageError> {
        self.check_not_poisoned()?;
        self.check_no_unflushed_staged()?;
        let stamp = self.allocate_write_stamp()?;
        let hdr = WalHeaderSlot {
            index,
            term,
            entry_hash: 0,
            parent_hash: 0,
            prepare_offset: 0,
            prepare_len: 0,
            payload_crc32c: 0,
            segment_gen: stamp.generation,
            flags: FLAG_FAULTY_INVALID,
        };
        let hdr_off = self.header_offset(index);
        let encoded = hdr.encode_with_stamps(stamp.sequence, WriteStamp::default());
        self.write_headers_checked(hdr_off, &encoded)?;
        if let Err(e) = self.headers.sync_data() {
            self.sync_poisoned = true;
            return Err(e);
        }
        self.slot_locations.remove(&index);
        self.faulty_headers.insert(index);
        self.highest_written_index = self.highest_written_index.max(index);
        Ok(())
    }

    /// In-place segment recycling (`etcd#22442` compliant: retains `idx > upto_index`,
    /// zeroes evicted header slots in `wal_headers` and syncs `headers` so stale or
    /// CRC-corrupt headers from prior wraps cannot inflate `highest_seen_idx` on restart,
    /// bumps `segment_gen`, and never calls `unlink`!).
    pub fn recycle_upto(&mut self, upto_index: LogIndex) -> Result<u64, StorageError> {
        self.check_not_poisoned()?;
        self.check_no_unflushed_staged()?;
        let evicted: Vec<LogIndex> = self
            .slot_locations
            .keys()
            .copied()
            .filter(|&idx| idx <= upto_index)
            .chain(
                self.faulty_headers
                    .iter()
                    .copied()
                    .filter(|&idx| idx <= upto_index),
            )
            .collect();

        let zero_hdr = [0u8; HEADER_SLOT_SIZE];
        let mut wrote_any = false;
        for &idx in &evicted {
            let off = self.header_offset(idx);
            let aliased_by_live = self
                .slot_locations
                .keys()
                .chain(self.faulty_headers.iter())
                .any(|&other| other > upto_index && self.header_offset(other) == off);
            if !aliased_by_live {
                self.write_headers_checked(off, &zero_hdr)?;
                wrote_any = true;
            }
        }
        if wrote_any && let Err(e) = self.headers.sync_data() {
            self.sync_poisoned = true;
            return Err(e);
        }

        let tail = whole_prefix_offset(self.next_prepare_offset);
        let evicts_tail = self
            .slot_locations
            .range(..=upto_index)
            .any(|(_, &(offset, len))| whole_prefix_offset(offset + u64::from(len)) == tail);
        self.slot_locations.retain(|&idx, _| idx > upto_index);
        self.faulty_headers.retain(|&idx| idx > upto_index);
        if let Some(next_gen) = self.segment_gen.checked_add(1) {
            self.segment_gen = next_gen;
            self.write_sequence = 0;
        }
        // When all entries are compacted, wrap the prepare ring cursor in-place cleanly! A damaged
        // slot can still have an intact prepare. After a restart it counts again, and writes from
        // the start of the ring would run into it.
        if self.slot_locations.is_empty() || evicts_tail {
            self.go_on_where_recovery_would();
        }
        Ok(self.segment_gen)
    }

    /// Moves the write position behind the newest entry, unless a slot is damaged. A repair can
    /// have been written last, and after a compaction no header points to it. Recovery would not
    /// look for a torn write behind it.
    fn go_on_where_recovery_would(&mut self) {
        if !self.faulty_headers.is_empty() {
            return;
        }
        if self.slot_locations.is_empty() {
            self.next_prepare_offset = 0;
            return;
        }
        let newest = self
            .slot_locations
            .iter()
            .filter_map(|(&idx, &place)| Some((self.read_header_record_at(idx)?.stamp, place)))
            .max();
        if let Some((stamp, (offset, len))) = newest
            && stamp.sequence != 0
        {
            self.next_prepare_offset = whole_prefix_offset(offset + u64::from(len));
        }
    }

    /// Reads the intact payload for `index` from `wal_prepares`, verifying CRC32C,
    /// `EntryMeta::index`, payload digest, and cross-checking against any valid Ring 2 header
    /// to reject misdirected reads.
    pub fn read_payload(&self, index: LogIndex) -> Result<Option<Vec<u8>>, StorageError> {
        let Some(&(off, len)) = self.slot_locations.get(&index) else {
            return Ok(None);
        };
        let mut raw = vec![0u8; len as usize];
        self.prepares.read_at(off, &mut raw)?;
        let Some((meta, payload, _gen)) = decode_prepare_frame(&raw) else {
            return Err(StorageError::MalformedRecord {
                reason: "prepare CRC or header mismatch",
            });
        };
        if meta.index != index
            || payload.len() != (meta.payload_bytes as usize)
            || (!payload.is_empty() && payload_digest_128(&payload) != meta.payload_digest)
        {
            return Err(StorageError::MalformedRecord {
                reason: "prepare metadata or digest disagrees with requested slot",
            });
        }
        if let Some(h) = self
            .read_header_at(index)
            .filter(|h| is_valid_header_flags(h.flags))
            && (h.term != meta.term
                || h.entry_hash != meta.entry_hash
                || h.parent_hash != meta.parent_hash
                || h.payload_crc32c != crc32c(&payload))
        {
            return Err(StorageError::MalformedRecord {
                reason: "prepare frame disagrees with Ring 2 header (misdirected read)",
            });
        }
        Ok(Some(payload))
    }

    /// Recovers the 2-ring WAL from `anchor`, classifying EVERY slot under CTRL:
    /// - Enforces TigerBeetle's 5-condition `@TruncateTorn` rule for proven torn tails.
    /// - Enforces TigerBeetle PR `#2711` view-mismatch detection (`header.term != prepare.term` -> `.faulty`).
    /// - Enforces PR `#1951` hash-chain continuity across intact slots & `anchor`.
    /// - NEVER silently truncates a corrupt prefix or ambiguous slot!
    ///
    /**
     * @cc [owner:p404,label:durability] wal-ctrl-non-truncation
     * `TwoRingWal::recover` never silently truncates a corrupt prefix, a view-mismatched header,
     * or a `CorruptHeader` appearing after a valid header past a superseded tombstone, if that
     * header still names its slot, if Ring 1 has a frame of that index, or if part of Ring 1 is
     * unreadable. Only proven torn tails, provably stale pre-conflict/pre-snapshot suffixes and
     * corrupt headers without any trace of an entry are truncated.
     */
    #[allow(rustdoc::broken_intra_doc_links)]
    pub fn recover(
        &mut self,
        anchor: SnapshotAnchor,
        max_inflight_writes: usize,
        local_boot_ts: u64,
    ) -> Result<WalRecoveryReport, StorageError> {
        let mut log = LogWindow::new(anchor);
        let mut payloads = BTreeMap::new();
        let mut truncated_torn_tail = Vec::new();
        let mut faulty_indices = Vec::new();
        self.slot_locations.clear();
        self.faulty_headers.clear();
        self.lost_prepares.clear();
        self.staged = None;
        self.sync_poisoned = false;

        // Read the full live header window. A stamped header beyond a tombstone
        // can prove that the tombstone itself was returned by a stale sector read.
        let scan_limit = self.header_slots.min(MAX_LOG_WINDOW);
        let mut decoded_headers = Vec::with_capacity(scan_limit);
        let mut live_intervals: Vec<(LogIndex, u64, u32)> = Vec::new();
        let mut highest_seen_idx = anchor.index;
        let mut last_valid_prepare_idx = anchor.index;
        let mut highest_prepare_end = 0;
        let mut cursor_stamp = WriteStamp::default();
        let mut header_fence: Option<WriteStamp> = None;
        let mut past_fence_valid = false;
        let mut evidence = Evidence::default();
        let mut newest_header = WriteStamp::default();
        let mut doubtful = Vec::new();

        for step in 1..=scan_limit {
            let Some(idx) = anchor.index.checked_add(step as u64) else {
                break;
            };
            let mut raw = [0u8; HEADER_SLOT_SIZE];
            let scan = if self
                .headers
                .read_at(self.header_offset(idx), &mut raw)
                .is_err()
            {
                HeaderScan::CorruptHeader
            } else if WalHeaderSlot::is_all_zero(&raw) {
                HeaderScan::Blank
            } else if let Some(record) = HeaderRecord::decode(&raw) {
                self.observe_write_stamp(record.stamp);
                evidence.add_header(&record);
                newest_header = newest_header.max(record.stamp);
                let h = record.slot;
                if h.index == idx && h.flags & FLAG_TRUNCATED != 0 {
                    header_fence =
                        Some(header_fence.map_or(record.stamp, |fence| fence.max(record.stamp)));
                    past_fence_valid = false;
                    HeaderScan::Truncated(record)
                } else if h.index == idx {
                    if header_fence.is_none_or(|fence| record.stamp.is_after(fence)) {
                        highest_seen_idx = idx;
                        past_fence_valid = true;
                        let end = h.prepare_offset.saturating_add(h.prepare_len as u64);
                        if h.prepare_len > 0 && end <= self.prepares.len() {
                            if record.stamp.is_after(cursor_stamp) {
                                highest_prepare_end = end;
                                cursor_stamp = record.stamp;
                            } else if record.stamp.sequence == 0 {
                                if h.prepare_offset == 0 {
                                    highest_prepare_end = end;
                                } else {
                                    highest_prepare_end = highest_prepare_end.max(end);
                                }
                            }
                            last_valid_prepare_idx = idx;
                            live_intervals.push((idx, h.prepare_offset, h.prepare_len));
                        }
                        HeaderScan::Valid(record)
                    } else {
                        HeaderScan::PriorWrap
                    }
                } else if h.index < idx && (idx - h.index).is_multiple_of(self.header_slots as u64)
                {
                    HeaderScan::PriorWrap
                } else {
                    HeaderScan::CorruptHeader
                }
            } else {
                HeaderScan::CorruptHeader
            };
            if matches!(scan, HeaderScan::CorruptHeader)
                && (header_fence.is_none() || past_fence_valid)
            {
                if raw.starts_with(&MAGIC_HDR) && read_u64(&raw, 8) == Some(idx) {
                    highest_seen_idx = idx;
                } else {
                    doubtful.push(idx);
                }
            }
            decoded_headers.push((idx, scan));
        }

        // Read Ring 1 before accepting any Ring 2 header: a stale sector can point to
        // a perfectly intact older version of an entry.
        let mut catalog = self.scan_prepares(
            anchor.index,
            decoded_headers.last().map_or(anchor.index, |&(idx, _)| idx),
        );
        self.observe_write_stamp(catalog.latest);
        // A corrupt header that does not name its slot is left from a compacted entry or from none,
        // unless Ring 1 has a record of an entry in that slot.
        let was_written = |idx: &LogIndex| {
            !catalog.complete
                || catalog.by_index.contains_key(idx)
                || catalog.damaged_at(*idx).next().is_some()
        };
        if let Some(last) = doubtful.into_iter().rfind(was_written) {
            highest_seen_idx = highest_seen_idx.max(last);
        }
        let mut dead = catalog.take_overwritten();
        dead.extend(catalog.take_unfinished(anchor, &decoded_headers, newest_header));
        for p in catalog.by_index.values().flatten() {
            if p.stamp.sequence != 0 {
                evidence.add(p.meta.index, p.meta.term, p.stamp, p.conflict);
            }
        }
        let last_written = evidence.last_live_index(anchor, scan_limit as u64);

        // Validate chain and term continuity, while preserving a verifiable suffix above a
        // damaged mid-log header. A genuine chain break still fences its entire lineage.
        let mut prev_hash = anchor.entry_hash;
        let mut prev_hash_known = true;
        let mut max_intact_term = anchor.term;
        let mut prev_conflict = None;
        let mut active_conflict_fence: Option<WriteStamp> = None;
        let mut gap_fence: Option<WriteStamp> = None;
        let mut chain_broken_suffix = false;
        let mut truncated_stale_suffix = false;

        for (position, &(idx, scan)) in decoded_headers.iter().enumerate() {
            if idx > highest_seen_idx {
                break;
            }

            let mut pin = (0, 0);
            let mut pin_parent = 0;
            let mut next_conflict = None;
            let parent = prev_hash_known.then_some(prev_hash);
            let fence = prev_conflict.max(gap_fence);
            let replacement = if chain_broken_suffix {
                Replacement::Unchanged
            } else {
                let later = decoded_headers.get(position + 1..).unwrap_or_default();
                match scan {
                    HeaderScan::Valid(old) => {
                        catalog.replacement_for(old, parent, max_intact_term, fence)
                    }
                    HeaderScan::Truncated(old) => {
                        let fence = fence.max(Some(old.stamp));
                        catalog.confirmed_by(later, idx, parent, max_intact_term, fence)
                    }
                    HeaderScan::Blank | HeaderScan::PriorWrap => {
                        catalog.confirmed_by(later, idx, parent, max_intact_term, fence)
                    }
                    HeaderScan::CorruptHeader => Replacement::Unchanged,
                }
            };
            if let Replacement::Intact(candidate) = replacement {
                let len = candidate.len as u32;
                // Drop the replaced stale header's old Ring 1 interval before recording the
                // replacement interval so wrapped headerless tail prepares are never masked.
                live_intervals.retain(|&(i, _, _)| i != idx);
                live_intervals.push((idx, candidate.offset, len));
                if candidate.stamp.is_after(cursor_stamp) {
                    highest_prepare_end = candidate.offset + candidate.len;
                    cursor_stamp = candidate.stamp;
                }
                // Preserve conflict-truncation boundaries recorded directly in Ring 1 (or on
                // the matching Ring 2 header during repair) so healed lower-term conflicts
                // still truncate stale higher-term suffixes!
                let replacement_conflict = if candidate.conflict.sequence != 0 {
                    Some(candidate.conflict)
                } else if let HeaderScan::Valid(old) = scan
                    && old.slot.flags & FLAG_CONFLICT_TRUNCATE_ABOVE != 0
                    && old.slot.entry_hash == candidate.meta.entry_hash
                {
                    Some(old.conflict)
                } else {
                    None
                };
                if let Some(p) = self.heal_prepare_header(candidate, replacement_conflict) {
                    log.push_new(p.meta, local_boot_ts).map_err(|_| {
                        StorageError::MalformedRecord {
                            reason: "replacement WAL entry rejected by LogWindow",
                        }
                    })?;
                    self.slot_locations.insert(idx, (candidate.offset, len));
                    payloads.insert(idx, p.payload);
                    prev_hash = p.meta.entry_hash;
                    prev_hash_known = true;
                    max_intact_term = p.meta.term;
                    prev_conflict = replacement_conflict;
                    if let Some(c) = replacement_conflict {
                        active_conflict_fence = Some(active_conflict_fence.map_or(c, |f| f.max(c)));
                    }
                    gap_fence = None;
                    continue;
                }
            }

            if let HeaderScan::Valid(record) = scan {
                let h = record.slot;
                let conflict =
                    (h.flags & FLAG_CONFLICT_TRUNCATE_ABOVE != 0).then_some(record.conflict);
                // A competing newer prepare disqualifies the old header even if
                // the replacement could not be verified or healed.
                let use_header = matches!(replacement, Replacement::Unchanged);
                if use_header && h.flags & FLAG_FAULTY_INVALID != 0 {
                    if !chain_broken_suffix && h.term != 0 {
                        pin = (h.term, h.entry_hash);
                        pin_parent = h.parent_hash;
                        next_conflict = conflict;
                    }
                } else if use_header {
                    let prepare = self.read_prepare(h.prepare_offset, h.prepare_len as u64);
                    let views_match = prepare.as_ref().is_none_or(|p| {
                        p.meta.index == h.index
                            && p.meta.term == h.term
                            && p.meta.entry_hash == h.entry_hash
                            && p.meta.parent_hash == h.parent_hash
                            && (record.stamp.sequence == 0 || p.stamp == record.stamp)
                    });
                    let complete = prepare.as_ref().is_some_and(|p| {
                        views_match && p.digest_ok() && crc32c(&p.payload) == h.payload_crc32c
                    });
                    let chain_ok =
                        !chain_broken_suffix && (!prev_hash_known || h.parent_hash == prev_hash);
                    let term_ok = h.term >= max_intact_term;
                    let overwritten_by_other_slot =
                        prepare.as_ref().is_some_and(|p| p.meta.index != h.index);
                    let conflict_fence = prev_conflict.max(active_conflict_fence);
                    let fenced_by_conflict = active_conflict_fence.is_some_and(|f| {
                        f.sequence != 0 && record.stamp.sequence != 0 && !record.stamp.is_after(f)
                    });
                    let stale = (idx > anchor.index.saturating_add(1) || !term_ok)
                        && prev_hash_known
                        && (complete || prepare.is_none() || overwritten_by_other_slot)
                        && (!term_ok
                            || ((prev_conflict.is_some() || fenced_by_conflict) && !chain_ok));
                    if stale
                        && !later_replacement(
                            &decoded_headers,
                            position,
                            max_intact_term,
                            conflict_fence,
                        )
                    {
                        live_intervals.retain(|&(i, _, _)| i < idx);
                        truncated_stale_suffix = true;
                        break;
                    }
                    let fenced = gap_fence
                        .is_some_and(|fence| fence.sequence != 0 && !record.stamp.is_after(fence));
                    if stale || fenced {
                        live_intervals.retain(|&(i, _, _)| i != idx);
                    }

                    if !stale && !fenced {
                        if prev_hash_known && !chain_ok {
                            chain_broken_suffix = true;
                        }
                        if views_match && chain_ok && term_ok && h.term != 0 && h.entry_hash != 0 {
                            pin = (h.term, h.entry_hash);
                            pin_parent = h.parent_hash;
                            next_conflict = conflict;
                        }
                        if complete
                            && chain_ok
                            && term_ok
                            && let Some(p) = prepare
                        {
                            log.push_new(p.meta, local_boot_ts).map_err(|_| {
                                StorageError::MalformedRecord {
                                    reason: "intact WAL entry rejected by LogWindow",
                                }
                            })?;
                            self.slot_locations
                                .insert(idx, (h.prepare_offset, h.prepare_len));
                            payloads.insert(idx, p.payload);
                            prev_hash = h.entry_hash;
                            prev_hash_known = true;
                            max_intact_term = h.term;
                            prev_conflict = conflict;
                            if let Some(c) = conflict {
                                active_conflict_fence =
                                    Some(active_conflict_fence.map_or(c, |f| f.max(c)));
                            }
                            gap_fence = None;
                            continue;
                        }
                    }
                }
            }

            let (term, hash) = pin;
            let parent = if hash == 0 {
                gap_fence = prev_conflict.or(gap_fence);
                prev_hash
            } else {
                pin_parent
            };
            push_faulty_placeholder(
                &mut log,
                faulty_placeholder(idx, term, parent, hash),
                idx,
                local_boot_ts,
            )?;
            faulty_indices.push(idx);
            prev_hash = hash;
            prev_hash_known = hash != 0;
            max_intact_term = max_intact_term.max(term);
            prev_conflict = next_conflict;
            if let Some(c) = next_conflict {
                active_conflict_fence = Some(active_conflict_fence.map_or(c, |f| f.max(c)));
            }
        }

        // D-33: Advance past the newest intact prepares of damaged slots. They can be the only
        // record of an acknowledged entry, so the next write must not land on them. Prepares of
        // other slots are dead. Legacy writes still use adjacency and wrap.
        for &(idx, scan) in &decoded_headers {
            if idx > highest_seen_idx {
                break;
            }
            let corrupt_tail =
                idx > last_valid_prepare_idx && matches!(scan, HeaderScan::CorruptHeader);
            if !corrupt_tail && !faulty_indices.contains(&idx) {
                continue;
            }
            let frame = catalog
                .by_index
                .get(&idx)
                .into_iter()
                .flatten()
                .filter(|p| {
                    !tagged_interval_overlaps_any(&live_intervals, p.offset, p.len)
                        && if p.stamp.sequence == 0 {
                            corrupt_tail && (p.offset == highest_prepare_end || p.offset == 0)
                        } else {
                            p.stamp > cursor_stamp
                        }
                })
                .max_by_key(|p| (p.stamp, p.offset));
            if let Some(p) = frame {
                highest_prepare_end = p.offset + p.len;
                if p.stamp.sequence != 0 {
                    cursor_stamp = p.stamp;
                }
                live_intervals.push((idx, p.offset, p.len as u32));
            }
        }

        if !truncated_stale_suffix && !chain_broken_suffix {
            // A `FLAG_TRUNCATED` tombstone at index `k` only fences prepares at indices `>= k`,
            // never at lower indices `< k` (the conflict write itself is not newer than its
            // suffix tombstones, which start at `k = conflict_idx + 1`).
            let mut tail_header_fence: Option<WriteStamp> = decoded_headers
                .iter()
                .filter(|&&(h_idx, _)| h_idx <= highest_seen_idx)
                .filter_map(|&(_, scan)| match scan {
                    HeaderScan::Truncated(rec) => Some(rec.stamp),
                    _ => None,
                })
                .max();
            for &(idx, scan) in decoded_headers
                .iter()
                .filter(|(idx, _)| *idx > highest_seen_idx)
            {
                let tombstone = match scan {
                    HeaderScan::Blank | HeaderScan::PriorWrap => None,
                    HeaderScan::Truncated(record) => {
                        tail_header_fence =
                            Some(tail_header_fence.map_or(record.stamp, |f| f.max(record.stamp)));
                        Some(record)
                    }
                    HeaderScan::Valid(_) | HeaderScan::CorruptHeader => break,
                };
                let fence = prev_conflict.max(gap_fence).max(tail_header_fence);
                let candidates = catalog
                    .by_index
                    .get(&idx)
                    .into_iter()
                    .flatten()
                    .filter(|p| {
                        survives_fence(p.stamp, fence) && prepare_survives_tombstone(p, tombstone)
                    });
                let mut damaged = catalog.damaged_at(idx).filter(|p| {
                    survives_fence(p.stamp, fence)
                        && tombstone.is_none_or(|t| survives_fence(p.stamp, Some(t.stamp)))
                        && !tagged_interval_overlaps_any(&live_intervals, p.offset, p.len)
                });
                let linked = candidates.clone().filter(|p| {
                    p.meta.term >= max_intact_term
                        && (!prev_hash_known || p.meta.parent_hash == prev_hash)
                });
                let overlaps = |p: &PrepareLocation| {
                    tagged_interval_overlaps_any(&live_intervals, p.offset, p.len)
                };
                let Some(first) = linked.clone().find(|p| !overlaps(p)) else {
                    // After a truncation, the next write follows the last retired prepare.
                    let retired_ends = decoded_headers.iter().filter_map(|(_, scan)| match scan {
                        HeaderScan::Truncated(t) if t.slot.prepare_len != 0 => Some(
                            t.slot
                                .prepare_offset
                                .saturating_add(u64::from(t.slot.prepare_len)),
                        ),
                        _ => None,
                    });
                    if max_inflight_writes > 0
                        && [
                            highest_prepare_end,
                            whole_prefix_offset(highest_prepare_end),
                            0,
                        ]
                        .into_iter()
                        .chain(retired_ends.flat_map(|end| [end, whole_prefix_offset(end)]))
                        .any(|offset| {
                            damaged.clone().all(|p| p.offset == offset)
                                && self.is_torn_tail_at(
                                    offset,
                                    idx,
                                    fence,
                                    tombstone,
                                    &live_intervals,
                                )
                        })
                    {
                        truncated_torn_tail.push(idx);
                        break;
                    }
                    if damaged.count() == 0 {
                        break;
                    }
                    push_faulty_placeholder(
                        &mut log,
                        faulty_placeholder(idx, 0, prev_hash, 0),
                        idx,
                        local_boot_ts,
                    )?;
                    faulty_indices.push(idx);
                    prev_hash = 0;
                    prev_hash_known = false;
                    continue;
                };
                let latest = candidates
                    .clone()
                    .filter(|p| !overlaps(p))
                    .max_by_key(|p| (p.stamp, p.offset))
                    .unwrap_or(first);
                let ambiguous = linked.take(2).count() > 1
                    || (first.stamp.sequence != 0
                        && candidates.clone().any(|p| p.stamp.is_after(first.stamp)))
                    || damaged.any(|p| p.stamp.is_after(first.stamp))
                    || (first.stamp.sequence == 0
                        && tombstone.is_some_and(|t| t.slot.prepare_len != 0))
                    || !catalog.complete;

                let mut adopted = false;
                let tail_conflict = (first.conflict.sequence != 0).then_some(first.conflict);
                if prev_hash_known
                    && !ambiguous
                    && first.meta.term != 0
                    && first.meta.entry_hash != 0
                    && let Some(p) = self.heal_prepare_header(first, tail_conflict)
                {
                    log.push_new(p.meta, local_boot_ts).map_err(|_| {
                        StorageError::MalformedRecord {
                            reason: "adopted tail WAL entry rejected by LogWindow",
                        }
                    })?;
                    self.slot_locations
                        .insert(idx, (first.offset, first.len as u32));
                    live_intervals.push((idx, first.offset, first.len as u32));
                    payloads.insert(idx, p.payload);
                    prev_hash = p.meta.entry_hash;
                    max_intact_term = p.meta.term;
                    adopted = true;
                }
                if !adopted {
                    push_faulty_placeholder(
                        &mut log,
                        faulty_placeholder(idx, 0, prev_hash, 0),
                        idx,
                        local_boot_ts,
                    )?;
                    faulty_indices.push(idx);
                    prev_hash = 0;
                }
                prev_hash_known = adopted;

                let end = latest.offset + latest.len;
                if latest.stamp.is_after(cursor_stamp) {
                    highest_prepare_end = end;
                    cursor_stamp = latest.stamp;
                } else if first.stamp.sequence == 0 {
                    let first_end = first.offset + first.len;
                    highest_prepare_end = if first.offset == 0 {
                        first_end
                    } else {
                        highest_prepare_end.max(first_end)
                    };
                }
            }
        }

        // The passes above stop at the first slot that they cannot link to the log. A newer
        // record of a later slot proves that the log went on, so report the rest as faulty.
        truncated_torn_tail.retain(|&idx| idx > last_written);
        for idx in log.last_index().saturating_add(1)..=last_written {
            let parent = log.last_hash();
            push_faulty_placeholder(
                &mut log,
                faulty_placeholder(idx, 0, parent, 0),
                idx,
                local_boot_ts,
            )?;
            faulty_indices.push(idx);
            // Keep the next write off the newest prepare of this slot (see D-33).
            let newest = catalog.by_index.get(&idx).into_iter().flatten();
            if let Some(p) = newest.max_by_key(|p| p.stamp)
                && p.stamp.is_after(cursor_stamp)
            {
                highest_prepare_end = p.offset + p.len;
                cursor_stamp = p.stamp;
            }
        }

        // Finish an interrupted truncation. The next write can replace the only tombstone.
        let end = log.last_index();
        let left_over = |&&(idx, scan): &&(LogIndex, HeaderScan)| {
            let retired = match scan {
                HeaderScan::Valid(_) | HeaderScan::CorruptHeader => return idx > end,
                HeaderScan::Truncated(record) => record.stamp,
                HeaderScan::Blank | HeaderScan::PriorWrap => WriteStamp::default(),
            };
            let mut prepares = catalog.by_index.get(&idx).into_iter().flatten();
            idx > end && prepares.any(|p| p.stamp.is_after(retired))
        };
        if let Some(&(last, _)) = decoded_headers.iter().rfind(left_over) {
            let stamp = self.allocate_write_stamp()?;
            self.write_suffix_tombstones_up_to(end, last, stamp, &BTreeMap::new())?;
            if let Err(e) = self.headers.sync_data() {
                self.sync_poisoned = true;
                return Err(e);
            }
        }

        // After the next write or compaction, nothing would show that these appends never finished.
        for &(idx, _) in decoded_headers.iter().filter(|(idx, _)| *idx > end) {
            dead.extend(catalog.damaged_at(idx).map(|p| p.offset));
        }

        // Later writes get newer stamps, and then unfinished prepares would look like finished ones.
        let mut erased = false;
        for offset in dead {
            let (last_of_magic, _) = own_bytes(offset, 0);
            if !tagged_interval_overlaps_any(&live_intervals, last_of_magic, 1) {
                self.write_prepares_checked(last_of_magic, &[0])?;
                erased = true;
            }
        }
        if erased && let Err(e) = self.prepares.sync_data() {
            self.sync_poisoned = true;
            return Err(e);
        }

        self.faulty_headers.extend(faulty_indices.iter().copied());
        self.next_prepare_offset = whole_prefix_offset(highest_prepare_end);
        self.highest_written_index = log.last_index().max(highest_seen_idx);

        let newest = WriteStamp {
            generation: self.segment_gen,
            sequence: self.write_sequence,
        };
        for &index in &faulty_indices {
            if log.get(index).is_none_or(|e| e.term != 0) {
                continue;
            }
            let intact = catalog.by_index.get(&index).into_iter().flatten();
            let intact = intact.map(|p| (p.offset, p.len, p.stamp));
            let damaged = catalog
                .damaged_at(index)
                .map(|p| (p.offset, p.len, p.stamp));
            for (offset, len, stamp) in intact.chain(damaged) {
                // A damaged prepare can carry any stamp, and a legacy one carries none.
                let usable = stamp.sequence != 0 && !stamp.is_after(newest);
                self.lost_prepares.push(LostPrepare {
                    index,
                    offset,
                    len,
                    stamp: if usable { stamp } else { newest },
                });
            }
        }

        Ok(WalRecoveryReport {
            log,
            payloads,
            truncated_torn_tail,
            faulty_indices,
            next_prepare_offset: self.next_prepare_offset,
        })
    }

    fn heal_prepare_header(
        &mut self,
        location: &PrepareLocation,
        conflict: Option<WriteStamp>,
    ) -> Option<PrepareFrame> {
        let p = self.read_prepare(location.offset, location.len)?;
        if p.meta != location.meta || p.stamp != location.stamp || !p.digest_ok() {
            return None;
        }
        let header = WalHeaderSlot {
            index: p.meta.index,
            term: p.meta.term,
            entry_hash: p.meta.entry_hash,
            parent_hash: p.meta.parent_hash,
            prepare_offset: location.offset,
            prepare_len: location.len as u32,
            payload_crc32c: crc32c(&p.payload),
            segment_gen: p.stamp.generation,
            flags: FLAG_VALID
                | if conflict.is_some() {
                    FLAG_CONFLICT_TRUNCATE_ABOVE
                } else {
                    0
                },
        };
        let raw = header.encode_with_stamps(p.stamp.sequence, conflict.unwrap_or_default());
        if self
            .headers
            .write_at(self.header_offset(header.index), &raw)
            .is_err()
        {
            return None;
        }
        if self.headers.sync_data().is_err() {
            self.sync_poisoned = true;
            return None;
        }
        Some(p)
    }

    fn prepare_prefix(&self, offset: u64) -> Option<PreparePrefix> {
        // Every field used here sits in the part that both layouts share.
        let mut raw = [0u8; LEGACY_PREPARE_PREFIX_SIZE];
        self.prepares.read_at(offset, &mut raw).ok()?;
        if raw.get(..8) != Some(&MAGIC_PREP[..]) {
            return None;
        }
        Some(PreparePrefix {
            offset,
            index: read_u64(&raw, 8)?,
            payload_len: u64::from(read_u32(&raw, 72)?),
            stamp: WriteStamp {
                generation: read_u64(&raw, 120)?,
                sequence: read_u32(&raw, 136)?,
            },
        })
    }

    fn read_prepare(&self, offset: u64, len: u64) -> Option<PrepareFrame> {
        self.read_prepare_checked(offset, len).ok().flatten()
    }

    /// Reads a frame found by scanning, where no header says which layout it uses.
    ///
    /// Returns the frame and its length. A layout whose payload digest also matches wins,
    /// so bytes next to a frame cannot make it decode as the other layout.
    fn read_scanned_prepare(&self, prefix: &PreparePrefix) -> Option<(PrepareFrame, u64)> {
        let mut damaged = None;
        for size in PREPARE_PREFIX_SIZES {
            let len = prefix.frame_len(size);
            if let Some(frame) = self.read_prepare(prefix.offset, len) {
                if frame.digest_ok() {
                    return Some((frame, len));
                }
                damaged.get_or_insert((frame, len));
            }
        }
        damaged
    }

    fn read_prepare_checked(
        &self,
        offset: u64,
        len: u64,
    ) -> Result<Option<PrepareFrame>, StorageError> {
        if len < (LEGACY_PREPARE_PREFIX_SIZE + 4) as u64
            || len > u32::MAX as u64
            || offset
                .checked_add(len)
                .is_none_or(|end| end > self.prepares.len())
        {
            return Ok(None);
        }
        let mut raw = vec![0u8; len as usize];
        self.prepares.read_at(offset, &mut raw)?;
        let Some((meta, payload, generation)) = decode_prepare_frame(&raw) else {
            return Ok(None);
        };
        let Some(sequence) = read_u32(&raw, 136) else {
            return Ok(None);
        };
        // 0.1.1 kept the conflict stamp only in the Ring 2 header.
        let conflict = if raw.len() == PREPARE_PREFIX_SIZE + payload.len() + 4 {
            match (read_u64(&raw, 140), read_u32(&raw, 148)) {
                (Some(generation), Some(sequence)) => WriteStamp {
                    generation,
                    sequence,
                },
                _ => return Ok(None),
            }
        } else {
            WriteStamp::default()
        };
        Ok(Some(PrepareFrame {
            meta,
            payload,
            stamp: WriteStamp {
                generation,
                sequence,
            },
            conflict,
        }))
    }

    fn scan_prepares(&self, after: LogIndex, through: LogIndex) -> PrepareCatalog {
        const CHUNK: usize = 64 * 1024;
        const OVERLAP: usize = MAGIC_PREP.len() - 1;

        let mut catalog = PrepareCatalog {
            by_index: BTreeMap::new(),
            damaged: BTreeMap::new(),
            intact: Vec::new(),
            latest: WriteStamp::default(),
            complete: true,
        };
        let mut bytes = vec![0; CHUNK + OVERLAP];
        let cap = self.prepares.len();
        let mut cursor = 0;
        while cursor < cap {
            let mut step = (cap - cursor).min(CHUNK as u64) as usize;
            let mut len = (cap - cursor).min((step + OVERLAP) as u64) as usize;
            let Some(mut buf) = bytes.get_mut(..len) else {
                break;
            };
            if self.prepares.read_at(cursor, buf).is_err() {
                // Keep scanning around unreadable sectors, but an incomplete scan cannot
                // establish that a headerless frame has no competing version.
                step = step.min(SECTOR_SIZE - (cursor % SECTOR_SIZE as u64) as usize);
                len = (cap - cursor).min((step + OVERLAP) as u64) as usize;
                let Some(sector) = bytes.get_mut(..len) else {
                    break;
                };
                buf = sector;
                if self.prepares.read_at(cursor, buf).is_err() {
                    let Some(readable) = bytes.get_mut(..step) else {
                        break;
                    };
                    buf = readable;
                    if self.prepares.read_at(cursor, buf).is_err() {
                        catalog.complete = false;
                        cursor += step as u64;
                        continue;
                    }
                }
            }

            let mut pos = 0;
            while let Some(rest) = buf.get(pos..) {
                let Some(skip) = rest.iter().position(|byte| *byte == MAGIC_PREP[0]) else {
                    break;
                };
                pos += skip;
                if pos >= step {
                    break;
                }
                let offset = cursor + pos as u64;
                pos += 1;
                if !buf
                    .get(pos - 1..)
                    .is_some_and(|tail| tail.starts_with(&MAGIC_PREP))
                {
                    continue;
                }
                let Some(prefix) = self.prepare_prefix(offset) else {
                    if cap - offset >= LEGACY_PREPARE_PREFIX_SIZE as u64 {
                        catalog.complete = false;
                    }
                    continue;
                };
                if let Some((frame, len)) = self.read_scanned_prepare(&prefix) {
                    catalog.latest = catalog.latest.max(frame.stamp);
                    catalog.intact.push((offset, len));
                    if frame.meta.index > after && frame.meta.index <= through {
                        if frame.digest_ok() {
                            catalog.by_index.entry(frame.meta.index).or_default().push(
                                PrepareLocation {
                                    meta: frame.meta,
                                    stamp: frame.stamp,
                                    conflict: frame.conflict,
                                    offset,
                                    len,
                                },
                            );
                        } else {
                            catalog.record_damage(&prefix, len, len);
                        }
                    }
                    // Skip payload bytes, which may themselves contain encoded WAL data. If an old
                    // frame ends with the first bytes of the magic, a newer frame that starts
                    // there leaves the old one intact.
                    pos += len as usize - MAGIC_PREP.len();
                } else if prefix.index > after && prefix.index <= through {
                    // The layout is unknown. Use the shorter length: the longer one could
                    // reach into the next live frame and hide an acknowledged entry.
                    catalog.record_damage(
                        &prefix,
                        prefix.frame_len(LEGACY_PREPARE_PREFIX_SIZE),
                        MAGIC_PREP.len() as u64,
                    );
                }
            }
            cursor += step.max(pos) as u64;
        }
        catalog
    }

    fn is_torn_tail_at(
        &self,
        offset: u64,
        index: LogIndex,
        fence: Option<WriteStamp>,
        tombstone: Option<HeaderRecord>,
        live_intervals: &[(LogIndex, u64, u32)],
    ) -> bool {
        let min_len = (PREPARE_PREFIX_SIZE + 4) as u64;
        offset.saturating_add(min_len) <= self.prepares.len()
            && !tagged_interval_overlaps_any(live_intervals, offset, min_len)
            && self.prepare_prefix(offset).is_some_and(|prefix| {
                prefix.index == index
                    && survives_fence(prefix.stamp, fence)
                    && tombstone.is_none_or(|t| t.stamp.sequence == 0 || prefix.stamp > t.stamp)
                    && !tagged_interval_overlaps_any(
                        live_intervals,
                        offset,
                        prefix.frame_len(PREPARE_PREFIX_SIZE),
                    )
                    && PREPARE_PREFIX_SIZES.iter().all(|&size| {
                        matches!(
                            self.read_prepare_checked(offset, prefix.frame_len(size)),
                            Ok(None)
                        )
                    })
            })
    }

    fn overlaps_live_slot(&self, start: u64, len: u64) -> bool {
        let end = start.saturating_add(len);
        self.slot_locations.values().any(|&(live_off, live_len)| {
            let live_end = live_off.saturating_add(live_len as u64);
            start < live_end && live_off < end
        })
    }

    fn allocate_prepare_offset_at(
        &self,
        tail: u64,
        frame_len: u64,
        cap: u64,
        extra_pinned: &[(u64, u32)],
    ) -> Option<u64> {
        if tail.saturating_add(frame_len) <= cap
            && !self.overlaps_live_slot(tail, frame_len)
            && !interval_overlaps_any(extra_pinned, tail, frame_len)
        {
            return Some(tail);
        }
        if frame_len <= cap
            && !self.overlaps_live_slot(0, frame_len)
            && !interval_overlaps_any(extra_pinned, 0, frame_len)
        {
            return Some(0);
        }
        None
    }

    /// Borrows the prepare device.
    pub fn prepares_device(&self) -> &P {
        &self.prepares
    }

    /// Borrows the prepare device mutably. Direct writes bypass frame integrity
    /// checks and can invalidate the current slot map.
    pub fn prepares_device_mut(&mut self) -> &mut P {
        &mut self.prepares
    }

    /// Borrows the header device.
    pub fn headers_device(&self) -> &H {
        &self.headers
    }

    /// Borrows the header device mutably. Direct writes bypass the ordering
    /// between prepare frames and their headers.
    pub fn headers_device_mut(&mut self) -> &mut H {
        &mut self.headers
    }
}

#[derive(Clone, Copy)]
enum HeaderScan {
    Blank,
    PriorWrap,
    Truncated(HeaderRecord),
    Valid(HeaderRecord),
    CorruptHeader,
}

struct PreparePrefix {
    offset: u64,
    index: LogIndex,
    payload_len: u64,
    stamp: WriteStamp,
}

impl PreparePrefix {
    const fn frame_len(&self, prefix_size: usize) -> u64 {
        self.payload_len + (prefix_size + 4) as u64
    }
}

struct PrepareFrame {
    meta: EntryMeta,
    payload: Vec<u8>,
    stamp: WriteStamp,
    conflict: WriteStamp,
}

impl PrepareFrame {
    fn digest_ok(&self) -> bool {
        self.payload.len() == self.meta.payload_bytes as usize
            && (self.payload.is_empty()
                || payload_digest_128(&self.payload) == self.meta.payload_digest)
    }
}

struct PrepareLocation {
    meta: EntryMeta,
    stamp: WriteStamp,
    conflict: WriteStamp,
    offset: u64,
    len: u64,
}

struct PrepareCatalog {
    by_index: BTreeMap<LogIndex, Vec<PrepareLocation>>,
    damaged: BTreeMap<LogIndex, Vec<PrepareDamage>>,
    /// Offset and length of every intact prepare, also of slots outside the scanned range.
    intact: Vec<(u64, u64)>,
    latest: WriteStamp,
    complete: bool,
}

/// A prepare, intact or damaged, of a slot that recovery reported without a known entry.
struct LostPrepare {
    index: LogIndex,
    offset: u64,
    len: u64,
    stamp: WriteStamp,
}

struct PrepareDamage {
    offset: u64,
    stamp: WriteStamp,
    len: u64,
    erase_len: u64,
}

/// What the records of both rings say about which slots were written last.
#[derive(Default)]
struct Evidence {
    /// Index, term and stamp of every record. Headers of the old format have no stamp.
    records: Vec<(LogIndex, Term, WriteStamp)>,
    /// Slots from this index on were empty when this stamp was given out.
    cuts: Vec<(LogIndex, WriteStamp)>,
}

impl Evidence {
    fn add_header(&mut self, record: &HeaderRecord) {
        let h = &record.slot;
        if record.stamp.sequence == 0 && h.flags & FLAG_FAULTY_INVALID != 0 {
            // A damage mark of 0.1.1. It does not show whether the entries above it are newer.
        } else if h.flags & FLAG_TRUNCATED == 0 {
            self.add(h.index, h.term, record.stamp, record.conflict);
        } else if record.stamp.sequence != 0 {
            self.cuts.push((h.index, record.stamp));
        }
    }

    fn add(&mut self, index: LogIndex, term: Term, stamp: WriteStamp, conflict: WriteStamp) {
        self.records.push((index, term, stamp));
        if conflict.sequence != 0 {
            self.cuts.push((index.saturating_add(1), conflict));
        }
    }

    /// The last slot above `anchor` with a record that no later write removed.
    fn last_live_index(&self, anchor: SnapshotAnchor, slots: u64) -> LogIndex {
        let live = self.records.iter().filter(|&&(index, term, stamp)| {
            let cut = |&(from, at): &(LogIndex, WriteStamp)| from <= index && !stamp.is_after(at);
            // Terms never go down along the log, so a newer entry below with a higher term
            // means that this one was already gone.
            let outdated = |&(below, newer_term, at): &(LogIndex, Term, WriteStamp)| {
                below < index && newer_term > term && (at.sequence == 0 || at.is_after(stamp))
            };
            stamp.sequence != 0
                && index > anchor.index
                && index - anchor.index <= slots
                && (term == 0 || (term >= anchor.term && !self.records.iter().any(outdated)))
                && !self.cuts.iter().any(cut)
        });
        live.map(|&(index, ..)| index).max().unwrap_or(anchor.index)
    }
}

enum Replacement<'a> {
    Unchanged,
    Intact(&'a PrepareLocation),
    Ambiguous,
}

impl PrepareCatalog {
    fn record_damage(&mut self, prefix: &PreparePrefix, len: u64, erase_len: u64) {
        self.damaged
            .entry(prefix.index)
            .or_default()
            .push(PrepareDamage {
                offset: prefix.offset,
                stamp: prefix.stamp,
                len,
                erase_len,
            });
    }

    /// Removes the damaged prepares whose stamp an intact prepare has overwritten, and returns
    /// their offsets. They were dead by then, and what looks like their stamp means nothing.
    fn take_overwritten(&mut self) -> Vec<u64> {
        let mut overwritten = Vec::new();
        for prepares in self.damaged.values_mut() {
            prepares.retain(|p| {
                // A small prepare in the old format ends before a new prefix would.
                let prefix = p.len.min(PREPARE_PREFIX_SIZE as u64);
                let (start, end) = (p.offset + MAGIC_PREP.len() as u64, p.offset + prefix);
                let keep = !self
                    .intact
                    .iter()
                    .any(|&(offset, len)| offset < end && start < offset + len);
                if !keep {
                    overwritten.push(p.offset);
                }
                keep
            });
        }
        overwritten
    }

    /// Removes the prepares of appends that never finished, and returns their offsets.
    ///
    /// The headers of a write follow only after all its prepares were synced. So a prepare that is
    /// newer than every header is part of the log only if the slot before it leads to it. That
    /// also holds after one fault in each slot.
    ///
    /// Damaged prepares do not show what they follow. They go only if nothing leads to their slot
    /// and it has no header. Any other could be the last trace of an acknowledged entry.
    fn take_unfinished(
        &mut self,
        anchor: SnapshotAnchor,
        headers: &[(LogIndex, HeaderScan)],
        newest_header: WriteStamp,
    ) -> Vec<u64> {
        let mut unfinished = Vec::new();
        if !self.complete {
            return unfinished;
        }
        // Entry hashes that the slot before can have. Zero stands for an unknown one.
        let mut hashes = vec![anchor.entry_hash];
        // The newest prepare up to the current slot that replaced nothing. Appends go up, so if a
        // later slot has an older prepare, this one is a repair, and recovery kept the older one.
        let mut newest_repair = WriteStamp::default();
        for &(index, scan) in headers {
            let mut next = Vec::new();
            let has_header = match scan {
                HeaderScan::Valid(record) => {
                    next.push(record.slot.entry_hash);
                    true
                }
                HeaderScan::CorruptHeader => {
                    next.push(0);
                    true
                }
                HeaderScan::Blank | HeaderScan::PriorWrap | HeaderScan::Truncated(_) => false,
            };
            if let Some(prepares) = self.by_index.get_mut(&index) {
                for p in prepares.iter().filter(|p| p.conflict.sequence == 0) {
                    newest_repair = newest_repair.max(p.stamp);
                }
                prepares.retain(|p| {
                    let keep = !p.stamp.is_after(newest_header)
                        || newest_repair.is_after(p.stamp)
                        || hashes.contains(&0)
                        || hashes.contains(&p.meta.parent_hash);
                    if keep {
                        next.push(p.meta.entry_hash);
                    } else {
                        unfinished.push(p.offset);
                    }
                    keep
                });
            }
            if !has_header
                && hashes.is_empty()
                && let Some(damaged) = self.damaged.get_mut(&index)
            {
                damaged.retain(|p| {
                    // A tear through the prefix can leave no stamp at all.
                    let no_stamp = p.stamp.sequence == 0 && newest_header.sequence != 0;
                    let keep = !no_stamp && !p.stamp.is_after(newest_header);
                    if !keep {
                        unfinished.push(p.offset);
                    }
                    keep
                });
            }
            hashes = next;
        }
        unfinished
    }

    fn damaged_at(&self, index: LogIndex) -> impl Iterator<Item = &PrepareDamage> + Clone {
        self.damaged.get(&index).into_iter().flatten()
    }

    fn replacement_for(
        &self,
        old: HeaderRecord,
        parent: Option<Digest>,
        min_term: Term,
        fence: Option<WriteStamp>,
    ) -> Replacement<'_> {
        if old.stamp.sequence == 0 {
            // Legacy headers cannot order their own prepare relative to other versions.
            return Replacement::Unchanged;
        }
        let index = old.slot.index;
        let after = old.stamp.max(fence.unwrap_or_default());
        let newer = self
            .by_index
            .get(&index)
            .into_iter()
            .flatten()
            .filter(|p| p.stamp.is_after(after));
        let Some(best) = newer.clone().max_by_key(|p| p.stamp) else {
            return if self.damaged_at(index).any(|p| p.stamp.is_after(after)) {
                Replacement::Ambiguous
            } else {
                Replacement::Unchanged
            };
        };
        if self.complete
            && parent == Some(best.meta.parent_hash)
            && best.meta.term >= min_term
            && best.meta.term != 0
            && best.meta.entry_hash != 0
            && newer.filter(|p| p.stamp == best.stamp).take(2).count() == 1
            && !self.damaged_at(index).any(|p| p.stamp >= best.stamp)
        {
            Replacement::Intact(best)
        } else {
            Replacement::Ambiguous
        }
    }

    /// The prepare of a slot without a header, if a header in `later` proves that the log
    /// contained it.
    fn confirmed_by(
        &self,
        later: &[(LogIndex, HeaderScan)],
        index: LogIndex,
        parent: Option<Digest>,
        min_term: Term,
        fence: Option<WriteStamp>,
    ) -> Replacement<'_> {
        let newest = |index: LogIndex, parent: Digest| {
            let prepares = self.by_index.get(&index).into_iter().flatten();
            prepares
                .filter(|p| p.stamp.sequence != 0 && survives_fence(p.stamp, fence))
                .max_by_key(|p| p.stamp)
                .filter(|p| {
                    p.meta.parent_hash == parent
                        && !self.damaged_at(index).any(|d| d.stamp >= p.stamp)
                })
        };
        let Some(found) = parent.and_then(|parent| newest(index, parent)) else {
            return Replacement::Unchanged;
        };
        if !self.complete || found.meta.term < min_term || found.meta.entry_hash == 0 {
            return Replacement::Unchanged;
        }
        let mut last = found;
        for &(index, scan) in later {
            if let HeaderScan::Valid(next) = scan
                && next.stamp.is_after(found.stamp)
            {
                return if next.slot.parent_hash == last.meta.entry_hash {
                    Replacement::Intact(found)
                } else {
                    Replacement::Unchanged
                };
            }
            let Some(next) = newest(index, last.meta.entry_hash) else {
                break;
            };
            last = next;
        }
        Replacement::Unchanged
    }
}

/// Where to write the next frame after a restart, if the log ends at `offset`.
///
/// A torn write can have left all of a frame here except its first bytes. If the next write is torn
/// too, its magic could complete the old frame. So the stamp must be in the same sector.
fn whole_prefix_offset(offset: u64) -> u64 {
    let sector = SUBSECTOR_SIZE as u64;
    let left = sector - offset % sector;
    if left < PREPARE_PREFIX_SIZE as u64 {
        offset.saturating_add(left)
    } else {
        offset
    }
}

fn survives_fence(stamp: WriteStamp, fence: Option<WriteStamp>) -> bool {
    fence.is_none_or(|fence| fence.sequence == 0 || stamp.is_after(fence))
}

fn prepare_survives_tombstone(p: &PrepareLocation, tombstone: Option<HeaderRecord>) -> bool {
    tombstone.is_none_or(|t| {
        if t.stamp.sequence != 0 {
            p.stamp.is_after(t.stamp)
        } else if p.stamp.sequence != 0 {
            p.stamp.generation >= t.stamp.generation
        } else {
            // Legacy tombstones only identify one retired frame. A stamped write was
            // recorded after that format. Older competing frames remain ambiguous.
            p.meta.entry_hash != t.slot.entry_hash
                || p.offset != t.slot.prepare_offset
                || p.len != u64::from(t.slot.prepare_len)
        }
    })
}

fn later_replacement(
    headers: &[(LogIndex, HeaderScan)],
    position: usize,
    min_term: Term,
    conflict: Option<WriteStamp>,
) -> bool {
    headers.iter().skip(position + 1).any(|&(_, scan)| {
        if let HeaderScan::Valid(record) = scan {
            is_valid_header_flags(record.slot.flags)
                && record.slot.term != 0
                && record.slot.term >= min_term
                && conflict.is_none_or(|fence| fence.sequence == 0 || record.stamp.is_after(fence))
        } else {
            false
        }
    })
}

fn next_write_stamp(
    segment_gen: &mut u64,
    write_sequence: &mut u32,
) -> Result<WriteStamp, StorageError> {
    if *write_sequence == u32::MAX {
        *segment_gen = segment_gen
            .checked_add(1)
            .ok_or(StorageError::MalformedRecord {
                reason: "WAL write generation exhausted",
            })?;
        *write_sequence = 0;
    }
    *write_sequence += 1;
    Ok(WriteStamp {
        generation: *segment_gen,
        sequence: *write_sequence,
    })
}

fn validate_prepare_payload(entry: EntryMeta, payload: &[u8]) -> Result<(), StorageError> {
    if payload.len() != (entry.payload_bytes as usize) {
        return Err(StorageError::MalformedRecord {
            reason: "payload length disagrees with EntryMeta::payload_bytes",
        });
    }
    if !payload.is_empty() && payload_digest_128(payload) != entry.payload_digest {
        return Err(StorageError::MalformedRecord {
            reason: "payload digest disagrees with EntryMeta::payload_digest",
        });
    }
    Ok(())
}

fn interval_overlaps_any(intervals: &[(u64, u32)], start: u64, len: u64) -> bool {
    let end = start.saturating_add(len);
    intervals.iter().any(|&(live_off, live_len)| {
        let live_end = live_off.saturating_add(live_len as u64);
        start < live_end && live_off < end
    })
}

/// Offset and length of the bytes that a prepare shares with no other intact one. One can end with
/// the first bytes of the magic of the next one, so the outer seven bytes can belong to both.
fn own_bytes(offset: u64, len: u64) -> (u64, u64) {
    let edge = MAGIC_PREP.len() as u64 - 1;
    (offset + edge, len.saturating_sub(2 * edge).max(1))
}

fn tagged_interval_overlaps_any(intervals: &[(LogIndex, u64, u32)], start: u64, len: u64) -> bool {
    let end = start.saturating_add(len);
    intervals.iter().any(|&(_, live_off, live_len)| {
        let live_end = live_off.saturating_add(live_len as u64);
        start < live_end && live_off < end
    })
}

fn push_faulty_placeholder(
    log: &mut LogWindow,
    placeholder: EntryMeta,
    idx: LogIndex,
    local_boot_ts: u64,
) -> Result<(), StorageError> {
    log.push_new(placeholder, local_boot_ts)
        .map_err(|_| StorageError::MalformedRecord {
            reason: "failed to insert CTRL faulty placeholder during WAL recovery",
        })?;
    if !log.mark_faulty(idx) {
        return Err(StorageError::MalformedRecord {
            reason: "failed to mark CTRL slot faulty during WAL recovery",
        });
    }
    Ok(())
}

fn faulty_placeholder(
    index: LogIndex,
    term: Term,
    parent_hash: Digest,
    entry_hash: Digest,
) -> EntryMeta {
    EntryMeta {
        index,
        term,
        parent_hash,
        entry_hash,
        payload_digest: 0,
        payload_bytes: 0,
        ts: ClockInterval::exact(0),
        key_hint: 0,
        client_id: 0,
        seq_no: 0,
        kind: EntryKind::Data,
    }
}

/// Encodes a `wal_prepares` frame (`PREPARE_PREFIX_SIZE` + `payload.len()` + 4-byte CRC32C).
pub fn encode_prepare_frame(entry: EntryMeta, payload: &[u8], segment_gen: u64) -> Vec<u8> {
    encode_prepare_frame_with_stamp(
        entry,
        payload,
        WriteStamp {
            generation: segment_gen,
            sequence: 0,
        },
        WriteStamp::default(),
    )
}

fn encode_prepare_frame_with_stamp(
    entry: EntryMeta,
    payload: &[u8],
    stamp: WriteStamp,
    conflict: WriteStamp,
) -> Vec<u8> {
    let total = PREPARE_PREFIX_SIZE + payload.len() + 4;
    let mut out = vec![0u8; total];
    if let Some(m) = out.get_mut(..8) {
        m.copy_from_slice(&MAGIC_PREP);
    }
    write_u64(&mut out, 8, entry.index);
    write_u64(&mut out, 16, entry.term);
    write_u128(&mut out, 24, entry.parent_hash);
    write_u128(&mut out, 40, entry.entry_hash);
    write_u128(&mut out, 56, entry.payload_digest);
    write_u32(&mut out, 72, payload.len() as u32);
    write_u32(&mut out, 76, entry.payload_bytes);
    write_u64(&mut out, 80, entry.ts.earliest);
    write_u64(&mut out, 88, entry.ts.latest);
    write_u64(&mut out, 96, entry.key_hint);
    write_u64(&mut out, 104, entry.client_id);
    write_u64(&mut out, 112, entry.seq_no);
    write_u64(&mut out, 120, stamp.generation);

    let (kind_tag, v_old, v_new, learners) = match entry.kind {
        EntryKind::Data => (0u16, 0u16, 0u16, 0u16),
        EntryKind::NoOp => (1, 0, 0, 0),
        EntryKind::EndLease => (2, 0, 0, 0),
        EntryKind::EnterJoint(m) => (3, m.voters_old.raw(), m.voters_new.raw(), m.learner_bits()),
        EntryKind::LeaveJoint(m) => (4, m.voters_old.raw(), m.voters_new.raw(), m.learner_bits()),
    };
    write_u16(&mut out, 128, kind_tag);
    write_u16(&mut out, 130, v_old);
    write_u16(&mut out, 132, v_new);
    write_u16(&mut out, 134, learners);
    write_u32(&mut out, 136, stamp.sequence);
    write_u64(&mut out, 140, conflict.generation);
    write_u32(&mut out, 148, conflict.sequence);

    if let Some(dst) = out.get_mut(PREPARE_PREFIX_SIZE..PREPARE_PREFIX_SIZE + payload.len()) {
        dst.copy_from_slice(payload);
    }
    let crc = match out.get(..total - 4) {
        Some(body) => crc32c(body),
        None => 0,
    };
    write_u32(&mut out, total - 4, crc);
    out
}

/// Decodes and CRC32C-verifies a `wal_prepares` frame.
///
/// `raw` must be exactly one frame. Its length selects the layout: the current 152-byte
/// prefix, or the 140-byte prefix written by 0.1.1.
pub fn decode_prepare_frame(raw: &[u8]) -> Option<(EntryMeta, Vec<u8>, u64)> {
    if raw.len() < LEGACY_PREPARE_PREFIX_SIZE + 4 {
        return None;
    }
    if raw.get(..8) != Some(&MAGIC_PREP[..]) {
        return None;
    }
    let total = raw.len();
    let stored_crc = read_u32(raw, total - 4)?;
    let expected_crc = crc32c(raw.get(..total - 4)?);
    if stored_crc != expected_crc {
        return None;
    }
    let payload_len = read_u32(raw, 72)? as usize;
    let prefix_size = (total - 4).checked_sub(payload_len)?;
    if !PREPARE_PREFIX_SIZES.contains(&prefix_size) {
        return None;
    }

    let kind_tag = read_u16(raw, 128)?;
    let v_old = read_u16(raw, 130)?;
    let v_new = read_u16(raw, 132)?;
    let learners = read_u16(raw, 134)?;
    let kind = match kind_tag {
        0 => EntryKind::Data,
        1 => EntryKind::NoOp,
        2 => EntryKind::EndLease,
        3 => EntryKind::EnterJoint(Membership::from_bits(v_old, v_new, learners)),
        4 => EntryKind::LeaveJoint(Membership::from_bits(v_old, v_new, learners)),
        _ => return None,
    };

    let meta = EntryMeta {
        index: read_u64(raw, 8)?,
        term: read_u64(raw, 16)?,
        parent_hash: read_u128(raw, 24)?,
        entry_hash: read_u128(raw, 40)?,
        payload_digest: read_u128(raw, 56)?,
        payload_bytes: read_u32(raw, 76)?,
        ts: ClockInterval::bounded(read_u64(raw, 80)?, read_u64(raw, 88)?),
        key_hint: read_u64(raw, 96)?,
        client_id: read_u64(raw, 104)?,
        seq_no: read_u64(raw, 112)?,
        kind,
    };
    let segment_gen = read_u64(raw, 120)?;
    let payload = raw.get(prefix_size..prefix_size + payload_len)?.to_vec();
    Some((meta, payload, segment_gen))
}

fn write_u16(buf: &mut [u8], off: usize, v: u16) {
    if let Some(dst) = buf.get_mut(off..off + 2) {
        dst.copy_from_slice(&v.to_le_bytes());
    }
}

fn write_u32(buf: &mut [u8], off: usize, v: u32) {
    if let Some(dst) = buf.get_mut(off..off + 4) {
        dst.copy_from_slice(&v.to_le_bytes());
    }
}

fn write_u64(buf: &mut [u8], off: usize, v: u64) {
    if let Some(dst) = buf.get_mut(off..off + 8) {
        dst.copy_from_slice(&v.to_le_bytes());
    }
}

fn write_u128(buf: &mut [u8], off: usize, v: u128) {
    if let Some(dst) = buf.get_mut(off..off + 16) {
        dst.copy_from_slice(&v.to_le_bytes());
    }
}

fn read_u16(buf: &[u8], off: usize) -> Option<u16> {
    let mut b = [0u8; 2];
    b.copy_from_slice(buf.get(off..off + 2)?);
    Some(u16::from_le_bytes(b))
}

fn read_u32(buf: &[u8], off: usize) -> Option<u32> {
    let mut b = [0u8; 4];
    b.copy_from_slice(buf.get(off..off + 4)?);
    Some(u32::from_le_bytes(b))
}

fn read_u64(buf: &[u8], off: usize) -> Option<u64> {
    let mut b = [0u8; 8];
    b.copy_from_slice(buf.get(off..off + 8)?);
    Some(u64::from_le_bytes(b))
}

fn read_u128(buf: &[u8], off: usize) -> Option<u128> {
    let mut b = [0u8; 16];
    b.copy_from_slice(buf.get(off..off + 16)?);
    Some(u128::from_le_bytes(b))
}
