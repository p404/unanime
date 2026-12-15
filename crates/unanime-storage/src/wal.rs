//! 2-ring physically separated WAL (`wal_prepares` + `wal_headers`),
//! in-place segment recycling, proven torn-tail truncation, and view-mismatch
//! CTRL `.faulty` classification.
//!
//! Write order (strict):
//! 1. Write hash-chained frame (`EntryMeta` + payload + CRC32C) to `wal_prepares`.
//! 2. Write 128-byte redundant header to `wal_headers`.
//! 3. Sync `wal_prepares` then `wal_headers` via `sync_both_rings` (`sync_data()` per ring).

use std::collections::{BTreeMap, BTreeSet};

use unanime_kernel::{
    ClockInterval, Digest, EntryKind, EntryMeta, LogIndex, LogWindow, MAX_LOG_WINDOW, Membership,
    SnapshotAnchor, Term,
};

use crate::block_io::{BlockDevice, SECTOR_SIZE, StorageError};
use crate::checksum::{crc32c, payload_digest_128};

/// Fixed size of each redundant header slot in `wal_headers` (128 bytes).
pub const HEADER_SLOT_SIZE: usize = 128;

/// Fixed size of the prepare record envelope prefix in `wal_prepares` (140 bytes + payload + 4-byte CRC).
pub const PREPARE_PREFIX_SIZE: usize = 140;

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
    /// Highest valid `prepare_offset` end in `wal_prepares` (for next append cursor).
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
    /// Highest log index written in the current generation (used to tombstone overwritten suffixes).
    highest_written_index: LogIndex,
    /// Sticky poison set on `sync_data()` error: blocks further writes until `recover()`.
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
            highest_written_index: 0,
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
        if self.write_sequence == u32::MAX {
            self.segment_gen =
                self.segment_gen
                    .checked_add(1)
                    .ok_or(StorageError::MalformedRecord {
                        reason: "WAL write generation exhausted",
                    })?;
            self.write_sequence = 0;
        }
        self.write_sequence += 1;
        Ok(WriteStamp {
            generation: self.segment_gen,
            sequence: self.write_sequence,
        })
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

    /// Appends a single entry + payload in strict 2-ring order (`wal_prepares` first,
    /// `wal_headers` second) with explicit suffix-truncation control, followed by
    /// `sync_both_rings` (`sync_data()` per ring).
    pub fn append_and_sync_with_truncate(
        &mut self,
        entry: EntryMeta,
        payload: &[u8],
        truncate_suffix: bool,
    ) -> Result<u64, StorageError> {
        let off = self.stage_append_with_truncate(entry, payload, truncate_suffix)?;
        self.sync_both_rings()?;
        Ok(off)
    }

    /// Stages a batch of entries into `wal_prepares` first and `wal_headers` second,
    /// tombstoning any genuinely conflicting overwritten suffix above the batch tail,
    /// then flushes the batch with one `sync_data()` per ring via `sync_both_rings`.
    pub fn append_batch_and_sync(
        &mut self,
        batch: &[(EntryMeta, &[u8])],
    ) -> Result<(), StorageError> {
        self.append_batch_and_sync_with_truncate(batch, true)
    }

    /// Stages a batch of entries into `wal_prepares` first and `wal_headers` second with
    /// explicit `truncate_suffix` control (never writing suffix tombstones when
    /// `truncate_suffix == false`), then flushes with one `sync_data()` per ring.
    pub fn append_batch_and_sync_with_truncate(
        &mut self,
        batch: &[(EntryMeta, &[u8])],
        truncate_suffix: bool,
    ) -> Result<(), StorageError> {
        self.check_not_poisoned()?;
        let Some(batch_max_entry) = batch.iter().map(|&(e, _)| e).max_by_key(|e| e.index) else {
            return Ok(());
        };
        // Inspect existing Ring 2 headers BEFORE Pass 2 overwrites them: only tombstone
        // suffix slots when the caller authorizes truncation AND the write genuinely
        // conflicts with the existing suffix (never on duplicate AppendReq or CTRL repair!).
        let should_tombstone = truncate_suffix && self.needs_suffix_tombstone(batch_max_entry);
        // Pass 1: Write ALL prepare frames to Ring 1 FIRST!
        let mut staged_headers = Vec::with_capacity(batch.len());
        for &(entry, payload) in batch {
            staged_headers.push(self.stage_prepare(
                entry,
                payload,
                should_tombstone && entry.index == batch_max_entry.index,
            )?);
        }
        // Pass 2: Write ALL redundant headers to Ring 2 SECOND!
        for hdr in staged_headers {
            self.stage_header(hdr)?;
        }
        // P0-2 / Bug 4: Only tombstone tail slots on an authorized conflicting overwrite!
        if should_tombstone {
            self.stage_suffix_tombstones(batch_max_entry.index)?;
            self.highest_written_index = batch_max_entry.index;
        } else {
            self.highest_written_index = self.highest_written_index.max(batch_max_entry.index);
        }
        self.sync_both_rings()
    }

    /// Writes Ring 1 (`wal_prepares`) then Ring 2 (`wal_headers`) without syncing yet.
    /// Delegates to `stage_append_with_truncate(entry, payload, true)` for backwards compatibility.
    pub fn stage_append(&mut self, entry: EntryMeta, payload: &[u8]) -> Result<u64, StorageError> {
        self.stage_append_with_truncate(entry, payload, true)
    }

    /// Writes Ring 1 (`wal_prepares`) then Ring 2 (`wal_headers`) without syncing yet.
    ///
    /// When `truncate_suffix == false` (CTRL repair, idempotent duplicate `AppendReq`, or
    /// non-conflicting append), this never writes `FLAG_TRUNCATED` suffix tombstones even if
    /// headers above `entry.index` are unreadable. When `truncate_suffix == true`,
    /// stages `FLAG_TRUNCATED` tombstones if overwriting a conflicting prior suffix.
    pub fn stage_append_with_truncate(
        &mut self,
        entry: EntryMeta,
        payload: &[u8],
        truncate_suffix: bool,
    ) -> Result<u64, StorageError> {
        self.check_not_poisoned()?;
        let should_tombstone = truncate_suffix && self.needs_suffix_tombstone(entry);
        let hdr = self.stage_prepare(entry, payload, should_tombstone)?;
        self.stage_header(hdr)?;
        if should_tombstone {
            self.stage_suffix_tombstones(entry.index)?;
            self.highest_written_index = entry.index;
        } else {
            self.highest_written_index = self.highest_written_index.max(entry.index);
        }
        Ok(hdr.slot.prepare_offset)
    }

    fn stage_prepare(
        &mut self,
        entry: EntryMeta,
        payload: &[u8],
        truncate_suffix: bool,
    ) -> Result<HeaderRecord, StorageError> {
        let previous_conflict = self.read_header_record_at(entry.index).filter(|h| {
            (h.slot.flags & FLAG_CONFLICT_TRUNCATE_ABOVE) != 0
                && h.slot.term == entry.term
                && h.slot.entry_hash == entry.entry_hash
        });
        let stamp = self.allocate_write_stamp()?;
        let (offset, len, payload_crc) = self.write_prepare_frame(entry, payload, stamp)?;
        let mut flags = FLAG_VALID;
        let mut conflict = WriteStamp::default();
        if truncate_suffix {
            flags |= FLAG_CONFLICT_TRUNCATE_ABOVE;
            conflict = stamp;
        } else if let Some(previous) = previous_conflict {
            flags |= FLAG_CONFLICT_TRUNCATE_ABOVE;
            conflict = previous.conflict;
        }
        Ok(HeaderRecord {
            slot: WalHeaderSlot {
                index: entry.index,
                term: entry.term,
                entry_hash: entry.entry_hash,
                parent_hash: entry.parent_hash,
                prepare_offset: offset,
                prepare_len: len,
                payload_crc32c: payload_crc,
                segment_gen: stamp.generation,
                flags,
            },
            stamp,
            conflict,
        })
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

    /// Stages a CTRL `.faulty` slot repair into Ring 1 then Ring 2 without syncing yet.
    /// Never writes suffix tombstones even when neighboring headers are unreadable.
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
        if let Some(next) = self
            .read_header_at(entry.index.saturating_add(1))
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
    pub fn truncate_suffix_above(&mut self, keep_upto: LogIndex) -> Result<(), StorageError> {
        self.check_not_poisoned()?;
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
                .map(|p| (p.offset, p.len))
                .chain(
                    retired
                        .damaged
                        .values()
                        .flatten()
                        .map(|p| (p.offset, p.erase_len)),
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
            if let Err(e) = self.stage_suffix_tombstones(keep_upto) {
                self.sync_poisoned = true;
                return Err(e);
            }
            self.sync_both_rings()?;
            self.highest_written_index = keep_upto;
        }
        Ok(())
    }

    fn stage_suffix_tombstones(&mut self, keep_upto: LogIndex) -> Result<(), StorageError> {
        let stamp = self.allocate_write_stamp()?;
        // D-32: Bound tombstones strictly to `header_slots - 1` slots above `keep_upto` so
        // modulo header addressing NEVER wraps back onto and overwrites `keep_upto` itself!
        let max_tombstones = (self.header_slots as u64).saturating_sub(u64::from(keep_upto != 0));
        let limit = self
            .highest_written_index
            .min(keep_upto.saturating_add(max_tombstones));
        let mut idx = keep_upto.saturating_add(1);
        while idx <= limit {
            let prev_hdr = self.read_header_at(idx);
            let tomb = WalHeaderSlot {
                index: idx,
                term: 0,
                entry_hash: prev_hdr.map_or(0, |h| h.entry_hash),
                parent_hash: 0,
                prepare_offset: prev_hdr.map_or(0, |h| h.prepare_offset),
                prepare_len: prev_hdr.map_or(0, |h| h.prepare_len),
                payload_crc32c: 0,
                segment_gen: self.segment_gen,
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
        self.slot_locations.retain(|&i, _| i <= keep_upto);
        self.faulty_headers.retain(|&i| i <= keep_upto);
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

    /// Syncs Ring 1 (`wal_prepares`) followed by Ring 2 (`wal_headers`) via `sync_data()`.
    /// Poisons the WAL handle on any sync error until `recover()`.
    pub fn sync_both_rings(&mut self) -> Result<(), StorageError> {
        self.check_not_poisoned()?;
        if let Err(e) = self.prepares.sync_data() {
            self.sync_poisoned = true;
            return Err(e);
        }
        if let Err(e) = self.headers.sync_data() {
            self.sync_poisoned = true;
            return Err(e);
        }
        Ok(())
    }

    /// Repairs a CTRL `.faulty` slot with a peer-supplied hash-verified entry + payload,
    /// clearing `FLAG_FAULTY_INVALID` without truncating intact suffix entries above `entry.index`,
    /// and syncing both rings.
    pub fn repair_slot(&mut self, entry: EntryMeta, payload: &[u8]) -> Result<(), StorageError> {
        let _ = self.stage_repair(entry, payload)?;
        self.sync_both_rings()?;
        Ok(())
    }

    /// Writes an explicit CTRL `FLAG_FAULTY_INVALID` marker into `wal_headers` for `index`
    /// so a reboot never misclassifies the corrupt slot as a clean torn tail!
    pub fn mark_header_faulty(&mut self, index: LogIndex, term: Term) -> Result<(), StorageError> {
        self.check_not_poisoned()?;
        let hdr = WalHeaderSlot {
            index,
            term,
            entry_hash: 0,
            parent_hash: 0,
            prepare_offset: 0,
            prepare_len: 0,
            payload_crc32c: 0,
            segment_gen: self.segment_gen,
            flags: FLAG_FAULTY_INVALID,
        };
        let hdr_off = self.header_offset(index);
        let encoded = hdr.encode();
        self.write_headers_checked(hdr_off, &encoded)?;
        if let Err(e) = self.headers.sync_data() {
            self.sync_poisoned = true;
            return Err(e);
        }
        self.slot_locations.remove(&index);
        self.faulty_headers.insert(index);
        Ok(())
    }

    /// In-place segment recycling (`etcd#22442` compliant: retains `idx > upto_index`,
    /// zeroes evicted header slots in `wal_headers` and syncs `headers` so stale or
    /// CRC-corrupt headers from prior wraps cannot inflate `highest_seen_idx` on restart,
    /// bumps `segment_gen`, and never calls `unlink`!).
    pub fn recycle_upto(&mut self, upto_index: LogIndex) -> Result<u64, StorageError> {
        self.check_not_poisoned()?;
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

        self.slot_locations.retain(|&idx, _| idx > upto_index);
        self.faulty_headers.retain(|&idx| idx > upto_index);
        if let Some(next_gen) = self.segment_gen.checked_add(1) {
            self.segment_gen = next_gen;
            self.write_sequence = 0;
        }
        // When all entries are compacted, wrap the prepare ring cursor in-place cleanly!
        if self.slot_locations.is_empty() {
            self.next_prepare_offset = 0;
        }
        Ok(self.segment_gen)
    }

    /// Reads the intact payload for `index` from `wal_prepares`, verifying CRC32C.
    pub fn read_payload(&self, index: LogIndex) -> Result<Option<Vec<u8>>, StorageError> {
        let Some(&(off, len)) = self.slot_locations.get(&index) else {
            return Ok(None);
        };
        let mut raw = vec![0u8; len as usize];
        self.prepares.read_at(off, &mut raw)?;
        let Some((_meta, payload, _gen)) = decode_prepare_frame(&raw) else {
            return Err(StorageError::MalformedRecord {
                reason: "prepare CRC or header mismatch",
            });
        };
        Ok(Some(payload))
    }

    /// Recovers the 2-ring WAL from `anchor`, classifying EVERY slot under CTRL:
    /// - Enforces TigerBeetle's 5-condition `@TruncateTorn` rule for proven torn tails.
    /// - Enforces TigerBeetle PR `#2711` view-mismatch detection (`header.term != prepare.term` -> `.faulty`).
    /// - Enforces PR `#1951` hash-chain continuity across intact slots & `anchor`.
    /// - NEVER silently truncates a corrupt prefix or ambiguous slot!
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
        self.sync_poisoned = false;

        // Read the full live header window. A stamped header beyond a tombstone
        // can prove that the tombstone itself was returned by a stale sector read.
        let scan_limit = self.header_slots.min(MAX_LOG_WINDOW);
        let mut decoded_headers = Vec::with_capacity(scan_limit);
        let mut live_intervals = Vec::new();
        let mut highest_seen_idx = anchor.index;
        let mut last_valid_prepare_idx = anchor.index;
        let mut highest_prepare_end = 0;
        let mut cursor_stamp = WriteStamp::default();
        let mut header_fence: Option<WriteStamp> = None;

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
                let h = record.slot;
                if h.index == idx && h.flags & FLAG_TRUNCATED != 0 {
                    header_fence =
                        Some(header_fence.map_or(record.stamp, |fence| fence.max(record.stamp)));
                    HeaderScan::Truncated(record)
                } else if h.index == idx {
                    if header_fence.is_none_or(|fence| record.stamp.is_after(fence)) {
                        highest_seen_idx = idx;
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
                            live_intervals.push((h.prepare_offset, h.prepare_len));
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
            if matches!(scan, HeaderScan::CorruptHeader) && header_fence.is_none() {
                highest_seen_idx = idx;
            }
            decoded_headers.push((idx, scan));
        }

        // Read Ring 1 before accepting any Ring 2 header: a stale sector can point to
        // a perfectly intact older version of an entry.
        let catalog = self.scan_prepares(
            anchor.index,
            decoded_headers.last().map_or(anchor.index, |&(idx, _)| idx),
        );
        self.observe_write_stamp(catalog.latest);

        // Validate chain and term continuity, while preserving a verifiable suffix above a
        // damaged mid-log header. A genuine chain break still fences its entire lineage.
        let mut prev_hash = anchor.entry_hash;
        let mut prev_hash_known = true;
        let mut max_intact_term = anchor.term;
        let mut prev_conflict = None;
        let mut gap_fence: Option<WriteStamp> = None;
        let mut chain_broken_suffix = false;
        let mut truncated_stale_suffix = false;

        for (position, &(idx, scan)) in decoded_headers.iter().enumerate() {
            if idx > highest_seen_idx {
                break;
            }

            let mut pin = (0, 0);
            let mut next_conflict = None;
            if let HeaderScan::Valid(record) = scan {
                let h = record.slot;
                let conflict =
                    (h.flags & FLAG_CONFLICT_TRUNCATE_ABOVE != 0).then_some(record.conflict);
                let replacement = if is_valid_header_flags(h.flags) && !chain_broken_suffix {
                    catalog.replacement_for(
                        record,
                        prev_hash_known.then_some(prev_hash),
                        max_intact_term,
                        prev_conflict.max(gap_fence),
                    )
                } else {
                    Replacement::Unchanged
                };
                if let Replacement::Intact(candidate) = replacement {
                    let len = candidate.len as u32;
                    live_intervals.push((candidate.offset, len));
                    if candidate.stamp.is_after(cursor_stamp) {
                        highest_prepare_end = candidate.offset + candidate.len;
                        cursor_stamp = candidate.stamp;
                    }
                    // A repair may write this entry after its existing successors.
                    // Preserve an explicit conflict fence only for the same entry.
                    let replacement_conflict =
                        conflict.filter(|_| candidate.meta.entry_hash == h.entry_hash);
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
                        gap_fence = None;
                        continue;
                    }
                }

                // A competing newer prepare disqualifies the old header even if
                // the replacement could not be verified or healed.
                let use_header = matches!(replacement, Replacement::Unchanged);
                if use_header && h.flags & FLAG_FAULTY_INVALID != 0 {
                    if !chain_broken_suffix && h.term != 0 && h.entry_hash != 0 {
                        pin = (h.term, h.entry_hash);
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
                    let stale = idx > anchor.index.saturating_add(1)
                        && prev_hash_known
                        && (complete || prepare.is_none())
                        && (!term_ok || (prev_conflict.is_some() && !chain_ok));
                    if stale
                        && !later_replacement(
                            &decoded_headers,
                            position,
                            max_intact_term,
                            prev_conflict,
                        )
                    {
                        truncated_stale_suffix = true;
                        break;
                    }
                    let fenced = gap_fence
                        .is_some_and(|fence| fence.sequence != 0 && !record.stamp.is_after(fence));

                    if !stale && !fenced {
                        if prev_hash_known && !chain_ok {
                            chain_broken_suffix = true;
                        }
                        if views_match && chain_ok && term_ok && h.term != 0 && h.entry_hash != 0 {
                            pin = (h.term, h.entry_hash);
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
                            gap_fence = None;
                            continue;
                        }
                    }
                }
            }

            let (term, hash) = pin;
            if hash == 0 {
                gap_fence = prev_conflict.or(gap_fence);
            }
            push_faulty_placeholder(
                &mut log,
                faulty_placeholder(idx, term, prev_hash, hash),
                idx,
                local_boot_ts,
            )?;
            faulty_indices.push(idx);
            prev_hash = hash;
            prev_hash_known = hash != 0;
            max_intact_term = max_intact_term.max(term);
            prev_conflict = next_conflict;
        }

        // D-33: Advance past intact prepares whose tail headers are corrupt, so a later
        // repair does not write over them. Legacy writes still use adjacency and wrap.
        for &(idx, scan) in &decoded_headers {
            if idx <= last_valid_prepare_idx
                || idx > highest_seen_idx
                || !matches!(scan, HeaderScan::CorruptHeader)
            {
                continue;
            }
            let frame = catalog
                .by_index
                .get(&idx)
                .into_iter()
                .flatten()
                .filter(|p| {
                    !interval_overlaps_any(&live_intervals, p.offset, p.len)
                        && if p.stamp.sequence == 0 {
                            p.offset == highest_prepare_end || p.offset == 0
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
                live_intervals.push((p.offset, p.len as u32));
            }
        }

        if !truncated_stale_suffix && !chain_broken_suffix {
            let fence = prev_conflict.max(gap_fence);
            for &(idx, scan) in decoded_headers
                .iter()
                .filter(|(idx, _)| *idx > highest_seen_idx)
            {
                let tombstone = match scan {
                    HeaderScan::Blank | HeaderScan::PriorWrap => None,
                    HeaderScan::Truncated(record) => Some(record),
                    HeaderScan::Valid(_) | HeaderScan::CorruptHeader => break,
                };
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
                        && !interval_overlaps_any(&live_intervals, p.offset, p.len)
                });
                let linked = candidates.clone().filter(|p| {
                    p.meta.term >= max_intact_term
                        && (!prev_hash_known || p.meta.parent_hash == prev_hash)
                });
                let overlaps =
                    |p: &PrepareLocation| interval_overlaps_any(&live_intervals, p.offset, p.len);
                let Some(first) = linked.clone().find(|p| !overlaps(p)) else {
                    if max_inflight_writes > 0
                        && [highest_prepare_end, 0].into_iter().any(|offset| {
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
                if prev_hash_known
                    && !ambiguous
                    && first.meta.term != 0
                    && first.meta.entry_hash != 0
                    && let Some(p) = self.heal_prepare_header(first, None)
                {
                    log.push_new(p.meta, local_boot_ts).map_err(|_| {
                        StorageError::MalformedRecord {
                            reason: "adopted tail WAL entry rejected by LogWindow",
                        }
                    })?;
                    self.slot_locations
                        .insert(idx, (first.offset, first.len as u32));
                    live_intervals.push((first.offset, first.len as u32));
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

        self.faulty_headers.extend(faulty_indices.iter().copied());
        self.next_prepare_offset = highest_prepare_end;
        self.highest_written_index = log.last_index();

        Ok(WalRecoveryReport {
            log,
            payloads,
            truncated_torn_tail,
            faulty_indices,
            next_prepare_offset: highest_prepare_end,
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
        self.headers
            .write_at(self.header_offset(header.index), &raw)
            .ok()?;
        self.headers.sync_data().ok()?;
        Some(p)
    }

    fn prepare_prefix(&self, offset: u64) -> Option<PreparePrefix> {
        let mut raw = [0u8; PREPARE_PREFIX_SIZE];
        self.prepares.read_at(offset, &mut raw).ok()?;
        if raw.get(..8) != Some(&MAGIC_PREP[..]) {
            return None;
        }
        Some(PreparePrefix {
            offset,
            index: read_u64(&raw, 8)?,
            len: u64::from(read_u32(&raw, 72)?) + (PREPARE_PREFIX_SIZE + 4) as u64,
            stamp: WriteStamp {
                generation: read_u64(&raw, 120)?,
                sequence: read_u32(&raw, 136)?,
            },
        })
    }

    fn read_prepare(&self, offset: u64, len: u64) -> Option<PrepareFrame> {
        self.read_prepare_checked(offset, len).ok().flatten()
    }

    fn read_prepare_checked(
        &self,
        offset: u64,
        len: u64,
    ) -> Result<Option<PrepareFrame>, StorageError> {
        if len < (PREPARE_PREFIX_SIZE + 4) as u64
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
        Ok(Some(PrepareFrame {
            meta,
            payload,
            stamp: WriteStamp {
                generation,
                sequence,
            },
        }))
    }

    fn scan_prepares(&self, after: LogIndex, through: LogIndex) -> PrepareCatalog {
        const CHUNK: usize = 64 * 1024;
        const OVERLAP: usize = MAGIC_PREP.len() - 1;

        let mut catalog = PrepareCatalog {
            by_index: BTreeMap::new(),
            damaged: BTreeMap::new(),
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
                    if cap - offset >= PREPARE_PREFIX_SIZE as u64 {
                        catalog.complete = false;
                    }
                    continue;
                };
                if let Some(frame) = self.read_prepare(offset, prefix.len) {
                    catalog.latest = catalog.latest.max(frame.stamp);
                    if frame.meta.index > after && frame.meta.index <= through {
                        if frame.digest_ok() {
                            catalog.by_index.entry(frame.meta.index).or_default().push(
                                PrepareLocation {
                                    meta: frame.meta,
                                    stamp: frame.stamp,
                                    offset,
                                    len: prefix.len,
                                },
                            );
                        } else {
                            catalog.record_damage(&prefix, prefix.len);
                        }
                    }
                    // Skip payload bytes, which may themselves contain encoded WAL data.
                    pos += prefix.len as usize - 1;
                } else if prefix.index > after && prefix.index <= through {
                    catalog.record_damage(&prefix, MAGIC_PREP.len() as u64);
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
        live_intervals: &[(u64, u32)],
    ) -> bool {
        let min_len = (PREPARE_PREFIX_SIZE + 4) as u64;
        offset.saturating_add(min_len) <= self.prepares.len()
            && !interval_overlaps_any(live_intervals, offset, min_len)
            && self.prepare_prefix(offset).is_some_and(|prefix| {
                prefix.index == index
                    && survives_fence(prefix.stamp, fence)
                    && tombstone.is_none_or(|t| t.stamp.sequence == 0 || prefix.stamp > t.stamp)
                    && !interval_overlaps_any(live_intervals, offset, prefix.len)
                    && matches!(self.read_prepare_checked(offset, prefix.len), Ok(None))
            })
    }

    fn overlaps_live_slot(&self, start: u64, len: u64) -> bool {
        let end = start.saturating_add(len);
        self.slot_locations.values().any(|&(live_off, live_len)| {
            let live_end = live_off.saturating_add(live_len as u64);
            start < live_end && live_off < end
        })
    }

    fn allocate_prepare_offset(&self, frame_len: u64, cap: u64) -> Option<u64> {
        let tail = self.next_prepare_offset;
        if tail.saturating_add(frame_len) <= cap && !self.overlaps_live_slot(tail, frame_len) {
            return Some(tail);
        }
        if frame_len <= cap && !self.overlaps_live_slot(0, frame_len) {
            return Some(0);
        }
        None
    }

    /*
     * `write_prepare_frame` rejects (`MalformedRecord`) any payload whose byte length
     * disagrees with `entry.payload_bytes` or (for non-empty payloads) whose 128-bit digest
     * disagrees with `entry.payload_digest` before writing to Ring 1.
     */
    fn write_prepare_frame(
        &mut self,
        entry: EntryMeta,
        payload: &[u8],
        stamp: WriteStamp,
    ) -> Result<(u64, u32, u32), StorageError> {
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
        let frame = encode_prepare_frame_with_stamp(entry, payload, stamp);
        let frame_len = frame.len() as u64;
        let off = self
            .allocate_prepare_offset(frame_len, self.prepares.len())
            .ok_or(StorageError::WalCapacityExceeded)?;
        self.write_prepares_checked(off, &frame)?;
        self.next_prepare_offset = off.saturating_add(frame_len);
        self.slot_locations
            .insert(entry.index, (off, frame.len() as u32));
        Ok((off, frame.len() as u32, crc32c(payload)))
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
    len: u64,
    stamp: WriteStamp,
}

struct PrepareFrame {
    meta: EntryMeta,
    payload: Vec<u8>,
    stamp: WriteStamp,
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
    offset: u64,
    len: u64,
}

struct PrepareCatalog {
    by_index: BTreeMap<LogIndex, Vec<PrepareLocation>>,
    damaged: BTreeMap<LogIndex, Vec<PrepareDamage>>,
    latest: WriteStamp,
    complete: bool,
}

struct PrepareDamage {
    offset: u64,
    stamp: WriteStamp,
    len: u64,
    erase_len: u64,
}

enum Replacement<'a> {
    Unchanged,
    Intact(&'a PrepareLocation),
    Ambiguous,
}

impl PrepareCatalog {
    fn record_damage(&mut self, prefix: &PreparePrefix, erase_len: u64) {
        self.damaged
            .entry(prefix.index)
            .or_default()
            .push(PrepareDamage {
                offset: prefix.offset,
                stamp: prefix.stamp,
                len: prefix.len,
                erase_len,
            });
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

fn interval_overlaps_any(intervals: &[(u64, u32)], start: u64, len: u64) -> bool {
    let end = start.saturating_add(len);
    intervals.iter().any(|&(live_off, live_len)| {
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
    )
}

fn encode_prepare_frame_with_stamp(entry: EntryMeta, payload: &[u8], stamp: WriteStamp) -> Vec<u8> {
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
pub fn decode_prepare_frame(raw: &[u8]) -> Option<(EntryMeta, Vec<u8>, u64)> {
    if raw.len() < PREPARE_PREFIX_SIZE + 4 {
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
    if PREPARE_PREFIX_SIZE + payload_len + 4 != total {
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
    let payload = raw
        .get(PREPARE_PREFIX_SIZE..PREPARE_PREFIX_SIZE + payload_len)?
        .to_vec();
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
