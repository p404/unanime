//! Replicated superblock storage inspired by TigerBeetle.
//!
//! Each sector holds the same logical record and its own copy tag. Writes sync
//! one sector at a time and require four verified copies. Recovery selects the
//! highest generation with at least two distinct matching tags, checks adjacent
//! generations, and restores at least three correctly tagged copies. This leaves
//! an open quorum after the loss of one more sector.

use std::collections::{BTreeMap, BTreeSet};

use unanime_kernel::{
    ClockInterval, DedupEntry, DedupRing, Digest, MAX_DEDUP_ENTRIES, Membership, NodeId, NodeSet,
    SnapshotAnchor, Term,
};

use crate::block_io::{BlockDevice, SECTOR_SIZE, StorageError};
use crate::checksum::{crc32c, payload_digest_128};

/// Number of sectors reserved for redundant superblock copies.
pub const SUPERBLOCK_COPIES: usize = 5;

/// Space in bytes required for all superblock copies.
pub const SUPERBLOCK_TOTAL_BYTES: usize = SUPERBLOCK_COPIES * SECTOR_SIZE;

/// Minimum number of verified sectors required for a write.
pub const SUPERBLOCK_WRITE_QUORUM: usize = 4;

/// Minimum number of distinct matching copy tags required to select a record.
pub const SUPERBLOCK_OPEN_QUORUM: usize = 2;

/// Minimum number of correctly tagged copies required by [`SuperblockStore::open`].
pub const SUPERBLOCK_OPEN_REPAIR_QUORUM: usize = 3;

const SB_MAGIC: [u8; 8] = *b"UNANIMSB";
const SB_VERSION: u16 = 1;
/// Offset of the two-byte copy tag, zeroed for checksum and hash calculations.
const COPY_FIELD_OFFSET: usize = 10;
/// Byte offset of the 4-byte `DedupRing` header (`[len: u8, cursor: u8, reserved: u16]`).
const DEDUP_OFFSET: usize = 160;
/// Byte offset of the fixed `MAX_DEDUP_ENTRIES` (64 × 24 = 1,536 B) dedup entry array.
const DEDUP_ENTRIES_OFFSET: usize = DEDUP_OFFSET + 4;
/// Serialized size of one `(client_id, seq_no, applied_index)` dedup entry in bytes.
const DEDUP_ENTRY_BYTES: usize = 24;
/// Byte offset of the embedded 128-bit `self_hash` covering `[0..SELF_HASH_OFFSET]`.
const SELF_HASH_OFFSET: usize = DEDUP_ENTRIES_OFFSET + MAX_DEDUP_ENTRIES * DEDUP_ENTRY_BYTES;
/// Size of the serialized record, including the deduplication ring and CRC32C.
/// The rest of the sector is zero padding.
pub const SUPERBLOCK_RECORD_BYTES: usize = SELF_HASH_OFFSET + 24;
const RECORD_BYTES: usize = SUPERBLOCK_RECORD_BYTES;

const _: () = assert!(SUPERBLOCK_RECORD_BYTES <= SECTOR_SIZE);
const _: () = assert!(SECTOR_SIZE - SUPERBLOCK_RECORD_BYTES >= 1800);

/// Consensus metadata shared by all copies of a generation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SuperblockRecord {
    /// Monotonic superblock generation (`0` = formatted bootstrap, increments by 1).
    pub sequence: u64,
    /// `self_hash` of the immediate predecessor superblock (`0` for `sequence == 0`).
    pub parent_hash: Digest,
    /// Durable consensus term.
    pub term: Term,
    /// Durable vote in `term` (`0` = None).
    pub voted_for: NodeId,
    /// Fortified leader ID, or zero if no leader is fortified.
    pub fortified_lead: NodeId,
    /// Store epoch associated with the fortified leader.
    pub fortified_lead_epoch: u64,
    /// Active WAL segment recycling generation (monotonic across recycles).
    pub segment_gen: u64,
    /// Snapshot boundary with membership, timestamps, and client deduplication state.
    pub snapshot_anchor: SnapshotAnchor,
}

impl SuperblockRecord {
    /// Creates the initial `sequence = 0` superblock for a fresh cluster bootstrap.
    pub const fn bootstrap(initial_voters: NodeSet) -> Self {
        Self {
            sequence: 0,
            parent_hash: 0,
            term: 0,
            voted_for: 0,
            fortified_lead: 0,
            fortified_lead_epoch: 0,
            segment_gen: 1,
            snapshot_anchor: SnapshotAnchor {
                index: 0,
                term: 0,
                entry_hash: 0,
                parent_hash: 0,
                state_checksum: 0,
                last_included_ts: ClockInterval::exact(0),
                max_compacted_ts_latest: 0,
                membership: Membership::simple(initial_voters),
                dedup_ring: unanime_kernel::DedupRing::new(),
            },
        }
    }

    /// Derives the next generation, linking its parent hash to this record.
    pub fn next_update(&self) -> Self {
        Self {
            sequence: self.sequence.saturating_add(1),
            parent_hash: self.self_hash(),
            ..*self
        }
    }

    /// Returns the hash used by the next generation to identify its parent.
    pub fn self_hash(&self) -> Digest {
        let mut buf = [0u8; RECORD_BYTES];
        self.encode_body_zero_copy(&mut buf);
        // The hash includes the embedded digest and excludes the trailing CRC32C.
        match buf.get(..RECORD_BYTES - 4) {
            Some(body) => payload_digest_128(body),
            None => 0,
        }
    }

    /// Encodes a record in a zero-padded sector. The copy tag occupies bytes
    /// `10..12` and is zero during CRC32C calculation.
    pub fn encode_sector(&self, copy: u16, sector: &mut [u8; SECTOR_SIZE]) {
        sector.fill(0);
        let mut raw = [0u8; RECORD_BYTES];
        self.encode_body_zero_copy(&mut raw);
        let crc = crc32c_excluding_copy(&raw);
        write_u16(&mut raw, COPY_FIELD_OFFSET, copy);
        write_u32(&mut raw, RECORD_BYTES - 4, crc);
        if let Some(dst) = sector.get_mut(..RECORD_BYTES) {
            dst.copy_from_slice(&raw);
        }
    }

    /// Returns the record and stored copy tag after checking the format, tag
    /// range, CRC32C, embedded digest, and deduplication ring.
    pub fn decode_sector(sector: &[u8; SECTOR_SIZE]) -> Option<(Self, u16)> {
        let raw = sector.get(..RECORD_BYTES)?;
        if raw.get(..8) != Some(&SB_MAGIC[..]) {
            return None;
        }
        let version = read_u16(raw, 8)?;
        if version != SB_VERSION {
            return None;
        }
        let stored_copy = read_u16(raw, COPY_FIELD_OFFSET)?;
        if (stored_copy as usize) >= SUPERBLOCK_COPIES {
            return None;
        }
        let stored_crc = read_u32(raw, RECORD_BYTES - 4)?;
        let expected_crc = crc32c_excluding_copy(raw);
        if stored_crc != expected_crc {
            return None;
        }

        let sequence = read_u64(raw, 12)?;
        let parent_hash = read_u128(raw, 20)?;
        let term = read_u64(raw, 36)?;
        let voted_for = read_u16(raw, 44)?;
        let fortified_lead = read_u16(raw, 46)?;
        let fortified_lead_epoch = read_u64(raw, 48)?;
        let segment_gen = read_u64(raw, 56)?;

        let snap_index = read_u64(raw, 64)?;
        let snap_term = read_u64(raw, 72)?;
        let snap_entry_hash = read_u128(raw, 80)?;
        let snap_parent_hash = read_u128(raw, 96)?;
        let snap_state_checksum = read_u128(raw, 112)?;
        let snap_ts_earliest = read_u64(raw, 128)?;
        let snap_ts_latest = read_u64(raw, 136)?;
        let snap_max_compacted = read_u64(raw, 144)?;
        let membership = Membership::from_bits(
            read_u16(raw, 152)?,
            read_u16(raw, 154)?,
            read_u16(raw, 156)?,
        );
        if read_u16(raw, 158)? != 0 {
            return None;
        }

        // Until the ring fills, the next insertion point must equal its length.
        let dedup_len = usize::from(*raw.get(DEDUP_OFFSET)?);
        let dedup_cursor = usize::from(*raw.get(DEDUP_OFFSET + 1)?);
        if read_u16(raw, DEDUP_OFFSET + 2)? != 0 {
            return None;
        }
        if dedup_len > MAX_DEDUP_ENTRIES
            || dedup_cursor >= MAX_DEDUP_ENTRIES
            || (dedup_len < MAX_DEDUP_ENTRIES && dedup_cursor != dedup_len)
        {
            return None;
        }
        let mut dedup_entries = [DedupEntry::ZERO; MAX_DEDUP_ENTRIES];
        for (idx, slot) in dedup_entries.iter_mut().enumerate().take(dedup_len) {
            let base = DEDUP_ENTRIES_OFFSET + idx * DEDUP_ENTRY_BYTES;
            *slot = DedupEntry {
                client_id: read_u64(raw, base)?,
                seq_no: read_u64(raw, base + 8)?,
                applied_index: read_u64(raw, base + 16)?,
            };
        }
        let inactive_start = DEDUP_ENTRIES_OFFSET + dedup_len * DEDUP_ENTRY_BYTES;
        if raw
            .get(inactive_start..SELF_HASH_OFFSET)?
            .iter()
            .any(|&b| b != 0)
        {
            return None;
        }
        let dedup_ring = DedupRing::from_parts(dedup_entries, dedup_len, dedup_cursor)?;

        let stored_self_hash = read_u128(raw, SELF_HASH_OFFSET)?;
        if read_u32(raw, SELF_HASH_OFFSET + 16)? != 0 {
            return None;
        }

        let rec = Self {
            sequence,
            parent_hash,
            term,
            voted_for,
            fortified_lead,
            fortified_lead_epoch,
            segment_gen,
            snapshot_anchor: SnapshotAnchor {
                index: snap_index,
                term: snap_term,
                entry_hash: snap_entry_hash,
                parent_hash: snap_parent_hash,
                state_checksum: snap_state_checksum,
                last_included_ts: ClockInterval::bounded(snap_ts_earliest, snap_ts_latest),
                max_compacted_ts_latest: snap_max_compacted,
                membership,
                dedup_ring,
            },
        };

        // Check the digest of the canonical fields independently of the sector CRC.
        let computed = rec.self_hash_without_embedded();
        if stored_self_hash != computed {
            return None;
        }
        Some((rec, stored_copy))
    }

    fn self_hash_without_embedded(&self) -> Digest {
        let mut buf = [0u8; RECORD_BYTES];
        self.encode_fields_up_to_self_hash(&mut buf);
        match buf.get(..SELF_HASH_OFFSET) {
            Some(prefix) => payload_digest_128(prefix),
            None => 0,
        }
    }

    fn encode_fields_up_to_self_hash(&self, out: &mut [u8; RECORD_BYTES]) {
        if let Some(m) = out.get_mut(..8) {
            m.copy_from_slice(&SB_MAGIC);
        }
        write_u16(out, 8, SB_VERSION);
        write_u16(out, COPY_FIELD_OFFSET, 0); // always 0 during hash/CRC calculation
        write_u64(out, 12, self.sequence);
        write_u128(out, 20, self.parent_hash);
        write_u64(out, 36, self.term);
        write_u16(out, 44, self.voted_for);
        write_u16(out, 46, self.fortified_lead);
        write_u64(out, 48, self.fortified_lead_epoch);
        write_u64(out, 56, self.segment_gen);

        let a = &self.snapshot_anchor;
        write_u64(out, 64, a.index);
        write_u64(out, 72, a.term);
        write_u128(out, 80, a.entry_hash);
        write_u128(out, 96, a.parent_hash);
        write_u128(out, 112, a.state_checksum);
        write_u64(out, 128, a.last_included_ts.earliest);
        write_u64(out, 136, a.last_included_ts.latest);
        write_u64(out, 144, a.max_compacted_ts_latest);
        write_u16(out, 152, a.membership.voters_old.raw());
        write_u16(out, 154, a.membership.voters_new.raw());
        write_u16(out, 156, a.membership.learner_bits());
        write_u16(out, 158, 0);

        let dedup_len = a.dedup_ring.len().min(MAX_DEDUP_ENTRIES);
        let dedup_cursor = if dedup_len == MAX_DEDUP_ENTRIES {
            a.dedup_ring.cursor() % MAX_DEDUP_ENTRIES
        } else {
            dedup_len
        };
        if let Some(b) = out.get_mut(DEDUP_OFFSET) {
            *b = dedup_len as u8;
        }
        if let Some(b) = out.get_mut(DEDUP_OFFSET + 1) {
            *b = dedup_cursor as u8;
        }
        write_u16(out, DEDUP_OFFSET + 2, 0);
        let entries = a.dedup_ring.entries();
        for (idx, e) in entries.iter().enumerate().take(dedup_len) {
            let base = DEDUP_ENTRIES_OFFSET + idx * DEDUP_ENTRY_BYTES;
            write_u64(out, base, e.client_id);
            write_u64(out, base + 8, e.seq_no);
            write_u64(out, base + 16, e.applied_index);
        }
    }

    fn encode_body_zero_copy(&self, out: &mut [u8; RECORD_BYTES]) {
        self.encode_fields_up_to_self_hash(out);
        let h = self.self_hash_without_embedded();
        write_u128(out, SELF_HASH_OFFSET, h);
        write_u32(out, SELF_HASH_OFFSET + 16, 0);
    }
}

/// Bitmask covering all `SUPERBLOCK_COPIES` physical slots (`0b1_1111`).
const ALL_COPIES_MASK: u8 = (1u8 << SUPERBLOCK_COPIES) - 1;

/// Identifies damaged or stale physical superblock copies needing serial repair.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RepairPlan {
    /// Bitmask of copy indices `0..SUPERBLOCK_COPIES` that need rewriting from the winning record.
    pub damaged_mask: u8,
}

impl RepairPlan {
    /// Returns whether all sectors contain the selected record with the expected tags.
    pub const fn is_clean(&self) -> bool {
        self.damaged_mask == 0
    }

    /// Returns whether the sector at `copy` needs repair.
    pub const fn needs_repair(&self, copy: usize) -> bool {
        copy < SUPERBLOCK_COPIES && (self.damaged_mask & (1u8 << copy)) != 0
    }
}

/// Maintains redundant copies of one superblock record on a [`BlockDevice`].
pub struct SuperblockStore<D: BlockDevice> {
    dev: D,
    current: SuperblockRecord,
    /// Sectors awaiting repair before the next generation can be written.
    unrepaired_mask: u8,
    /// After a failed update, reopen to determine which generation survived.
    /// Retrying a different record at the same sequence could create a fork.
    poisoned: bool,
}

impl<D: BlockDevice> SuperblockStore<D> {
    /// Writes `initial` to a fresh device, verifies a write quorum, and syncs
    /// its parent directory.
    pub fn format(mut dev: D, initial: SuperblockRecord) -> Result<Self, StorageError> {
        let verified_tags = write_and_verify_quorum(&mut dev, &initial)?;
        dev.sync_parent_dir()?;
        Ok(Self {
            dev,
            current: initial,
            unrepaired_mask: ALL_COPIES_MASK ^ verified_tags,
            poisoned: false,
        })
    }

    /// Selects the newest generation with an open quorum and checks for forks
    /// and inconsistent parent hashes. Repairs enough sectors to leave at least
    /// three correctly tagged copies, then returns a plan for any remaining repairs.
    pub fn open(mut dev: D) -> Result<(Self, RepairPlan), StorageError> {
        let mut decoded: [Option<(SuperblockRecord, u16)>; SUPERBLOCK_COPIES] =
            [None; SUPERBLOCK_COPIES];
        let mut hashes: [Option<Digest>; SUPERBLOCK_COPIES] = [None; SUPERBLOCK_COPIES];
        let mut sector = [0u8; SECTOR_SIZE];

        for copy_idx in 0..SUPERBLOCK_COPIES {
            let offset = (copy_idx * SECTOR_SIZE) as u64;
            if dev.read_at(offset, &mut sector).is_ok()
                && let Some((rec, stored_copy)) = SuperblockRecord::decode_sector(&sector)
            {
                let h = rec.self_hash();
                if let Some(slot) = decoded.get_mut(copy_idx) {
                    *slot = Some((rec, stored_copy));
                }
                if let Some(hslot) = hashes.get_mut(copy_idx) {
                    *hslot = Some(h);
                }
            }
        }

        // Count each tag once per record, even when several sectors return the same
        // copy. Competing quorums at the same sequence indicate a fork.
        let mut winner_opt: Option<(SuperblockRecord, Digest, usize)> = None;
        let mut max_distinct_seen = 0usize;

        for (i, slot) in decoded.iter().enumerate() {
            let (Some((rec, _)), Some(h)) = (slot, hashes.get(i).copied().flatten()) else {
                continue;
            };
            let mut tag_mask: u8 = 0;
            for (j, other) in decoded.iter().enumerate() {
                if let (Some((orec, otag)), Some(oh)) = (other, hashes.get(j).copied().flatten())
                    && orec.sequence == rec.sequence
                    && oh == h
                {
                    tag_mask |= 1u8 << otag;
                }
            }
            let distinct = tag_mask.count_ones() as usize;
            if distinct > max_distinct_seen {
                max_distinct_seen = distinct;
            }
            if distinct >= SUPERBLOCK_OPEN_QUORUM {
                match winner_opt {
                    None => winner_opt = Some((*rec, h, distinct)),
                    Some((w, wh, _)) => {
                        if rec.sequence == w.sequence && h != wh {
                            return Err(StorageError::SuperblockFork {
                                sequence: rec.sequence,
                            });
                        }
                        if rec.sequence > w.sequence {
                            winner_opt = Some((*rec, h, distinct));
                        }
                    }
                }
            }
        }

        let Some((winner, winner_hash, winner_distinct)) = winner_opt else {
            return Err(StorageError::SuperblockOpenQuorumLost {
                valid: max_distinct_seen,
                required: SUPERBLOCK_OPEN_QUORUM,
            });
        };

        // Check adjacent generations and flag every sector that needs rewriting.
        // One stray record can remain on a failed sector. A child with the wrong
        // parent requires at least three matching copies of the selected record.
        let mut damaged_mask = 0u8;
        let mut audited_non_winners = BTreeSet::new();
        let mut child_tags: BTreeMap<Digest, u8> = BTreeMap::new();
        let mut stray_anomaly_count = 0usize;
        let mut first_anomaly_err: Option<StorageError> = None;

        for copy_idx in 0..SUPERBLOCK_COPIES {
            let bit = 1u8 << copy_idx;
            match (
                decoded.get(copy_idx).copied().flatten(),
                hashes.get(copy_idx).copied().flatten(),
            ) {
                (Some((rec, stored_copy)), Some(h)) => {
                    if rec.sequence == winner.sequence && h == winner_hash {
                        if (stored_copy as usize) != copy_idx {
                            damaged_mask |= bit;
                        }
                        continue;
                    }

                    damaged_mask |= bit;
                    // Repair each affected sector, counting duplicate reads of
                    // one record and tag only once when checking conflicts.
                    if !audited_non_winners.insert((h, stored_copy)) {
                        continue;
                    }

                    // An interrupted update can leave only the next generation ahead.
                    if rec.sequence > winner.sequence.saturating_add(1) {
                        return Err(StorageError::SuperblockParentMismatch {
                            sequence: rec.sequence,
                        });
                    }

                    if rec.sequence == winner.sequence {
                        stray_anomaly_count += 1;
                        if first_anomaly_err.is_none() {
                            first_anomaly_err = Some(StorageError::SuperblockFork {
                                sequence: rec.sequence,
                            });
                        }
                        continue;
                    }

                    if rec.sequence == winner.sequence.saturating_add(1) {
                        if rec.parent_hash != winner_hash {
                            if winner_distinct < SUPERBLOCK_OPEN_REPAIR_QUORUM {
                                return Err(StorageError::SuperblockParentMismatch {
                                    sequence: rec.sequence,
                                });
                            }
                            stray_anomaly_count += 1;
                            if first_anomaly_err.is_none() {
                                first_anomaly_err = Some(StorageError::SuperblockParentMismatch {
                                    sequence: rec.sequence,
                                });
                            }
                        } else {
                            *child_tags.entry(h).or_default() |= 1u8 << stored_copy;
                        }
                        continue;
                    }

                    if rec.sequence.saturating_add(1) == winner.sequence && h != winner.parent_hash
                    {
                        stray_anomaly_count += 1;
                        if first_anomaly_err.is_none() {
                            first_anomaly_err = Some(StorageError::SuperblockParentMismatch {
                                sequence: winner.sequence,
                            });
                        }
                    }
                }
                _ => {
                    damaged_mask |= bit;
                }
            }
        }

        // One child branch can remain after an interrupted update. Count distinct
        // copy tags on all competing branches as conflicts.
        let child_support = child_tags.values().map(|mask| mask.count_ones() as usize);
        let competing_children =
            child_support.clone().sum::<usize>() - child_support.max().unwrap_or(0);
        stray_anomaly_count += competing_children;
        if competing_children > 0 && first_anomaly_err.is_none() {
            first_anomaly_err = Some(StorageError::SuperblockFork {
                sequence: winner.sequence.saturating_add(1),
            });
        }
        if stray_anomaly_count > 1
            && let Some(err) = first_anomaly_err
        {
            return Err(err);
        }

        // Restore enough correctly tagged copies to survive another sector loss.
        // Prioritize sectors without the selected payload to preserve readable copies.
        let mut intact_count = (!damaged_mask & ALL_COPIES_MASK).count_ones() as usize;
        if intact_count < SUPERBLOCK_OPEN_REPAIR_QUORUM {
            for repair_misdirected_winner in [false, true] {
                for copy_idx in 0..SUPERBLOCK_COPIES {
                    if intact_count >= SUPERBLOCK_OPEN_REPAIR_QUORUM {
                        break;
                    }
                    let bit = 1u8 << copy_idx;
                    if (damaged_mask & bit) == 0 {
                        continue;
                    }
                    let holds_winner_payload = matches!(
                        (
                            decoded.get(copy_idx).copied().flatten(),
                            hashes.get(copy_idx).copied().flatten()
                        ),
                        (Some((rec, _)), Some(h))
                            if rec.sequence == winner.sequence && h == winner_hash
                    );
                    if holds_winner_payload != repair_misdirected_winner {
                        continue;
                    }
                    winner.encode_sector(copy_idx as u16, &mut sector);
                    let offset = (copy_idx * SECTOR_SIZE) as u64;
                    if dev.write_at(offset, &sector).is_ok() {
                        dev.sync_data()?;
                        if verify_copy_on_disk(&dev, copy_idx, &winner, winner_hash) {
                            damaged_mask &= !bit;
                            intact_count += 1;
                        }
                    }
                }
            }
            if intact_count < SUPERBLOCK_OPEN_REPAIR_QUORUM {
                return Err(StorageError::SuperblockWriteQuorumLost {
                    verified: intact_count,
                    required: SUPERBLOCK_OPEN_REPAIR_QUORUM,
                });
            }
        }

        Ok((
            Self {
                dev,
                current: winner,
                unrepaired_mask: damaged_mask,
                poisoned: false,
            },
            RepairPlan { damaged_mask },
        ))
    }

    /// Returns the currently durable superblock record.
    pub const fn current(&self) -> SuperblockRecord {
        self.current
    }

    /// True if a prior write/sync failure poisoned this handle (reopen required).
    pub const fn is_poisoned(&self) -> bool {
        self.poisoned
    }

    /// Commits `next` after restoring the current write quorum. Its sequence and
    /// parent hash must match the values derived by [`SuperblockRecord::next_update`].
    ///
    /// The current record advances only after four distinct copies pass read-back
    /// verification. A sync error or failed write quorum poisons the handle.
    /// Reopen the store before attempting another update.
    pub fn commit_update(&mut self, next: SuperblockRecord) -> Result<(), StorageError> {
        if self.poisoned {
            return Err(StorageError::SuperblockWriteQuorumLost {
                verified: 0,
                required: SUPERBLOCK_WRITE_QUORUM,
            });
        }
        if next.sequence != self.current.sequence.saturating_add(1)
            || next.parent_hash != self.current.self_hash()
        {
            return Err(StorageError::SuperblockParentMismatch {
                sequence: next.sequence,
            });
        }
        // Restore the current generation before overwriting any of its sectors.
        if self.unrepaired_mask != 0 {
            self.repair_current_before_advance()?;
        }
        match write_and_verify_quorum(&mut self.dev, &next) {
            Ok(verified_tags) => {
                self.current = next;
                self.unrepaired_mask = ALL_COPIES_MASK ^ verified_tags;
                Ok(())
            }
            Err(e) => {
                self.poisoned = true;
                Err(e)
            }
        }
    }

    /// Rewrites the sectors in `plan` in copy order, syncing and reading back
    /// successful writes. A nonempty repair requires four intact copies and can
    /// therefore succeed with one unavailable sector.
    pub fn repair(&mut self, plan: RepairPlan) -> Result<(), StorageError> {
        if self.poisoned {
            return Err(StorageError::SuperblockWriteQuorumLost {
                verified: 0,
                required: SUPERBLOCK_WRITE_QUORUM,
            });
        }
        if plan.is_clean() {
            return Ok(());
        }
        let expected_hash = self.current.self_hash();
        let mut sector = [0u8; SECTOR_SIZE];
        for copy_idx in 0..SUPERBLOCK_COPIES {
            if plan.needs_repair(copy_idx) {
                self.current.encode_sector(copy_idx as u16, &mut sector);
                let offset = (copy_idx * SECTOR_SIZE) as u64;
                if self.dev.write_at(offset, &sector).is_ok() {
                    if let Err(e) = self.dev.sync_data() {
                        self.poisoned = true;
                        return Err(e);
                    }
                    if verify_copy_on_disk(&self.dev, copy_idx, &self.current, expected_hash) {
                        self.unrepaired_mask &= !(1u8 << copy_idx);
                    }
                }
            }
        }
        let intact = (!self.unrepaired_mask & ALL_COPIES_MASK).count_ones() as usize;
        if intact < SUPERBLOCK_WRITE_QUORUM {
            self.poisoned = true;
            return Err(StorageError::SuperblockWriteQuorumLost {
                verified: intact,
                required: SUPERBLOCK_WRITE_QUORUM,
            });
        }
        Ok(())
    }

    fn repair_current_before_advance(&mut self) -> Result<(), StorageError> {
        let expected_hash = self.current.self_hash();
        let mut sector = [0u8; SECTOR_SIZE];
        for copy_idx in 0..SUPERBLOCK_COPIES {
            let bit = 1u8 << copy_idx;
            if (self.unrepaired_mask & bit) != 0 {
                self.current.encode_sector(copy_idx as u16, &mut sector);
                let offset = (copy_idx * SECTOR_SIZE) as u64;
                if self.dev.write_at(offset, &sector).is_ok() {
                    if let Err(e) = self.dev.sync_data() {
                        self.poisoned = true;
                        return Err(e);
                    }
                    if verify_copy_on_disk(&self.dev, copy_idx, &self.current, expected_hash) {
                        self.unrepaired_mask &= !bit;
                    }
                }
            }
        }
        let intact = (!self.unrepaired_mask & ALL_COPIES_MASK).count_ones() as usize;
        if intact < SUPERBLOCK_WRITE_QUORUM {
            self.poisoned = true;
            return Err(StorageError::SuperblockWriteQuorumLost {
                verified: intact,
                required: SUPERBLOCK_WRITE_QUORUM,
            });
        }
        Ok(())
    }

    /// Borrows the underlying block device.
    pub fn device(&self) -> &D {
        &self.dev
    }

    /// Borrows the device mutably. Direct writes bypass the superblock quorum
    /// and can invalidate the cached record and repair plan.
    pub fn device_mut(&mut self) -> &mut D {
        &mut self.dev
    }
}

fn verify_copy_on_disk<D: BlockDevice>(
    dev: &D,
    copy_idx: usize,
    expected: &SuperblockRecord,
    expected_hash: Digest,
) -> bool {
    let offset = (copy_idx * SECTOR_SIZE) as u64;
    let mut readback = [0u8; SECTOR_SIZE];
    if dev.read_at(offset, &mut readback).is_err() {
        return false;
    }
    matches!(
        SuperblockRecord::decode_sector(&readback),
        Some((decoded, stored_copy))
            if (stored_copy as usize) == copy_idx
                && decoded.sequence == expected.sequence
                && decoded.self_hash() == expected_hash
    )
}

/// Syncs each successful write before starting the next sector. After the final
/// write, checks the tag, CRC, and record hash of every readable copy and returns
/// the mask of verified sectors if a write quorum survives.
fn write_and_verify_quorum<D: BlockDevice>(
    dev: &mut D,
    record: &SuperblockRecord,
) -> Result<u8, StorageError> {
    let expected_hash = record.self_hash();
    let mut sector = [0u8; SECTOR_SIZE];
    let mut write_ok = 0usize;

    for copy_idx in 0..SUPERBLOCK_COPIES {
        record.encode_sector(copy_idx as u16, &mut sector);
        let offset = (copy_idx * SECTOR_SIZE) as u64;
        if dev.write_at(offset, &sector).is_ok() {
            dev.sync_data()?;
            write_ok += 1;
        }
    }
    if write_ok < SUPERBLOCK_WRITE_QUORUM {
        return Err(StorageError::SuperblockWriteQuorumLost {
            verified: write_ok,
            required: SUPERBLOCK_WRITE_QUORUM,
        });
    }

    let mut verified_tags: u8 = 0;
    for copy_idx in 0..SUPERBLOCK_COPIES {
        if verify_copy_on_disk(dev, copy_idx, record, expected_hash) {
            verified_tags |= 1u8 << copy_idx;
        }
    }
    let verified = verified_tags.count_ones() as usize;

    if verified < SUPERBLOCK_WRITE_QUORUM {
        return Err(StorageError::SuperblockWriteQuorumLost {
            verified,
            required: SUPERBLOCK_WRITE_QUORUM,
        });
    }
    Ok(verified_tags)
}

/// Computes the CRC32C over the record body with the copy tag set to zero.
fn crc32c_excluding_copy(raw: &[u8]) -> u32 {
    let mut tmp = [0u8; RECORD_BYTES - 4];
    if let (Some(dst), Some(src)) = (tmp.get_mut(..RECORD_BYTES - 4), raw.get(..RECORD_BYTES - 4)) {
        dst.copy_from_slice(src);
    }
    if let Some(c) = tmp.get_mut(COPY_FIELD_OFFSET..COPY_FIELD_OFFSET + 2) {
        c.fill(0);
    }
    crc32c(&tmp)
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
