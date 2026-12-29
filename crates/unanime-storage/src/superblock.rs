//! 5-copy serial write-verify superblock (`SuperblockStore`).
//!
//! Safety guarantees:
//! - 5 physically distinct 4 KiB sectors (`copy = 0, 1, 2, 3, 4`).
//! - `copy: u16` is explicitly excluded from the CRC32C checksum so misdirected
//!   reads/writes deduplicate cleanly across copies.
//! - Serial write 0→1→2→3→4 + `fdatasync` + serial read-back verify requires **4/5**
//!   valid copies; startup open requires **2/5** valid copies (`4 + 2 > 5`) and
//!   automatically repairs the winning record to **>= 3/5** durable copies before
//!   returning (preventing single-sector-loss rollback).
//! - Tolerates 1 permanently dead (`EIO`) sector across `format`, `open`, `repair`,
//!   `commit_update`, and mid-update power failures without bricking.
//! - Enforces monotonic `sequence` + `parent_hash` chain and explicit `SuperblockFork`
//!   and `SuperblockParentMismatch` detection while allowing a winning quorum to
//!   override a single stray copy left on a dead sector.

use std::collections::{BTreeMap, BTreeSet};

use unanime_kernel::{
    ClockInterval, DedupEntry, DedupRing, Digest, MAX_DEDUP_ENTRIES, Membership, NodeId, NodeSet,
    SnapshotAnchor, Term,
};

use crate::block_io::{BlockDevice, SECTOR_SIZE, StorageError};
use crate::checksum::{crc32c, payload_digest_128};

/// Number of redundant physical superblock copies (4 primary + 1 spare sector).
pub const SUPERBLOCK_COPIES: usize = 5;

/// Total byte footprint of the 5-copy superblock file (`5 × 4096 = 20 KiB`).
pub const SUPERBLOCK_TOTAL_BYTES: usize = SUPERBLOCK_COPIES * SECTOR_SIZE;

/// Minimum verified copies required to commit a superblock update (`4/5`, tolerates 1 dead sector).
pub const SUPERBLOCK_WRITE_QUORUM: usize = 4;

/// Minimum intact matching copies required to open at startup (`2/5`, `4 + 2 > 5`).
pub const SUPERBLOCK_OPEN_QUORUM: usize = 2;

/// Minimum durable copies guaranteed by `SuperblockStore::open` before returning (`3/5`).
pub const SUPERBLOCK_OPEN_REPAIR_QUORUM: usize = 3;

const SB_MAGIC: [u8; 8] = *b"UNANIMSB";
const SB_VERSION: u16 = 1;
/// Byte offset of `copy: u16` inside a 4 KiB sector (excluded from CRC!).
const COPY_FIELD_OFFSET: usize = 10;
/// Byte offset of the 4-byte `DedupRing` header (`[len: u8, cursor: u8, reserved: u16]`).
const DEDUP_OFFSET: usize = 160;
/// Byte offset of the fixed `MAX_DEDUP_ENTRIES` (64 × 24 = 1,536 B) dedup entry array.
const DEDUP_ENTRIES_OFFSET: usize = DEDUP_OFFSET + 4;
/// Serialized size of one `(client_id, seq_no, applied_index)` dedup entry in bytes.
const DEDUP_ENTRY_BYTES: usize = 24;
/// Byte offset of the embedded 128-bit `self_hash` covering `[0..SELF_HASH_OFFSET]`.
const SELF_HASH_OFFSET: usize = DEDUP_ENTRIES_OFFSET + MAX_DEDUP_ENTRIES * DEDUP_ENTRY_BYTES;
/// Serialized payload length inside each 4 KiB sector (excluding trailing zero padding).
/// Includes the fixed 1,540-byte `SnapshotAnchor.dedup_ring`, leaving
/// `4096 - 1724 = 2372` bytes of headroom inside each 4 KiB sector.
pub const SUPERBLOCK_RECORD_BYTES: usize = SELF_HASH_OFFSET + 24;
const RECORD_BYTES: usize = SUPERBLOCK_RECORD_BYTES;

const _: () = assert!(SUPERBLOCK_RECORD_BYTES <= SECTOR_SIZE);
const _: () = assert!(SECTOR_SIZE - SUPERBLOCK_RECORD_BYTES >= 1800);

/// The commit hint follows the record in the same sector, outside the record's CRC. Versions
/// up to 0.1.4 ignore these bytes and write zeros over them.
const HINT_OFFSET: usize = RECORD_BYTES;
const HINT_MAGIC: [u8; 8] = *b"UNANCMT1";
const HINT_BYTES: usize = 52;
const _: () = assert!(HINT_OFFSET + HINT_BYTES <= SECTOR_SIZE);

/// Durable note that this replica knew the log was committed up to `index`.
///
/// It lets a restarted replica apply and compact its log without first committing a new entry.
/// It is only an optimisation of what a later leader would report: a missing hint is safe, and
/// a hint must never be stored in a record whose term is below `learned_in_term`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CommitHint {
    /// Highest log index known to be committed.
    pub index: u64,
    /// Term of the entry at `index`.
    pub term: Term,
    /// Hash-chain digest of the entry at `index`.
    pub entry_hash: Digest,
    /// Term this replica was in when it learned of the commit. With this term durable, the
    /// replica rejects any older leader that could still overwrite the entry.
    pub learned_in_term: Term,
}

impl CommitHint {
    fn encode(&self) -> [u8; HINT_BYTES] {
        let mut raw = [0u8; HINT_BYTES];
        write_u64(&mut raw, 0, u64::from_le_bytes(HINT_MAGIC));
        write_u64(&mut raw, 8, self.index);
        write_u64(&mut raw, 16, self.term);
        write_u128(&mut raw, 24, self.entry_hash);
        write_u64(&mut raw, 40, self.learned_in_term);
        let crc = raw.get(..HINT_BYTES - 4).map_or(0, crc32c);
        write_u32(&mut raw, HINT_BYTES - 4, crc);
        raw
    }

    fn decode(sector: &[u8; SECTOR_SIZE]) -> Option<Self> {
        let raw = sector.get(HINT_OFFSET..HINT_OFFSET + HINT_BYTES)?;
        let crc = crc32c(raw.get(..HINT_BYTES - 4)?);
        if raw.get(..8)? != HINT_MAGIC || read_u32(raw, HINT_BYTES - 4)? != crc {
            return None;
        }
        Some(Self {
            index: read_u64(raw, 8)?,
            term: read_u64(raw, 16)?,
            entry_hash: read_u128(raw, 24)?,
            learned_in_term: read_u64(raw, 40)?,
        })
    }
}

fn encode_copy(
    record: &SuperblockRecord,
    hint: Option<CommitHint>,
    copy: u16,
    sector: &mut [u8; SECTOR_SIZE],
) {
    record.encode_sector(copy, sector);
    if let Some(hint) = hint
        && let Some(raw) = sector.get_mut(HINT_OFFSET..HINT_OFFSET + HINT_BYTES)
    {
        raw.copy_from_slice(&hint.encode());
    }
}

/// Logical durable superblock record persisted across 5 redundant sectors.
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
    /// Reserved fortified leader ID (`0` when unused).
    pub fortified_lead: NodeId,
    /// Reserved fortified store epoch (`0` when unused).
    pub fortified_lead_epoch: u64,
    /// Active WAL segment recycling generation (monotonic across recycles).
    pub segment_gen: u64,
    /// Durable snapshot, hash-chain, membership, and LeaseGuard anchor.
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

    /// Derives the next chained superblock update (`sequence + 1`, `parent_hash = self.self_hash()`).
    pub fn next_update(&self) -> Self {
        Self {
            sequence: self.sequence.saturating_add(1),
            parent_hash: self.self_hash(),
            ..*self
        }
    }

    /// Computes canonical content hash (independent of `copy: u16`).
    pub fn self_hash(&self) -> Digest {
        let mut buf = [0u8; RECORD_BYTES];
        self.encode_body_zero_copy(&mut buf);
        // Hash bytes 0..RECORD_BYTES - 4 (excluding trailing 4-byte CRC32C and with `copy` zeroed)
        match buf.get(..RECORD_BYTES - 4) {
            Some(body) => payload_digest_128(body),
            None => 0,
        }
    }

    /// Encodes record into `sector` (4 KiB) with `copy` written at offset 10
    /// and CRC32C computed over `[0..10]` + `[12..RECORD_BYTES-4]` (excluding `copy`!).
    pub fn encode_sector(&self, copy: u16, sector: &mut [u8; SECTOR_SIZE]) {
        sector.fill(0);
        let mut raw = [0u8; RECORD_BYTES];
        self.encode_body_zero_copy(&mut raw);
        let crc = crc32c_excluding_copy(&raw);
        // Write `copy` AFTER CRC calculation so CRC is strictly invariant across copies 0..SUPERBLOCK_COPIES!
        write_u16(&mut raw, COPY_FIELD_OFFSET, copy);
        write_u32(&mut raw, RECORD_BYTES - 4, crc);
        if let Some(dst) = sector.get_mut(..RECORD_BYTES) {
            dst.copy_from_slice(&raw);
        }
    }

    /// Decodes a 4 KiB sector, validating magic, version, and copy-invariant CRC32C.
    /// Returns `(decoded_record, stored_copy_field)` if intact.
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

        // Bug 6: Decode and strictly validate embedded `SnapshotAnchor.dedup_ring`.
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

        // Cross-check embedded self_hash against recomputed hash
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
    /// True if all `SUPERBLOCK_COPIES` copies are identical and intact (including `copy` tags).
    pub const fn is_clean(&self) -> bool {
        self.damaged_mask == 0
    }

    /// True if physical copy `c` (`0..SUPERBLOCK_COPIES`) needs repair.
    pub const fn needs_repair(&self, copy: usize) -> bool {
        copy < SUPERBLOCK_COPIES && (self.damaged_mask & (1u8 << copy)) != 0
    }
}

/// 5-copy serial write-verify superblock manager over any `BlockDevice`.
pub struct SuperblockStore<D: BlockDevice> {
    dev: D,
    current: SuperblockRecord,
    /// Bitmask of copies (`0..SUPERBLOCK_COPIES`) not yet verified at `self.current`; repaired
    /// before advancing to `current + 1` so stale copies cannot cause rollback.
    unrepaired_mask: u8,
    /// Sticky fail-closed poison set after any failed write/sync so a caller cannot
    /// retry a different record at the same sequence and create a split-brain fork.
    poisoned: bool,
    /// Commit hint stored beside `current`.
    hint: Option<CommitHint>,
}

impl<D: BlockDevice> SuperblockStore<D> {
    /// Formats a fresh 5-copy superblock on `dev`, writes copies 0→4 serially with
    /// per-copy `fdatasync`, verifies `4/5` distinct read-back copies, and syncs parent dir.
    pub fn format(mut dev: D, initial: SuperblockRecord) -> Result<Self, StorageError> {
        let verified_tags = write_and_verify_quorum(&mut dev, &initial, None)?;
        dev.sync_parent_dir()?;
        Ok(Self {
            dev,
            current: initial,
            unrepaired_mask: ALL_COPIES_MASK ^ verified_tags,
            poisoned: false,
            hint: None,
        })
    }

    /// Opens an existing 5-copy superblock, auditing all 5 copies for forks, parent
    /// chain breaks, misdirected reads, and `2/5` distinct-copy quorum validity,
    /// then automatically repairing the winning record to at least `3/5` durable copies
    /// before returning.
    /**
     * @cc [owner:p404,label:durability] superblock-open-quorum-and-unique-tag-repair
     * `SuperblockStore::open` requires at least 2 distinct physical `stored_copy` tags for the
     * winning record, rejects forks/parent mismatches exceeding the single-stray budget, and in
     * Phase 4 repairs non-winner sectors first and duplicate-tag misdirected copies before any
     * unique-tag copy so at least 2 distinct tags remain durable at every crash point until 3/5
     * properly tagged copies are verified.
     */
    #[allow(rustdoc::broken_intra_doc_links)]
    pub fn open(mut dev: D) -> Result<(Self, RepairPlan), StorageError> {
        let mut decoded: [Option<(SuperblockRecord, u16)>; SUPERBLOCK_COPIES] =
            [None; SUPERBLOCK_COPIES];
        let mut hashes: [Option<Digest>; SUPERBLOCK_COPIES] = [None; SUPERBLOCK_COPIES];
        let mut sector = [0u8; SECTOR_SIZE];
        let mut hints: [Option<CommitHint>; SUPERBLOCK_COPIES] = [None; SUPERBLOCK_COPIES];

        // Phase 1: Read and decode all physical copies.
        for copy_idx in 0..SUPERBLOCK_COPIES {
            let offset = (copy_idx * SECTOR_SIZE) as u64;
            if dev.read_at(offset, &mut sector).is_ok()
                && let Some((rec, stored_copy)) = SuperblockRecord::decode_sector(&sector)
            {
                if let Some(slot) = hints.get_mut(copy_idx) {
                    *slot = CommitHint::decode(&sector);
                }
                let h = rec.self_hash();
                if let Some(slot) = decoded.get_mut(copy_idx) {
                    *slot = Some((rec, stored_copy));
                }
                if let Some(hslot) = hashes.get_mut(copy_idx) {
                    *hslot = Some(h);
                }
            }
        }

        // Phase 2 (`P0-4` + distinct-tag dedup + Bug 14): Pick the HIGHEST sequence that has
        // `>= SUPERBLOCK_OPEN_QUORUM` (2/5) DISTINCT physical copy tags!
        // If two distinct hashes at the SAME sequence both reach `>= 2` distinct physical copy
        // tags, fail closed immediately with `SuperblockFork`.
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

        // Every hint was true when written and stays true, so take the highest one that sits
        // beside the winning record.
        let mut hint: Option<CommitHint> = None;
        for ((copy, copy_hash), copy_hint) in decoded.iter().zip(&hashes).zip(&hints) {
            if let (Some((record, _)), Some(h)) = (copy, copy_hint)
                && record.sequence == winner.sequence
                && *copy_hash == Some(winner_hash)
                && h.learned_in_term <= winner.term
                && hint.is_none_or(|best| h.index > best.index)
            {
                hint = Some(*h);
            }
        }

        // Phase 3: Audit every physical copy against `winner` & parent/child chain, building
        // the serial repair plan for damaged, stale, or misdirected sectors.
        // Bug 14: A winning quorum (`>= 2` distinct copies, and `>= 3` once committed) beats a
        // SINGLE stray conflicting copy left on 1 permanently dead sector (same sequence or
        // mismatched immediate parent), whereas `>= 2` conflicting copies, any fork ahead of
        // `winner` (`winner.sequence + 1`), or any copy `>= 2` generations ahead (`D-17c`)
        // fails closed!
        let mut damaged_mask = 0u8;
        // Copies whose record is intact but whose hint is not. They still count for the quorum.
        let mut stale_hint_mask = 0u8;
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
                        } else if hints.get(copy_idx) != Some(&hint) {
                            stale_hint_mask |= bit;
                        }
                        continue;
                    }

                    damaged_mask |= bit;
                    // Every physical sector needs repair, but a misdirected duplicate
                    // contributes only one logical record to the anomaly budget.
                    if !audited_non_winners.insert((h, stored_copy)) {
                        continue;
                    }

                    // D-17c defense-in-depth: a valid copy >= 2 generations ahead of `winner`
                    // proves an interrupted multi-generation rollback anomaly; fail closed!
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

        // One child branch can be left by an interrupted update. Count distinct tags on
        // the competing branches so misdirected duplicates cannot consume the stray budget.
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

        // Phase 4 (Bug 11): Guarantee at least `SUPERBLOCK_OPEN_REPAIR_QUORUM` (3/5) properly
        // tagged copies of `winner` are durable on disk before `open()` returns so a host that
        // skips `repair()` can never suffer rollback on a subsequent single-sector loss + restart.
        // Repair in strict priority order so `winner`'s >= 2 distinct `stored_copy` tags are
        // preserved at every intermediate crash point:
        //   Tier 0: non-winner sectors (`!holds_winner_payload`)
        //   Tier 1: misdirected winner sectors carrying a DUPLICATE tag (`tag_counts[tag] > 1`),
        //           repeating while progress is made as newly verified copies increase tag counts
        //   Tier 2: remaining misdirected winner sectors (only if Tiers 0+1 cannot reach 3)
        let mut intact_count = (!damaged_mask & ALL_COPIES_MASK).count_ones() as usize;
        if intact_count < SUPERBLOCK_OPEN_REPAIR_QUORUM {
            let mut winner_tags: [Option<usize>; SUPERBLOCK_COPIES] = [None; SUPERBLOCK_COPIES];
            let mut tag_counts = [0usize; SUPERBLOCK_COPIES];
            for copy_idx in 0..SUPERBLOCK_COPIES {
                if let (Some((rec, stored_copy)), Some(h)) = (
                    decoded.get(copy_idx).copied().flatten(),
                    hashes.get(copy_idx).copied().flatten(),
                ) && rec.sequence == winner.sequence
                    && h == winner_hash
                    && (stored_copy as usize) < SUPERBLOCK_COPIES
                {
                    let t = stored_copy as usize;
                    if let Some(slot) = winner_tags.get_mut(copy_idx) {
                        *slot = Some(t);
                    }
                    if let Some(cnt) = tag_counts.get_mut(t) {
                        *cnt += 1;
                    }
                }
            }
            for tier in 0..3u8 {
                loop {
                    let mut progressed = false;
                    for copy_idx in 0..SUPERBLOCK_COPIES {
                        if intact_count >= SUPERBLOCK_OPEN_REPAIR_QUORUM {
                            break;
                        }
                        let bit = 1u8 << copy_idx;
                        if (damaged_mask & bit) == 0 {
                            continue;
                        }
                        let cur_tag = winner_tags.get(copy_idx).copied().flatten();
                        let eligible = match tier {
                            0 => cur_tag.is_none(),
                            1 => {
                                cur_tag.is_some_and(|t| tag_counts.get(t).copied().unwrap_or(0) > 1)
                            }
                            _ => cur_tag.is_some(),
                        };
                        if !eligible {
                            continue;
                        }
                        encode_copy(&winner, hint, copy_idx as u16, &mut sector);
                        let offset = (copy_idx * SECTOR_SIZE) as u64;
                        if dev.write_at(offset, &sector).is_ok() {
                            dev.sync_data()?;
                            if verify_copy_on_disk(&dev, copy_idx, &winner, winner_hash, hint) {
                                damaged_mask &= !bit;
                                intact_count += 1;
                                if let Some(old_t) = cur_tag
                                    && let Some(cnt) = tag_counts.get_mut(old_t)
                                {
                                    *cnt = cnt.saturating_sub(1);
                                }
                                if let Some(slot) = winner_tags.get_mut(copy_idx) {
                                    *slot = Some(copy_idx);
                                }
                                if let Some(cnt) = tag_counts.get_mut(copy_idx) {
                                    *cnt += 1;
                                }
                                progressed = true;
                            }
                        }
                    }
                    if tier != 1 || !progressed || intact_count >= SUPERBLOCK_OPEN_REPAIR_QUORUM {
                        break;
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

        damaged_mask |= stale_hint_mask;
        Ok((
            Self {
                dev,
                current: winner,
                unrepaired_mask: damaged_mask,
                poisoned: false,
                hint,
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

    /**
     * Commits a hash-chained superblock update across at least 4 of 5 verified copies.
     *
     * `commit_update` rejects (`SuperblockParentMismatch`) any `next` whose `sequence`
     * is not `current.sequence + 1` or whose `parent_hash` does not equal `current.self_hash()`,
     * fails closed if poisoned by a prior failed commit/sync, and verifies >= 4/5
     * distinct serial read-back copies before advancing `self.current`.
     */
    /**
     * @cc [owner:p404,label:durability] superblock-chained-quorum-commit
     * `commit_update` rejects poisoned handles, requires exact non-wrapping
     * `current.sequence.checked_add(1) == Some(next.sequence)` and
     * `next.parent_hash == current.self_hash()`, repairs degraded copies before advancing, and
     * verifies at least 4/5 distinct serial read-back copies before advancing `self.current`.
     */
    #[allow(rustdoc::broken_intra_doc_links)]
    pub fn commit_update(&mut self, next: SuperblockRecord) -> Result<(), StorageError> {
        self.commit_update_with_hint(next, None)
    }

    /// Commit hint stored beside the current record, if any.
    pub const fn commit_hint(&self) -> Option<CommitHint> {
        self.hint
    }

    /// Commits `next` with a commit hint in the same writes. The stored hint stays if `hint`
    /// is `None` or lower.
    pub fn commit_update_with_hint(
        &mut self,
        next: SuperblockRecord,
        hint: Option<CommitHint>,
    ) -> Result<(), StorageError> {
        if hint.is_some_and(|h| h.learned_in_term > next.term) {
            return Err(StorageError::MalformedRecord {
                reason: "commit hint is newer than the record's term",
            });
        }
        let hint = match (self.hint, hint) {
            (Some(stored), Some(new)) if new.index <= stored.index => Some(stored),
            (stored, new) => new.or(stored),
        };
        if self.poisoned {
            return Err(StorageError::SuperblockWriteQuorumLost {
                verified: 0,
                required: SUPERBLOCK_WRITE_QUORUM,
            });
        }
        if self.current.sequence.checked_add(1) != Some(next.sequence)
            || next.parent_hash != self.current.self_hash()
        {
            return Err(StorageError::SuperblockParentMismatch {
                sequence: next.sequence,
            });
        }
        // D-17 / D-18: Repair degraded/stale copies of `current` before writing `next`
        // so advancing never drops `current` below quorum and rolls back to `current - 1`.
        if self.unrepaired_mask != 0 {
            self.repair_current_before_advance()?;
        }
        match write_and_verify_quorum(&mut self.dev, &next, hint) {
            Ok(verified_tags) => {
                self.current = next;
                self.hint = hint;
                self.unrepaired_mask = ALL_COPIES_MASK ^ verified_tags;
                Ok(())
            }
            Err(e) => {
                self.poisoned = true;
                Err(e)
            }
        }
    }

    /// Repairs all damaged/stale copies listed in `plan` serially in copy order `0..5`,
    /// read-back verifying each repaired copy.
    ///
    /// Tolerates 1 permanently dead (`EIO`) sector without poisoning or bricking future
    /// updates as long as `>= SUPERBLOCK_WRITE_QUORUM` (4/5) copies are verified intact.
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
                encode_copy(&self.current, self.hint, copy_idx as u16, &mut sector);
                let offset = (copy_idx * SECTOR_SIZE) as u64;
                if self.dev.write_at(offset, &sector).is_ok() {
                    if let Err(e) = self.dev.sync_data() {
                        self.poisoned = true;
                        return Err(e);
                    }
                    if verify_copy_on_disk(
                        &self.dev,
                        copy_idx,
                        &self.current,
                        expected_hash,
                        self.hint,
                    ) {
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
                encode_copy(&self.current, self.hint, copy_idx as u16, &mut sector);
                let offset = (copy_idx * SECTOR_SIZE) as u64;
                if self.dev.write_at(offset, &sector).is_ok() {
                    if let Err(e) = self.dev.sync_data() {
                        self.poisoned = true;
                        return Err(e);
                    }
                    if verify_copy_on_disk(
                        &self.dev,
                        copy_idx,
                        &self.current,
                        expected_hash,
                        self.hint,
                    ) {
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

    /// Exposes underlying device (e.g. for fault injection in tests).
    pub fn device(&self) -> &D {
        &self.dev
    }

    /// Exposes mutable underlying device (e.g. for fault injection in tests).
    pub fn device_mut(&mut self) -> &mut D {
        &mut self.dev
    }
}

fn verify_copy_on_disk<D: BlockDevice>(
    dev: &D,
    copy_idx: usize,
    expected: &SuperblockRecord,
    expected_hash: Digest,
    expected_hint: Option<CommitHint>,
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
                && CommitHint::decode(&readback) == expected_hint
    )
}

/// Writes copies 0→4 serially with per-copy `sync_data()` (so a power cut can
/// tear at most ONE copy), then reads back 0→4 verifying distinct copy tags,
/// CRC, and self_hash, requiring `>= 4/5` verified distinct copies.
/// Returns the bitmask of verified distinct copy tags on success.
fn write_and_verify_quorum<D: BlockDevice>(
    dev: &mut D,
    record: &SuperblockRecord,
    hint: Option<CommitHint>,
) -> Result<u8, StorageError> {
    let expected_hash = record.self_hash();
    let mut sector = [0u8; SECTOR_SIZE];
    let mut write_ok = 0usize;

    // Phase 1: Serial write + fdatasync per copy (0 -> 1 -> 2 -> 3 -> 4)
    for copy_idx in 0..SUPERBLOCK_COPIES {
        encode_copy(record, hint, copy_idx as u16, &mut sector);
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

    // Phase 2: Serial read-back verify copy 0 -> 1 -> 2 -> 3 -> 4 with distinct copy tags
    let mut verified_tags: u8 = 0;
    for copy_idx in 0..SUPERBLOCK_COPIES {
        if verify_copy_on_disk(dev, copy_idx, record, expected_hash, hint) {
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

/// Computes CRC32C over `[0..10]` and `[12..RECORD_BYTES - 4]`, excluding `copy: u16`!
fn crc32c_excluding_copy(raw: &[u8]) -> u32 {
    let mut tmp = [0u8; RECORD_BYTES - 4];
    if let (Some(dst), Some(src)) = (tmp.get_mut(..RECORD_BYTES - 4), raw.get(..RECORD_BYTES - 4)) {
        dst.copy_from_slice(src);
    }
    // Zero out `copy` field (bytes 10..12) so CRC32C is strictly copy-independent!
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
