//! Fixed-capacity `#![no_std]` log window with CTRL `.faulty` tracking,
//! TigerBeetle PR #1951 hash-chain continuity, LeaseGuard timestamp bounds,
//! and append-time membership resolution.

use crate::types::{
    ClockInterval, Digest, EntryKind, EntryMeta, KeyId, LogIndex, MAX_LIMBO_KEYS, MAX_LOG_WINDOW,
    Membership, NodeSet, SnapshotAnchor, Term,
};

/// Result of attempting to apply an incoming `AppendReq` entry to the log window.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AppendOutcome {
    /// Entry appended or repaired cleanly; caller must persist WAL before replying.
    Accepted {
        /// New highest log index after this operation.
        last_index: LogIndex,
        /// True if an existing matching slot was retained without truncation.
        was_matching_duplicate: bool,
        /// True only if a conflicting suffix was truncated before appending.
        truncated_conflict: bool,
    },
    /// Previous entry `(prev_idx, prev_term)` did not match (or is `.faulty`).
    PrevMismatch {
        /// Suggested conflict index for fast backtrack.
        conflict_idx: LogIndex,
        /// Term at `conflict_idx` (`0` if beyond log end).
        conflict_term: Term,
    },
    /// Entry violates hash-chain continuity (`entry.parent_hash != prev.entry_hash`).
    HashChainBroken,
    /// Log window capacity (`MAX_LOG_WINDOW`) exceeded; compaction/snapshot required.
    WindowFull,
}

/// Fixed-capacity hot log window backed by durable WAL + snapshot anchor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LogWindow {
    /// Durable snapshot & hash-chain anchor at the floor of this window.
    pub anchor: SnapshotAnchor,
    /// Entries stored contiguously at `entries[0..len]`, corresponding to
    /// log indices `anchor.index + 1 ..= anchor.index + len`.
    entries: [EntryMeta; MAX_LOG_WINDOW],
    /// Local monotonic receipt/creation timestamps for LeaseGuard Mode B.
    local_ts: [u64; MAX_LOG_WINDOW],
    /// Number of valid entries currently in `entries[0..len]`.
    len: usize,
    /// Bitmask of CTRL `.faulty` slots within `0..len` (bit `i` = slot `anchor.index + 1 + i`).
    faulty_bits: u64,
    /// Local monotonic timestamp of `anchor.index` when compacted locally (Mode B lease continuity).
    anchor_local_ts: Option<u64>,
    /// Maximum local monotonic timestamp over compacted entries (Mode B clock safety).
    pub max_compacted_local_ts: u64,
}

impl LogWindow {
    /// Creates an empty log window anchored at `anchor`.
    pub const fn new(anchor: SnapshotAnchor) -> Self {
        Self {
            anchor,
            entries: [EntryMeta::ZERO; MAX_LOG_WINDOW],
            local_ts: [0; MAX_LOG_WINDOW],
            len: 0,
            faulty_bits: 0,
            anchor_local_ts: None,
            max_compacted_local_ts: 0,
        }
    }

    /// Number of entries currently stored above `anchor.index`.
    #[inline]
    pub const fn window_len(&self) -> usize {
        self.len
    }

    /// Highest log index in the log (including `anchor.index`).
    #[inline]
    pub const fn last_index(&self) -> LogIndex {
        self.anchor.index.saturating_add(self.len as u64)
    }

    /// Term of the highest entry in the log (`anchor.term` if window is empty).
    #[inline]
    pub const fn last_term(&self) -> Term {
        if self.len == 0 {
            self.anchor.term
        } else {
            self.entries[self.len - 1].term
        }
    }

    /// Hash-chain digest at `last_index()`.
    #[inline]
    pub const fn last_hash(&self) -> Digest {
        if self.len == 0 {
            self.anchor.entry_hash
        } else {
            self.entries[self.len - 1].entry_hash
        }
    }

    /// Returns entry metadata at `index`, if present in the hot window.
    #[inline]
    pub const fn get(&self, index: LogIndex) -> Option<EntryMeta> {
        if index <= self.anchor.index {
            return None;
        }
        let offset = (index - self.anchor.index - 1) as usize;
        if offset < self.len {
            Some(self.entries[offset])
        } else {
            None
        }
    }

    /// Returns local monotonic timestamp at `index` (LeaseGuard Mode B).
    #[inline]
    pub const fn local_ts_of(&self, index: LogIndex) -> Option<u64> {
        if index == 0 {
            return None;
        }
        if index == self.anchor.index {
            return self.anchor_local_ts;
        }
        if index < self.anchor.index {
            return None;
        }
        let offset = (index - self.anchor.index - 1) as usize;
        if offset < self.len {
            Some(self.local_ts[offset])
        } else {
            None
        }
    }

    /// Returns term at `index` (checking `anchor` if `index == anchor.index`;
    /// returns `None` for compacted indices strictly below `anchor.index`, including `0`
    /// whenever `anchor.index > 0`).
    #[inline]
    pub const fn term_of(&self, index: LogIndex) -> Option<Term> {
        if index == self.anchor.index {
            return Some(self.anchor.term);
        }
        if index < self.anchor.index {
            return None;
        }
        match self.get(index) {
            Some(e) => Some(e.term),
            None => None,
        }
    }

    /// Returns hash-chain digest at `index` (checking `anchor` if `index == anchor.index`;
    /// returns `None` for compacted indices strictly below `anchor.index`, including `0`
    /// whenever `anchor.index > 0`).
    #[inline]
    pub const fn hash_of(&self, index: LogIndex) -> Option<Digest> {
        if index == self.anchor.index {
            return Some(self.anchor.entry_hash);
        }
        if index < self.anchor.index {
            return None;
        }
        match self.get(index) {
            Some(e) => Some(e.entry_hash),
            None => None,
        }
    }

    /// Returns LeaseGuard timestamp interval at `index`.
    #[inline]
    pub const fn ts_of(&self, index: LogIndex) -> Option<ClockInterval> {
        if index == 0 {
            return None;
        }
        if index == self.anchor.index {
            return Some(self.anchor.last_included_ts);
        }
        match self.get(index) {
            Some(e) => Some(e.ts),
            None => None,
        }
    }

    /// True if `index` is currently marked CTRL `.faulty`.
    #[inline]
    pub const fn is_faulty(&self, index: LogIndex) -> bool {
        if index <= self.anchor.index {
            return false;
        }
        let offset = (index - self.anchor.index - 1) as usize;
        if offset < self.len && offset < 64 {
            (self.faulty_bits & (1u64 << offset)) != 0
        } else {
            false
        }
    }

    /// Marks `index` as CTRL `.faulty` (non-truncating, non-voting on uncommitted slots).
    pub fn mark_faulty(&mut self, index: LogIndex) -> bool {
        if index <= self.anchor.index {
            return false;
        }
        let offset = (index - self.anchor.index - 1) as usize;
        if offset < self.len && offset < 64 {
            self.faulty_bits |= 1u64 << offset;
            true
        } else {
            false
        }
    }

    /// Clears the CTRL `.faulty` bit on `index` after hash-verified repair.
    pub fn clear_faulty(&mut self, index: LogIndex) -> bool {
        if index <= self.anchor.index {
            return false;
        }
        let offset = (index - self.anchor.index - 1) as usize;
        if offset < self.len && offset < 64 {
            self.faulty_bits &= !(1u64 << offset);
            true
        } else {
            false
        }
    }

    /// True if any slot strictly above `commit_index` is marked CTRL `.faulty`.
    pub fn has_faulty_above(&self, commit_index: LogIndex) -> bool {
        let mut i = 0;
        while i < self.len {
            let idx = self.anchor.index.saturating_add(1).saturating_add(i as u64);
            if idx > commit_index && ((self.faulty_bits & (1u64 << i)) != 0) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// True if any slot in the window is `.faulty`.
    #[inline]
    pub const fn has_any_faulty(&self) -> bool {
        self.faulty_bits != 0
    }

    /// True if any slot in `anchor.index + 1 ..= upto` is `.faulty`.
    pub fn has_faulty_upto(&self, upto: LogIndex) -> bool {
        let mut i = 0;
        while i < self.len {
            let idx = self.anchor.index.saturating_add(1).saturating_add(i as u64);
            if idx <= upto && ((self.faulty_bits & (1u64 << i)) != 0) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Lowest `.faulty` log index currently present in the window.
    pub fn lowest_faulty_index(&self) -> Option<LogIndex> {
        let mut i = 0;
        while i < self.len {
            if (self.faulty_bits & (1u64 << i)) != 0 {
                return Some(self.anchor.index.saturating_add(1).saturating_add(i as u64));
            }
            i += 1;
        }
        None
    }

    /// Maximum known entry term across `[from_index ..= last_index()]`, plus a flag
    /// indicating whether the highest slot(s) at or above `from_index` have unknown
    /// (`term == 0`) lost headers with no intact higher-index entry bounding their term
    /// (Prevents CTRL NACK truncation of committed entries across cluster sizes.)
    pub fn max_term_from(&self, from_index: LogIndex) -> (Term, bool) {
        let mut max_t: Term = 0;
        let mut unbounded_unknown = false;
        let mut i = 0;
        while i < self.len {
            let e = self.entries[i];
            if e.index >= from_index {
                if e.term == 0 {
                    unbounded_unknown = true;
                } else {
                    if e.term > max_t {
                        max_t = e.term;
                    }
                    unbounded_unknown = false;
                }
            }
            i += 1;
        }
        (max_t, unbounded_unknown)
    }

    /// True if any `.faulty` slot in `anchor.index + 1 ..= upto` lacks known metadata
    /// (`term == 0 || entry_hash == 0`, e.g., lost-header placeholder from crash recovery).
    #[allow(clippy::needless_bool)]
    pub fn has_unknown_header_upto(&self, upto: LogIndex) -> bool {
        let mut i = 0;
        while i < self.len {
            let idx = self.anchor.index.saturating_add(1).saturating_add(i as u64);
            if idx <= upto && ((self.faulty_bits & (1u64 << i)) != 0) {
                let e = self.entries[i];
                if e.term == 0 || e.entry_hash == 0 {
                    return true;
                }
            }
            i += 1;
        }
        false
    }

    /// Conservatively stamps all entries (and any compacted anchor floor) with
    /// `boot_monotonic_now` on crash-restart (Mode B reboot safety).
    pub fn stamp_reboot_local_ts(&mut self, boot_monotonic_now: u64) {
        if self.anchor.index > 0 {
            self.max_compacted_local_ts = boot_monotonic_now;
            self.anchor_local_ts = None;
        }
        let mut i = 0;
        while i < self.len {
            self.local_ts[i] = boot_monotonic_now;
            i += 1;
        }
    }

    /**
     * Appends a hash-chained entry at `last_index() + 1`.
     * Rejects (`HashChainBroken`) any entry whose `parent_hash` disagrees with `last_hash()`,
     * unless the immediate predecessor slot is marked CTRL `.faulty` (unknown predecessor
     * hash during crash recovery).
     */
    pub fn push_new(
        &mut self,
        entry: EntryMeta,
        local_now: u64,
    ) -> Result<LogIndex, AppendOutcome> {
        if self.len >= MAX_LOG_WINDOW || self.last_index() == u64::MAX {
            return Err(AppendOutcome::WindowFull);
        }
        let expected_idx = self.last_index().saturating_add(1);
        if entry.index != expected_idx {
            return Err(AppendOutcome::PrevMismatch {
                conflict_idx: self.last_index(),
                conflict_term: self.last_term(),
            });
        }
        let prev_is_faulty = self.len > 0 && self.is_faulty(self.last_index());
        if !prev_is_faulty && entry.parent_hash != self.last_hash() {
            return Err(AppendOutcome::HashChainBroken);
        }
        let slot = self.len;
        self.entries[slot] = entry;
        self.local_ts[slot] = local_now;
        self.faulty_bits &= !(1u64 << slot);
        self.len += 1;
        Ok(expected_idx)
    }

    /// Truncates the final entry ONLY when proven torn at the tail (CTRL `@TruncateTorn`)
    /// or when testing the `NC2` negative-control mutant.
    pub fn truncate_tail_to(&mut self, new_last_index: LogIndex) {
        let new_len = if new_last_index < self.anchor.index {
            0usize
        } else {
            (new_last_index - self.anchor.index) as usize
        };
        if new_len < self.len {
            let mut i = new_len;
            while i < self.len {
                self.entries[i] = EntryMeta::ZERO;
                self.local_ts[i] = 0;
                self.faulty_bits &= !(1u64 << i);
                i += 1;
            }
            self.len = new_len;
        }
    }

    /// Applies an incoming `AppendReq` entry with Raft Fig. 2 Rule 3 protection:
    /// never truncates suffix entries on a matching duplicate/reordered `AppendReq`
    /// or a hash-chain-verified repair of a `.faulty` slot.
    pub fn apply_append_entry(
        &mut self,
        prev_idx: LogIndex,
        prev_term: Term,
        entry: EntryMeta,
        local_now: u64,
    ) -> AppendOutcome {
        self.apply_append_entry_inner(prev_idx, prev_term, entry, local_now, false)
    }

    /// Fault-injection hook for negative-control testing only.
    #[cfg(feature = "fault-injection")]
    #[doc(hidden)]
    pub fn apply_append_entry_with_fault(
        &mut self,
        prev_idx: LogIndex,
        prev_term: Term,
        entry: EntryMeta,
        local_now: u64,
        bug_truncate_on_matching: bool,
    ) -> AppendOutcome {
        self.apply_append_entry_inner(
            prev_idx,
            prev_term,
            entry,
            local_now,
            bug_truncate_on_matching,
        )
    }

    /// Internal `AppendReq` entry handler supporting crate-private fault injection.
    pub(crate) fn apply_append_entry_inner(
        &mut self,
        prev_idx: LogIndex,
        prev_term: Term,
        entry: EntryMeta,
        local_now: u64,
        bug_truncate_on_matching: bool,
    ) -> AppendOutcome {
        // 1. Validate prev_idx / prev_term (D-5: reject if ANY slot <= prev_idx is `.faulty`)
        if prev_idx > self.last_index() {
            return AppendOutcome::PrevMismatch {
                conflict_idx: self.last_index(),
                conflict_term: self.last_term(),
            };
        }
        if prev_idx > self.anchor.index && self.has_faulty_upto(prev_idx) {
            let fault_idx = match self.lowest_faulty_index() {
                Some(fi) if fi <= prev_idx => fi,
                _ => prev_idx,
            };
            return AppendOutcome::PrevMismatch {
                conflict_idx: fault_idx,
                conflict_term: 0,
            };
        }
        match self.term_of(prev_idx) {
            Some(t) if t == prev_term => {}
            Some(t) => {
                return AppendOutcome::PrevMismatch {
                    conflict_idx: prev_idx,
                    conflict_term: t,
                };
            }
            None => {
                return AppendOutcome::PrevMismatch {
                    conflict_idx: self.anchor.index,
                    conflict_term: self.anchor.term,
                };
            }
        }
        // Validate hash-chain link against predecessor
        match self.hash_of(prev_idx) {
            Some(h) if h == entry.parent_hash => {}
            _ => return AppendOutcome::HashChainBroken,
        }
        if entry.index != prev_idx.saturating_add(1) || entry.term < prev_term {
            return AppendOutcome::PrevMismatch {
                conflict_idx: prev_idx,
                conflict_term: prev_term,
            };
        }
        // If entry is already covered by snapshot anchor, treat as idempotent accept
        if entry.index <= self.anchor.index {
            return AppendOutcome::Accepted {
                last_index: self.last_index(),
                was_matching_duplicate: true,
                truncated_conflict: false,
            };
        }

        let offset = (entry.index - self.anchor.index - 1) as usize;
        if offset >= MAX_LOG_WINDOW {
            return AppendOutcome::WindowFull;
        }

        let mut truncated_conflict = false;
        if offset < self.len {
            if self.is_faulty(entry.index) {
                // P0-#1 / D-6: Validate via `repair_faulty_slot` semantics before ever
                // truncating an intact suffix (CorruptHeader placeholders have term=0!).
                if !bug_truncate_on_matching && self.repair_faulty_slot_with_ts(entry, local_now) {
                    return AppendOutcome::Accepted {
                        last_index: self.last_index(),
                        was_matching_duplicate: false,
                        truncated_conflict: false,
                    };
                }
                // Genuine conflict against known faulty header term/hash or intact successor:
                // truncate the incompatible uncommitted suffix.
                self.truncate_tail_to(prev_idx);
                truncated_conflict = true;
            } else {
                let existing = self.entries[offset];
                let same_term = existing.term == entry.term;
                if same_term && !bug_truncate_on_matching {
                    // D-40b: Same (index, term) MUST agree on entry_hash (Log Matching).
                    if existing.entry_hash != entry.entry_hash {
                        return AppendOutcome::HashChainBroken;
                    }
                    // Raft Fig. 2 Rule 3: retain existing suffix without truncation.
                    return AppendOutcome::Accepted {
                        last_index: self.last_index(),
                        was_matching_duplicate: true,
                        truncated_conflict: false,
                    };
                }
                // Term conflict (or deliberate negative-control mutant): truncate conflicting suffix
                self.truncate_tail_to(prev_idx);
                truncated_conflict = true;
            }
        }

        match self.push_new(entry, local_now) {
            Ok(last) => AppendOutcome::Accepted {
                last_index: last,
                was_matching_duplicate: false,
                truncated_conflict,
            },
            Err(e) => e,
        }
    }

    /// Pure predicate checking whether `entry` validly repairs the `.faulty` slot at
    /// `entry.index` without breaking known metadata, predecessor chain, or intact successor.
    #[allow(clippy::needless_bool)]
    pub fn can_repair_faulty_slot(&self, entry: EntryMeta) -> bool {
        if !self.is_faulty(entry.index) {
            return false;
        }
        let offset = (entry.index - self.anchor.index - 1) as usize;
        if offset >= self.len {
            return false;
        }
        let existing = self.entries[offset];
        // P0-2: if slot already has a known non-zero term or hash (from intact header /
        // in-memory corruption), reject any mismatched-term or mismatched-hash candidate!
        if existing.term != 0 && entry.term != existing.term {
            return false;
        }
        if existing.entry_hash != 0 && entry.entry_hash != existing.entry_hash {
            return false;
        }
        // Verify predecessor link (hash chain + monotonic term) when predecessor is intact,
        // and enforce `LogTermsSorted` across ALL known predecessors (even across faulty gaps).
        if entry.term < self.anchor.term {
            return false;
        }
        let prev_idx = entry.index.saturating_sub(1);
        if prev_idx == self.anchor.index {
            if entry.parent_hash != self.anchor.entry_hash {
                return false;
            }
        } else if prev_idx > self.anchor.index && !self.is_faulty(prev_idx) {
            match self.hash_of(prev_idx) {
                Some(h) if h != entry.parent_hash => return false,
                _ => {}
            }
        }
        let mut pred_ok = true;
        let mut pred_off = 0usize;
        while pred_off < offset {
            let pred = self.entries[pred_off];
            if pred.term != 0 && entry.term < pred.term {
                pred_ok = false;
            }
            pred_off += 1;
        }
        if !pred_ok {
            return false;
        }
        // P0-2 & P1-2: if an intact successor (or faulty successor with known parent_hash) exists
        // at `index + 1`, pin `entry.entry_hash` to `successor.parent_hash`; AND scan ALL slots
        // strictly above `offset` so multi-faulty-slot gaps never violate `LogTermsSorted`!
        let next_offset = offset + 1;
        if next_offset < self.len {
            let next_e = self.entries[next_offset];
            if (self.faulty_bits & (1u64 << next_offset)) == 0 {
                if next_e.parent_hash != entry.entry_hash || entry.term > next_e.term {
                    return false;
                }
            } else if next_e.parent_hash != 0 && next_e.parent_hash != entry.entry_hash {
                return false;
            }
        }
        let mut succ_ok = true;
        let mut scan_off = next_offset;
        while scan_off < self.len {
            let succ = self.entries[scan_off];
            if succ.term != 0 && succ.term < entry.term {
                succ_ok = false;
            }
            scan_off += 1;
        }
        succ_ok
    }

    /// Repairs a single `.faulty` slot from a peer's intact entry after verifying
    /// known term/hash match, predecessor hash-chain link, and intact
    /// successor `parent_hash` link.
    pub fn repair_faulty_slot(&mut self, entry: EntryMeta) -> bool {
        if !self.can_repair_faulty_slot(entry) {
            return false;
        }
        let offset = (entry.index - self.anchor.index - 1) as usize;
        self.entries[offset] = entry;
        self.faulty_bits &= !(1u64 << offset);
        true
    }

    /// Repairs a `.faulty` slot and refreshes its local monotonic timestamp (Mode B
    /// LeaseGuard safety so repaired prior-term slots never retain a stale reboot timestamp).
    pub fn repair_faulty_slot_with_ts(&mut self, entry: EntryMeta, local_now: u64) -> bool {
        if !self.repair_faulty_slot(entry) {
            return false;
        }
        let offset = (entry.index - self.anchor.index - 1) as usize;
        if local_now > self.local_ts[offset] {
            self.local_ts[offset] = local_now;
        }
        true
    }

    /// Returns true iff local entries strictly above `new_anchor.index` are compatible
    /// with `new_anchor` and should be preserved across snapshot installation:
    /// drops entries above `new_anchor.index` ONLY if something proves they do not follow
    /// `new_anchor` (a known term/hash mismatch at `new_anchor.index`, OR a `parent_hash`/term
    /// conflict at `new_anchor.index + 1`). Never treats a `.faulty` slot at `new_anchor.index`
    /// as an automatic mismatch!
    #[allow(clippy::if_same_then_else, clippy::needless_bool)]
    pub fn snapshot_compatible_with_suffix(&self, new_anchor: &SnapshotAnchor) -> bool {
        match self.get(new_anchor.index) {
            None => false,
            Some(existing) => {
                let slot_ok = if !self.is_faulty(new_anchor.index) {
                    if existing.term == new_anchor.term
                        && existing.entry_hash == new_anchor.entry_hash
                    {
                        true
                    } else {
                        false
                    }
                } else {
                    let term_ok = if existing.term == 0 {
                        true
                    } else if existing.term == new_anchor.term {
                        true
                    } else {
                        false
                    };
                    let hash_ok = if existing.entry_hash == 0 {
                        true
                    } else if existing.entry_hash == new_anchor.entry_hash {
                        true
                    } else {
                        false
                    };
                    if term_ok && hash_ok { true } else { false }
                };
                if !slot_ok {
                    return false;
                }
                let next_idx = new_anchor.index.saturating_add(1);
                let next_ok = match self.get(next_idx) {
                    None => true,
                    Some(next_e) => {
                        if !self.is_faulty(next_idx) {
                            if next_e.parent_hash == new_anchor.entry_hash
                                && next_e.term >= new_anchor.term
                            {
                                true
                            } else {
                                false
                            }
                        } else {
                            let next_term_ok = if next_e.term == 0 {
                                true
                            } else if next_e.term >= new_anchor.term {
                                true
                            } else {
                                false
                            };
                            let next_parent_ok = if next_e.parent_hash == 0 {
                                true
                            } else if next_e.parent_hash == new_anchor.entry_hash {
                                true
                            } else {
                                false
                            };
                            if next_term_ok && next_parent_ok {
                                true
                            } else {
                                false
                            }
                        }
                    }
                };
                if !next_ok {
                    return false;
                }
                // P1-2: Scan ALL remaining suffix slots strictly above `new_anchor.index` so
                // consecutive faulty headers can never leave a lower-term suffix intact above
                // `new_anchor` (preserving `LogTermsSorted` and LeaseGuard invariants).
                let mut succ_ok = true;
                let mut scan_off = (new_anchor.index - self.anchor.index) as usize;
                while scan_off < self.len {
                    let succ = self.entries[scan_off];
                    if succ.term != 0 && succ.term < new_anchor.term {
                        succ_ok = false;
                    }
                    scan_off += 1;
                }
                succ_ok
            }
        }
    }

    /// Installs a verified snapshot anchor, keeping entries above `new_anchor.index`
    /// only when they are compatible with `new_anchor`, truncating strictly
    /// `idx <= new_anchor.index`, and updating the compacted local-clock ceiling.
    /**
     * @cc [owner:p404,label:safety] snapshot-compat-and-local-ts
     * `install_snapshot` discards entries above `new_anchor.index` unless
     * `snapshot_compatible_with_suffix` holds across every suffix slot, preserves `anchor_local_ts`
     * only when `new_anchor.index` was locally intact before compaction, zeroes all evicted tail
     * slots canonically, and never mixes remote `ts.latest` into `max_compacted_local_ts`.
     */
    #[allow(rustdoc::broken_intra_doc_links)]
    pub fn install_snapshot(&mut self, new_anchor: SnapshotAnchor, local_now: u64) {
        self.install_snapshot_inner(new_anchor, false, local_now);
    }

    /// Internal snapshot installer supporting crate-private fault injection.
    pub(crate) fn install_snapshot_inner(
        &mut self,
        new_anchor: SnapshotAnchor,
        bug_keep_tail: bool,
        local_now: u64,
    ) {
        if new_anchor.index <= self.anchor.index {
            return;
        }

        // Update local-clock ceiling across compacted slots (never mix remote ts.latest in Mode B!)
        let mut compacted_local = self.max_compacted_local_ts;
        if local_now > compacted_local {
            compacted_local = local_now;
        }
        let mut scan = 0;
        while scan < self.len {
            let idx = self
                .anchor
                .index
                .saturating_add(1)
                .saturating_add(scan as u64);
            if idx <= new_anchor.index && self.local_ts[scan] > compacted_local {
                compacted_local = self.local_ts[scan];
            }
            scan += 1;
        }
        self.max_compacted_local_ts = compacted_local;

        // Bug 3a: Drop entries above snapshot ONLY if something proves they do not follow it!
        let matches_local = self.snapshot_compatible_with_suffix(&new_anchor);
        let new_anchor_local_ts = if matches_local && !self.is_faulty(new_anchor.index) {
            self.local_ts_of(new_anchor.index)
        } else {
            None
        };

        if matches_local || bug_keep_tail {
            // Shift surviving suffix strictly above new_anchor.index in-place (`shift >= 1 => i < src`)
            let shift = (new_anchor.index - self.anchor.index) as usize;
            let keep = self.len.saturating_sub(shift);
            let mut new_faulty: u64 = 0;
            let mut i = 0;
            while i < keep {
                let src = shift + i;
                if src < self.len {
                    self.entries[i] = self.entries[src];
                    self.local_ts[i] = self.local_ts[src];
                    if (self.faulty_bits & (1u64 << src)) != 0 {
                        new_faulty |= 1u64 << i;
                    }
                }
                i += 1;
            }
            let mut z = keep;
            while z < self.len {
                self.entries[z] = EntryMeta::ZERO;
                self.local_ts[z] = 0;
                z += 1;
            }
            self.anchor = new_anchor;
            self.anchor_local_ts = new_anchor_local_ts;
            self.len = keep;
            self.faulty_bits = new_faulty;
        } else {
            // HashiCorp Bug #3 fix: discard entire conflicting/stale local log in-place
            let mut z = 0;
            while z < self.len {
                self.entries[z] = EntryMeta::ZERO;
                self.local_ts[z] = 0;
                z += 1;
            }
            self.anchor = new_anchor;
            self.anchor_local_ts = None;
            self.len = 0;
            self.faulty_bits = 0;
        }
    }

    /// Maximum `ts.latest` over ALL entries with `term < current_term`
    /// (including compacted entries via `anchor.max_compacted_ts_latest`).
    /// Returns `None` if no prior-term entries exist.
    pub fn max_prior_term_ts_latest(&self, current_term: Term) -> Option<u64> {
        let mut best: Option<u64> = None;
        if self.anchor.index > 0 && self.anchor.term < current_term {
            best = Some(self.anchor.max_compacted_ts_latest);
        }
        let mut i = 0;
        while i < self.len {
            let e = self.entries[i];
            if e.term < current_term {
                best = match best {
                    Some(cur) if cur >= e.ts.latest => Some(cur),
                    _ => Some(e.ts.latest),
                };
            }
            i += 1;
        }
        best
    }

    /// Maximum `local_ts` over all entries with `term < current_term` (LeaseGuard Mode B).
    pub fn max_prior_term_local_ts(&self, current_term: Term) -> Option<u64> {
        let mut best: Option<u64> = None;
        if self.anchor.index > 0 && self.anchor.term < current_term {
            best = Some(self.max_compacted_local_ts);
        }
        let mut i = 0;
        while i < self.len {
            if self.entries[i].term < current_term {
                let t = self.local_ts[i];
                best = match best {
                    Some(cur) if cur >= t => Some(cur),
                    _ => Some(t),
                };
            }
            i += 1;
        }
        best
    }

    /// Highest log index whose term is strictly less than `current_term`.
    pub fn last_prior_term_index(&self, current_term: Term) -> LogIndex {
        let mut last = if self.anchor.index > 0 && self.anchor.term < current_term {
            self.anchor.index
        } else {
            0
        };
        let mut i = 0;
        while i < self.len {
            if self.entries[i].term < current_term {
                last = self.entries[i].index;
            }
            i += 1;
        }
        last
    }

    /// Collects keys touched in the LeaseGuard limbo region `(commit_index, last_prior_term_index]`.
    /// Returns `(keys, count, overflowed)` where `overflowed == true` conservatively blocks all limbo reads.
    pub fn limbo_keys(
        &self,
        commit_index: LogIndex,
        current_term: Term,
    ) -> ([KeyId; MAX_LIMBO_KEYS], usize, bool) {
        let mut keys = [0u64; MAX_LIMBO_KEYS];
        let mut count = 0usize;
        let mut overflowed = false;
        let last_prior = self.last_prior_term_index(current_term);
        let mut i = 0;
        while i < self.len {
            let e = self.entries[i];
            if e.index > commit_index && e.index <= last_prior {
                if e.key_hint == 0 {
                    // Key hint 0 = conservative wildcard touching all keys
                    overflowed = true;
                } else {
                    let mut seen = false;
                    let mut j = 0;
                    while j < count {
                        if keys[j] == e.key_hint {
                            seen = true;
                        }
                        j += 1;
                    }
                    if !seen {
                        if count < MAX_LIMBO_KEYS {
                            keys[count] = e.key_hint;
                            count += 1;
                        } else {
                            overflowed = true;
                        }
                    }
                }
            }
            i += 1;
        }
        (keys, count, overflowed)
    }

    /// Scans the ENTIRE log suffix strictly above `after_index` for any config entry
    /// (closes `etcd-io/raft#558` — never trusts volatile `commit_index` alone!).
    pub fn has_conf_change_after(&self, after_index: LogIndex) -> bool {
        let mut i = 0;
        while i < self.len {
            let e = self.entries[i];
            if e.index > after_index
                && matches!(e.kind, EntryKind::EnterJoint(_) | EntryKind::LeaveJoint(_))
            {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Highest index of any config entry in the log (`anchor.index` if none in window).
    pub fn last_conf_change_index(&self) -> LogIndex {
        let mut last = self.anchor.index;
        let mut i = 0;
        while i < self.len {
            let e = self.entries[i];
            if matches!(e.kind, EntryKind::EnterJoint(_) | EntryKind::LeaveJoint(_)) {
                last = e.index;
            }
            i += 1;
        }
        last
    }

    /// Active membership at `upto_index` (exact snapshot membership at compaction point).
    pub fn membership_at(&self, upto_index: LogIndex) -> Membership {
        let mut m = self.anchor.membership;
        let mut i = 0;
        while i < self.len {
            let e = self.entries[i];
            if e.index <= upto_index {
                m = entry_membership_or(e.kind, m);
            }
            i += 1;
        }
        m
    }

    /// Returns true iff the newest committed config entry at or before `upto_index`
    /// is a `LeaveJoint(new_cfg)` that genuinely transitioned `self_id` from member -> non-member
    /// (preventing brand-new late joiners replaying unrelated historical `LeaveJoint` entries from
    /// prematurely closing `RemovalLatch`).
    #[allow(clippy::needless_bool)]
    pub fn committed_removal_transitioned_out(
        &self,
        upto_index: LogIndex,
        self_id: crate::types::NodeId,
    ) -> bool {
        self.committed_departures(upto_index).1.contains(self_id)
    }

    /// Returns the latest committed removal boundary and the replicas it removed.
    pub(crate) fn committed_departures(&self, upto_index: LogIndex) -> (LogIndex, NodeSet) {
        let mut prev_before_joint = self.anchor.membership;
        let mut prev_cfg = self.anchor.membership;
        let mut cur_cfg = self.anchor.membership;
        let mut prev_was_enter_joint = false;
        let mut leave_index = 0;
        let mut i = 0;
        while i < self.len {
            let e = self.entries[i];
            if e.index <= upto_index {
                match e.kind {
                    EntryKind::EnterJoint(m) => {
                        prev_before_joint = cur_cfg;
                        prev_cfg = cur_cfg;
                        cur_cfg = m;
                        prev_was_enter_joint = false;
                        leave_index = 0;
                    }
                    EntryKind::LeaveJoint(m) => {
                        prev_was_enter_joint = cur_cfg.is_joint();
                        prev_cfg = cur_cfg;
                        cur_cfg = m;
                        leave_index = e.index;
                    }
                    EntryKind::Data | EntryKind::NoOp | EntryKind::EndLease => {}
                }
            }
            i += 1;
        }
        let mut prior = prev_cfg.all_members();
        // Older EnterJoint records may have dropped departing learners immediately.
        if prev_was_enter_joint && prev_before_joint.voters_old.raw() == prev_cfg.voters_old.raw() {
            prior = prior.union(prev_before_joint.all_members());
        }
        let departures = if leave_index == 0 {
            NodeSet::EMPTY
        } else {
            NodeSet::from_raw(prior.raw() & !cur_cfg.all_members().raw())
        };
        (leave_index, departures)
    }

    /// Maximum `ts.latest` over all entries with `index <= upto_index` (including prior anchor).
    pub fn max_ts_latest_upto(&self, upto_index: LogIndex) -> u64 {
        let mut best = self.anchor.max_compacted_ts_latest;
        let mut i = 0;
        while i < self.len {
            let e = self.entries[i];
            if e.index <= upto_index && e.ts.latest > best {
                best = e.ts.latest;
            }
            i += 1;
        }
        best
    }

    /// Append-time active membership (Raft §6): latest config entry in the log, or `anchor.membership`.
    pub fn latest_membership(&self) -> Membership {
        let mut m = self.anchor.membership;
        let mut i = 0;
        while i < self.len {
            let e = self.entries[i];
            m = entry_membership_or(e.kind, m);
            i += 1;
        }
        m
    }

    /// Sum of `payload_bytes` strictly above `commit_index` (2-of-3 quorum-paced admission).
    pub fn uncommitted_payload_bytes(&self, commit_index: LogIndex) -> u64 {
        let mut total = 0u64;
        let mut i = 0;
        while i < self.len {
            if self.entries[i].index > commit_index {
                total = total.saturating_add(self.entries[i].payload_bytes as u64);
            }
            i += 1;
        }
        total
    }
}

#[inline]
const fn entry_membership_or(kind: EntryKind, fallback: Membership) -> Membership {
    match kind {
        EntryKind::EnterJoint(cfg) | EntryKind::LeaveJoint(cfg) => cfg,
        EntryKind::Data | EntryKind::NoOp | EntryKind::EndLease => fallback,
    }
}
