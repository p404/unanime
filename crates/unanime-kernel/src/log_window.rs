//! Fixed-capacity `#![no_std]` log window with CTRL `.faulty` tracking,
//! TigerBeetle PR #1951 hash-chain continuity, LeaseGuard timestamp bounds,
//! and append-time membership resolution.

use crate::types::{
    ClockInterval, Digest, EntryKind, EntryMeta, KeyId, LogIndex, MAX_LIMBO_KEYS, MAX_LOG_WINDOW,
    Membership, NodeSet, SnapshotAnchor, Term,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Result of attempting to apply an incoming `AppendReq` entry to the log window.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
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
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LogWindow {
    /// Durable snapshot & hash-chain anchor at the floor of this window.
    pub anchor: SnapshotAnchor,
    /// Entries stored contiguously at `entries[0..len]`, corresponding to
    /// log indices `anchor.index + 1 ..= anchor.index + len`.
    pub(crate) entries: [EntryMeta; MAX_LOG_WINDOW],
    /// Local monotonic receipt/creation timestamps for LeaseGuard Mode B.
    pub(crate) local_ts: [u64; MAX_LOG_WINDOW],
    /// Number of valid entries currently in `entries[0..len]`.
    pub(crate) len: usize,
    /// Bitmask of CTRL `.faulty` slots within `0..len` (bit `i` = slot `anchor.index + 1 + i`).
    pub(crate) faulty_bits: u64,
    /// Local monotonic timestamp of `anchor.index` when compacted locally (Mode B lease continuity).
    pub(crate) anchor_local_ts: Option<u64>,
    /// Maximum local monotonic timestamp over compacted entries (Mode B clock safety).
    pub max_compacted_local_ts: u64,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl LogWindow {
    /// Creates an empty log window anchored at `anchor`.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires anchor.dedup_ring.spec_wf(),
        ensures
            r.spec_wf(),
            r.spec_anchor() == anchor,
            r.spec_len() == 0,
            r.spec_faulty_bits() == 0u64,
            r.spec_entries() == Seq::<EntryMeta>::empty(),
            r.spec_abs_log() == Seq::<crate::reflex_spec::AbsEntry>::empty(),
    ))]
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
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures r as int == self.spec_len()
    ))]
    pub const fn window_len(&self) -> usize {
        self.len
    }

    /// Highest log index in the log (including `anchor.index`).
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires self.spec_wf(),
        ensures r == self.spec_last_index(),
    ))]
    pub const fn last_index(&self) -> LogIndex {
        self.anchor.index.saturating_add(self.len as u64)
    }

    /// Term of the highest entry in the log (`anchor.term` if window is empty).
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires self.spec_wf(),
        ensures r == self.spec_last_term(),
    ))]
    pub const fn last_term(&self) -> Term {
        if self.len == 0 {
            self.anchor.term
        } else {
            self.entries[self.len - 1].term
        }
    }

    /// Hash-chain digest at `last_index()`.
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires self.spec_wf(),
        ensures r == self.spec_last_hash(),
    ))]
    pub const fn last_hash(&self) -> Digest {
        if self.len == 0 {
            self.anchor.entry_hash
        } else {
            self.entries[self.len - 1].entry_hash
        }
    }

    /// Returns entry metadata at `index`, if present in the hot window.
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires self.spec_wf(),
        ensures r == self.spec_get(index),
    ))]
    pub const fn get(&self, index: LogIndex) -> Option<EntryMeta> {
        if index <= self.anchor.index {
            return None;
        }
        let diff = index - self.anchor.index - 1;
        if diff < self.len as u64 {
            Some(self.entries[diff as usize])
        } else {
            None
        }
    }

    /// Returns local monotonic timestamp at `index` (LeaseGuard Mode B).
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires self.spec_wf(),
        ensures r == self.spec_local_ts_of(index),
    ))]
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
        let diff = index - self.anchor.index - 1;
        if diff < self.len as u64 {
            Some(self.local_ts[diff as usize])
        } else {
            None
        }
    }

    /// Returns term at `index` (checking `anchor` if `index == anchor.index`;
    /// returns `None` for compacted indices strictly below `anchor.index`, including `0`
    /// whenever `anchor.index > 0`).
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires self.spec_wf(),
        ensures r == self.spec_term_of(index),
    ))]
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
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires self.spec_wf(),
        ensures r == self.spec_hash_of(index),
    ))]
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
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires self.spec_wf(),
        ensures r == self.spec_ts_of(index),
    ))]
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
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires self.spec_wf(),
        ensures
            r == self.spec_is_faulty(index),
            self.spec_faulty_bits() == 0u64 ==> !r,
    ))]
    pub const fn is_faulty(&self, index: LogIndex) -> bool {
        if index <= self.anchor.index {
            return false;
        }
        let diff = index - self.anchor.index - 1;
        if diff < self.len as u64 && diff < 64 {
            let offset = diff as usize;
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                let fb: u64 = self.faulty_bits;
                let off: u64 = offset as u64;
                assert(fb == 0u64 ==> (fb & (1u64 << off)) == 0u64) by (bit_vector)
                    requires off < 64u64;
            }
            (self.faulty_bits & (1u64 << offset)) != 0
        } else {
            false
        }
    }

    /// Marks `index` as CTRL `.faulty` (non-truncating, non-voting on uncommitted slots).
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires old(self).spec_wf(),
        ensures final(self).spec_wf(),
    ))]
    pub fn mark_faulty(&mut self, index: LogIndex) -> bool {
        if index <= self.anchor.index {
            return false;
        }
        let diff = index - self.anchor.index - 1;
        if diff < self.len as u64 && diff < 64 {
            let offset = diff as usize;
            self.faulty_bits |= 1u64 << offset;
            true
        } else {
            false
        }
    }

    /// Clears the CTRL `.faulty` bit on `index` after hash-verified repair.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires old(self).spec_wf(),
        ensures final(self).spec_wf(),
    ))]
    pub fn clear_faulty(&mut self, index: LogIndex) -> bool {
        if index <= self.anchor.index {
            return false;
        }
        let diff = index - self.anchor.index - 1;
        if diff < self.len as u64 && diff < 64 {
            let offset = diff as usize;
            self.faulty_bits &= !(1u64 << offset);
            true
        } else {
            false
        }
    }

    /// True if any slot strictly above `commit_index` is marked CTRL `.faulty`.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires self.spec_wf(),
        ensures self.spec_faulty_bits() == 0u64 ==> !r,
    ))]
    pub fn has_faulty_above(&self, commit_index: LogIndex) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                i <= self.len,
            decreases self.len - i,
        ))]
        while i < self.len {
            let idx = self.anchor.index.saturating_add(1).saturating_add(i as u64);
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                let fb: u64 = self.faulty_bits;
                let iu: u64 = i as u64;
                assert(fb == 0u64 ==> (fb & (1u64 << iu)) == 0u64) by (bit_vector)
                    requires iu < 64u64;
            }
            if idx > commit_index && ((self.faulty_bits & (1u64 << i)) != 0) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// True if any slot in the window is `.faulty`.
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures r == (self.spec_faulty_bits() != 0u64)
    ))]
    pub const fn has_any_faulty(&self) -> bool {
        self.faulty_bits != 0
    }

    /// True if any slot in `anchor.index + 1 ..= upto` is `.faulty`.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires self.spec_wf(),
        ensures self.spec_faulty_bits() == 0u64 ==> !r,
    ))]
    pub fn has_faulty_upto(&self, upto: LogIndex) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                i <= self.len,
            decreases self.len - i,
        ))]
        while i < self.len {
            let idx = self.anchor.index.saturating_add(1).saturating_add(i as u64);
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                let fb: u64 = self.faulty_bits;
                let iu: u64 = i as u64;
                assert(fb == 0u64 ==> (fb & (1u64 << iu)) == 0u64) by (bit_vector)
                    requires iu < 64u64;
            }
            if idx <= upto && ((self.faulty_bits & (1u64 << i)) != 0) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Lowest `.faulty` log index currently present in the window.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires self.spec_wf(),
        ensures self.spec_faulty_bits() == 0u64 ==> r is None,
    ))]
    pub fn lowest_faulty_index(&self) -> Option<LogIndex> {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                i <= self.len,
            decreases self.len - i,
        ))]
        while i < self.len {
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                let fb: u64 = self.faulty_bits;
                let ii: u64 = i as u64;
                assert(fb == 0u64 ==> (fb & (1u64 << ii)) == 0u64) by (bit_vector)
                    requires ii < 64u64;
            }
            if (self.faulty_bits & (1u64 << i)) != 0 {
                return Some(self.anchor.index.saturating_add(1).saturating_add(i as u64));
            }
            i += 1;
        }
        None
    }

    /// Whether `other` lacks an intact entry of this log or holds another one in its place. A slot
    /// that is damaged in `other` says nothing.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires
            self.spec_wf(),
            other.spec_wf(),
    ))]
    pub(crate) fn is_replaced_in(&self, other: &Self) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                other.spec_wf(),
                i <= self.len,
            decreases self.len - i,
        ))]
        while i < self.len {
            let e = self.entries[i];
            let is_same = match other.hash_of(e.index) {
                Some(hash) => hash == e.entry_hash,
                None => false,
            };
            if !is_same && !self.is_faulty(e.index) && !other.is_faulty(e.index) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Highest `.faulty` log index currently present in the window.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires self.spec_wf(),
        ensures self.spec_faulty_bits() == 0u64 ==> r is None,
    ))]
    pub fn highest_faulty_index(&self) -> Option<LogIndex> {
        let mut i = self.len;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                i <= self.len,
            decreases i,
        ))]
        while i > 0 {
            i -= 1;
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                let fb: u64 = self.faulty_bits;
                let iu: u64 = i as u64;
                assert(fb == 0u64 ==> (fb & (1u64 << iu)) == 0u64) by (bit_vector)
                    requires iu < 64u64;
            }
            if (self.faulty_bits & (1u64 << i)) != 0 {
                return Some(self.anchor.index.saturating_add(1).saturating_add(i as u64));
            }
        }
        None
    }

    /// Maximum known entry term across `[from_index ..= last_index()]`, plus a flag
    /// indicating whether any slot in that range has a lost header (`term == 0`). Its entry
    /// can have a later term than all known ones: slots above it may be stale.
    /// (Prevents CTRL NACK truncation of committed entries across cluster sizes.)
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires self.spec_wf(),
    ))]
    pub fn max_term_from(&self, from_index: LogIndex) -> (Term, bool) {
        let mut max_t: Term = 0;
        let mut unbounded_unknown = false;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                i <= self.len,
            decreases self.len - i,
        ))]
        while i < self.len {
            let e = self.entries[i];
            if e.index >= from_index {
                if e.term == 0 {
                    unbounded_unknown = true;
                } else if e.term > max_t {
                    max_t = e.term;
                }
            }
            i += 1;
        }
        (max_t, unbounded_unknown)
    }

    /// True if any `.faulty` slot in `anchor.index + 1 ..= upto` lacks known metadata
    /// (`term == 0 || entry_hash == 0`, e.g., lost-header placeholder from crash recovery).
    #[allow(clippy::needless_bool)]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires self.spec_wf(),
    ))]
    pub fn has_unknown_header_upto(&self, upto: LogIndex) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                i <= self.len,
            decreases self.len - i,
        ))]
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
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).spec_anchor() == old(self).spec_anchor(),
            final(self).spec_len() == old(self).spec_len(),
            final(self).spec_entries() == old(self).spec_entries(),
            final(self).spec_faulty_bits() == old(self).spec_faulty_bits(),
            final(self).spec_abs_log() == old(self).spec_abs_log(),
            old(self).spec_wave1_clean() ==> final(self).spec_wave1_clean(),
    ))]
    pub fn stamp_reboot_local_ts(&mut self, boot_monotonic_now: u64) {
        if self.anchor.index > 0 {
            self.max_compacted_local_ts = boot_monotonic_now;
            self.anchor_local_ts = None;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                self.anchor == old(self).anchor,
                self.len == old(self).len,
                self.entries == old(self).entries,
                self.faulty_bits == old(self).faulty_bits,
                i <= self.len,
            decreases self.len - i,
        ))]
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
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).spec_anchor() == old(self).spec_anchor(),
            (old(self).spec_wave1_clean()
                && old(self).spec_len() < MAX_LOG_WINDOW as int
                && entry.index == (old(self).spec_last_index() as int + 1) as u64
                && entry.parent_hash == old(self).spec_last_hash()) ==> r is Ok,
            match r {
                Ok(new_idx) =>
                    old(self).spec_len() < MAX_LOG_WINDOW as int
                    && new_idx == (old(self).spec_last_index() as int + 1) as u64
                    && entry.index == new_idx
                    && final(self).spec_len() == old(self).spec_len() + 1
                    && final(self).spec_entries() == old(self).spec_entries().push(entry)
                    && final(self).spec_abs_log() == old(self).spec_abs_log().push(Self::spec_abs_entry(entry))
                    && (old(self).spec_faulty_bits() == 0u64 ==> final(self).spec_faulty_bits() == 0u64)
                    && (old(self).spec_wave1_clean() && matches!(entry.kind, EntryKind::Data | EntryKind::NoOp) ==> final(self).spec_wave1_clean()),
                Err(_) => *final(self) == *old(self),
            }
    ))]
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
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            let fb: u64 = self.faulty_bits;
            let sl: u64 = slot as u64;
            assert(fb == 0u64 ==> (fb & !(1u64 << sl)) == 0u64) by (bit_vector)
                requires sl < 64u64;
        }
        self.faulty_bits &= !(1u64 << slot);
        self.len += 1;
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            assert(self.spec_entries() =~= old(self).spec_entries().push(entry));
            assert(self.spec_abs_log() =~= old(self).spec_abs_log().push(Self::spec_abs_entry(entry)));
        }
        Ok(expected_idx)
    }

    /// Truncates the final entry ONLY when proven torn at the tail (CTRL `@TruncateTorn`)
    /// or when testing the `NC2` negative-control mutant.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).spec_anchor() == old(self).spec_anchor(),
            new_last_index < old(self).spec_anchor().index ==>
                final(self).spec_len() == 0
                && final(self).spec_entries() == Seq::<EntryMeta>::empty()
                && final(self).spec_abs_log() == Seq::<crate::reflex_spec::AbsEntry>::empty(),
            old(self).spec_anchor().index <= new_last_index < old(self).spec_last_index() ==> {
                let keep = (new_last_index - old(self).spec_anchor().index) as int;
                final(self).spec_len() == keep
                && final(self).spec_entries() == old(self).spec_entries().take(keep)
                && final(self).spec_abs_log() == old(self).spec_abs_log().take(keep)
            },
            new_last_index >= old(self).spec_last_index() ==> *final(self) == *old(self),
            old(self).spec_faulty_bits() == 0u64 ==> final(self).spec_faulty_bits() == 0u64,
            old(self).spec_wave1_clean() ==> final(self).spec_wave1_clean(),
    ))]
    pub fn truncate_tail_to(&mut self, new_last_index: LogIndex) {
        if new_last_index >= self.last_index() {
            return;
        }
        let new_len = if new_last_index < self.anchor.index {
            0usize
        } else {
            (new_last_index - self.anchor.index) as usize
        };
        if new_len < self.len {
            let mut i = new_len;
            #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
                invariant
                    self.anchor == old(self).anchor,
                    self.len == old(self).len,
                    0 <= new_len <= i <= self.len <= MAX_LOG_WINDOW,
                    self.anchor.index as int + self.len as int <= u64::MAX as int,
                    self.anchor.dedup_ring.spec_wf(),
                    forall|k: int| 0 <= k < new_len ==> self.entries[k] == old(self).entries[k],
                    old(self).spec_faulty_bits() == 0u64 ==> self.faulty_bits == 0u64,
                decreases self.len - i,
            ))]
            while i < self.len {
                self.entries[i] = EntryMeta::ZERO;
                self.local_ts[i] = 0;
                #[cfg(verus_keep_ghost)]
                vstd::prelude::proof! {
                    let fb: u64 = self.faulty_bits;
                    let iu: u64 = i as u64;
                    assert(fb == 0u64 ==> (fb & !(1u64 << iu)) == 0u64) by (bit_vector)
                        requires iu < 64u64;
                }
                self.faulty_bits &= !(1u64 << i);
                i += 1;
            }
            self.len = new_len;
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                assert(self.spec_entries() =~= old(self).spec_entries().take(new_len as int));
                assert(self.spec_abs_log() =~= old(self).spec_abs_log().take(new_len as int));
            }
        }
    }

    /// Applies an incoming `AppendReq` entry with Raft Fig. 2 Rule 3 protection:
    /// never truncates suffix entries on a matching duplicate/reordered `AppendReq`
    /// or a hash-chain-verified repair of a `.faulty` slot.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).spec_anchor() == old(self).spec_anchor(),
            old(self).spec_wave1_clean() && matches!(entry.kind, EntryKind::Data | EntryKind::NoOp) ==> final(self).spec_wave1_clean(),
            old(self).spec_wave1_clean() ==> match r {
                AppendOutcome::Accepted { was_matching_duplicate, .. } =>
                    entry.index == prev_idx + 1
                    && (prev_idx == 0 || (prev_idx as int <= old(self).spec_len() && old(self).spec_entries()[prev_idx as int - 1].term == prev_term))
                    && (if was_matching_duplicate {
                        entry.index as int <= old(self).spec_len()
                        && old(self).spec_entries()[prev_idx as int].term == entry.term
                        && old(self).spec_entries()[prev_idx as int].entry_hash == entry.entry_hash
                        && final(self).spec_abs_log() == old(self).spec_abs_log()
                    } else {
                        !(entry.index as int <= old(self).spec_len() && old(self).spec_entries()[prev_idx as int].term == entry.term)
                        && final(self).spec_abs_log() == old(self).spec_abs_log().take(prev_idx as int).push(Self::spec_abs_entry(entry))
                    }),
                _ => *final(self) == *old(self),
            }
    ))]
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
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).spec_anchor() == old(self).spec_anchor(),
            old(self).spec_wave1_clean() && matches!(entry.kind, EntryKind::Data | EntryKind::NoOp) ==> final(self).spec_wave1_clean(),
            old(self).spec_wave1_clean() && !bug_truncate_on_matching ==> match r {
                AppendOutcome::Accepted { was_matching_duplicate, .. } =>
                    entry.index == prev_idx + 1
                    && (prev_idx == 0 || (prev_idx as int <= old(self).spec_len() && old(self).spec_entries()[prev_idx as int - 1].term == prev_term))
                    && (if was_matching_duplicate {
                        entry.index as int <= old(self).spec_len()
                        && old(self).spec_entries()[prev_idx as int].term == entry.term
                        && old(self).spec_entries()[prev_idx as int].entry_hash == entry.entry_hash
                        && *final(self) == *old(self)
                    } else {
                        !(entry.index as int <= old(self).spec_len() && old(self).spec_entries()[prev_idx as int].term == entry.term)
                        && final(self).spec_entries() == old(self).spec_entries().take(prev_idx as int).push(entry)
                        && final(self).spec_abs_log() == old(self).spec_abs_log().take(prev_idx as int).push(Self::spec_abs_entry(entry))
                    }),
                AppendOutcome::WindowFull =>
                    *final(self) == *old(self)
                    && entry.index == prev_idx + 1
                    && (prev_idx == 0 || (prev_idx as int <= old(self).spec_len() && old(self).spec_entries()[prev_idx as int - 1].term == prev_term))
                    && prev_idx as int >= MAX_LOG_WINDOW as int,
                AppendOutcome::PrevMismatch { .. } =>
                    *final(self) == *old(self)
                    && !(entry.index == prev_idx + 1
                        && entry.term >= prev_term
                        && (prev_idx == 0 && prev_term == 0
                            || (prev_idx > 0 && prev_idx as int <= old(self).spec_len() && old(self).spec_entries()[prev_idx as int - 1].term == prev_term))),
                AppendOutcome::HashChainBroken =>
                    *final(self) == *old(self),
            }
    ))]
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

        let diff = entry.index - self.anchor.index - 1;
        if diff >= MAX_LOG_WINDOW as u64 {
            return AppendOutcome::WindowFull;
        }
        let offset = diff as usize;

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

        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            if old(self).spec_wave1_clean() && !bug_truncate_on_matching {
                if !truncated_conflict {
                    assert(self.spec_entries() =~= old(self).spec_entries().take(prev_idx as int));
                    assert(self.spec_abs_log() =~= old(self).spec_abs_log().take(prev_idx as int));
                }
                if prev_idx == 0 {
                    assert(self.spec_last_hash() == entry.parent_hash);
                } else {
                    assert(self.spec_entries()[prev_idx as int - 1] == old(self).spec_entries()[prev_idx as int - 1]);
                    assert(self.spec_last_hash() == entry.parent_hash);
                }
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

    /// True if `entry` is certainly in the log of the leader of `term`: it has that term, or
    /// the known slots after it link it to an entry that does.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires self.spec_wf(),
    ))]
    pub fn leads_to_term(&self, entry: EntryMeta, term: Term) -> bool {
        if entry.term == term {
            return true;
        }
        let mut hash = entry.entry_hash;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                i <= self.len,
            decreases self.len - i,
        ))]
        while i < self.len {
            let next = self.entries[i];
            if next.index > entry.index {
                if next.term == 0 || next.entry_hash == 0 || next.parent_hash != hash {
                    return false;
                }
                if next.term == term {
                    return true;
                }
                hash = next.entry_hash;
            }
            i += 1;
        }
        false
    }

    /// The lost slot that a replica must repair before it can prove what the slots from `index` on
    /// held: the highest one below the first known entry of `term` above `index`. All slots between
    /// the two are known, so a copy of it can be checked at once (`leads_to_term`). If no entry of
    /// `term` is known there, it is the highest lost slot, which may have held one. None if no lost
    /// slot above `index` is in the way.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires self.spec_wf(),
    ))]
    pub(crate) fn lost_slot_to_repair_first(
        &self,
        index: LogIndex,
        term: Term,
    ) -> Option<LogIndex> {
        let mut lost = None;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                i <= self.len,
            decreases self.len - i,
        ))]
        while i < self.len {
            let entry = self.entries[i];
            if entry.index > index {
                if entry.term == 0 || entry.entry_hash == 0 {
                    lost = Some(entry.index);
                } else if entry.term == term {
                    return lost;
                }
            }
            i += 1;
        }
        lost
    }

    /// One of the `.faulty` slots above `index`, if there is any. `turn` picks it.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires self.spec_wf(),
    ))]
    pub(crate) fn faulty_slot_above(&self, index: LogIndex, turn: u64) -> Option<LogIndex> {
        let mut count: u64 = 0;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                i <= self.len,
                count <= i,
            decreases self.len - i,
        ))]
        while i < self.len {
            let at = self.entries[i].index;
            if at > index && self.is_faulty(at) {
                count += 1;
            }
            i += 1;
        }
        if count == 0 {
            return None;
        }
        let mut skip = turn % count;
        i = 0;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                i <= self.len,
            decreases self.len - i,
        ))]
        while i < self.len {
            let at = self.entries[i].index;
            if at > index && self.is_faulty(at) {
                if skip == 0 {
                    return Some(at);
                }
                skip -= 1;
            }
            i += 1;
        }
        None
    }

    /// Takes the repairs of damaged slots that `other` holds and this log still lacks. An entry of a
    /// term after `term` does not count: its write has not started.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires
            old(self).spec_wf(),
            other.spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).spec_anchor() == old(self).spec_anchor(),
            old(self).spec_faulty_bits() == 0u64 ==> *final(self) == *old(self),
    ))]
    pub(crate) fn keep_repairs_of(&mut self, other: &Self, term: Term) {
        if self.faulty_bits == 0 {
            return;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                other.spec_wf(),
                self.spec_anchor() == old(self).spec_anchor(),
                old(self).spec_faulty_bits() != 0u64,
                i <= other.len,
            decreases other.len - i,
        ))]
        while i < other.len {
            let e = other.entries[i];
            if !other.is_faulty(e.index) && e.term <= term {
                let _ = self.repair_faulty_slot_with_ts(e, other.local_ts[i]);
            }
            i += 1;
        }
    }

    /// Whether `anchor`, a snapshot from a replica that is not the leader, can repair this log. It
    /// can if it replaces every entry, or if this log certainly continues it.
    ///
    /// `term` is the newest term that this replica has stored. A lost slot can have held an entry
    /// that this replica acknowledged, and the entries above it can be left over from before that.
    /// So with a lost slot at or below the end of the snapshot, the entries above must prove that the
    /// leader of `term` had its last entry, as for a repair of the lost slot itself.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires self.spec_wf(),
    ))]
    pub(crate) fn can_be_repaired_by(&self, anchor: &SnapshotAnchor, term: Term) -> bool {
        // What commits after the snapshot has at least its term. If that is newer than `term`, this
        // replica has acknowledged nothing of it.
        if anchor.index >= self.last_index() || anchor.term > term {
            return true;
        }
        if !self.has_unknown_header_upto(self.last_index()) || self.certainly_conflicts_with(anchor)
        {
            // Entries that do not follow a committed entry can never commit.
            return true;
        }
        if !self.snapshot_compatible_with_suffix(anchor) {
            return false;
        }
        let last = EntryMeta {
            index: anchor.index,
            term: anchor.term,
            entry_hash: anchor.entry_hash,
            ..EntryMeta::ZERO
        };
        !self.has_unknown_header_upto(anchor.index) || self.leads_to_term(last, term)
    }

    /// Whether the entries after `anchor.index` certainly do not follow `anchor`, which is committed.
    ///
    /// An intact entry with no lost slot below it is the last one that this replica stored at its
    /// index. If it is not the entry of `anchor`, all that was stored above follows the wrong entry,
    /// also what a lost slot held. In every other log with a lost slot, the entry can be left over
    /// from before a lost write, and those above it can be good.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires self.spec_wf(),
    ))]
    fn certainly_conflicts_with(&self, anchor: &SnapshotAnchor) -> bool {
        match self.get(anchor.index) {
            None => false,
            Some(e) => {
                if self.has_unknown_header_upto(self.last_index()) {
                    (e.term != anchor.term || e.entry_hash != anchor.entry_hash)
                        && !self.is_faulty(anchor.index)
                        && !self.has_unknown_header_upto(anchor.index)
                } else {
                    !self.snapshot_compatible_with_suffix(anchor)
                }
            }
        }
    }

    /// Drops the entries after `anchor.index` if they certainly do not follow `anchor`. The snapshot
    /// is committed, so they can never commit.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).spec_anchor() == old(self).spec_anchor(),
            old(self).spec_faulty_bits() == 0u64 ==> final(self).spec_faulty_bits() == 0u64,
            old(self).spec_wave1_clean() ==> final(self).spec_wave1_clean(),
    ))]
    pub(crate) fn drop_tail_that_conflicts_with(&mut self, anchor: &SnapshotAnchor) {
        if self.certainly_conflicts_with(anchor) {
            self.truncate_tail_to(anchor.index);
        }
    }

    /// Forgets the known entries behind a slot whose header was lost, except those that are
    /// certainly in the log of the leader of `term`.
    ///
    /// The others can be left over from before a lost write, and their slots can have held entries
    /// that this replica acknowledged later. A conflict with such a leftover must not truncate
    /// the lost slots above it, so its slot counts as lost too. Call this only when that leader
    /// has sent an entry or a snapshot: until then, the copy here can be the last one.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).spec_anchor() == old(self).spec_anchor(),
            final(self).spec_len() == old(self).spec_len(),
            old(self).spec_faulty_bits() == 0u64 ==> *final(self) == *old(self),
    ))]
    pub fn distrust_behind_lost_slots(&mut self, term: Term) {
        if self.faulty_bits == 0 {
            return;
        }
        let mut after_lost_slot = false;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                self.anchor == old(self).anchor,
                self.len == old(self).len,
                old(self).spec_faulty_bits() != 0u64,
                i <= self.len,
            decreases self.len - i,
        ))]
        while i < self.len {
            after_lost_slot = self.distrust_slot(i, after_lost_slot, term);
            i += 1;
        }
    }

    /// Does the work of `distrust_behind_lost_slots` for one slot. Returns whether a lost slot is
    /// at `offset` or before it.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires
            old(self).spec_wf(),
            offset < old(self).len,
        ensures
            final(self).spec_wf(),
            final(self).anchor == old(self).anchor,
            final(self).len == old(self).len,
    ))]
    fn distrust_slot(&mut self, offset: usize, after_lost_slot: bool, term: Term) -> bool {
        let e = self.entries[offset];
        // The parent hash of a lost slot can come from an entry that was just forgotten.
        if after_lost_slot && !self.leads_to_term(e, term) {
            self.forget_slot(offset);
        }
        after_lost_slot || e.term == 0
    }

    /// Makes the slot at `offset` a `.faulty` slot with unknown contents.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires
            old(self).spec_wf(),
            offset < old(self).len,
        ensures
            final(self).spec_wf(),
            final(self).anchor == old(self).anchor,
            final(self).len == old(self).len,
    ))]
    fn forget_slot(&mut self, offset: usize) {
        self.entries[offset] = EntryMeta {
            index: self.entries[offset].index,
            ..EntryMeta::ZERO
        };
        self.faulty_bits |= 1u64 << offset;
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            assert forall|i: int| 0 <= i < self.spec_len() implies
                (#[trigger] self.spec_entries()[i]).index == (self.anchor.index as int + 1 + i) as u64 by {
                assert(old(self).spec_entries()[i].index == (self.anchor.index as int + 1 + i) as u64);
                if i != offset as int {
                    assert(self.spec_entries()[i] == old(self).spec_entries()[i]);
                }
            }
        }
    }

    /// Pure predicate checking whether `entry` validly repairs the `.faulty` slot at
    /// `entry.index` without breaking known metadata, predecessor chain, or intact successor.
    #[allow(clippy::needless_bool)]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires self.spec_wf(),
        ensures
            r ==> entry.index > self.spec_anchor().index && (entry.index - self.spec_anchor().index - 1) < self.spec_len(),
            self.spec_faulty_bits() == 0u64 ==> !r,
    ))]
    pub fn can_repair_faulty_slot(&self, entry: EntryMeta) -> bool {
        if !self.is_faulty(entry.index) {
            return false;
        }
        let diff = entry.index - self.anchor.index - 1;
        if diff >= self.len as u64 {
            return false;
        }
        let offset = diff as usize;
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
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                pred_off <= offset < self.len,
            decreases offset - pred_off,
        ))]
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
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                next_offset <= scan_off <= self.len,
            decreases self.len - scan_off,
        ))]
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
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).spec_anchor() == old(self).spec_anchor(),
            r ==> entry.index > old(self).spec_anchor().index
                && (entry.index - old(self).spec_anchor().index - 1) < final(self).spec_len(),
            old(self).spec_faulty_bits() == 0u64 ==> !r && *final(self) == *old(self),
    ))]
    pub fn repair_faulty_slot(&mut self, entry: EntryMeta) -> bool {
        if !self.can_repair_faulty_slot(entry) {
            return false;
        }
        let offset = (entry.index - self.anchor.index - 1) as usize;
        self.entries[offset] = entry;
        self.faulty_bits &= !(1u64 << offset);
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            assert forall|i: int| 0 <= i < self.spec_len() implies
                (#[trigger] self.spec_entries()[i]).index == (self.anchor.index as int + 1 + i) as u64 by {
                if i != offset as int {
                    assert(self.spec_entries()[i] == old(self).spec_entries()[i]);
                }
            }
        }
        true
    }

    /// Repairs a `.faulty` slot and refreshes its local monotonic timestamp (Mode B
    /// LeaseGuard safety so repaired prior-term slots never retain a stale reboot timestamp).
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).spec_anchor() == old(self).spec_anchor(),
            old(self).spec_faulty_bits() == 0u64 ==> !r && *final(self) == *old(self),
    ))]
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
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires self.spec_wf(),
        ensures r ==> new_anchor.index > self.spec_anchor().index && (new_anchor.index - self.spec_anchor().index - 1) < self.spec_len(),
    ))]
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
                #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
                    invariant
                        self.spec_wf(),
                        scan_off <= self.len,
                    decreases self.len - scan_off,
                ))]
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
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires
            old(self).spec_wf(),
            new_anchor.dedup_ring.spec_wf(),
            new_anchor.index <= u64::MAX - (MAX_LOG_WINDOW as u64),
        ensures final(self).spec_wf(),
    ))]
    pub fn install_snapshot(&mut self, new_anchor: SnapshotAnchor, local_now: u64) {
        self.install_snapshot_inner(new_anchor, false, local_now);
    }

    /// Internal snapshot installer supporting crate-private fault injection.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires
            old(self).spec_wf(),
            new_anchor.dedup_ring.spec_wf(),
            new_anchor.index <= u64::MAX - (MAX_LOG_WINDOW as u64),
        ensures final(self).spec_wf(),
    ))]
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
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                scan <= self.len,
            decreases self.len - scan,
        ))]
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
            let shift_u64 = new_anchor.index - self.anchor.index;
            let shift = if shift_u64 >= self.len as u64 {
                self.len
            } else {
                shift_u64 as usize
            };
            let keep = self.len.saturating_sub(shift);
            let mut new_faulty: u64 = 0;
            let mut i = 0;
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                assert forall|s: int| shift as int <= s < self.len implies (#[trigger] self.entries[s]).index == (self.anchor.index as int + 1 + s) as u64 by {
                    assert(self.entries[s] == self.spec_entries()[s]);
                }
            }
            #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
                invariant
                    self.anchor == old(self).anchor,
                    self.len == old(self).len,
                    0 <= shift <= self.len <= MAX_LOG_WINDOW,
                    new_anchor.index > self.anchor.index,
                    keep > 0 ==> shift as int == new_anchor.index as int - self.anchor.index as int,
                    keep == self.len - shift,
                    keep <= self.len <= MAX_LOG_WINDOW,
                    i <= keep,
                    forall|k: int| 0 <= k < i ==> (#[trigger] self.entries[k]).index == (new_anchor.index as int + 1 + k) as u64,
                    forall|s: int| shift as int + i <= s < self.len ==> (#[trigger] self.entries[s]).index == (self.anchor.index as int + 1 + s) as u64,
                decreases keep - i,
            ))]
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
            #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
                invariant
                    keep <= z <= self.len <= MAX_LOG_WINDOW,
                    forall|k: int| 0 <= k < keep ==> self.entries[k].index == (new_anchor.index as int + 1 + k) as u64,
                decreases self.len - z,
            ))]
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
            #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
                invariant
                    z <= self.len <= MAX_LOG_WINDOW,
                decreases self.len - z,
            ))]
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
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires self.spec_wf(),
        ensures
            self.spec_anchor().index == 0 ==> (
                (r is None ==> forall|k: int| 0 <= k < self.spec_len() ==> self.spec_entries()[k].term >= current_term)
                && (forall|k: int| 0 <= k < self.spec_len() && self.spec_entries()[k].term < current_term ==>
                    r is Some && r.unwrap() >= self.spec_entries()[k].ts.latest)
            ),
    ))]
    pub fn max_prior_term_ts_latest(&self, current_term: Term) -> Option<u64> {
        let mut best: Option<u64> = None;
        if self.anchor.index > 0 && self.anchor.term < current_term {
            best = Some(self.anchor.max_compacted_ts_latest);
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                i <= self.len,
                self.spec_anchor().index == 0 ==> (
                    (best is None ==> forall|k: int| 0 <= k < i ==> self.spec_entries()[k].term >= current_term)
                    && (forall|k: int| 0 <= k < i && self.spec_entries()[k].term < current_term ==>
                        best is Some && best.unwrap() >= self.spec_entries()[k].ts.latest)
                ),
            decreases self.len - i,
        ))]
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
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires self.spec_wf(),
        ensures
            self.spec_anchor().index == 0 ==> (
                (r is None ==> forall|k: int| 0 <= k < self.spec_len() ==> self.spec_entries()[k].term >= current_term)
                && (forall|k: int| 0 <= k < self.spec_len() && self.spec_entries()[k].term < current_term ==>
                    r is Some && r.unwrap() >= self.spec_local_ts()[k])
            ),
    ))]
    pub fn max_prior_term_local_ts(&self, current_term: Term) -> Option<u64> {
        let mut best: Option<u64> = None;
        if self.anchor.index > 0 && self.anchor.term < current_term {
            best = Some(self.max_compacted_local_ts);
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                i <= self.len,
                self.spec_anchor().index == 0 ==> (
                    (best is None ==> forall|k: int| 0 <= k < i ==> self.spec_entries()[k].term >= current_term)
                    && (forall|k: int| 0 <= k < i && self.spec_entries()[k].term < current_term ==>
                        best is Some && best.unwrap() >= self.spec_local_ts()[k])
                ),
            decreases self.len - i,
        ))]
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
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires self.spec_wf(),
        ensures
            self.spec_anchor().index == 0 ==> (
                forall|k: int| 0 <= k < self.spec_len() && self.spec_entries()[k].term < current_term ==>
                    self.spec_entries()[k].index <= r
            ),
    ))]
    pub fn last_prior_term_index(&self, current_term: Term) -> LogIndex {
        let mut last = if self.anchor.index > 0 && self.anchor.term < current_term {
            self.anchor.index
        } else {
            0
        };
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                i <= self.len,
                self.spec_anchor().index == 0 ==> (
                    forall|k: int| 0 <= k < i && self.spec_entries()[k].term < current_term ==>
                        self.spec_entries()[k].index <= last
                ),
            decreases self.len - i,
        ))]
        while i < self.len {
            if self.entries[i].term < current_term {
                #[cfg(verus_keep_ghost)]
                vstd::prelude::proof! {
                    if self.spec_anchor().index == 0 {
                        assert(self.spec_entries()[i as int].index == (i + 1) as u64);
                        assert forall|k: int| 0 <= k < i as int && self.spec_entries()[k].term < current_term
                        implies self.spec_entries()[k].index <= self.spec_entries()[i as int].index by {
                            assert(self.spec_entries()[k].index == (k + 1) as u64);
                        }
                    }
                }
                last = self.entries[i].index;
            }
            i += 1;
        }
        last
    }

    /// Collects keys touched in the LeaseGuard limbo region `(commit_index, last_prior_term_index]`.
    /// Returns `(keys, count, overflowed)` where `overflowed == true` conservatively blocks all limbo reads.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires self.spec_wf(),
        ensures
            r.1 <= MAX_LIMBO_KEYS,
            self.spec_anchor().index == 0 && !r.2 ==> (
                forall|k: int| 0 <= k < self.spec_len()
                    && self.spec_entries()[k].index > commit_index
                    && self.spec_entries()[k].term < current_term ==>
                        self.spec_entries()[k].key_hint != 0
                        && Self::spec_limbo_has_key(r.0, r.1, self.spec_entries()[k].key_hint)
            ),
    ))]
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
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                i <= self.len,
                count <= MAX_LIMBO_KEYS,
                count as nat == self.spec_limbo_prefix(commit_index, last_prior, i as int).0.len(),
                overflowed == self.spec_limbo_prefix(commit_index, last_prior, i as int).1,
                forall|m: int| 0 <= m < count as int ==>
                    keys[m] == self.spec_limbo_prefix(commit_index, last_prior, i as int).0[m],
                self.spec_anchor().index == 0 ==> (
                    forall|k: int| 0 <= k < self.spec_len() && self.spec_entries()[k].term < current_term ==>
                        self.spec_entries()[k].index <= last_prior
                ),
            decreases self.len - i,
        ))]
        while i < self.len {
            let e = self.entries[i];
            if e.index > commit_index && e.index <= last_prior {
                if e.key_hint == 0 {
                    // Key hint 0 = conservative wildcard touching all keys
                    overflowed = true;
                } else {
                    let mut seen = false;
                    let mut j = 0;
                    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
                        invariant
                            j <= count <= MAX_LIMBO_KEYS,
                            count as nat == self.spec_limbo_prefix(commit_index, last_prior, i as int).0.len(),
                            forall|m: int| 0 <= m < count as int ==>
                                keys[m] == self.spec_limbo_prefix(commit_index, last_prior, i as int).0[m],
                            seen <==> exists|m: int| 0 <= m < j as int && keys[m] == e.key_hint,
                        decreases count - j,
                    ))]
                    while j < count {
                        if keys[j] == e.key_hint {
                            seen = true;
                        }
                        j += 1;
                    }
                    #[cfg(verus_keep_ghost)]
                    vstd::prelude::proof! {
                        let prev = self.spec_limbo_prefix(commit_index, last_prior, i as int).0;
                        if seen {
                            let m = choose|m: int| 0 <= m < count as int && keys[m] == e.key_hint;
                            assert(prev[m] == e.key_hint);
                            assert(prev.contains(e.key_hint));
                        } else {
                            if prev.contains(e.key_hint) {
                                let m = choose|m: int| 0 <= m < prev.len() && prev[m] == e.key_hint;
                                assert(keys[m] == e.key_hint);
                                assert(false);
                            }
                        }
                    }
                    if !seen {
                        if count < MAX_LIMBO_KEYS {
                            keys[count] = e.key_hint;
                            count += 1;
                            #[cfg(verus_keep_ghost)]
                            vstd::prelude::proof! {
                                let prev = self.spec_limbo_prefix(commit_index, last_prior, i as int).0;
                                let next = self.spec_limbo_prefix(commit_index, last_prior, (i + 1) as int).0;
                                assert(self.spec_entries()[i as int] == e);
                                assert(next == prev.push(e.key_hint));
                                assert forall|m: int| 0 <= m < count as int implies keys[m] == next[m] by {
                                    if m == (count - 1) as int {
                                        assert(keys[m] == e.key_hint);
                                    } else {
                                        assert(keys[m] == prev[m]);
                                    }
                                }
                            }
                        } else {
                            overflowed = true;
                        }
                    }
                }
            }
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                assert(self.spec_entries()[i as int] == e);
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            if self.spec_anchor().index == 0 && !overflowed {
                self.lemma_spec_limbo_prefix_complete(
                    commit_index,
                    current_term,
                    last_prior,
                    self.spec_len(),
                );
                let pkeys = self.spec_limbo_prefix(commit_index, last_prior, self.spec_len()).0;
                assert forall|k: int| 0 <= k < self.spec_len()
                    && self.spec_entries()[k].index > commit_index
                    && self.spec_entries()[k].term < current_term
                implies self.spec_entries()[k].key_hint != 0
                    && Self::spec_limbo_has_key(keys, count, self.spec_entries()[k].key_hint) by {
                    let key = self.spec_entries()[k].key_hint;
                    assert(pkeys.contains(key));
                    let j = choose|j: int| 0 <= j < pkeys.len() && pkeys[j] == key;
                    assert(keys[j] == pkeys[j]);
                }
            }
        }
        (keys, count, overflowed)
    }

    /// Scans the ENTIRE log suffix strictly above `after_index` for any config entry
    /// (closes `etcd-io/raft#558` — never trusts volatile `commit_index` alone!).
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires self.spec_wf(),
    ))]
    pub fn has_conf_change_after(&self, after_index: LogIndex) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                i <= self.len,
            decreases self.len - i,
        ))]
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

    /// How far a replica with this log may follow `leader_commit`. If the last change adds it, but an
    /// older one leaves it out, it stops before the older one until the last one is committed too.
    /// Otherwise it would take itself for removed if a new leader replaces the last change.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires self.spec_wf(),
        ensures self.spec_wave1_clean() ==> r == leader_commit,
    ))]
    pub(crate) fn commit_limit_for(
        &self,
        self_id: crate::types::NodeId,
        leader_commit: LogIndex,
    ) -> LogIndex {
        if !self.latest_membership().all_members().contains(self_id) {
            return leader_commit;
        }
        let mut left_out_at = 0;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                i <= self.len,
                self.spec_wave1_clean() ==> left_out_at == 0,
            decreases self.len - i,
        ))]
        while i < self.len {
            let e = self.entries[i];
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                if self.spec_wave1_clean() {
                    assert(e == self.spec_entries()[i as int]);
                }
            }
            if e.index <= leader_commit {
                match e.kind {
                    EntryKind::EnterJoint(m) | EntryKind::LeaveJoint(m) => {
                        if m.all_members().contains(self_id) {
                            left_out_at = 0;
                        } else if left_out_at == 0 {
                            left_out_at = e.index;
                        }
                    }
                    EntryKind::Data | EntryKind::NoOp | EntryKind::EndLease => {}
                }
            }
            i += 1;
        }
        if left_out_at == 0 {
            leader_commit
        } else {
            left_out_at.saturating_sub(1)
        }
    }

    /// Highest index of any config entry in the log (`anchor.index` if none in window).
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires self.spec_wf(),
    ))]
    pub fn last_conf_change_index(&self) -> LogIndex {
        let mut last = self.anchor.index;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                i <= self.len,
            decreases self.len - i,
        ))]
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
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires self.spec_wf(),
        ensures self.spec_wave1_clean() ==> r == self.spec_anchor().membership,
    ))]
    pub fn membership_at(&self, upto_index: LogIndex) -> Membership {
        let mut m = self.anchor.membership;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                i <= self.len,
                self.spec_wave1_clean() ==> m == self.anchor.membership,
            decreases self.len - i,
        ))]
        while i < self.len {
            let e = self.entries[i];
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                if self.spec_wave1_clean() {
                    assert(e == self.spec_entries()[i as int]);
                }
            }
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
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires self.spec_wf(),
    ))]
    pub fn committed_removal_transitioned_out(
        &self,
        upto_index: LogIndex,
        self_id: crate::types::NodeId,
    ) -> bool {
        self.committed_departures(upto_index).1.contains(self_id)
    }

    /// Returns the latest committed removal boundary and the replicas it removed.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires self.spec_wf(),
    ))]
    pub(crate) fn committed_departures(&self, upto_index: LogIndex) -> (LogIndex, NodeSet) {
        let mut prev_before_joint = self.anchor.membership;
        let mut prev_cfg = self.anchor.membership;
        let mut cur_cfg = self.anchor.membership;
        let mut prev_was_enter_joint = false;
        let mut leave_index = 0;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                i <= self.len,
            decreases self.len - i,
        ))]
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
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires self.spec_wf(),
    ))]
    pub fn max_ts_latest_upto(&self, upto_index: LogIndex) -> u64 {
        let mut best = self.anchor.max_compacted_ts_latest;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                i <= self.len,
            decreases self.len - i,
        ))]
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
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires self.spec_wf(),
        ensures self.spec_wave1_clean() ==> r == self.spec_anchor().membership,
    ))]
    pub fn latest_membership(&self) -> Membership {
        let mut m = self.anchor.membership;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                i <= self.len,
                self.spec_wave1_clean() ==> m == self.anchor.membership,
            decreases self.len - i,
        ))]
        while i < self.len {
            let e = self.entries[i];
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                if self.spec_wave1_clean() {
                    assert(e == self.spec_entries()[i as int]);
                }
            }
            m = entry_membership_or(e.kind, m);
            i += 1;
        }
        m
    }

    /// Sum of `payload_bytes` strictly above `commit_index` (2-of-3 quorum-paced admission).
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires self.spec_wf(),
    ))]
    pub fn uncommitted_payload_bytes(&self, commit_index: LogIndex) -> u64 {
        let mut total = 0u64;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                i <= self.len,
            decreases self.len - i,
        ))]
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
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r => ensures matches!(kind, EntryKind::Data | EntryKind::NoOp | EntryKind::EndLease) ==> r == fallback
))]
const fn entry_membership_or(kind: EntryKind, fallback: Membership) -> Membership {
    match kind {
        EntryKind::EnterJoint(cfg) | EntryKind::LeaveJoint(cfg) => cfg,
        EntryKind::Data | EntryKind::NoOp | EntryKind::EndLease => fallback,
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    impl LogWindow {
        pub open(crate) spec fn spec_anchor(&self) -> SnapshotAnchor {
            self.anchor
        }

        pub closed spec fn spec_len(&self) -> int {
            self.len as int
        }

        pub closed spec fn spec_entries(&self) -> Seq<EntryMeta> {
            Seq::new(self.len as nat, |i: int| self.entries[i])
        }

        pub closed spec fn spec_local_ts(&self) -> Seq<u64> {
            Seq::new(self.len as nat, |i: int| self.local_ts[i])
        }

        pub closed spec fn spec_faulty_bits(&self) -> u64 {
            self.faulty_bits
        }

        pub closed spec fn spec_anchor_local_ts(&self) -> Option<u64> {
            self.anchor_local_ts
        }

        pub open spec fn spec_wf(&self) -> bool {
            0 <= self.spec_len() <= MAX_LOG_WINDOW as int
            && self.spec_entries().len() == self.spec_len()
            && self.spec_local_ts().len() == self.spec_len()
            && self.spec_anchor().index as int + self.spec_len() <= u64::MAX as int
            && self.spec_anchor().dedup_ring.spec_wf()
            && (forall|i: int| 0 <= i < self.spec_len() ==>
                (#[trigger] self.spec_entries()[i]).index == (self.spec_anchor().index as int + 1 + i) as u64)
        }

        pub open spec fn spec_hash_chain_wf(&self) -> bool {
            forall|i: int| 0 <= i < self.spec_len() ==>
                (#[trigger] self.spec_entries()[i]).parent_hash == (if i == 0 {
                    self.spec_anchor().entry_hash
                } else {
                    self.spec_entries()[i - 1].entry_hash
                })
        }

        pub open spec fn spec_wave1_clean(&self) -> bool {
            &&& self.spec_wf()
            &&& self.spec_anchor().index == 0
            &&& self.spec_anchor().term == 0
            &&& self.spec_faulty_bits() == 0u64
            &&& self.spec_hash_chain_wf()
            &&& (forall|i: int| 0 <= i < self.spec_len() ==> {
                let k = (#[trigger] self.spec_entries()[i]).kind;
                k is Data || k is NoOp
            })
        }

        pub open spec fn spec_last_index(&self) -> LogIndex {
            (self.spec_anchor().index as int + self.spec_len()) as u64
        }

        pub open spec fn spec_last_term(&self) -> Term {
            if self.spec_len() == 0 {
                self.spec_anchor().term
            } else {
                self.spec_entries()[self.spec_len() - 1].term
            }
        }

        pub open spec fn spec_last_hash(&self) -> Digest {
            if self.spec_len() == 0 {
                self.spec_anchor().entry_hash
            } else {
                self.spec_entries()[self.spec_len() - 1].entry_hash
            }
        }

        pub open spec fn spec_get(&self, index: LogIndex) -> Option<EntryMeta> {
            if index <= self.spec_anchor().index {
                None
            } else {
                let off = (index - self.spec_anchor().index - 1) as int;
                if off < self.spec_len() {
                    Some(self.spec_entries()[off])
                } else {
                    None
                }
            }
        }

        pub open spec fn spec_local_ts_of(&self, index: LogIndex) -> Option<u64> {
            if index == 0 {
                None
            } else if index == self.spec_anchor().index {
                self.spec_anchor_local_ts()
            } else if index < self.spec_anchor().index {
                None
            } else {
                let off = (index - self.spec_anchor().index - 1) as int;
                if off < self.spec_len() {
                    Some(self.spec_local_ts()[off])
                } else {
                    None
                }
            }
        }

        pub open spec fn spec_term_of(&self, index: LogIndex) -> Option<Term> {
            if index == self.spec_anchor().index {
                Some(self.spec_anchor().term)
            } else if index < self.spec_anchor().index {
                None
            } else {
                match self.spec_get(index) {
                    Some(e) => Some(e.term),
                    None => None,
                }
            }
        }

        pub open spec fn spec_hash_of(&self, index: LogIndex) -> Option<Digest> {
            if index == self.spec_anchor().index {
                Some(self.spec_anchor().entry_hash)
            } else if index < self.spec_anchor().index {
                None
            } else {
                match self.spec_get(index) {
                    Some(e) => Some(e.entry_hash),
                    None => None,
                }
            }
        }

        pub open spec fn spec_ts_of(&self, index: LogIndex) -> Option<ClockInterval> {
            if index == 0 {
                None
            } else if index == self.spec_anchor().index {
                Some(self.spec_anchor().last_included_ts)
            } else {
                match self.spec_get(index) {
                    Some(e) => Some(e.ts),
                    None => None,
                }
            }
        }

        pub open spec fn spec_is_faulty(&self, index: LogIndex) -> bool {
            if index <= self.spec_anchor().index {
                false
            } else {
                let off = (index - self.spec_anchor().index - 1) as int;
                off < self.spec_len() && off < 64 && (self.spec_faulty_bits() & (1u64 << (off as u64))) != 0u64
            }
        }

        pub open spec fn spec_abs_entry(e: EntryMeta) -> crate::reflex_spec::AbsEntry {
            crate::reflex_spec::AbsEntry {
                term: e.term as nat,
                key: e.key_hint as nat,
                val: e.entry_hash as nat,
                ts: e.ts.earliest as nat,
            }
        }

        pub open spec fn spec_abs_log(&self) -> Seq<crate::reflex_spec::AbsEntry> {
            Seq::new(self.spec_len() as nat, |i: int| Self::spec_abs_entry(self.spec_entries()[i]))
        }

        pub open spec fn spec_limbo_has_key(
            keys: [KeyId; MAX_LIMBO_KEYS],
            count: usize,
            key: KeyId,
        ) -> bool {
            exists|j: int| 0 <= j < count as int && keys[j] == key
        }

        pub open spec fn spec_limbo_prefix(
            &self,
            commit_index: LogIndex,
            last_prior: LogIndex,
            i: int,
        ) -> (Seq<KeyId>, bool)
            decreases (if i > 0 { i } else { 0 }),
        {
            if i <= 0 {
                (Seq::empty(), false)
            } else {
                let (prev_keys, prev_ov) = self.spec_limbo_prefix(commit_index, last_prior, i - 1);
                let e = self.spec_entries()[i - 1];
                if e.index > commit_index && e.index <= last_prior {
                    if e.key_hint == 0 {
                        (prev_keys, true)
                    } else if prev_keys.contains(e.key_hint) {
                        (prev_keys, prev_ov)
                    } else if prev_keys.len() < MAX_LIMBO_KEYS as nat {
                        (prev_keys.push(e.key_hint), prev_ov)
                    } else {
                        (prev_keys, true)
                    }
                } else {
                    (prev_keys, prev_ov)
                }
            }
        }

        pub proof fn lemma_spec_limbo_prefix_complete(
            &self,
            commit_index: LogIndex,
            current_term: Term,
            last_prior: LogIndex,
            i: int,
        )
            requires
                self.spec_wf(),
                0 <= i <= self.spec_len(),
                self.spec_anchor().index == 0,
                forall|k: int| 0 <= k < self.spec_len() && self.spec_entries()[k].term < current_term ==>
                    self.spec_entries()[k].index <= last_prior,
            ensures
                self.spec_limbo_prefix(commit_index, last_prior, i).0.len() <= MAX_LIMBO_KEYS as nat,
                !self.spec_limbo_prefix(commit_index, last_prior, i).1 ==> (
                    forall|k: int| 0 <= k < i
                        && self.spec_entries()[k].index > commit_index
                        && self.spec_entries()[k].term < current_term ==>
                            self.spec_entries()[k].key_hint != 0
                            && self.spec_limbo_prefix(commit_index, last_prior, i).0.contains(self.spec_entries()[k].key_hint)
                ),
            decreases i,
        {
            if i > 0 {
                self.lemma_spec_limbo_prefix_complete(commit_index, current_term, last_prior, i - 1);
                let (prev_keys, prev_ov) = self.spec_limbo_prefix(commit_index, last_prior, i - 1);
                let (cur_keys, cur_ov) = self.spec_limbo_prefix(commit_index, last_prior, i);
                if !cur_ov {
                    assert(!prev_ov);
                    let e = self.spec_entries()[i - 1];
                    assert forall|k: int| 0 <= k < i
                        && self.spec_entries()[k].index > commit_index
                        && self.spec_entries()[k].term < current_term
                    implies self.spec_entries()[k].key_hint != 0
                        && cur_keys.contains(self.spec_entries()[k].key_hint) by {
                        if k == i - 1 {
                            assert(e.index <= last_prior);
                            assert(e.key_hint != 0);
                            if prev_keys.contains(e.key_hint) {
                                assert(cur_keys == prev_keys);
                            } else {
                                assert(cur_keys == prev_keys.push(e.key_hint));
                                assert(cur_keys[cur_keys.len() - 1] == e.key_hint);
                            }
                        } else {
                            let key = self.spec_entries()[k].key_hint;
                            assert(prev_keys.contains(key));
                            if cur_keys != prev_keys {
                                let j = choose|j: int| 0 <= j < prev_keys.len() && prev_keys[j] == key;
                                assert(cur_keys[j] == prev_keys[j]);
                            }
                        }
                    }
                }
            }
        }
    }
}
