//! `unanime-kernel` — Proof-native, `#![no_std]`, `#![forbid(unsafe_code)]`,
//! zero-dependency consensus safety kernel for `unanime`.
//!
//! Co-designed 1-to-1 with `specs/tla/UnanimeBase.tla` and `UnanimeReconfig.tla`.

#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub mod log_window;
pub mod machine;
pub mod messages;
#[cfg(verus_keep_ghost)]
pub mod reflex_bridge;
#[cfg(verus_keep_ghost)]
pub mod reflex_spec;
pub mod types;

pub use log_window::{AppendOutcome, LogWindow};
pub use machine::{
    CtrlQueryState, NodeState, PeerProgress, PendingSend, PendingWalWrite, PersistedState,
    VolatileState, authorize_read, begin_wal_write, build_local_snapshot_anchor,
    compaction_needed_for_members, crash_recover, failover_rank, forget_wal_write,
    log_at_least_as_up_to_date, next_owned_term, start_pre_vote_canary, step,
};
#[cfg(feature = "trace")]
pub use messages::TraceRecord;
pub use messages::{
    CtrlSlotStatus, Effect, Input, NetMsg, PersistAckKind, ProposeError, SafeHaltReason,
    StepEffects,
};
#[cfg(feature = "fault-injection")]
pub use types::FaultMutants;
pub use types::{
    ClientId, ClockInterval, ClockMode, DedupEntry, DedupRing, Digest, EntryKind, EntryMeta,
    KernelConfig, KeyId, LOG_WINDOW_CONTROL_HEADROOM, LogIndex, MAX_DEDUP_ENTRIES, MAX_LIMBO_KEYS,
    MAX_LOG_WINDOW, MAX_PEERS, MAX_PENDING_SENDS, MAX_PENDING_WAL, MAX_STEP_EFFECTS, Membership,
    NodeId, NodeSet, PersistId, ReadAuth, Role, SeqNo, SnapshotAnchor, Term,
};

#[cfg(kani)]
mod kani_proofs {
    use super::*;

    /// Proves disjoint term ownership (`(T' - 1) % MAX_PEERS == (id - 1) % MAX_PEERS`) and strict
    /// monotonicity across all valid `NodeId` pairs in `1..=MAX_PEERS`, even after replacement.
    #[kani::proof]
    fn kani_disjoint_term_ownership() {
        let n: usize = kani::any();
        kani::assume((1..=MAX_PEERS).contains(&n));
        let a: NodeId = kani::any();
        let b: NodeId = kani::any();
        kani::assume(a >= 1 && (a as usize) <= MAX_PEERS);
        kani::assume(b >= 1 && (b as usize) <= MAX_PEERS);
        kani::assume(a != b);
        let base: Term = kani::any();
        // Bound base to 0..10_000 for fast CBMC bitblasting of `%`; Lean 4 covers unbounded u64.
        kani::assume(base < 10_000);

        let ta = next_owned_term(a, base, n);
        let tb = next_owned_term(b, base, n);
        assert!(ta > base);
        assert!(tb > base);
        assert!((ta - 1) % (MAX_PEERS as u64) != (tb - 1) % (MAX_PEERS as u64));
        assert!(ta != tb);
    }

    /// Proves Joint Consensus quorum intersection: any two quorums of `(C_old, C_new)`
    /// intersect in BOTH `C_old` and `C_new`.
    #[kani::proof]
    fn kani_joint_quorum_intersection() {
        let raw_old: u16 = kani::any();
        let raw_new: u16 = kani::any();
        let raw_q1: u16 = kani::any();
        let raw_q2: u16 = kani::any();
        let mask: u16 = (1u16 << MAX_PEERS) - 1;
        let voters_old = NodeSet::from_raw(raw_old & mask);
        let voters_new = NodeSet::from_raw(raw_new & mask);
        let q1 = NodeSet::from_raw(raw_q1 & mask);
        let q2 = NodeSet::from_raw(raw_q2 & mask);
        kani::assume(!voters_old.is_empty());

        let m = Membership {
            voters_old,
            voters_new,
            learners: NodeSet::EMPTY,
            outgoing_learners: NodeSet::EMPTY,
        };
        if m.is_quorum(q1) && m.is_quorum(q2) {
            let shared = q1.intersect(q2);
            assert!(!shared.intersect(voters_old).is_empty());
            if m.is_joint() {
                assert!(!shared.intersect(voters_new).is_empty());
            }
        }
    }

    /// Proves Raft Fig. 2 Rule 3: a matching duplicate `AppendReq` NEVER truncates
    /// suffix entries from `LogWindow`.
    #[kani::proof]
    fn kani_rule3_duplicate_append_preserves_suffix() {
        let t1: Term = kani::any();
        let t2: Term = kani::any();
        kani::assume(t1 >= 1 && t2 >= t1);

        let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
        let mut lw = PersistedState::bootstrap(voters).log;
        let e1 = EntryMeta {
            index: 1,
            term: t1,
            parent_hash: 0,
            entry_hash: 0xAA,
            payload_digest: 1,
            payload_bytes: 64,
            ts: ClockInterval::exact(10),
            key_hint: 1,
            client_id: 1,
            seq_no: 1,
            kind: EntryKind::Data,
        };
        let e2 = EntryMeta {
            index: 2,
            term: t2,
            parent_hash: 0xAA,
            entry_hash: 0xBB,
            payload_digest: 2,
            payload_bytes: 64,
            ts: ClockInterval::exact(11),
            key_hint: 1,
            client_id: 1,
            seq_no: 2,
            kind: EntryKind::Data,
        };
        assert!(lw.push_new(e1, 10).is_ok());
        assert!(lw.push_new(e2, 11).is_ok());

        let outcome = lw.apply_append_entry(0, 0, e1, 12);
        assert!(matches!(
            outcome,
            AppendOutcome::Accepted {
                last_index: 2,
                was_matching_duplicate: true,
                truncated_conflict: false
            }
        ));
        assert!(lw.last_index() == 2);
        assert!(lw.get(2) == Some(e2));
    }

    /// Proves LeaseGuard Mode B (`LocalMonotonic`) NEVER authorizes an inherited
    /// prior-term read (`commit_term < staged_term`) and NEVER authorizes after expiry.
    #[kani::proof]
    fn kani_leaseguard_mode_b_safety() {
        let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
        let mut pers = PersistedState::bootstrap(voters);
        let prior_term: Term = kani::any();
        let cur_term: Term = kani::any();
        kani::assume(prior_term >= 1 && cur_term > prior_term);
        pers.term = cur_term;

        let e1 = EntryMeta {
            index: 1,
            term: prior_term,
            parent_hash: 0,
            entry_hash: 0x11,
            payload_digest: 1,
            payload_bytes: 64,
            ts: ClockInterval::exact(10),
            key_hint: 1,
            client_id: 1,
            seq_no: 1,
            kind: EntryKind::Data,
        };
        assert!(pers.log.push_new(e1, 10).is_ok());

        let cfg = KernelConfig {
            self_id: 1,
            clock_mode: ClockMode::LocalMonotonic,
            lease_delta: 20,
            drift_epsilon: 2,
            detect_ticks: 30,
            rank_stagger_ticks: 6,
            max_uncommitted_bytes: 1024,
            max_inflight_msgs: 8,
            max_inflight_bytes: 1024,
            liveness_fabric_enabled: false,
        };
        let mut st = crash_recover(cfg, pers, ClockInterval::exact(10));
        st.volatile.role = Role::Leader;
        st.volatile.staged_term = cur_term;
        st.volatile.commit_index = 1;

        let now_t: u64 = kani::any();
        let key: KeyId = kani::any();
        let auth = authorize_read(&st, key, ClockInterval::exact(now_t));
        assert!(auth == ReadAuth::NoLease);
    }

    /// Proves LeaseGuard Mode A (`BoundedUncertainty`) NEVER authorizes a read once
    /// `commit_ts.earliest + lease_delta < now.latest`.
    #[kani::proof]
    fn kani_leaseguard_mode_a_expiry_safety() {
        let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
        let mut pers = PersistedState::bootstrap(voters);
        pers.term = 1;
        let ts_earliest: u64 = kani::any();
        let lease_delta: u64 = kani::any();
        let now_latest: u64 = kani::any();
        kani::assume(ts_earliest <= 1_000_000);
        kani::assume(lease_delta <= 1_000_000);
        kani::assume(ts_earliest + lease_delta < now_latest);

        let e1 = EntryMeta {
            index: 1,
            term: 1,
            parent_hash: 0,
            entry_hash: 0x11,
            payload_digest: 1,
            payload_bytes: 64,
            ts: ClockInterval::bounded(ts_earliest, ts_earliest + 2),
            key_hint: 1,
            client_id: 1,
            seq_no: 1,
            kind: EntryKind::Data,
        };
        assert!(pers.log.push_new(e1, ts_earliest).is_ok());

        let cfg = KernelConfig {
            self_id: 1,
            clock_mode: ClockMode::BoundedUncertainty,
            lease_delta,
            drift_epsilon: 0,
            detect_ticks: 30,
            rank_stagger_ticks: 6,
            max_uncommitted_bytes: 1024,
            max_inflight_msgs: 8,
            max_inflight_bytes: 1024,
            liveness_fabric_enabled: false,
        };
        let mut st = crash_recover(cfg, pers, ClockInterval::exact(ts_earliest));
        st.volatile.role = Role::Leader;
        st.volatile.staged_term = 1;
        st.volatile.commit_index = 1;

        let auth = authorize_read(
            &st,
            1,
            ClockInterval::bounded(now_latest.saturating_sub(2), now_latest),
        );
        assert!(auth == ReadAuth::NoLease);
    }
}
