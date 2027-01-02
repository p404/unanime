//! Pure deterministic state machine for `unanime-kernel`:
//! explicit `PersistedState` vs `VolatileState`, `PersistAck` barrier,
//! forward-before-leader-sync, disjoint-term ranked Pre-Vote, Joint Consensus,
//! LeaseGuard Mode A/B + limbo region, and CTRL `nack_quorum`.

use crate::log_window::{AppendOutcome, LogWindow};
use crate::messages::{
    CtrlSlotStatus, Effect, Input, NetMsg, PersistAckKind, ProposeError, SafeHaltReason,
    StepEffects,
};
#[cfg(feature = "fault-injection")]
use crate::types::FaultMutants;
use crate::types::{
    ClientId, ClockInterval, ClockMode, EntryKind, EntryMeta, KernelConfig, KeyId,
    LOG_WINDOW_CONTROL_HEADROOM, LogIndex, MAX_LOG_WINDOW, MAX_PEERS, MAX_PENDING_SENDS,
    MAX_PENDING_WAL, Membership, NodeId, NodeSet, PersistId, ReadAuth, Role, SeqNo, SnapshotAnchor,
    Term, mix128,
};
pub use crate::types::{DedupEntry, DedupRing};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Durable replica state persisted across crashes via 5-copy superblock + 2-ring WAL.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
pub struct PersistedState {
    /// Durable monotonic term.
    pub term: Term,
    /// Durable vote in `term` (`0` = None).
    pub voted_for: NodeId,
    /// Durable WAL prefix + snapshot anchor + CTRL `.faulty` bitset.
    pub log: LogWindow,
    /// Reserved fortified leader ID (`0` when unused).
    pub fortified_lead: NodeId,
    /// Reserved fortified store epoch (`0` when unused).
    pub fortified_lead_epoch: u64,
    /// Bounded 64-entry deterministic client deduplication ring at `log.anchor.index`.
    pub dedup: DedupRing,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl PersistedState {
    /// Creates an empty initial persisted state for a fresh cluster bootstrap.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures
            r.term == 0,
            r.voted_for == 0,
            r.log.spec_wf(),
            r.log.spec_wave1_clean(),
            r.log.spec_len() == 0,
            r.log.spec_abs_log() == Seq::<crate::reflex_spec::AbsEntry>::empty(),
            r.log.spec_anchor().membership == (Membership {
                voters_old: initial_voters,
                voters_new: NodeSet::spec_empty(),
                learners: NodeSet::spec_empty(),
                outgoing_learners: NodeSet::spec_empty(),
            }),
            r.log.spec_anchor().dedup_ring.spec_wf(),
            r.dedup.spec_wf(),
    ))]
    pub const fn bootstrap(initial_voters: NodeSet) -> Self {
        Self::bootstrap_with_learners(initial_voters, NodeSet::EMPTY)
    }

    /// Creates an empty initial persisted state naming both initial voters and initial
    /// non-voting learners (lets a joining learner start with an open `RemovalLatch`).
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures
            r.term == 0,
            r.voted_for == 0,
            r.log.spec_wf(),
            r.log.spec_wave1_clean(),
            r.log.spec_len() == 0,
            r.log.spec_abs_log() == Seq::<crate::reflex_spec::AbsEntry>::empty(),
            r.log.spec_anchor().membership == (Membership {
                voters_old: initial_voters,
                voters_new: NodeSet::spec_empty(),
                learners: initial_learners,
                outgoing_learners: NodeSet::spec_empty(),
            }),
            r.log.spec_anchor().dedup_ring.spec_wf(),
            r.dedup.spec_wf(),
    ))]
    pub const fn bootstrap_with_learners(
        initial_voters: NodeSet,
        initial_learners: NodeSet,
    ) -> Self {
        let anchor = SnapshotAnchor {
            index: 0,
            term: 0,
            entry_hash: 0,
            parent_hash: 0,
            state_checksum: 0,
            last_included_ts: ClockInterval::exact(0),
            max_compacted_ts_latest: 0,
            membership: Membership {
                voters_old: initial_voters,
                voters_new: NodeSet::EMPTY,
                learners: initial_learners,
                outgoing_learners: NodeSet::EMPTY,
            },
            dedup_ring: DedupRing::new(),
        };
        Self {
            term: 0,
            voted_for: 0,
            log: LogWindow::new(anchor),
            fortified_lead: 0,
            fortified_lead_epoch: 0,
            dedup: DedupRing::new(),
        }
    }
}

/// Deferred WAL write held strictly until `persisted.term >= entry.term`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
pub struct PendingWalWrite {
    /// Correlated persistence ID matching any `PendingSend` awaiting this WAL write.
    pub persist_id: PersistId,
    /// Entry metadata to persist once `persisted.term >= entry.term`.
    pub entry: EntryMeta,
    /// True only when `LogWindow` genuinely truncated a conflicting suffix.
    pub truncate_suffix: bool,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl PendingWalWrite {
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        ensures Self::EMPTY.persist_id == 0
    ))]
    const EMPTY: Self = Self {
        persist_id: 0,
        entry: EntryMeta::ZERO,
        truncate_suffix: false,
    };
}

/// Outbound message held strictly until `Input::PersistAck(persist_id)` completes
/// AND `persisted.term >= min_persisted_term`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
pub struct PendingSend {
    /// Required persistence barrier ID (`0` = WAL barrier already cleared, awaiting HardState term).
    pub persist_id: PersistId,
    /// Minimum durable `persisted.term` required before this message may leave.
    pub min_persisted_term: Term,
    /// Recipient peer ID.
    pub to: NodeId,
    /// True = control priority lane; False = bulk data lane.
    pub is_control: bool,
    /// Message to emit once barrier clears.
    pub msg: NetMsg,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl PendingSend {
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        ensures Self::EMPTY.persist_id == 0
    ))]
    const EMPTY: Self = Self {
        persist_id: 0,
        min_persisted_term: 0,
        to: 0,
        is_control: true,
        msg: NetMsg::CtrlRepairReq { term: 0, index: 0 },
    };
}

/// Per-peer replication progress & Layer-1 dual-bounded `Inflights` tracking.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Default))]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
pub struct PeerProgress {
    /// Highest log index confirmed durably persisted on this peer.
    pub match_index: LogIndex,
    /// Next log index to send to this peer.
    pub next_index: LogIndex,
    /// Current number of unacknowledged in-flight entries.
    pub inflight_msgs: u16,
    /// Current unacknowledged in-flight payload bytes (soft byte bound).
    pub inflight_bytes: u64,
    /// Last tick on which this peer confirmed liveness (for `CheckQuorum`).
    pub last_ack_tick: u64,
    /// True when peer is in Probe mode (after drop or rejection).
    pub probing: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Default for PeerProgress {
        fn default() -> (r: Self)
            ensures
                r.match_index == 0,
                r.next_index == 0,
                r.inflight_msgs == 0,
                r.inflight_bytes == 0,
                r.last_ack_tick == 0,
                !r.probing,
        {
            Self {
                match_index: 0,
                next_index: 0,
                inflight_msgs: 0,
                inflight_bytes: 0,
                last_ack_tick: 0,
                probing: false,
            }
        }
    }
}

/// Active CTRL repair query tracker for an uncommitted `.faulty` slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Default))]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
pub struct CtrlQueryState {
    /// Index currently being resolved (`0` = none).
    pub target_index: LogIndex,
    /// Peers that returned explicit clean non-faulty `Nack`.
    pub nack_peers: NodeSet,
    /// Peers that returned `Faulty`.
    pub faulty_peers: NodeSet,
    /// Minimum suffix term floor under which `nack_peers` were collected; any increase
    /// invalidates prior NACKs collected under an older lower floor.
    pub min_term: Term,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Default for CtrlQueryState {
        fn default() -> (r: Self)
            ensures
                r.target_index == 0,
                r.nack_peers == NodeSet::spec_empty(),
                r.faulty_peers == NodeSet::spec_empty(),
                r.min_term == 0,
        {
            Self {
                target_index: 0,
                nack_peers: NodeSet::EMPTY,
                faulty_peers: NodeSet::EMPTY,
                min_term: 0,
            }
        }
    }
}

/// Volatile state reset cleanly on `crash_recover`.
#[derive(Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
pub struct VolatileState {
    /// Current consensus role.
    pub role: Role,
    /// In-memory term (`>= persisted.term`, may lead while superblock persist is in flight).
    pub staged_term: Term,
    /// In-memory vote (`0` = None).
    pub staged_voted_for: NodeId,
    /// Volatile log (on Leader, may lead `persisted.log` by forwarded-before-sync entries).
    pub vol_log: LogWindow,
    /// Outbound messages held behind `PersistAck` barriers (Rule P1).
    pub(crate) pending_sends: [PendingSend; MAX_PENDING_SENDS],
    pub(crate) pending_sends_len: usize,
    /// Deferred WAL writes held until `persisted.term >= entry.term`.
    pub(crate) pending_wal_writes: [PendingWalWrite; MAX_PENDING_WAL],
    pub(crate) pending_wal_writes_len: usize,
    /// Monotonic generator for `PersistId`.
    pub next_persist_id: PersistId,
    /// Highest log index known committed by a quorum.
    pub commit_index: LogIndex,
    /// Pending follower `leader_commit` ceiling staged for `PersistAck(Wal)`.
    pub(crate) staged_leader_commit: LogIndex,
    /// Highest uncapped `leader_commit` observed from valid leaders (catch-up latch guard).
    pub known_leader_commit: LogIndex,
    /// Highest index delivered to local state machine (`<= min(commit_index, persisted.log.last_index())`).
    pub applied_index: LogIndex,
    /// Per-peer replication & Layer-1 flow-control state (`peers[id - 1]`).
    pub peers: [PeerProgress; MAX_PEERS],
    /// Committed removals that this leader repeats to each removed peer on every tick.
    ///
    /// An acknowledgement does not end this: a replica that knows of its removal sends nothing,
    /// so it left the replica before the removal took effect there.
    pub(crate) pending_departed_commit: [LogIndex; MAX_PEERS],
    /// Voters that granted `VoteResp` in `staged_term`.
    pub votes_granted: NodeSet,
    /// Voters that granted `PreVoteResp` for the active Pre-Vote probe.
    pub pre_votes_granted: NodeSet,
    /// Active Pre-Vote target term (`0` when not in `PreCandidate`).
    pub pre_vote_term: Term,
    /// True if the active Pre-Vote was started with `bypass_leader_stickiness`.
    pub pre_vote_bypass_stickiness: bool,
    /// Volatile burned-term escape floor (never mutates durable term).
    pub pre_vote_base_term: Term,
    /// Tick at which next election / Pre-Vote attempt fires.
    pub election_deadline_tick: u64,
    /// Consecutive election retry count (`0` uses deterministic rank stagger; `>= 1` adds jitter).
    pub election_attempt: u32,
    /// Last tick a valid leader heartbeat/append was observed.
    pub last_leader_contact_tick: u64,
    /// Last tick a majority of voters confirmed liveness to this Leader (`CheckQuorum`).
    pub last_quorum_ack_tick: u64,
    /// Current known leader ID (`0` = unknown).
    pub current_leader: NodeId,
    /// Sticky removal fence once this node has been removed from active membership.
    pub removal_latch: bool,
    /// Term in which an `EndLease` entry was proposed (immediately revokes leader reads/proposals).
    pub end_lease_proposed_term: Term,
    /// Term in which an `EndLease` entry committed (lets successor skip LeaseGuard wait).
    pub end_lease_committed_term: Term,
    /// Staged inbound snapshot persist ID (`0` = none).
    pub(crate) staged_snapshot_id: PersistId,
    /// Staged inbound snapshot anchor awaiting `PersistAck(Snapshot)`.
    pub(crate) staged_snapshot_anchor: SnapshotAnchor,
    /// Peer that sent the staged inbound snapshot (`0` = local compaction).
    pub(crate) staged_snapshot_from: NodeId,
    /// When this replica last offered its snapshot to each damaged peer (`0` = never).
    pub(crate) snapshot_offer_tick: [u64; MAX_PEERS],
    /// Highest index for which the leader has already emitted a local compaction request.
    pub(crate) staged_compaction_index: LogIndex,
    /// Current `LeadSupportUntil` reported by `LivenessProvider`.
    pub current_lsu: u64,
    /// Peak `LSU` observed in the current leader term (`LSU == max_lsu` required for conf change!).
    pub max_lsu: u64,
    /// Highest HLC/clock timestamp observed (CockroachDB Theorem 4.7 causal clock propagation).
    pub observed_max_clock: u64,
    /// Deterministic client-session deduplication ring.
    pub dedup: DedupRing,
    /// CTRL uncommitted-slot repair/NACK accumulator.
    pub ctrl_query: CtrlQueryState,
    /// If `Some`, replica has fail-closed halted on unrecoverable storage fault.
    pub halted: Option<SafeHaltReason>,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl VolatileState {
    /// Committed removal index still being advertised to `peer`, or zero.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures
            NodeSet::spec_valid_id(peer) ==> r == self.spec_pending_departed_commit()[(peer - 1) as int],
            !NodeSet::spec_valid_id(peer) ==> r == 0,
    ))]
    pub const fn pending_departure(&self, peer: NodeId) -> LogIndex {
        if NodeSet::valid_id(peer) {
            self.pending_departed_commit[(peer - 1) as usize]
        } else {
            0
        }
    }

    /// Number of WAL writes currently deferred inside the kernel behind `PersistAck(HardState)`.
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures r as int == self.spec_pending_wal_writes_len(),
    ))]
    pub const fn pending_wal_writes_len(&self) -> usize {
        self.pending_wal_writes_len
    }
}

impl Clone for VolatileState {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

/// Complete `unanime-kernel` replica state.
#[derive(Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
pub struct NodeState {
    /// Static kernel configuration.
    pub cfg: KernelConfig,
    /// Durable state (5-copy superblock + 2-ring WAL).
    pub persisted: PersistedState,
    /// Volatile state (reset on crash-restart).
    pub volatile: VolatileState,
    /// Reaching negative-control mutant switches (`fault-injection` feature only).
    #[cfg(feature = "fault-injection")]
    pub mutants: FaultMutants,
}

impl Clone for NodeState {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r => ensures
        r as int == (if (a as int) * (b as int) > u64::MAX as int { u64::MAX as int } else { (a as int) * (b as int) }),
))]
const fn sat_mul_u64(a: u64, b: u64) -> u64 {
    if b == 0 {
        0
    } else if a > u64::MAX / b {
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            assert((a as int) * (b as int) > u64::MAX as int) by (nonlinear_arith)
                requires b > 0, a > u64::MAX / b;
        }
        u64::MAX
    } else {
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            assert((a as int) * (b as int) <= u64::MAX as int) by (nonlinear_arith)
                requires b > 0, a <= u64::MAX / b;
        }
        a * b
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r => ensures r == (opt == Some(val)),
))]
const fn opt_u64_eq_val(opt: Option<u64>, val: u64) -> bool {
    match opt {
        Some(v) => v == val,
        None => false,
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r => ensures r == (opt == Some(val)),
))]
const fn opt_u128_eq_val(opt: Option<u128>, val: u128) -> bool {
    match opt {
        Some(v) => v == val,
        None => false,
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r => ensures r == (a == b),
))]
const fn opt_u64_eq(a: Option<u64>, b: Option<u64>) -> bool {
    match (a, b) {
        (Some(x), Some(y)) => x == y,
        (None, None) => true,
        _ => false,
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r => ensures r == (a == b),
))]
const fn opt_u128_eq(a: Option<u128>, b: Option<u128>) -> bool {
    match (a, b) {
        (Some(x), Some(y)) => x == y,
        (None, None) => true,
        _ => false,
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r => ensures r == matches!(role, Role::Follower | Role::RecoveringHead),
))]
const fn is_follower_or_recovering(role: Role) -> bool {
    match role {
        Role::Follower | Role::RecoveringHead => true,
        Role::PreCandidate | Role::Candidate | Role::Leader => false,
    }
}

#[allow(clippy::needless_bool)]
#[inline]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r => ensures r == (enabled && current_lsu < max_lsu),
))]
const fn lsu_blocks_reconfig(enabled: bool, current_lsu: u64, max_lsu: u64) -> bool {
    if enabled && current_lsu < max_lsu {
        true
    } else {
        false
    }
}

#[allow(clippy::if_same_then_else, clippy::needless_bool)]
#[inline]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r => ensures r == (role == Role::Leader
        || (current_leader != 0 && current_leader != ignore_sender
            && (if now_earliest >= last_contact { (now_earliest - last_contact) as u64 } else { 0u64 }) < detect_ticks)),
))]
const fn is_leader_fresh(
    role: Role,
    current_leader: NodeId,
    ignore_sender: NodeId,
    now_earliest: u64,
    last_contact: u64,
    detect_ticks: u64,
) -> bool {
    match role {
        Role::Leader => true,
        Role::Follower | Role::PreCandidate | Role::Candidate | Role::RecoveringHead => {
            if current_leader != 0
                && current_leader != ignore_sender
                && now_earliest.saturating_sub(last_contact) < detect_ticks
            {
                true
            } else {
                false
            }
        }
    }
}

#[allow(clippy::if_same_then_else, clippy::needless_bool)]
#[inline]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r => ensures r == (role == Role::Leader || (!bypass_leader_stickiness && leader_fresh)),
))]
const fn pre_vote_has_active_leader(
    role: Role,
    bypass_leader_stickiness: bool,
    leader_fresh: bool,
) -> bool {
    match role {
        Role::Leader => true,
        Role::Follower | Role::PreCandidate | Role::Candidate | Role::RecoveringHead => {
            if !bypass_leader_stickiness && leader_fresh {
                true
            } else {
                false
            }
        }
    }
}

#[allow(clippy::if_same_then_else, clippy::needless_bool)]
#[inline]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r => ensures r == (a || b),
))]
const fn bool_or(a: bool, b: bool) -> bool {
    if a {
        true
    } else if b {
        true
    } else {
        false
    }
}

#[allow(clippy::needless_bool)]
#[inline]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r => ensures r == (a && b),
))]
const fn bool_and(a: bool, b: bool) -> bool {
    if a && b { true } else { false }
}

#[inline]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r => ensures r == match opt { Some(v) => v != val, None => false },
))]
const fn opt_u64_ne_val(opt: Option<u64>, val: u64) -> bool {
    match opt {
        Some(v) => v != val,
        None => false,
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r => ensures r == match opt { Some(v) => v < limit, None => false },
))]
const fn opt_u64_lt(opt: Option<u64>, limit: u64) -> bool {
    match opt {
        Some(v) => v < limit,
        None => false,
    }
}

/**
 * Reconstructs volatile replica state after a restart from durable persisted state.
 * `crash_recover` stamps all recovered `LocalMonotonic` log entries with `boot_now.latest`
 * (preventing fast-reboot Mode B lease overlap) and enters `Role::RecoveringHead` if any
 * slot in `persisted.log` is marked CTRL `.faulty`.
 */
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r =>
    requires
        persisted.log.spec_wf(),
    ensures
        r.cfg == cfg,
        r.persisted.term == persisted.term,
        r.persisted.voted_for == persisted.voted_for,
        r.persisted.log.spec_wf(),
        r.persisted.log.spec_anchor() == persisted.log.spec_anchor(),
        r.persisted.log.spec_entries() == persisted.log.spec_entries(),
        r.persisted.log.spec_abs_log() == persisted.log.spec_abs_log(),
        r.persisted.log.spec_faulty_bits() == persisted.log.spec_faulty_bits(),
        persisted.log.spec_wave1_clean() ==> r.persisted.log.spec_wave1_clean(),
        r.volatile.spec_vol_log() == r.persisted.log,
        r.volatile.spec_staged_term() == persisted.term,
        r.volatile.spec_staged_voted_for() == persisted.voted_for,
        r.volatile.spec_pending_sends_len() == 0,
        r.volatile.spec_pending_wal_writes_len() == 0,
        r.volatile.spec_next_persist_id() == 1,
        r.volatile.spec_commit_index() == persisted.log.spec_anchor().index,
        r.volatile.spec_staged_leader_commit() == persisted.log.spec_anchor().index,
        r.volatile.spec_applied_index() == persisted.log.spec_anchor().index,
        r.volatile.spec_votes_granted() == NodeSet::spec_empty(),
        r.volatile.spec_end_lease_proposed_term() == 0,
        r.volatile.spec_end_lease_committed_term() == 0,
        r.volatile.spec_staged_snapshot_id() == 0,
        r.volatile.spec_staged_compaction_index() == 0,
        r.volatile.spec_observed_max_clock() == boot_now.latest,
        r.volatile.spec_halted() is None,
        persisted.log.spec_faulty_bits() == 0u64 ==> (
            r.volatile.spec_role() == Role::Follower
            && r.volatile.spec_ctrl_query().target_index == 0
        ),
        persisted.log.spec_wave1_clean() && persisted.log.spec_anchor().membership.spec_all_members().spec_contains(cfg.self_id) ==> !r.volatile.spec_removal_latch(),
        persisted.log.spec_anchor().dedup_ring.spec_wf() ==> r.volatile.spec_dedup().spec_wf(),
        forall|k: int| 0 <= k < MAX_PEERS as int ==> r.volatile.spec_peers()[k].match_index == 0u64,
        forall|k: int| 0 <= k < MAX_PEERS as int ==> r.volatile.spec_pending_departed_commit()[k] == 0,
))]
pub fn crash_recover(
    cfg: KernelConfig,
    mut persisted: PersistedState,
    boot_now: ClockInterval,
) -> NodeState {
    if cfg.clock_mode == ClockMode::LocalMonotonic {
        persisted.log.stamp_reboot_local_ts(boot_now.latest);
    }

    let damaged = persisted.log.has_any_faulty();
    let initial_role = if damaged {
        Role::RecoveringHead
    } else {
        Role::Follower
    };

    let membership = persisted.log.latest_membership();
    // A damaged WAL entry may re-add this node. Keep recovery traffic flowing while
    // RecoveringHead fences voting, campaigning and client operations.
    let removed = bool_and(
        !damaged,
        bool_and(
            !persisted
                .log
                .anchor
                .membership
                .all_members()
                .contains(cfg.self_id),
            !membership.all_members().contains(cfg.self_id),
        ),
    );
    let rank = failover_rank(cfg.self_id, persisted.term, membership.voters_old);
    let initial_deadline = boot_now
        .earliest
        .saturating_add(cfg.detect_ticks)
        .saturating_add(sat_mul_u64(rank, cfg.rank_stagger_ticks));

    let anchor_idx = persisted.log.anchor.index;
    let boot_anchor = persisted.log.anchor;
    // Restore client deduplication state strictly from the durable `anchor.dedup_ring`
    // at `anchor_idx` (since `applied_index` resets to `anchor_idx` and post-anchor
    // committed entries replay from `persisted.log`). Merging uncompacted post-anchor
    // `persisted.dedup` records here would evict older anchored entries before replay.
    let boot_dedup = boot_anchor.dedup_ring;
    persisted.dedup = boot_dedup;

    let volatile = VolatileState {
        role: initial_role,
        staged_term: persisted.term,
        staged_voted_for: persisted.voted_for,
        vol_log: persisted.log,
        pending_sends: [PendingSend::EMPTY; MAX_PENDING_SENDS],
        pending_sends_len: 0,
        pending_wal_writes: [PendingWalWrite::EMPTY; MAX_PENDING_WAL],
        pending_wal_writes_len: 0,
        next_persist_id: 1,
        commit_index: anchor_idx,
        staged_leader_commit: anchor_idx,
        known_leader_commit: anchor_idx,
        applied_index: anchor_idx,
        peers: [PeerProgress::default(); MAX_PEERS],
        pending_departed_commit: [0; MAX_PEERS],
        votes_granted: NodeSet::EMPTY,
        pre_votes_granted: NodeSet::EMPTY,
        pre_vote_term: 0,
        pre_vote_bypass_stickiness: false,
        pre_vote_base_term: persisted.term,
        election_deadline_tick: initial_deadline,
        election_attempt: 0,
        last_leader_contact_tick: boot_now.earliest,
        last_quorum_ack_tick: boot_now.earliest,
        current_leader: 0,
        removal_latch: removed,
        end_lease_proposed_term: 0,
        end_lease_committed_term: 0,
        staged_snapshot_id: 0,
        staged_snapshot_anchor: boot_anchor,
        staged_snapshot_from: 0,
        snapshot_offer_tick: [0; MAX_PEERS],
        staged_compaction_index: 0,
        current_lsu: 0,
        max_lsu: 0,
        observed_max_clock: boot_now.latest,
        dedup: boot_dedup,
        ctrl_query: CtrlQueryState::default(),
        halted: None,
    };

    let mut state = NodeState {
        cfg,
        persisted,
        volatile,
        #[cfg(feature = "fault-injection")]
        mutants: FaultMutants::default(),
    };
    // P1-#4 / D-9: Initialize `ctrl_query.target_index` on boot whenever `.faulty` slots exist
    // so `handle_tick` immediately issues `CtrlRepairReq` without needing an external trigger.
    if state.persisted.log.has_any_faulty() {
        refresh_recovery_role(&mut state);
    }
    state
}

/**
 * Records that the host has taken the WAL write of `entry` and may run it at any time.
 *
 * If the write replaces an older entry, that entry and everything after it leave
 * `persisted.log` now, not when the write is acknowledged. The disk may have lost them by then,
 * and a term change in between would bring them back as if they were still durable.
 * Hosts that run `step` themselves must call this before they start the write.
 */
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).volatile == old(state).volatile,
        final(state).persisted.term == old(state).persisted.term,
        final(state).persisted.voted_for == old(state).persisted.voted_for,
        final(state).persisted.log.spec_wf(),
        final(state).persisted.log.spec_anchor() == old(state).persisted.log.spec_anchor(),
        old(state).persisted.log.spec_wave1_clean() ==> (
            final(state).persisted.log.spec_wave1_clean()
            && (if 1 <= entry.index && entry.index as int <= old(state).persisted.log.spec_len()
                && (old(state).persisted.log.spec_entries()[entry.index as int - 1].term != entry.term
                    || old(state).persisted.log.spec_entries()[entry.index as int - 1].entry_hash != entry.entry_hash)
            {
                let keep = entry.index as int - 1;
                final(state).persisted.log.spec_entries() == old(state).persisted.log.spec_entries().take(keep)
                && final(state).persisted.log.spec_abs_log() == old(state).persisted.log.spec_abs_log().take(keep)
            } else {
                *final(state) == *old(state)
            })
        ),
))]
pub fn begin_wal_write(state: &mut NodeState, entry: EntryMeta) {
    let log = &mut state.persisted.log;
    let replaces = if log.is_faulty(entry.index) {
        !log.can_repair_faulty_slot(entry)
    } else {
        match log.get(entry.index) {
            Some(old) => old.term != entry.term || old.entry_hash != entry.entry_hash,
            None => false,
        }
    };
    if replaces {
        log.truncate_tail_to(entry.index.saturating_sub(1));
    }
}

/**
 * Computes the next disjoint election term owned by `self_id` above `base`.
 * For distinct valid `a, b in 1..=MAX_PEERS`, `next_owned_term` returns a term
 * strictly greater than `base` with `(term - 1) % MAX_PEERS == (self_id - 1) % MAX_PEERS`,
 * making same-term split votes structurally impossible even after replica replacement.
 */
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r => ensures
        NodeSet::spec_valid_id(self_id) && (base as int) + (MAX_PEERS as int) <= u64::MAX as int ==> (
            r > base
            && ((r as int) - 1) % (MAX_PEERS as int) == ((self_id as int) - 1) % (MAX_PEERS as int)
        ),
))]
pub const fn next_owned_term(self_id: NodeId, base: Term, _voter_count: usize) -> Term {
    let n = MAX_PEERS as u64;
    let target_rem = ((self_id.saturating_sub(1)) as u64) % n;
    let mut cand = base.saturating_add(1);
    let rem = cand.saturating_sub(1) % n;
    if rem <= target_rem {
        cand = cand.saturating_add(target_rem - rem);
    } else {
        cand = cand.saturating_add(n - (rem - target_rem));
    }
    cand
}

/// Deterministic failover rank `0..MAX_PEERS-1` from previous term `prev_term` (uses
/// `MAX_PEERS` stride so replaced replicas with higher IDs never collide in rank).
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r => ensures r < MAX_PEERS as u64,
))]
pub const fn failover_rank(self_id: NodeId, prev_term: Term, voters: NodeSet) -> u64 {
    if voters.is_empty() {
        return 0;
    }
    let n = MAX_PEERS as u64;
    let idx = ((self_id.saturating_sub(1)) as u64) % n;
    let prev = prev_term % n;
    (idx + n - prev) % n
}

/// Triggers a fail-slow canary rotation from a follower: starts a
/// stickiness-bypassing PreVote (and propagates `force_transfer = true` into the
/// subsequent `VoteReq` once PreVote quorum is reached), while an active `Role::Leader`
/// continues to reject PreVotes against itself.
pub fn start_pre_vote_canary(state: &mut NodeState, now: ClockInterval) -> StepEffects {
    step(state, Input::TriggerCanaryRotation { now })
}

/// Replays client deduplication records from `log` over `from_index..=upto_index`
/// onto `ring` in exact log order. Returns `None` if any slot in the range is absent.
/// Written with loop flags (no `return`/`break` inside loop) for Aeneas extraction.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r =>
    requires
        ring.spec_wf(),
        log.spec_wf(),
    ensures
        r is Some ==> r.unwrap().spec_wf(),
))]
fn replay_dedup_range(
    mut ring: DedupRing,
    log: &LogWindow,
    from_index: LogIndex,
    upto_index: LogIndex,
) -> Option<DedupRing> {
    if from_index > upto_index {
        return Some(ring);
    }
    let mut ok = true;
    let mut idx = from_index;
    let mut done = false;
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        invariant
            ring.spec_wf(),
            log.spec_wf(),
            from_index <= idx <= upto_index,
        decreases (if done { 0int } else { (upto_index - idx) as int + 1 }),
    ))]
    while !done {
        match log.get(idx) {
            Some(slot) => ring.record(slot.client_id, slot.seq_no, idx),
            None => ok = false,
        }
        if idx == upto_index || !ok {
            done = true;
        } else {
            idx += 1;
        }
    }
    if ok { Some(ring) } else { None }
}

/// Builds a verified local compaction `SnapshotAnchor` at `anchor_index`, embedding the
/// exact membership, LeaseGuard `max_compacted_ts_latest`, and `DedupRing`.
/// Returns `None` if `anchor_index` is not strictly above the current anchor, exceeds
/// `applied_index`, crosses a lost-header (`term == 0 || entry_hash == 0`) faulty slot,
/// or lacks metadata at `anchor_index`.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r =>
    requires
        state.persisted.log.spec_wf(),
        state.persisted.log.spec_anchor().dedup_ring.spec_wf(),
        state.volatile.spec_vol_log().spec_wf(),
    ensures
        r is Some ==> r.unwrap().dedup_ring.spec_wf(),
))]
pub fn build_local_snapshot_anchor(
    state: &NodeState,
    anchor_index: LogIndex,
) -> Option<SnapshotAnchor> {
    if anchor_index <= state.persisted.log.anchor.index
        || anchor_index > state.volatile.applied_index
    {
        return None;
    }
    if state.persisted.log.has_unknown_header_upto(anchor_index) {
        return None;
    }
    let entry_opt = match state.volatile.vol_log.get(anchor_index) {
        Some(e) => Some(e),
        None => state.persisted.log.get(anchor_index),
    };
    #[allow(clippy::question_mark)]
    let e = match entry_opt {
        Some(e) => e,
        None => return None,
    };
    if e.term == 0 || e.entry_hash == 0 {
        return None;
    }
    let snap_membership = state.volatile.vol_log.membership_at(anchor_index);
    // Keep the evidence of membership transitions while repairing damage or catching up.
    // Compact to a configuration omitting this node only after its removal is established.
    if !snap_membership.all_members().contains(state.cfg.self_id)
        && (state.persisted.log.has_any_faulty()
            || anchor_index < state.volatile.known_leader_commit
            || state
                .volatile
                .vol_log
                .latest_membership()
                .all_members()
                .contains(state.cfg.self_id)
            || !state
                .persisted
                .log
                .committed_removal_transitioned_out(anchor_index, state.cfg.self_id))
    {
        return None;
    }
    let mut a = state.persisted.log.anchor;
    a.index = anchor_index;
    a.term = e.term;
    a.entry_hash = e.entry_hash;
    a.parent_hash = e.parent_hash;
    a.last_included_ts = e.ts;
    let max_ts = state.volatile.vol_log.max_ts_latest_upto(anchor_index);
    if max_ts > a.max_compacted_ts_latest {
        a.max_compacted_ts_latest = max_ts;
    }
    a.membership = snap_membership;
    // Reconstruct the exact deduplication ring as of `anchor_index` from the prior
    // durable anchor and the committed log prefix `(anchor.index + 1)..=anchor_index`.
    // Reading `state.volatile.dedup` directly would miss records evicted by entries
    // applied after `anchor_index`.
    #[allow(clippy::question_mark)]
    let dedup_ring = match replay_dedup_range(
        state.persisted.log.anchor.dedup_ring,
        &state.persisted.log,
        state.persisted.log.anchor.index.saturating_add(1),
        anchor_index,
    ) {
        Some(ring) => ring,
        None => return None,
    };
    a.dedup_ring = dedup_ring;
    Some(a)
}

/// Returns `Some(applied_index)` when a newly added and applied member is missing
/// from the leader's snapshot membership.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r =>
    requires
        state.persisted.log.spec_wf(),
        state.volatile.spec_vol_log().spec_wf(),
    ensures
        state.volatile.spec_vol_log().spec_wave1_clean() ==> r is None,
))]
pub fn compaction_needed_for_members(state: &NodeState) -> Option<LogIndex> {
    if state.volatile.role != Role::Leader {
        return None;
    }
    let anchor_i = state.volatile.vol_log.anchor.index;
    if state.volatile.applied_index <= anchor_i {
        return None;
    }
    if state
        .persisted
        .log
        .has_unknown_header_upto(state.volatile.applied_index)
    {
        return None;
    }
    let anchor_members = state.volatile.vol_log.anchor.membership.all_members();
    let applied_members = state
        .volatile
        .vol_log
        .membership_at(state.volatile.applied_index)
        .all_members();
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        if state.volatile.spec_vol_log().spec_wave1_clean() {
            assert(state.volatile.vol_log.spec_wave1_clean());
            assert(applied_members == state.volatile.vol_log.spec_anchor().membership.spec_all_members());
            let ab = anchor_members.spec_bits();
            let mb = applied_members.spec_bits();
            assert(mb == ab);
            assert((mb & !ab) == 0u16) by (bit_vector) requires mb == ab;
        }
    }
    if (applied_members.raw() & !anchor_members.raw()) != 0 {
        Some(state.volatile.applied_index)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(state).volatile.vol_log.spec_wave1_clean(),
        old(out).spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(out).spec_wf(),
        old(state).volatile.vol_log.spec_wave1_clean() ==> (
            *final(state) == *old(state)
            && final(out).spec_effects() == old(out).spec_effects()
        ),
))]
fn stage_membership_snapshot(state: &mut NodeState, out: &mut StepEffects) {
    if !out.has_room() {
        return;
    }
    let index = match compaction_needed_for_members(state) {
        Some(index) if index > state.volatile.staged_compaction_index => index,
        _ => return,
    };
    if let Some(anchor) = build_local_snapshot_anchor(state, index) {
        let persist_id = alloc_persist_id(state);
        if out.push(Effect::PersistSnapshot { persist_id, anchor }) {
            state.volatile.staged_compaction_index = index;
        }
    }
}

/// Whether `log` holds an intact entry at the end of the snapshot that is not the snapshot's entry.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        log.spec_wf(),
))]
fn contradicts_entry(log: &LogWindow, anchor: &SnapshotAnchor) -> bool {
    match log.get(anchor.index) {
        Some(e) => bool_and(
            !log.is_faulty(anchor.index),
            bool_or(e.term != anchor.term, e.entry_hash != anchor.entry_hash),
        ),
        None => false,
    }
}

/// Stages a local snapshot that contains the removal at `removal_index`, for a removed replica
/// behind the current snapshot. It ends at the last applied entry, because that is the state the
/// host has. Does nothing while the host still has to confirm one that contains the removal.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(out).spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.vol_log == old(state).volatile.vol_log,
        final(out).spec_wf(),
))]
fn stage_departure_snapshot(state: &mut NodeState, removal_index: LogIndex, out: &mut StepEffects) {
    let index = state.volatile.applied_index;
    if !out.has_room()
        || index < removal_index
        || state.volatile.staged_compaction_index >= removal_index
    {
        return;
    }
    if let Some(anchor) = build_local_snapshot_anchor(state, index) {
        let persist_id = alloc_persist_id(state);
        if out.push(Effect::PersistSnapshot { persist_id, anchor }) {
            state.volatile.staged_compaction_index = index;
        }
    }
}

/// Standard Raft log-completeness predicate: `(t1, i1) >= (t2, i2)`.
#[inline]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r => ensures r == crate::reflex_spec::log_at_least_as_up_to_date(t1 as nat, i1 as nat, t2 as nat, i2 as nat),
))]
pub const fn log_at_least_as_up_to_date(t1: Term, i1: LogIndex, t2: Term, i2: LogIndex) -> bool {
    (t1 > t2) || (t1 == t2 && i1 >= i2)
}

/**
 * Authorizes a local linearizable read under LeaseGuard.
 * `authorize_read` returns `ReadAuth::NoLease` if the replica is halted, removed, not Leader,
 * has unsynced `persisted.term != staged_term`, has `commit_index == 0`, or has an expired lease;
 * in `LocalMonotonic` mode it returns `NoLease` for inherited prior-term commits (`commit_term != staged_term`);
 * in `BoundedUncertainty` mode it returns `LimboBlocked` if `key` overlaps `(commit_index, last_prior_term_index]`.
 */
/**
 * @cc [owner:p404,label:safety] lease-guard-read-fence
 * `authorize_read` returns `ReadAuth::NoLease` whenever halted, removed, non-leader, unsynced
 * (`persisted.term != staged_term`), after `EndLease` proposed/committed in `staged_term`, on
 * `commit_index == 0`, on expired lease, or in Mode A when inheriting from a term terminated by
 * `EndLease` (`commit_term <= end_lease_committed_term` or `EntryKind::EndLease`), or in Mode B
 * when `commit_term != staged_term`; in Mode A inherited reads, keys overlapping the limbo region
 * `(commit_index, last_prior_term_index]` return `ReadAuth::LimboBlocked`.
 */
#[allow(rustdoc::broken_intra_doc_links)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r =>
    requires state.volatile.spec_vol_log().spec_wf(),
    ensures
        matches!(r, ReadAuth::LocalImmediate { .. }) ==> (
            state.volatile.spec_halted() is None
            && !state.volatile.spec_removal_latch()
            && state.volatile.spec_role() == Role::Leader
            && state.persisted.term == state.volatile.spec_staged_term()
            && state.volatile.spec_commit_index() > 0
            && state.volatile.spec_vol_log().spec_term_of(state.volatile.spec_commit_index()) is Some
            && (state.volatile.spec_vol_log().spec_anchor().index == 0 ==> {
                let ci = state.volatile.spec_commit_index() as int;
                &&& 1 <= ci <= state.volatile.spec_vol_log().spec_len()
                &&& match state.cfg.clock_mode {
                    ClockMode::BoundedUncertainty =>
                        (state.volatile.spec_vol_log().spec_entries()[ci - 1].ts.earliest as int) + (state.cfg.lease_delta as int) >= now.latest as int
                        && (state.volatile.spec_vol_log().spec_entries()[ci - 1].term == state.volatile.spec_staged_term()
                            || (key != 0
                                && !crate::reflex_spec::key_in_limbo(
                                    state.volatile.spec_vol_log().spec_abs_log(),
                                    state.volatile.spec_commit_index() as nat,
                                    state.volatile.spec_staged_term() as nat,
                                    key as nat,
                                ))),
                    ClockMode::LocalMonotonic =>
                        state.volatile.spec_vol_log().spec_entries()[ci - 1].term == state.volatile.spec_staged_term()
                        && (state.volatile.spec_vol_log().spec_local_ts()[ci - 1] as int) + (state.cfg.lease_delta as int) > now.latest as int,
                }
            })
        ),
))]
pub fn authorize_read(state: &NodeState, key: KeyId, now: ClockInterval) -> ReadAuth {
    if state.volatile.halted.is_some() || state.volatile.removal_latch {
        return ReadAuth::NoLease;
    }
    if state.volatile.role != Role::Leader {
        return ReadAuth::NoLease;
    }
    if state.persisted.term != state.volatile.staged_term {
        return ReadAuth::NoLease;
    }
    // P0-1: Once EndLease is proposed or committed in this term, this leader MUST
    // immediately stop serving local reads (successor may skip the LeaseGuard wait).
    if state.volatile.staged_term > 0
        && state.volatile.end_lease_proposed_term == state.volatile.staged_term
    {
        return ReadAuth::NoLease;
    }
    if state.volatile.staged_term > 0
        && state.volatile.end_lease_committed_term == state.volatile.staged_term
    {
        return ReadAuth::NoLease;
    }

    let commit_idx = state.volatile.commit_index;
    if commit_idx == 0 {
        return ReadAuth::NoLease;
    }

    let commit_term = match state.volatile.vol_log.term_of(commit_idx) {
        Some(t) => t,
        None => return ReadAuth::NoLease,
    };

    // Holt #4 (`etcd#533`): even in a 1-voter singleton, Mode B (and non-limbo own-term)
    // requires a valid lease entry, never bypassing lease expiry or prior-term checks.
    #[cfg(feature = "fault-injection")]
    if state.mutants.singleton_read_before_commit
        && state.volatile.vol_log.latest_membership().voters_old.len() == 1
    {
        return ReadAuth::LocalImmediate {
            read_index: commit_idx,
        };
    }

    match state.cfg.clock_mode {
        ClockMode::BoundedUncertainty => {
            let commit_ts = match state.volatile.vol_log.ts_of(commit_idx) {
                Some(ts) => ts,
                None => return ReadAuth::NoLease,
            };
            // LeaseGuard §3.3: log[commitIndex].ts.earliest + Delta >= now.latest
            if commit_ts.earliest.saturating_add(state.cfg.lease_delta) < now.latest {
                return ReadAuth::NoLease;
            }
            if commit_term == state.volatile.staged_term {
                return ReadAuth::LocalImmediate {
                    read_index: commit_idx,
                };
            }
            // Never inherit a Mode A read lease from a term whose lease was terminated
            // by a committed `EndLease`, or directly from an `EndLease` entry itself.
            if state.volatile.end_lease_committed_term > 0
                && commit_term <= state.volatile.end_lease_committed_term
            {
                return ReadAuth::NoLease;
            }
            match state.volatile.vol_log.get(commit_idx) {
                Some(commit_entry) if matches!(commit_entry.kind, EntryKind::EndLease) => {
                    return ReadAuth::NoLease;
                }
                Some(_) => {}
                // The entry was compacted, so it may have been an `EndLease`.
                None => return ReadAuth::NoLease,
            }
            // Inherited lease: check limbo region (commit_index, last_prior_term_index]
            #[cfg(feature = "fault-injection")]
            if state.mutants.ignore_limbo_region {
                return ReadAuth::LocalImmediate {
                    read_index: commit_idx,
                };
            }
            let (limbo_keys, limbo_len, overflowed) = state
                .volatile
                .vol_log
                .limbo_keys(commit_idx, state.volatile.staged_term);
            if overflowed || key == 0 {
                return ReadAuth::LimboBlocked {
                    wait_term: state.volatile.staged_term,
                };
            }
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
                invariant
                    i <= limbo_len <= crate::types::MAX_LIMBO_KEYS,
                    forall|j: int| 0 <= j < i ==> limbo_keys[j] != key,
                decreases limbo_len - i,
            ))]
            while i < limbo_len {
                if limbo_keys[i] == key {
                    return ReadAuth::LimboBlocked {
                        wait_term: state.volatile.staged_term,
                    };
                }
                i += 1;
            }
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                if state.volatile.vol_log.spec_anchor().index == 0 {
                    assert(!crate::reflex_spec::key_in_limbo(
                        state.volatile.vol_log.spec_abs_log(),
                        state.volatile.commit_index as nat,
                        state.volatile.staged_term as nat,
                        key as nat,
                    )) by {
                        if crate::reflex_spec::key_in_limbo(
                            state.volatile.vol_log.spec_abs_log(),
                            state.volatile.commit_index as nat,
                            state.volatile.staged_term as nat,
                            key as nat,
                        ) {
                            let k = choose|k: int|
                                state.volatile.commit_index as int <= k < state.volatile.vol_log.spec_abs_log().len()
                                && state.volatile.vol_log.spec_abs_log()[k].term < state.volatile.staged_term as nat
                                && (state.volatile.vol_log.spec_abs_log()[k].key == 0nat
                                    || state.volatile.vol_log.spec_abs_log()[k].key == key as nat);
                            assert(state.volatile.vol_log.spec_entries()[k].index == (k + 1) as u64);
                            assert(state.volatile.vol_log.spec_entries()[k].index > commit_idx);
                            assert(state.volatile.vol_log.spec_entries()[k].term < state.volatile.staged_term);
                            assert(state.volatile.vol_log.spec_entries()[k].key_hint != 0);
                            let j = choose|j: int| 0 <= j < limbo_len as int && limbo_keys[j] == state.volatile.vol_log.spec_entries()[k].key_hint;
                            assert(limbo_keys[j] == key);
                            assert(false);
                        }
                    }
                }
            }
            ReadAuth::LocalImmediate {
                read_index: commit_idx,
            }
        }
        ClockMode::LocalMonotonic => {
            // LeaseGuard §5.3: inherited lease reads are UNSAFE with local monotonic timers only!
            if commit_term != state.volatile.staged_term {
                return ReadAuth::NoLease;
            }
            let local_ts = match state.volatile.vol_log.local_ts_of(commit_idx) {
                Some(t) => t,
                None => return ReadAuth::NoLease,
            };
            let max_valid_age = state
                .cfg
                .lease_delta
                .saturating_sub(state.cfg.drift_epsilon);
            if now.latest.saturating_sub(local_ts) < max_valid_age {
                ReadAuth::LocalImmediate {
                    read_index: commit_idx,
                }
            } else {
                ReadAuth::NoLease
            }
        }
    }
}

/**
 * Advances the deterministic consensus state machine by one `Input` event.
 * Once `state.volatile.halted` is `Some(_)`, `step` emits zero effects and performs zero
 * state transitions (fail-closed halt on unrecoverable CTRL corruption or hash-chain break).
 */
/**
 * @cc [owner:p404,label:safety] halt-and-persist-before-send
 * Once `state.volatile.halted` is `Some(_)`, `step` emits zero effects and performs zero
 * transitions. While running, no `VoteReq`, `VoteResp`, or `AppendResp(success: true)` leaves
 * before its backing `HardState` or `Wal` persistence barrier completes, and WAL acks never
 * advance past a `.faulty` predecessor slot.
 */
#[allow(rustdoc::broken_intra_doc_links)]
pub fn step(state: &mut NodeState, input: Input) -> StepEffects {
    let mut out = StepEffects::new();
    if state.volatile.halted.is_some() {
        return out;
    }

    match input {
        Input::Tick { now, retry_jitter } => {
            advance_observed_clock(state, now.latest);
            handle_tick(state, now, retry_jitter, &mut out);
        }
        Input::Propose {
            client_id,
            seq_no,
            key_hint,
            payload_digest,
            payload_bytes,
            kind,
            now,
        } => {
            advance_observed_clock(state, now.latest);
            // P1-6: Reject direct membership entries via `Input::Propose`; callers MUST go
            // through `Input::ProposeReconfig` so joint/LSU/single-inflight guards apply.
            if matches!(kind, EntryKind::EnterJoint(_) | EntryKind::LeaveJoint(_)) {
                out.push(Effect::ProposeRejected {
                    client_id,
                    seq_no,
                    reason: ProposeError::InvalidMembership,
                });
            } else {
                // `EndLease` ends the lease for every key, and hint 0 means "all keys".
                let key_hint = if matches!(kind, EntryKind::EndLease) {
                    0
                } else {
                    key_hint
                };
                handle_propose(
                    state,
                    client_id,
                    seq_no,
                    key_hint,
                    payload_digest,
                    payload_bytes,
                    kind,
                    now,
                    &mut out,
                );
            }
        }
        Input::ProposeReconfig {
            target_voters,
            target_learners,
            now,
        } => {
            advance_observed_clock(state, now.latest);
            handle_propose_reconfig(state, target_voters, target_learners, now, &mut out);
        }
        Input::RequestTakeoverHandoff { target } => {
            handle_takeover_handoff_request(state, target, &mut out);
        }
        Input::NetRecv { from, msg, now } => {
            advance_observed_clock(state, now.latest);
            handle_net_recv(state, from, msg, now, &mut out);
        }
        Input::PersistAck {
            persist_id,
            kind,
            now,
        } => {
            advance_observed_clock(state, now.latest);
            handle_persist_ack(state, persist_id, kind, now, &mut out);
        }
        Input::LocalCorruptSlot {
            index,
            is_proven_torn_tail,
        } => {
            handle_local_corrupt_slot(state, index, is_proven_torn_tail, &mut out);
        }
        Input::PeerUnreachable { peer } => {
            if NodeSet::valid_id(peer) {
                let p = &mut state.volatile.peers[(peer - 1) as usize];
                p.probing = true;
                p.inflight_msgs = 0;
                p.inflight_bytes = 0;
            }
        }
        Input::UpdateLiveness { lsu } => {
            state.volatile.current_lsu = lsu;
            if state.volatile.role == Role::Leader && lsu > state.volatile.max_lsu {
                state.volatile.max_lsu = lsu;
            }
        }
        Input::TriggerCanaryRotation { now } => {
            advance_observed_clock(state, now.latest);
            handle_canary_rotation(state, now, &mut out);
        }
    }

    out
}

#[inline]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile == (VolatileState {
            observed_max_clock: if ts > old(state).volatile.observed_max_clock { ts } else { old(state).volatile.observed_max_clock },
            ..old(state).volatile
        }),
))]
fn advance_observed_clock(state: &mut NodeState, ts: u64) {
    if ts > state.volatile.observed_max_clock {
        state.volatile.observed_max_clock = ts;
    }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r => ensures
        r == old(state).volatile.next_persist_id,
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile == (VolatileState {
            next_persist_id: if old(state).volatile.next_persist_id < u64::MAX {
                (old(state).volatile.next_persist_id + 1) as u64
            } else {
                u64::MAX
            },
            ..old(state).volatile
        }),
))]
fn alloc_persist_id(state: &mut NodeState) -> PersistId {
    let id = state.volatile.next_persist_id;
    state.volatile.next_persist_id = state.volatile.next_persist_id.saturating_add(1);
    id
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r => ensures r == spec_gated_msg_term(msg),
))]
const fn gated_msg_term(msg: NetMsg) -> Term {
    match msg {
        NetMsg::VoteReq { term, .. }
        | NetMsg::VoteResp { term, .. }
        | NetMsg::AppendResp { term, .. } => term,
        _ => 0,
    }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.spec_same_except_pending_sends(old(state).volatile),
        final(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(state).volatile.spec_pending_sends_len() < MAX_PENDING_SENDS as int ==> (
            final(state).volatile.spec_pending_sends_len() == old(state).volatile.spec_pending_sends_len() + 1
            && final(state).volatile.spec_pending_sends() == old(state).volatile.spec_pending_sends().push(PendingSend {
                persist_id,
                min_persisted_term: spec_gated_msg_term(msg),
                to,
                is_control,
                msg,
            })
        ),
        old(state).volatile.spec_pending_sends_len() == MAX_PENDING_SENDS as int ==> (
            *final(state) == *old(state)
        ),
        forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
            old(state).volatile.spec_pending_sends().contains(final(state).volatile.spec_pending_sends()[k])
            || final(state).volatile.spec_pending_sends()[k] == (PendingSend {
                persist_id,
                min_persisted_term: spec_gated_msg_term(msg),
                to,
                is_control,
                msg,
            }),
))]
fn queue_pending_send(
    state: &mut NodeState,
    persist_id: PersistId,
    to: NodeId,
    is_control: bool,
    msg: NetMsg,
) {
    if state.volatile.pending_sends_len < MAX_PENDING_SENDS {
        state.volatile.pending_sends[state.volatile.pending_sends_len] = PendingSend {
            persist_id,
            min_persisted_term: gated_msg_term(msg),
            to,
            is_control,
            msg,
        };
        state.volatile.pending_sends_len += 1;
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            assert(state.volatile.spec_pending_sends() =~= old(state).volatile.spec_pending_sends().push(PendingSend {
                persist_id,
                min_persisted_term: spec_gated_msg_term(msg),
                to,
                is_control,
                msg,
            }));
            assert forall|k: int| 0 <= k < old(state).volatile.spec_pending_sends_len() implies
                old(state).volatile.spec_pending_sends().contains(state.volatile.spec_pending_sends()[k]) by {
                assert(old(state).volatile.spec_pending_sends()[k] == state.volatile.spec_pending_sends()[k]);
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        if old(state).volatile.spec_pending_sends_len() == MAX_PENDING_SENDS as int {
            assert forall|k: int| 0 <= k < state.volatile.spec_pending_sends_len() implies
                old(state).volatile.spec_pending_sends().contains(state.volatile.spec_pending_sends()[k]) by {
                assert(old(state).volatile.spec_pending_sends()[k] == state.volatile.spec_pending_sends()[k]);
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires old(out).spec_wf(),
    ensures
        final(out).spec_wf(),
        old(out).spec_len() < MAX_STEP_EFFECTS as int ==> (
            final(out).spec_effects() == old(out).spec_effects().push(
                if ps.is_control {
                    Effect::NetSendControl { to: ps.to, msg: ps.msg }
                } else {
                    Effect::NetSendData { to: ps.to, msg: ps.msg }
                }
            )
        ),
        old(out).spec_len() == MAX_STEP_EFFECTS as int ==> (
            final(out).spec_effects() == old(out).spec_effects()
        ),
))]
fn emit_pending_send(ps: PendingSend, out: &mut StepEffects) {
    if ps.is_control {
        out.push(Effect::NetSendControl {
            to: ps.to,
            msg: ps.msg,
        });
    } else {
        out.push(Effect::NetSendData {
            to: ps.to,
            msg: ps.msg,
        });
    }
}

#[allow(clippy::if_same_then_else, clippy::needless_bool)]
#[inline]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r => ensures r == (pid == acked_id || pid == 0),
))]
const fn hardstate_barrier_met(pid: PersistId, acked_id: PersistId) -> bool {
    if pid == acked_id {
        true
    } else if pid == 0 {
        true
    } else {
        false
    }
}

/// Releases HardState-bound messages and any WAL-cleared messages (`persist_id == 0`)
/// whose `min_persisted_term` is now satisfied by `state.persisted.term` (in-place, zero stack temp).
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(out).spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.spec_same_except_pending_sends(old(state).volatile),
        final(state).volatile.spec_pending_sends_len() <= old(state).volatile.spec_pending_sends_len(),
        final(out).spec_wf(),
        old(out).spec_len() <= final(out).spec_len() <= old(out).spec_len() + old(state).volatile.spec_pending_sends_len(),
        forall|k: int| 0 <= k < old(out).spec_len() ==> final(out).spec_effects()[k] == old(out).spec_effects()[k],
        old(state).volatile.role != Role::RecoveringHead
        && old(state).persisted.log.spec_faulty_bits() == 0u64 ==> (
            final(state).volatile.spec_pending_sends() == spec_hs_kept(
                old(state).volatile.spec_pending_sends(),
                acked_id,
                old(state).persisted.term,
            )
            && (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> {
                let eff = #[trigger] final(out).spec_effects()[k];
                exists|j: int| 0 <= j < old(state).volatile.spec_pending_sends_len() && {
                    let ps = #[trigger] old(state).volatile.spec_pending_sends()[j];
                    (ps.persist_id == acked_id || ps.persist_id == 0)
                    && old(state).persisted.term >= ps.min_persisted_term
                    && eff == spec_pending_send_effect(ps)
                }
            })
            && (old(out).spec_len() + old(state).volatile.spec_pending_sends_len() <= MAX_STEP_EFFECTS as int ==>
                final(out).spec_effects() == old(out).spec_effects() + spec_hs_emitted(
                    old(state).volatile.spec_pending_sends(),
                    acked_id,
                    old(state).persisted.term,
                ))
        ),
))]
fn flush_pending_sends_after_hardstate(
    state: &mut NodeState,
    acked_id: PersistId,
    out: &mut StepEffects,
) {
    let block_elections = bool_or(
        state.volatile.role == Role::RecoveringHead,
        state
            .persisted
            .log
            .has_faulty_above(state.volatile.commit_index),
    );
    let old_len = state.volatile.pending_sends_len;
    let mut kept_len = 0usize;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        invariant
            old_len == old(state).volatile.spec_pending_sends_len(),
            old_len <= MAX_PENDING_SENDS,
            0 <= kept_len <= i <= old_len,
            state.cfg == old(state).cfg,
            state.persisted == old(state).persisted,
            state.volatile.spec_same_except_pending_sends(old(state).volatile),
            state.volatile.pending_sends_len == old_len,
            out.spec_wf(),
            old(out).spec_len() <= out.spec_len() <= old(out).spec_len() + i,
            forall|k: int| 0 <= k < old(out).spec_len() ==> out.spec_effects()[k] == old(out).spec_effects()[k],
            forall|k: int| i as int <= k < old_len as int ==> state.volatile.pending_sends[k] == old(state).volatile.spec_pending_sends()[k],
            old(state).volatile.role != Role::RecoveringHead && old(state).persisted.log.spec_faulty_bits() == 0u64 ==> !block_elections,
            !block_elections ==> (
                Seq::new(kept_len as nat, |k: int| state.volatile.pending_sends[k])
                    == spec_hs_kept(old(state).volatile.spec_pending_sends().take(i as int), acked_id, state.persisted.term)
                && (forall|k: int| old(out).spec_len() <= k < out.spec_len() ==> {
                    let eff = #[trigger] out.spec_effects()[k];
                    exists|j: int| 0 <= j < i as int && {
                        let ps = #[trigger] old(state).volatile.spec_pending_sends()[j];
                        (ps.persist_id == acked_id || ps.persist_id == 0)
                        && state.persisted.term >= ps.min_persisted_term
                        && eff == spec_pending_send_effect(ps)
                    }
                })
                && (old(out).spec_len() + old_len <= MAX_STEP_EFFECTS as int ==>
                    out.spec_effects() == old(out).spec_effects() + spec_hs_emitted(old(state).volatile.spec_pending_sends().take(i as int), acked_id, state.persisted.term))
            ),
        decreases old_len - i,
    ))]
    while i < old_len {
        let ps = state.volatile.pending_sends[i];
        let barrier_met = hardstate_barrier_met(ps.persist_id, acked_id);
        let is_election_msg = matches!(ps.msg, NetMsg::VoteReq { .. } | NetMsg::VoteResp { .. });
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            let orig_sends = old(state).volatile.spec_pending_sends();
            assert(orig_sends.take((i + 1) as int).drop_last() =~= orig_sends.take(i as int));
            assert(orig_sends.take((i + 1) as int).last() == ps);
        }
        if block_elections && is_election_msg {
            // Drop queued vote messages once the replica enters recovery with an uncommitted faulty slot.
        } else if barrier_met && state.persisted.term >= ps.min_persisted_term {
            emit_pending_send(ps, out);
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                if !block_elections {
                    assert(old(state).volatile.spec_pending_sends()[i as int] == ps);
                    if old(out).spec_len() + old_len <= MAX_STEP_EFFECTS as int {
                        assert(out.spec_effects() =~= old(out).spec_effects() + spec_hs_emitted(old(state).volatile.spec_pending_sends().take((i + 1) as int), acked_id, state.persisted.term));
                    }
                }
            }
        } else {
            if kept_len != i {
                state.volatile.pending_sends[kept_len] = ps;
            }
            kept_len += 1;
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                if !block_elections {
                    assert(Seq::new(kept_len as nat, |k: int| state.volatile.pending_sends[k])
                        =~= spec_hs_kept(old(state).volatile.spec_pending_sends().take((i + 1) as int), acked_id, state.persisted.term));
                }
            }
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        let orig_sends = old(state).volatile.spec_pending_sends();
        assert(orig_sends.take(old_len as int) =~= orig_sends);
    }
    let mut z = kept_len;
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        invariant
            kept_len <= z <= old_len <= MAX_PENDING_SENDS,
            state.cfg == old(state).cfg,
            state.persisted == old(state).persisted,
            state.volatile.spec_same_except_pending_sends(old(state).volatile),
            !block_elections ==> Seq::new(kept_len as nat, |k: int| state.volatile.pending_sends[k])
                == spec_hs_kept(old(state).volatile.spec_pending_sends(), acked_id, state.persisted.term),
        decreases old_len - z,
    ))]
    while z < old_len {
        state.volatile.pending_sends[z] = PendingSend::EMPTY;
        z += 1;
    }
    state.volatile.pending_sends_len = kept_len;
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        let orig_sends = old(state).volatile.spec_pending_sends();
        assert(orig_sends.take(old_len as int) =~= orig_sends);
        if !block_elections {
            assert(state.volatile.spec_pending_sends() =~= spec_hs_kept(orig_sends, acked_id, state.persisted.term));
        }
    }
}

/// Releases WAL-bound messages only if `state.persisted.term >= ps.min_persisted_term`;
/// otherwise clears `persist_id = 0` so `PersistAck(HardState)` releases them once durable!
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(out).spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.spec_same_except_pending_sends(old(state).volatile),
        final(state).volatile.spec_pending_sends_len() <= old(state).volatile.spec_pending_sends_len(),
        final(out).spec_wf(),
        old(out).spec_len() <= final(out).spec_len() <= old(out).spec_len() + old(state).volatile.spec_pending_sends_len(),
        forall|k: int| 0 <= k < old(out).spec_len() ==> final(out).spec_effects()[k] == old(out).spec_effects()[k],
        final(state).volatile.spec_pending_sends() == spec_wal_kept(
            old(state).volatile.spec_pending_sends(),
            acked_id,
            old(state).persisted.term,
        ),
        forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> {
            let eff = #[trigger] final(out).spec_effects()[k];
            exists|j: int| 0 <= j < old(state).volatile.spec_pending_sends_len() && {
                let ps = #[trigger] old(state).volatile.spec_pending_sends()[j];
                ps.persist_id == acked_id
                && old(state).persisted.term >= ps.min_persisted_term
                && eff == spec_pending_send_effect(ps)
            }
        },
        old(out).spec_len() + old(state).volatile.spec_pending_sends_len() <= MAX_STEP_EFFECTS as int ==>
            final(out).spec_effects() == old(out).spec_effects() + spec_wal_emitted(
                old(state).volatile.spec_pending_sends(),
                acked_id,
                old(state).persisted.term,
            ),
))]
fn flush_pending_sends_after_wal(
    state: &mut NodeState,
    acked_id: PersistId,
    out: &mut StepEffects,
) {
    let old_len = state.volatile.pending_sends_len;
    let mut kept_len = 0usize;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        invariant
            old_len == old(state).volatile.spec_pending_sends_len(),
            old_len <= MAX_PENDING_SENDS,
            0 <= kept_len <= i <= old_len,
            state.cfg == old(state).cfg,
            state.persisted == old(state).persisted,
            state.volatile.spec_same_except_pending_sends(old(state).volatile),
            state.volatile.pending_sends_len == old_len,
            out.spec_wf(),
            old(out).spec_len() <= out.spec_len() <= old(out).spec_len() + i,
            forall|k: int| 0 <= k < old(out).spec_len() ==> out.spec_effects()[k] == old(out).spec_effects()[k],
            forall|k: int| i as int <= k < old_len as int ==> state.volatile.pending_sends[k] == old(state).volatile.spec_pending_sends()[k],
            Seq::new(kept_len as nat, |k: int| state.volatile.pending_sends[k])
                == spec_wal_kept(old(state).volatile.spec_pending_sends().take(i as int), acked_id, state.persisted.term),
            forall|k: int| old(out).spec_len() <= k < out.spec_len() ==> {
                let eff = #[trigger] out.spec_effects()[k];
                exists|j: int| 0 <= j < i as int && {
                    let ps = #[trigger] old(state).volatile.spec_pending_sends()[j];
                    ps.persist_id == acked_id
                    && state.persisted.term >= ps.min_persisted_term
                    && eff == spec_pending_send_effect(ps)
                }
            },
            old(out).spec_len() + old_len <= MAX_STEP_EFFECTS as int ==>
                out.spec_effects() == old(out).spec_effects() + spec_wal_emitted(old(state).volatile.spec_pending_sends().take(i as int), acked_id, state.persisted.term),
        decreases old_len - i,
    ))]
    while i < old_len {
        let mut ps = state.volatile.pending_sends[i];
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            let orig_sends = old(state).volatile.spec_pending_sends();
            assert(orig_sends.take((i + 1) as int).drop_last() =~= orig_sends.take(i as int));
            assert(orig_sends.take((i + 1) as int).last() == ps);
        }
        if ps.persist_id == acked_id {
            if state.persisted.term >= ps.min_persisted_term {
                emit_pending_send(ps, out);
                #[cfg(verus_keep_ghost)]
                vstd::prelude::proof! {
                    assert(old(state).volatile.spec_pending_sends()[i as int] == ps);
                    if old(out).spec_len() + old_len <= MAX_STEP_EFFECTS as int {
                        assert(out.spec_effects() =~= old(out).spec_effects() + spec_wal_emitted(old(state).volatile.spec_pending_sends().take((i + 1) as int), acked_id, state.persisted.term));
                    }
                }
            } else {
                ps.persist_id = 0;
                state.volatile.pending_sends[kept_len] = ps;
                kept_len += 1;
                #[cfg(verus_keep_ghost)]
                vstd::prelude::proof! {
                    assert(Seq::new(kept_len as nat, |k: int| state.volatile.pending_sends[k])
                        =~= spec_wal_kept(old(state).volatile.spec_pending_sends().take((i + 1) as int), acked_id, state.persisted.term));
                }
            }
        } else {
            if kept_len != i {
                state.volatile.pending_sends[kept_len] = ps;
            }
            kept_len += 1;
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                assert(Seq::new(kept_len as nat, |k: int| state.volatile.pending_sends[k])
                    =~= spec_wal_kept(old(state).volatile.spec_pending_sends().take((i + 1) as int), acked_id, state.persisted.term));
            }
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        let orig_sends = old(state).volatile.spec_pending_sends();
        assert(orig_sends.take(old_len as int) =~= orig_sends);
    }
    let mut z = kept_len;
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        invariant
            kept_len <= z <= old_len <= MAX_PENDING_SENDS,
            state.cfg == old(state).cfg,
            state.persisted == old(state).persisted,
            state.volatile.spec_same_except_pending_sends(old(state).volatile),
            Seq::new(kept_len as nat, |k: int| state.volatile.pending_sends[k])
                == spec_wal_kept(old(state).volatile.spec_pending_sends(), acked_id, state.persisted.term),
        decreases old_len - z,
    ))]
    while z < old_len {
        state.volatile.pending_sends[z] = PendingSend::EMPTY;
        z += 1;
    }
    state.volatile.pending_sends_len = kept_len;
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        let orig_sends = old(state).volatile.spec_pending_sends();
        assert(orig_sends.take(old_len as int) =~= orig_sends);
        assert(state.volatile.spec_pending_sends() =~= spec_wal_kept(orig_sends, acked_id, state.persisted.term));
    }
}

/// Forgets a WAL write that the host will not confirm, or whose confirmation no longer counts.
/// The reply that waited for it would otherwise hold its place until the next term.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
))]
pub fn forget_wal_write(state: &mut NodeState, persist_id: PersistId) {
    drop_pending_sends_exact(state, persist_id);
}

/// Frees `pending_sends` slots for stale WAL acks so slots never leak (in-place).
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.spec_same_except_pending_sends(old(state).volatile),
        final(state).volatile.spec_pending_sends_len() <= old(state).volatile.spec_pending_sends_len(),
        final(state).volatile.spec_pending_sends() == spec_drop_sends_exact(
            old(state).volatile.spec_pending_sends(),
            stale_id,
        ),
        forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
            old(state).volatile.spec_pending_sends().contains(final(state).volatile.spec_pending_sends()[k]),
        forall|ps: PendingSend| old(state).volatile.spec_pending_sends().contains(ps) && ps.persist_id != stale_id ==>
            final(state).volatile.spec_pending_sends().contains(ps),
))]
fn drop_pending_sends_exact(state: &mut NodeState, stale_id: PersistId) {
    let old_len = state.volatile.pending_sends_len;
    let mut kept_len = 0usize;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        invariant
            old_len == old(state).volatile.spec_pending_sends_len(),
            old_len <= MAX_PENDING_SENDS,
            0 <= kept_len <= i <= old_len,
            state.cfg == old(state).cfg,
            state.persisted == old(state).persisted,
            state.volatile.spec_same_except_pending_sends(old(state).volatile),
            state.volatile.pending_sends_len == old_len,
            forall|k: int| i as int <= k < old_len as int ==> state.volatile.pending_sends[k] == old(state).volatile.spec_pending_sends()[k],
            Seq::new(kept_len as nat, |k: int| state.volatile.pending_sends[k])
                == spec_drop_sends_exact(old(state).volatile.spec_pending_sends().take(i as int), stale_id),
        decreases old_len - i,
    ))]
    while i < old_len {
        let ps = state.volatile.pending_sends[i];
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            let orig_sends = old(state).volatile.spec_pending_sends();
            assert(orig_sends.take((i + 1) as int).drop_last() =~= orig_sends.take(i as int));
            assert(orig_sends.take((i + 1) as int).last() == ps);
        }
        if ps.persist_id != stale_id {
            if kept_len != i {
                state.volatile.pending_sends[kept_len] = ps;
            }
            kept_len += 1;
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                assert(Seq::new(kept_len as nat, |k: int| state.volatile.pending_sends[k])
                    =~= spec_drop_sends_exact(old(state).volatile.spec_pending_sends().take((i + 1) as int), stale_id));
            }
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        let orig_sends = old(state).volatile.spec_pending_sends();
        assert(orig_sends.take(old_len as int) =~= orig_sends);
    }
    let mut z = kept_len;
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        invariant
            kept_len <= z <= old_len <= MAX_PENDING_SENDS,
            state.cfg == old(state).cfg,
            state.persisted == old(state).persisted,
            state.volatile.spec_same_except_pending_sends(old(state).volatile),
            Seq::new(kept_len as nat, |k: int| state.volatile.pending_sends[k])
                == spec_drop_sends_exact(old(state).volatile.spec_pending_sends(), stale_id),
        decreases old_len - z,
    ))]
    while z < old_len {
        state.volatile.pending_sends[z] = PendingSend::EMPTY;
        z += 1;
    }
    state.volatile.pending_sends_len = kept_len;
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        let orig_sends = old(state).volatile.spec_pending_sends();
        assert(orig_sends.take(old_len as int) =~= orig_sends);
        assert(state.volatile.spec_pending_sends() =~= spec_drop_sends_exact(orig_sends, stale_id));
        lemma_drop_sends_exact_props(orig_sends, stale_id);
    }
}

/// Drops queued `VoteReq`/`VoteResp` sends (when entering `RecoveringHead` on corruption).
fn drop_pending_election_sends(state: &mut NodeState) {
    let old_len = state.volatile.pending_sends_len;
    let mut kept_len = 0usize;
    let mut i = 0;
    while i < old_len {
        let ps = state.volatile.pending_sends[i];
        let is_election = matches!(ps.msg, NetMsg::VoteReq { .. } | NetMsg::VoteResp { .. });
        if !is_election {
            if kept_len != i {
                state.volatile.pending_sends[kept_len] = ps;
            }
            kept_len += 1;
        }
        i += 1;
    }
    let mut z = kept_len;
    while z < old_len {
        state.volatile.pending_sends[z] = PendingSend::EMPTY;
        z += 1;
    }
    state.volatile.pending_sends_len = kept_len;
}

/// Drops queued positive `AppendResp` sends covering `match_idx >= corrupt_index`.
fn drop_pending_append_acks_from(state: &mut NodeState, corrupt_index: LogIndex) {
    let old_len = state.volatile.pending_sends_len;
    let mut kept_len = 0usize;
    let mut i = 0;
    while i < old_len {
        let ps = state.volatile.pending_sends[i];
        let blocked = matches!(
            ps.msg,
            NetMsg::AppendResp {
                success: true,
                match_idx,
                ..
            } if match_idx >= corrupt_index
        );
        if !blocked {
            if kept_len != i {
                state.volatile.pending_sends[kept_len] = ps;
            }
            kept_len += 1;
        }
        i += 1;
    }
    let mut z = kept_len;
    while z < old_len {
        state.volatile.pending_sends[z] = PendingSend::EMPTY;
        z += 1;
    }
    state.volatile.pending_sends_len = kept_len;
}

/// Computes the minimum responder term strictly required for a CTRL NACK at `index`
/// to prove `index` uncommitted (accounts for higher-index suffix terms and lost headers).
/**
 * @cc [owner:p404,label:safety] ctrl-nack-term-epoch-monotonicity
 * `ctrl_query_min_term` computes the maximum known entry term across both `persisted.log` and
 * `vol_log` at or above `index`, or `staged_term` if any of those slots has a lost header.
 * Whenever this floor increases, accumulated `ctrl_query.nack_peers` must be cleared so stale
 * lower-epoch NACKs can never combine with later NACKs to truncate committed entries.
 */
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        state.persisted.log.spec_wf(),
        state.volatile.vol_log.spec_wf(),
))]
fn ctrl_query_min_term(state: &NodeState, index: LogIndex) -> Term {
    let (pers_max, pers_unbounded) = state.persisted.log.max_term_from(index);
    let (vol_max, vol_unbounded) = state.volatile.vol_log.max_term_from(index);
    let max_t = if vol_max > pers_max {
        vol_max
    } else {
        pers_max
    };
    if pers_unbounded || vol_unbounded || max_t == 0 {
        if state.volatile.staged_term > max_t {
            state.volatile.staged_term
        } else {
            max_t
        }
    } else {
        max_t
    }
}

/// Decides whether a peer's copy `e` may fill a slot whose own term and hash were lost.
/**
 * @cc [owner:p404,label:safety] ctrl-lost-header-repair
 * A slot with an unknown header may be repaired from a single peer only if the entry's own hash
 * verifies and the entry is certainly in the log of the leader of `persisted.term`: it has that
 * term, or known slots after it link it by hash to an entry that does.
 *
 * Why this is safe: a term has one leader, and that leader never changes an entry it holds. This
 * replica holds no entry from a later term. So the slot held either this same entry, or an older
 * one that the leader lacked when it was elected, which therefore never committed.
 *
 * Nothing weaker is enough. The next slot alone may be stale after a lost write, and peers that
 * agree may all report an entry that was replaced after this replica acknowledged the new one.
 */
#[allow(rustdoc::broken_intra_doc_links)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires state.persisted.log.spec_wf(),
))]
fn can_fill_lost_header(state: &NodeState, e: EntryMeta) -> bool {
    let own_hash = EntryMeta::compute_full_hash(
        e.index,
        e.term,
        e.parent_hash,
        e.payload_digest,
        e.payload_bytes,
        e.ts,
        e.key_hint,
        e.client_id,
        e.seq_no,
        e.kind,
    );
    if e.entry_hash != own_hash {
        return false;
    }
    state.persisted.log.leads_to_term(e, state.persisted.term)
}

/// Whether this replica has an intact entry at `index` that only its disk lacks. Its write is on its
/// way: the slot is neither lost nor damaged for good.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        state.persisted.log.spec_wf(),
        state.volatile.vol_log.spec_wf(),
))]
fn waits_for_its_write(state: &NodeState, index: LogIndex) -> bool {
    index > state.persisted.log.anchor.index
        && (state.persisted.log.is_faulty(index) || state.persisted.log.get(index).is_none())
        && !state.volatile.vol_log.is_faulty(index)
        && state.volatile.vol_log.get(index).is_some()
}

/// Stages a peer's copy `e` as the repair of the damaged slot `e.index`. Returns false if the
/// slot's own header is lost and this replica cannot prove yet that `e` belongs there.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        old(out).spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.vol_log.spec_wf(),
        final(state).volatile.vol_log.spec_anchor() == old(state).volatile.vol_log.spec_anchor(),
        final(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        final(out).spec_wf(),
))]
fn fill_damaged_slot(
    state: &mut NodeState,
    e: EntryMeta,
    now: ClockInterval,
    out: &mut StepEffects,
) -> bool {
    if e.term == 0 {
        return true;
    }
    // Bug 1 & D-7b: a slot whose own header is lost (placeholder `(0, 0)`) accepts
    // a peer's copy only under `can_fill_lost_header`. Otherwise it waits for a
    // leader `AppendReq` or `InstallSnapshot`. For a known header, check the
    // ENTRY's own term and hash, never the sender's current term.
    match state.persisted.log.get(e.index) {
        Some(existing) if existing.term == 0 || existing.entry_hash == 0 => {
            if !can_fill_lost_header(state, e) {
                return false;
            }
        }
        Some(existing) if e.term != existing.term || e.entry_hash != existing.entry_hash => {
            return true;
        }
        None => return true,
        _ => {}
    }
    // The write would have to wait for the new term, but no more writes can wait. The slot stays
    // damaged, so this replica asks for the entry again.
    if state.persisted.term < e.term && state.volatile.pending_wal_writes_len >= MAX_PENDING_WAL {
        return true;
    }
    // P1-#3 / D-7a, D-12 & Bug 5: Validate against `persisted.log`, stage repair
    // ONLY in `vol_log`, and emit `PersistWalEntry { truncate_suffix: false }`.
    // Bug 5: When a Leader repairs one of its OWN faulty slots, preserve existing
    // `local_ts` instead of bumping to `now` (prevents renewing an expired Mode B
    // lease on a partitioned old leader while keeping D-12 for non-leaders!).
    if state.persisted.log.can_repair_faulty_slot(e) {
        let repaired = if state.volatile.role == Role::Leader {
            state.volatile.vol_log.repair_faulty_slot(e)
        } else {
            state
                .volatile
                .vol_log
                .repair_faulty_slot_with_ts(e, now.latest)
        };
        if repaired {
            let pid = alloc_persist_id(state);
            emit_or_defer_wal_write(state, pid, e, false, out);
        }
    }
    true
}

/// Asks `to` for the highest damaged slot, if that is not the slot of the current query. What a
/// lost header described is proven through the slots above it, so those must be repaired first.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        state.persisted.log.spec_wf(),
        old(out).spec_wf(),
    ensures
        final(out).spec_wf(),
        old(out).spec_len() <= final(out).spec_len() <= old(out).spec_len() + 1,
))]
fn query_highest_damaged_slot(state: &NodeState, to: NodeId, out: &mut StepEffects) {
    match state.persisted.log.highest_faulty_index() {
        Some(index) if index > state.volatile.ctrl_query.target_index => {
            out.push(Effect::NetSendControl {
                to,
                msg: NetMsg::CtrlRepairReq {
                    term: state.volatile.staged_term,
                    index,
                },
            });
        }
        _ => {}
    }
}

/// Asks all voters for one more damaged slot than the one of the current query. About every second
/// time, it is the lost slot that the proof for that one needs first: the peer that holds a copy of
/// the lower slot can have lost the higher one itself, so `query_highest_damaged_slot` is not enough.
/// Otherwise it is any damaged slot, because perhaps no peer has that first one, and a peer can be
/// gone by the time this replica needs its copy.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        state.persisted.log.spec_wf(),
        old(out).spec_wf(),
    ensures
        final(out).spec_wf(),
        old(out).spec_len() <= final(out).spec_len() <= old(out).spec_len() + MAX_PEERS as int,
        forall|k: int| 0 <= k < old(out).spec_len() ==> final(out).spec_effects()[k] == old(out).spec_effects()[k],
))]
fn query_one_more_damaged_slot(
    state: &NodeState,
    membership: Membership,
    now: ClockInterval,
    out: &mut StepEffects,
) {
    let log = &state.persisted.log;
    let target = state.volatile.ctrl_query.target_index;
    // Mixed, so that every slot gets its turn whatever the time between two ticks is.
    let turn = mix128(now.earliest as u128) as u64;
    let mut next = None;
    if turn & 1 == 0 {
        next = log.lost_slot_to_repair_first(target, state.persisted.term);
    }
    if next.is_none() {
        next = log.faulty_slot_above(target, turn / 2);
    }
    if let Some(index) = next {
        let req = NetMsg::CtrlRepairReq {
            term: state.volatile.staged_term,
            index,
        };
        broadcast_to_voters(state, membership, true, req, out);
    }
}

/// Whether this replica leads, or heard from a leader not long ago.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires true,
))]
fn has_fresh_leader(state: &NodeState, now: ClockInterval) -> bool {
    is_leader_fresh(
        state.volatile.role,
        state.volatile.current_leader,
        0,
        now.earliest,
        state.volatile.last_leader_contact_tick,
        state.cfg.detect_ticks,
    )
}

/// Offers this replica's snapshot to `to`, which has a damaged slot that the snapshot contains.
///
/// A leader sends its snapshot anyway. But without a leader, the group may need the vote of the
/// damaged replica to elect one. The offer has the term 0, which no leader has: versions before
/// 0.1.7 refuse it as outdated.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(out).spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile == (VolatileState {
            snapshot_offer_tick: final(state).volatile.snapshot_offer_tick,
            ..old(state).volatile
        }),
        final(out).spec_wf(),
))]
fn offer_snapshot(state: &mut NodeState, to: NodeId, now: ClockInterval, out: &mut StepEffects) {
    let anchor = state.persisted.log.anchor;
    if anchor.index == 0
        || !NodeSet::valid_id(to)
        || !anchor.membership.all_members().contains(to)
        || has_fresh_leader(state, now)
    {
        return;
    }
    // The damaged replica asks on every tick, and hosts send their state with the snapshot.
    let last_offer = state.volatile.snapshot_offer_tick[(to - 1) as usize];
    if last_offer != 0 && now.earliest.saturating_sub(last_offer) < state.cfg.detect_ticks {
        return;
    }
    let msg = NetMsg::InstallSnapshot { term: 0, anchor };
    if out.push(Effect::NetSendData { to, msg }) {
        state.volatile.snapshot_offer_tick[(to - 1) as usize] = now.earliest.max(1);
    }
}

/// Repairs damaged slots with the snapshot of a replica that is not the leader. What a snapshot
/// contains is committed, so it is good whoever sends it. But the sender does not know the log of
/// this replica, so nothing that this replica may have acknowledged after it can go.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        old(out).spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted.term == old(state).persisted.term,
        final(state).persisted.voted_for == old(state).persisted.voted_for,
        final(state).persisted.log.spec_wf(),
        final(state).volatile.vol_log.spec_wf(),
        final(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        final(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        final(out).spec_wf(),
        old(state).persisted.log.spec_faulty_bits() == 0u64 ==> (
            *final(state) == *old(state)
            && final(out).spec_effects() == old(out).spec_effects()
        ),
))]
#[allow(clippy::collapsible_if)]
fn handle_offered_snapshot(
    state: &mut NodeState,
    from: NodeId,
    anchor: SnapshotAnchor,
    now: ClockInterval,
    out: &mut StepEffects,
) {
    let log = &state.persisted.log;
    if !log.has_faulty_upto(anchor.index)
        || from == state.cfg.self_id
        || !log.latest_membership().all_voters().contains(from)
        || !anchor.membership.all_members().contains(state.cfg.self_id)
        || has_fresh_leader(state, now)
    {
        return;
    }
    let applied_index = state.volatile.applied_index;
    if anchor.index <= applied_index {
        // The host of this replica already has a newer state. A snapshot of that one contains the
        // damaged slot too.
        if out.has_room() && state.volatile.staged_compaction_index < applied_index {
            if let Some(anchor) = build_local_snapshot_anchor(state, applied_index) {
                let persist_id = alloc_persist_id(state);
                if out.push(Effect::PersistSnapshot { persist_id, anchor }) {
                    state.volatile.staged_compaction_index = applied_index;
                }
            }
        }
        return;
    }
    let is_staged = state.volatile.staged_snapshot_id != 0
        && state.volatile.staged_snapshot_anchor.index >= anchor.index;
    let drops_committed =
        anchor.index < state.volatile.commit_index && !log.snapshot_compatible_with_suffix(&anchor);
    if is_staged || drops_committed || !log.can_be_repaired_by(&anchor, state.persisted.term) {
        return;
    }
    if anchor.term > state.persisted.term {
        // None of these entries can commit any more. Lost slots among them would stay damaged.
        state.persisted.log.truncate_tail_to(anchor.index);
        state.volatile.vol_log.truncate_tail_to(anchor.index);
    } else {
        // The host cuts what these drop before it stores the snapshot. After a crash between the
        // two, entries that do not follow the snapshot would look damaged.
        state.persisted.log.drop_tail_that_conflicts_with(&anchor);
        state
            .volatile
            .vol_log
            .drop_tail_that_conflicts_with(&anchor);
    }
    prune_pending_wal_writes(state);
    if anchor.term > state.volatile.staged_term {
        // A host must not store a snapshot of a later term than its own.
        become_follower(state, anchor.term, 0, now.earliest);
        let persist_id = alloc_persist_id(state);
        out.push(Effect::PersistHardState {
            persist_id,
            term: state.volatile.staged_term,
            voted_for: state.volatile.staged_voted_for,
        });
    }
    let persist_id = alloc_persist_id(state);
    state.volatile.staged_snapshot_id = persist_id;
    state.volatile.staged_snapshot_anchor = anchor;
    // Nobody waits for an answer. It would carry the term of this replica, and a replica that learns
    // of a new term can no longer prove what its lost slots held.
    state.volatile.staged_snapshot_from = 0;
    out.push(Effect::PersistSnapshot { persist_id, anchor });
}

/// Recomputes `RecoveringHead` role and next CTRL query target after any fault-bit change.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.vol_log == old(state).volatile.vol_log,
        final(state).volatile.staged_term == old(state).volatile.staged_term,
        final(state).volatile.staged_voted_for == old(state).volatile.staged_voted_for,
        old(state).volatile.role != Role::RecoveringHead ==> final(state).volatile.role == old(state).volatile.role,
        final(state).volatile.commit_index == old(state).volatile.commit_index,
        final(state).volatile.spec_staged_leader_commit() == old(state).volatile.spec_staged_leader_commit(),
        final(state).volatile.applied_index == old(state).volatile.applied_index,
        final(state).volatile.next_persist_id == old(state).volatile.next_persist_id,
        final(state).volatile.votes_granted == old(state).volatile.votes_granted,
        final(state).volatile.pending_sends == old(state).volatile.pending_sends,
        final(state).volatile.pending_sends_len == old(state).volatile.pending_sends_len,
        final(state).volatile.pending_wal_writes == old(state).volatile.pending_wal_writes,
        final(state).volatile.pending_wal_writes_len == old(state).volatile.pending_wal_writes_len,
        final(state).volatile.spec_pending_sends() == old(state).volatile.spec_pending_sends(),
        final(state).volatile.spec_pending_wal_writes() == old(state).volatile.spec_pending_wal_writes(),
        final(state).volatile.dedup == old(state).volatile.dedup,
        final(state).volatile.peers == old(state).volatile.peers,
        final(state).volatile.pending_departed_commit == old(state).volatile.pending_departed_commit,
        final(state).volatile.observed_max_clock == old(state).volatile.observed_max_clock,
        final(state).volatile.halted == old(state).volatile.halted,
        final(state).volatile.removal_latch == old(state).volatile.removal_latch,
        final(state).volatile.end_lease_proposed_term == old(state).volatile.end_lease_proposed_term,
        final(state).volatile.end_lease_committed_term == old(state).volatile.end_lease_committed_term,
        final(state).volatile.spec_staged_snapshot_id() == old(state).volatile.spec_staged_snapshot_id(),
        final(state).volatile.spec_staged_compaction_index() == old(state).volatile.spec_staged_compaction_index(),
        old(state).persisted.log.spec_faulty_bits() == 0u64 ==> (
            final(state).volatile == (VolatileState {
                ctrl_query: CtrlQueryState {
                    target_index: 0,
                    nack_peers: NodeSet::spec_empty(),
                    faulty_peers: NodeSet::spec_empty(),
                    min_term: 0,
                },
                role: if old(state).volatile.role == Role::RecoveringHead { Role::Follower } else { old(state).volatile.role },
                ..old(state).volatile
            })
        ),
))]
fn refresh_recovery_role(state: &mut NodeState) {
    match state.persisted.log.lowest_faulty_index() {
        None => {
            state.volatile.ctrl_query = CtrlQueryState::default();
            if state.volatile.role == Role::RecoveringHead {
                state.volatile.role = Role::Follower;
            }
        }
        Some(lowest) => {
            let cur_min_term = ctrl_query_min_term(state, lowest);
            if state.volatile.ctrl_query.target_index != lowest {
                state.volatile.ctrl_query = CtrlQueryState {
                    target_index: lowest,
                    nack_peers: NodeSet::EMPTY,
                    faulty_peers: NodeSet::EMPTY.insert(state.cfg.self_id),
                    min_term: cur_min_term,
                };
            } else if cur_min_term > state.volatile.ctrl_query.min_term {
                state.volatile.ctrl_query.nack_peers = NodeSet::EMPTY;
                state.volatile.ctrl_query.min_term = cur_min_term;
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.spec_same_except_pending_sends(old(state).volatile),
        final(state).volatile.spec_pending_sends_len() == 0,
        final(state).volatile.spec_pending_sends() == Seq::<PendingSend>::empty(),
))]
fn clear_pending_sends(state: &mut NodeState) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        invariant
            i <= state.volatile.pending_sends_len <= MAX_PENDING_SENDS,
            state.cfg == old(state).cfg,
            state.persisted == old(state).persisted,
            state.volatile.spec_same_except_pending_sends(old(state).volatile),
        decreases state.volatile.pending_sends_len - i,
    ))]
    while i < state.volatile.pending_sends_len {
        state.volatile.pending_sends[i] = PendingSend::EMPTY;
        i += 1;
    }
    state.volatile.pending_sends_len = 0;
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        assert(state.volatile.spec_pending_sends() =~= Seq::<PendingSend>::empty());
    }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.spec_same_except_pending_queues(old(state).volatile),
        final(state).volatile.spec_pending_wal_writes_len() == 0,
        final(state).volatile.spec_pending_sends_len() <= old(state).volatile.spec_pending_sends_len(),
        forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
            old(state).volatile.spec_pending_sends().contains(final(state).volatile.spec_pending_sends()[k]),
        forall|ps: PendingSend|
            old(state).volatile.spec_pending_sends().contains(ps)
            && (forall|w: int| 0 <= w < old(state).volatile.spec_pending_wal_writes_len() ==>
                old(state).volatile.spec_pending_wal_writes()[w].persist_id == 0
                || old(state).volatile.spec_pending_wal_writes()[w].persist_id != ps.persist_id)
            ==> final(state).volatile.spec_pending_sends().contains(ps),
))]
fn clear_pending_wal_writes(state: &mut NodeState) {
    let old_len = state.volatile.pending_wal_writes_len;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        invariant
            old_len == old(state).volatile.spec_pending_wal_writes_len(),
            old_len <= MAX_PENDING_WAL,
            i <= old_len,
            state.cfg == old(state).cfg,
            state.persisted == old(state).persisted,
            state.volatile.spec_same_except_pending_queues(old(state).volatile),
            state.volatile.spec_pending_sends_len() <= old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS,
            forall|k: int| i as int <= k < old_len as int ==> state.volatile.pending_wal_writes[k] == old(state).volatile.spec_pending_wal_writes()[k],
            forall|k: int| 0 <= k < state.volatile.spec_pending_sends_len() ==>
                old(state).volatile.spec_pending_sends().contains(state.volatile.spec_pending_sends()[k]),
            forall|ps: PendingSend|
                old(state).volatile.spec_pending_sends().contains(ps)
                && (forall|w: int| 0 <= w < i as int ==>
                    old(state).volatile.spec_pending_wal_writes()[w].persist_id == 0
                    || old(state).volatile.spec_pending_wal_writes()[w].persist_id != ps.persist_id)
                ==> state.volatile.spec_pending_sends().contains(ps),
        decreases old_len - i,
    ))]
    while i < old_len {
        let pid = state.volatile.pending_wal_writes[i].persist_id;
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof_decl! { let ghost prev_sends = state.volatile.spec_pending_sends(); }
        state.volatile.pending_wal_writes[i] = PendingWalWrite::EMPTY;
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            assert(state.volatile.spec_pending_sends() =~= prev_sends);
        }
        if pid != 0 {
            drop_pending_sends_exact(state, pid);
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                assert forall|k: int| 0 <= k < state.volatile.spec_pending_sends_len() implies
                    old(state).volatile.spec_pending_sends().contains(state.volatile.spec_pending_sends()[k]) by {
                    let ps = state.volatile.spec_pending_sends()[k];
                    assert(prev_sends.contains(ps));
                    let j = choose|j: int| 0 <= j < prev_sends.len() && prev_sends[j] == ps;
                    assert(old(state).volatile.spec_pending_sends().contains(prev_sends[j]));
                }
                assert forall|ps: PendingSend|
                    old(state).volatile.spec_pending_sends().contains(ps)
                    && (forall|w: int| 0 <= w < (i + 1) as int ==>
                        old(state).volatile.spec_pending_wal_writes()[w].persist_id == 0
                        || old(state).volatile.spec_pending_wal_writes()[w].persist_id != ps.persist_id)
                    implies state.volatile.spec_pending_sends().contains(ps) by {
                    assert(old(state).volatile.spec_pending_wal_writes()[i as int].persist_id == pid);
                    assert(ps.persist_id != pid);
                    assert(prev_sends.contains(ps));
                }
            }
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof_decl! { let ghost before_len_sends = state.volatile.spec_pending_sends(); }
    state.volatile.pending_wal_writes_len = 0;
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        assert(state.volatile.spec_pending_sends() =~= before_len_sends);
    }
}

/// Returns the existing deferred `PersistId` if an identical entry is already queued
/// in `pending_wal_writes`, preventing duplicate deferred writes after newer slots.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r =>
    requires state.volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
    ensures
        r is Some ==> exists|k: int| 0 <= k < state.volatile.spec_pending_wal_writes_len()
            && state.volatile.spec_pending_wal_writes()[k].persist_id == r.unwrap()
            && state.volatile.spec_pending_wal_writes()[k].entry.index == entry.index
            && state.volatile.spec_pending_wal_writes()[k].entry.term == entry.term
            && state.volatile.spec_pending_wal_writes()[k].entry.entry_hash == entry.entry_hash,
))]
fn find_pending_wal_write(state: &NodeState, entry: EntryMeta) -> Option<PersistId> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        invariant
            i <= state.volatile.pending_wal_writes_len <= MAX_PENDING_WAL,
        decreases state.volatile.pending_wal_writes_len - i,
    ))]
    while i < state.volatile.pending_wal_writes_len {
        let pw = state.volatile.pending_wal_writes[i];
        if pw.entry.index == entry.index
            && pw.entry.term == entry.term
            && pw.entry.entry_hash == entry.entry_hash
        {
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                assert(state.volatile.spec_pending_wal_writes()[i as int] == pw);
            }
            return Some(pw.persist_id);
        }
        i += 1;
    }
    None
}

/// Emits `Effect::PersistWalEntry` only if `state.persisted.term >= entry.term`
/// (and `out` has room); otherwise queue in `pending_wal_writes` until `PersistAck(HardState)`
/// confirms the term is durable on disk!
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        old(out).spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.spec_same_except_pending_wal_writes(old(state).volatile),
        final(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        final(out).spec_wf(),
        (old(state).persisted.term >= entry.term && old(out).spec_len() < MAX_STEP_EFFECTS as int) ==> (
            *final(state) == *old(state)
            && final(out).spec_effects() == old(out).spec_effects().push(Effect::PersistWalEntry {
                persist_id,
                entry,
                truncate_suffix,
            })
        ),
        !(old(state).persisted.term >= entry.term && old(out).spec_len() < MAX_STEP_EFFECTS as int) ==> (
            final(out).spec_effects() == old(out).spec_effects()
            && (old(state).volatile.spec_pending_wal_writes_len() < MAX_PENDING_WAL as int ==>
                final(state).volatile.spec_pending_wal_writes_len() == old(state).volatile.spec_pending_wal_writes_len() + 1
                && final(state).volatile.spec_pending_wal_writes() == old(state).volatile.spec_pending_wal_writes().push(
                    PendingWalWrite { persist_id, entry, truncate_suffix }
                ))
            && (old(state).volatile.spec_pending_wal_writes_len() == MAX_PENDING_WAL as int ==>
                *final(state) == *old(state))
        ),
))]
fn emit_or_defer_wal_write(
    state: &mut NodeState,
    persist_id: PersistId,
    entry: EntryMeta,
    truncate_suffix: bool,
    out: &mut StepEffects,
) {
    if state.persisted.term >= entry.term && out.has_room() {
        out.push(Effect::PersistWalEntry {
            persist_id,
            entry,
            truncate_suffix,
        });
    } else if state.volatile.pending_wal_writes_len < MAX_PENDING_WAL {
        state.volatile.pending_wal_writes[state.volatile.pending_wal_writes_len] =
            PendingWalWrite {
                persist_id,
                entry,
                truncate_suffix,
            };
        state.volatile.pending_wal_writes_len += 1;
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            assert(state.volatile.spec_pending_wal_writes() =~= old(state).volatile.spec_pending_wal_writes().push(
                PendingWalWrite { persist_id, entry, truncate_suffix }
            ));
        }
    }
}

/// Checks whether a queued `PendingWalWrite` is still live (strictly above compacted anchor, and
/// matching the current intact `vol_log` slot). A damaged entry below it is no reason to drop it:
/// `vol_log` keeps the entry, so a later write would count it although it is not on disk. The
/// confirmation of the write waits for the repair.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        state.persisted.log.spec_wf(),
        state.volatile.vol_log.spec_wf(),
))]
fn pending_wal_write_is_live(state: &NodeState, pw: PendingWalWrite) -> bool {
    if pw.entry.index <= state.persisted.log.anchor.index {
        return false;
    }
    if state.volatile.vol_log.is_faulty(pw.entry.index) {
        return false;
    }
    if let Some(cur) = state.volatile.vol_log.get(pw.entry.index) {
        if cur.term != pw.entry.term {
            return false;
        }
        cur.entry_hash == pw.entry.entry_hash
    } else {
        false
    }
}

/// Drops any stale, compacted, truncated, or corrupted entries from `pending_wal_writes`
/// and frees their dependent `pending_sends` slots.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.spec_same_except_pending_queues(old(state).volatile),
        final(state).volatile.spec_pending_wal_writes_len() <= old(state).volatile.spec_pending_wal_writes_len(),
        final(state).volatile.spec_pending_sends_len() <= old(state).volatile.spec_pending_sends_len(),
        forall|k: int| 0 <= k < final(state).volatile.spec_pending_wal_writes_len() ==>
            old(state).volatile.spec_pending_wal_writes().contains(final(state).volatile.spec_pending_wal_writes()[k]),
        forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
            old(state).volatile.spec_pending_sends().contains(final(state).volatile.spec_pending_sends()[k]),
        forall|ps: PendingSend|
            old(state).volatile.spec_pending_sends().contains(ps)
            && (forall|w: int| 0 <= w < old(state).volatile.spec_pending_wal_writes_len() ==>
                old(state).volatile.spec_pending_wal_writes()[w].persist_id == 0
                || old(state).volatile.spec_pending_wal_writes()[w].persist_id != ps.persist_id)
            ==> final(state).volatile.spec_pending_sends().contains(ps),
))]
fn prune_pending_wal_writes(state: &mut NodeState) {
    let old_len = state.volatile.pending_wal_writes_len;
    if old_len == 0 {
        return;
    }
    let mut kept_len = 0usize;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        invariant
            old_len == old(state).volatile.spec_pending_wal_writes_len(),
            old_len <= MAX_PENDING_WAL,
            0 <= kept_len <= i <= old_len,
            state.cfg == old(state).cfg,
            state.persisted == old(state).persisted,
            state.persisted.log.spec_wf(),
            state.volatile.vol_log.spec_wf(),
            state.volatile.spec_same_except_pending_queues(old(state).volatile),
            state.volatile.spec_pending_sends_len() <= old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS,
            state.volatile.pending_wal_writes_len == old_len,
            forall|k: int| i as int <= k < old_len as int ==> state.volatile.pending_wal_writes[k] == old(state).volatile.spec_pending_wal_writes()[k],
            forall|k: int| 0 <= k < kept_len as int ==> old(state).volatile.spec_pending_wal_writes().contains(state.volatile.pending_wal_writes[k]),
            forall|k: int| 0 <= k < state.volatile.spec_pending_sends_len() ==>
                old(state).volatile.spec_pending_sends().contains(state.volatile.spec_pending_sends()[k]),
            forall|ps: PendingSend|
                old(state).volatile.spec_pending_sends().contains(ps)
                && (forall|w: int| 0 <= w < i as int ==>
                    old(state).volatile.spec_pending_wal_writes()[w].persist_id == 0
                    || old(state).volatile.spec_pending_wal_writes()[w].persist_id != ps.persist_id)
                ==> state.volatile.spec_pending_sends().contains(ps),
        decreases old_len - i,
    ))]
    while i < old_len {
        let pw = state.volatile.pending_wal_writes[i];
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof_decl! { let ghost prev_sends = state.volatile.spec_pending_sends(); }
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            assert(old(state).volatile.spec_pending_wal_writes()[i as int] == pw);
        }
        if pending_wal_write_is_live(state, pw) {
            if kept_len != i {
                state.volatile.pending_wal_writes[kept_len] = pw;
            }
            kept_len += 1;
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                assert(old(state).volatile.spec_pending_wal_writes().contains(pw));
                assert(state.volatile.spec_pending_sends() =~= prev_sends);
            }
        } else if pw.persist_id != 0 {
            drop_pending_sends_exact(state, pw.persist_id);
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                assert forall|k: int| 0 <= k < state.volatile.spec_pending_sends_len() implies
                    old(state).volatile.spec_pending_sends().contains(state.volatile.spec_pending_sends()[k]) by {
                    let ps = state.volatile.spec_pending_sends()[k];
                    assert(prev_sends.contains(ps));
                    let j = choose|j: int| 0 <= j < prev_sends.len() && prev_sends[j] == ps;
                    assert(old(state).volatile.spec_pending_sends().contains(prev_sends[j]));
                }
            }
        }
        i += 1;
    }
    let mut z = kept_len;
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        invariant
            kept_len <= z <= old_len <= MAX_PENDING_WAL,
            old_len == old(state).volatile.spec_pending_wal_writes_len(),
            state.cfg == old(state).cfg,
            state.persisted == old(state).persisted,
            state.volatile.spec_same_except_pending_queues(old(state).volatile),
            state.volatile.spec_pending_sends_len() <= old(state).volatile.spec_pending_sends_len(),
            forall|k: int| 0 <= k < kept_len as int ==> old(state).volatile.spec_pending_wal_writes().contains(state.volatile.pending_wal_writes[k]),
            forall|k: int| 0 <= k < state.volatile.spec_pending_sends_len() ==>
                old(state).volatile.spec_pending_sends().contains(state.volatile.spec_pending_sends()[k]),
            forall|ps: PendingSend|
                old(state).volatile.spec_pending_sends().contains(ps)
                && (forall|w: int| 0 <= w < old_len as int ==>
                    old(state).volatile.spec_pending_wal_writes()[w].persist_id == 0
                    || old(state).volatile.spec_pending_wal_writes()[w].persist_id != ps.persist_id)
                ==> state.volatile.spec_pending_sends().contains(ps),
        decreases old_len - z,
    ))]
    while z < old_len {
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof_decl! { let ghost prev_sends = state.volatile.spec_pending_sends(); }
        state.volatile.pending_wal_writes[z] = PendingWalWrite::EMPTY;
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            assert(state.volatile.spec_pending_sends() =~= prev_sends);
        }
        z += 1;
    }
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof_decl! { let ghost before_len_sends = state.volatile.spec_pending_sends(); }
    state.volatile.pending_wal_writes_len = kept_len;
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        assert(state.volatile.spec_pending_sends() =~= before_len_sends);
    }
}

/// Flushes live deferred `PendingWalWrite` items whose `entry.term <= state.persisted.term`
/// once `PersistAck(HardState)` confirms term durability (in-place).
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        old(out).spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.spec_same_except_pending_queues(old(state).volatile),
        final(state).volatile.spec_pending_wal_writes_len() <= old(state).volatile.spec_pending_wal_writes_len(),
        final(state).volatile.spec_pending_sends_len() <= old(state).volatile.spec_pending_sends_len(),
        final(out).spec_wf(),
        old(out).spec_len() <= final(out).spec_len() <= old(out).spec_len() + old(state).volatile.spec_pending_wal_writes_len(),
        forall|k: int| 0 <= k < old(out).spec_len() ==> final(out).spec_effects()[k] == old(out).spec_effects()[k],
        forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==>
            final(out).spec_effects()[k] is PersistWalEntry,
        forall|k: int| 0 <= k < final(state).volatile.spec_pending_wal_writes_len() ==>
            old(state).volatile.spec_pending_wal_writes().contains(final(state).volatile.spec_pending_wal_writes()[k]),
        forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
            old(state).volatile.spec_pending_sends().contains(final(state).volatile.spec_pending_sends()[k]),
        forall|ps: PendingSend|
            old(state).volatile.spec_pending_sends().contains(ps)
            && (forall|w: int| 0 <= w < old(state).volatile.spec_pending_wal_writes_len() ==>
                old(state).volatile.spec_pending_wal_writes()[w].persist_id == 0
                || old(state).volatile.spec_pending_wal_writes()[w].persist_id != ps.persist_id)
            ==> final(state).volatile.spec_pending_sends().contains(ps),
        old(state).volatile.spec_pending_wal_writes_len() == 0 ==> (
            *final(state) == *old(state)
            && final(out).spec_effects() == old(out).spec_effects()
        ),
))]
fn flush_pending_wal_writes(state: &mut NodeState, out: &mut StepEffects) {
    let old_len = state.volatile.pending_wal_writes_len;
    if old_len == 0 {
        return;
    }
    let mut kept_len = 0usize;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        invariant
            old_len == old(state).volatile.spec_pending_wal_writes_len(),
            old_len <= MAX_PENDING_WAL,
            0 <= kept_len <= i <= old_len,
            state.cfg == old(state).cfg,
            state.persisted == old(state).persisted,
            state.persisted.log.spec_wf(),
            state.volatile.vol_log.spec_wf(),
            state.volatile.spec_same_except_pending_queues(old(state).volatile),
            state.volatile.spec_pending_sends_len() <= old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS,
            state.volatile.pending_wal_writes_len == old_len,
            out.spec_wf(),
            old(out).spec_wf(),
            out.spec_len() <= old(out).spec_len() + i,
            old(out).spec_len() <= out.spec_len(),
            forall|k: int| 0 <= k < old(out).spec_len() ==> out.spec_effects()[k] == old(out).spec_effects()[k],
            forall|k: int| old(out).spec_len() <= k < out.spec_len() ==> out.spec_effects()[k] is PersistWalEntry,
            forall|k: int| i as int <= k < old_len as int ==> state.volatile.pending_wal_writes[k] == old(state).volatile.spec_pending_wal_writes()[k],
            forall|k: int| 0 <= k < kept_len as int ==> old(state).volatile.spec_pending_wal_writes().contains(state.volatile.pending_wal_writes[k]),
            forall|k: int| 0 <= k < state.volatile.spec_pending_sends_len() ==>
                old(state).volatile.spec_pending_sends().contains(state.volatile.spec_pending_sends()[k]),
            forall|ps: PendingSend|
                old(state).volatile.spec_pending_sends().contains(ps)
                && (forall|w: int| 0 <= w < i as int ==>
                    old(state).volatile.spec_pending_wal_writes()[w].persist_id == 0
                    || old(state).volatile.spec_pending_wal_writes()[w].persist_id != ps.persist_id)
                ==> state.volatile.spec_pending_sends().contains(ps),
        decreases old_len - i,
    ))]
    while i < old_len {
        let pw = state.volatile.pending_wal_writes[i];
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof_decl! { let ghost prev_sends = state.volatile.spec_pending_sends(); }
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            assert(old(state).volatile.spec_pending_wal_writes()[i as int] == pw);
        }
        if !pending_wal_write_is_live(state, pw) {
            // Drop stale, compacted, truncated, or corrupted deferred WAL write and its pending sends.
            if pw.persist_id != 0 {
                drop_pending_sends_exact(state, pw.persist_id);
                #[cfg(verus_keep_ghost)]
                vstd::prelude::proof! {
                    assert forall|k: int| 0 <= k < state.volatile.spec_pending_sends_len() implies
                        old(state).volatile.spec_pending_sends().contains(state.volatile.spec_pending_sends()[k]) by {
                        let ps = state.volatile.spec_pending_sends()[k];
                        assert(prev_sends.contains(ps));
                        let j = choose|j: int| 0 <= j < prev_sends.len() && prev_sends[j] == ps;
                        assert(old(state).volatile.spec_pending_sends().contains(prev_sends[j]));
                    }
                }
            }
        } else if state.persisted.term >= pw.entry.term && out.has_room() {
            out.push(Effect::PersistWalEntry {
                persist_id: pw.persist_id,
                entry: pw.entry,
                truncate_suffix: pw.truncate_suffix,
            });
        } else {
            if kept_len != i {
                state.volatile.pending_wal_writes[kept_len] = pw;
            }
            kept_len += 1;
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                assert(old(state).volatile.spec_pending_wal_writes().contains(pw));
                assert(state.volatile.spec_pending_sends() =~= prev_sends);
            }
        }
        i += 1;
    }
    let mut z = kept_len;
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        invariant
            kept_len <= z <= old_len <= MAX_PENDING_WAL,
            old_len == old(state).volatile.spec_pending_wal_writes_len(),
            state.cfg == old(state).cfg,
            state.persisted == old(state).persisted,
            state.volatile.spec_same_except_pending_queues(old(state).volatile),
            state.volatile.spec_pending_sends_len() <= old(state).volatile.spec_pending_sends_len(),
            forall|k: int| 0 <= k < kept_len as int ==> old(state).volatile.spec_pending_wal_writes().contains(state.volatile.pending_wal_writes[k]),
            forall|k: int| 0 <= k < state.volatile.spec_pending_sends_len() ==>
                old(state).volatile.spec_pending_sends().contains(state.volatile.spec_pending_sends()[k]),
            forall|ps: PendingSend|
                old(state).volatile.spec_pending_sends().contains(ps)
                && (forall|w: int| 0 <= w < old_len as int ==>
                    old(state).volatile.spec_pending_wal_writes()[w].persist_id == 0
                    || old(state).volatile.spec_pending_wal_writes()[w].persist_id != ps.persist_id)
                ==> state.volatile.spec_pending_sends().contains(ps),
        decreases old_len - z,
    ))]
    while z < old_len {
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof_decl! { let ghost prev_sends = state.volatile.spec_pending_sends(); }
        state.volatile.pending_wal_writes[z] = PendingWalWrite::EMPTY;
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            assert(state.volatile.spec_pending_sends() =~= prev_sends);
        }
        z += 1;
    }
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof_decl! { let ghost before_len_sends = state.volatile.spec_pending_sends(); }
    state.volatile.pending_wal_writes_len = kept_len;
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        assert(state.volatile.spec_pending_sends() =~= before_len_sends);
    }
}

/// Computes the safe `leader_commit` to advertise to `peer` in `AppendReq`.
/// When `peer` is an incoming or re-added member present in uncommitted `vol_log.latest_membership()`
/// yet absent from committed `vol_log.membership_at(commit_index)`, advertise `0` until the
/// configuration entry adding `peer` commits so `peer` never trips `RemovalLatch` on an older
/// committed `LeaveJoint` while catching up to its own uncommitted `EnterJoint`. Once `peer` has
/// stored that entry it needs the commit index: without it, it cannot compact, and a full log
/// could keep it from storing the entry that commits the change.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r =>
    requires state.volatile.vol_log.spec_wf(),
    ensures
        state.volatile.vol_log.spec_wave1_clean()
        && state.volatile.vol_log.spec_anchor().membership.spec_all_members().spec_contains(peer)
            ==> r == state.volatile.commit_index,
))]
fn leader_commit_for_peer(state: &NodeState, peer: NodeId) -> LogIndex {
    let commit_i = state.volatile.commit_index;
    if commit_i == 0 {
        return 0;
    }
    let log = &state.volatile.vol_log;
    if log.membership_at(commit_i).all_members().contains(peer) {
        return commit_i;
    }
    if NodeSet::valid_id(peer)
        && log.latest_membership().all_members().contains(peer)
        && state.volatile.peers[(peer - 1) as usize].match_index >= log.last_conf_change_index()
    {
        return commit_i;
    }
    0
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r =>
    requires state.volatile.vol_log.spec_wf(),
    ensures
        state.volatile.vol_log.spec_wave1_clean()
            ==> r == state.volatile.vol_log.spec_anchor().membership.spec_all_members(),
))]
fn replication_members(state: &NodeState) -> NodeSet {
    let log = &state.volatile.vol_log;
    let r = log
        .membership_at(state.volatile.commit_index)
        .all_members()
        .union(log.latest_membership().all_members());
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        if log.spec_wave1_clean() {
            let m = log.spec_anchor().membership.spec_all_members();
            assert((m.spec_bits() | m.spec_bits()) == m.spec_bits()) by (bit_vector);
            NodeSet::lemma_eq_by_bits(r, m);
        }
    }
    r
}

/// Fail-slow canary rotation handler: starts a stickiness-bypassing PreVote
/// on a healthy Follower so a single follower detecting a slow leader can rotate leadership.
fn handle_canary_rotation(state: &mut NodeState, now: ClockInterval, out: &mut StepEffects) {
    if state.volatile.role != Role::Follower
        || state.volatile.removal_latch
        || state.persisted.log.has_any_faulty()
    {
        return;
    }
    state.volatile.election_attempt = state.volatile.election_attempt.saturating_add(1);
    reset_election_deadline(state, now.earliest, 0);
    start_pre_vote(state, now.earliest, true, out);
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires old(state).volatile.vol_log.spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.spec_same_except_deadline(old(state).volatile),
))]
fn reset_election_deadline(state: &mut NodeState, now: u64, retry_jitter: u64) {
    let membership = state.volatile.vol_log.latest_membership();
    let delay = if state.volatile.election_attempt == 0 {
        let rank = failover_rank(
            state.cfg.self_id,
            state.volatile.staged_term,
            membership.voters_old,
        );
        state
            .cfg
            .detect_ticks
            .saturating_add(sat_mul_u64(rank, state.cfg.rank_stagger_ticks))
    } else {
        state.cfg.detect_ticks.saturating_add(retry_jitter)
    };
    state.volatile.election_deadline_tick = now.saturating_add(delay);
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.vol_log.spec_wf(),
        final(state).volatile.vol_log.spec_anchor() == old(state).persisted.log.spec_anchor(),
        old(state).persisted.log.spec_faulty_bits() == 0u64 ==>
            final(state).volatile.vol_log == old(state).persisted.log,
        final(state).volatile.staged_term == (if new_term > old(state).volatile.staged_term { new_term } else { old(state).volatile.staged_term }),
        final(state).volatile.staged_voted_for == (if new_term > old(state).volatile.staged_term { 0u16 } else { old(state).volatile.staged_voted_for }),
        old(state).volatile.role != Role::RecoveringHead ==> final(state).volatile.role == Role::Follower,
        final(state).volatile.commit_index == old(state).volatile.commit_index,
        final(state).volatile.spec_staged_leader_commit() == old(state).volatile.commit_index,
        final(state).volatile.applied_index == old(state).volatile.applied_index,
        final(state).volatile.next_persist_id == old(state).volatile.next_persist_id,
        final(state).volatile.votes_granted == NodeSet::spec_empty(),
        final(state).volatile.spec_pending_wal_writes_len() == 0,
        final(state).volatile.spec_pending_sends_len() <= old(state).volatile.spec_pending_sends_len(),
        new_term > old(state).volatile.staged_term ==> final(state).volatile.spec_pending_sends_len() == 0,
        new_term <= old(state).volatile.staged_term ==> (
            forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
                old(state).volatile.spec_pending_sends().contains(final(state).volatile.spec_pending_sends()[k])
        ),
        new_term <= old(state).volatile.staged_term ==> (
            forall|ps: PendingSend|
                old(state).volatile.spec_pending_sends().contains(ps)
                && (forall|w: int| 0 <= w < old(state).volatile.spec_pending_wal_writes_len() ==>
                    old(state).volatile.spec_pending_wal_writes()[w].persist_id == 0
                    || old(state).volatile.spec_pending_wal_writes()[w].persist_id != ps.persist_id)
                ==> final(state).volatile.spec_pending_sends().contains(ps)
        ),
        final(state).volatile.observed_max_clock == old(state).volatile.observed_max_clock,
        final(state).volatile.dedup == old(state).volatile.dedup,
        final(state).volatile.peers == old(state).volatile.peers,
        final(state).volatile.halted == old(state).volatile.halted,
        final(state).volatile.removal_latch == old(state).volatile.removal_latch,
        final(state).volatile.end_lease_proposed_term == old(state).volatile.end_lease_proposed_term,
        final(state).volatile.end_lease_committed_term == old(state).volatile.end_lease_committed_term,
        final(state).volatile.spec_staged_snapshot_id() == old(state).volatile.spec_staged_snapshot_id(),
        final(state).volatile.spec_staged_compaction_index() == 0,
        forall|k: int| 0 <= k < MAX_PEERS as int ==> final(state).volatile.pending_departed_commit[k] == 0u64,
        old(state).persisted.log.spec_faulty_bits() == 0u64 ==> (
            (new_term > old(state).volatile.staged_term ==> final(state).volatile.ctrl_query.target_index == 0)
            && (new_term <= old(state).volatile.staged_term ==> final(state).volatile.ctrl_query == old(state).volatile.ctrl_query)
        ),
))]
fn become_follower(state: &mut NodeState, new_term: Term, leader: NodeId, now: u64) {
    let term_advanced = new_term > state.volatile.staged_term;
    if term_advanced {
        state.volatile.staged_term = new_term;
        state.volatile.staged_voted_for = 0;
        clear_pending_sends(state);
        // D-8: Clear any prior-term CTRL query NACK/Faulty accumulator on term change.
        state.volatile.ctrl_query = CtrlQueryState::default();
        refresh_recovery_role(state);
    }
    if state.volatile.role != Role::RecoveringHead {
        state.volatile.role = Role::Follower;
    }
    state.volatile.current_leader = leader;
    state.volatile.pending_departed_commit = [0; MAX_PEERS];
    state.volatile.votes_granted = NodeSet::EMPTY;
    state.volatile.pre_votes_granted = NodeSet::EMPTY;
    state.volatile.pre_vote_term = 0;
    state.volatile.pre_vote_bypass_stickiness = false;
    state.volatile.staged_compaction_index = 0;
    state.volatile.election_attempt = 0;
    if leader != 0 {
        state.volatile.last_leader_contact_tick = now;
    }
    if state.volatile.staged_term > state.volatile.pre_vote_base_term {
        state.volatile.pre_vote_base_term = state.volatile.staged_term;
    }
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        assert(state.volatile.spec_pending_wal_writes() =~= old(state).volatile.spec_pending_wal_writes());
        if !term_advanced {
            assert(state.volatile.spec_pending_sends() =~= old(state).volatile.spec_pending_sends());
        } else {
            assert(state.volatile.spec_pending_sends() =~= Seq::<PendingSend>::empty());
        }
    }
    // Discard any unpersisted volatile entries beyond durable WAL upon stepping down
    clear_pending_wal_writes(state);
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof_decl! { let ghost after_clear_sends = state.volatile.spec_pending_sends(); }
    // The host still writes the repairs of damaged slots. A repair is a copy of the entry that this
    // log held, so it is good in the new term too.
    let held = state.volatile.vol_log;
    state.volatile.vol_log = state.persisted.log;
    state
        .volatile
        .vol_log
        .keep_repairs_of(&held, state.persisted.term);
    state.volatile.staged_leader_commit = state.volatile.commit_index;
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        assert(state.volatile.spec_pending_sends() =~= after_clear_sends);
    }
    reset_election_deadline(state, now, 0);
}

/// Whether this replica may start an election. A voter that the last config entry removes can
/// still lead until that entry is committed: the voters that stay may lack it, and a replica that
/// has it refuses to vote for them (Raft dissertation, section 4.2.2).
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r =>
    requires
        state.persisted.log.spec_wf(),
    ensures
        state.persisted.log.spec_wave1_clean() ==>
            r == state.persisted.log.spec_anchor().membership.spec_all_voters().spec_contains(state.cfg.self_id),
))]
fn may_lead(state: &NodeState) -> bool {
    let log = &state.persisted.log;
    // A leader proposes a change only when the one before it is committed.
    let before_last = log.last_conf_change_index().saturating_sub(1);
    let commit_index = state.volatile.commit_index;
    let committed = log.membership_at(if commit_index > before_last {
        commit_index
    } else {
        before_last
    });
    log.latest_membership()
        .all_voters()
        .contains(state.cfg.self_id)
        || committed.all_voters().contains(state.cfg.self_id)
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        old(out).spec_wf(),
        old(out).spec_len() + MAX_PEERS as int + 1 <= MAX_STEP_EFFECTS as int,
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(out).spec_wf(),
))]
fn start_pre_vote(
    state: &mut NodeState,
    _now: u64,
    bypass_stickiness: bool,
    out: &mut StepEffects,
) {
    if state.volatile.removal_latch || state.volatile.role == Role::RecoveringHead {
        return;
    }
    if state
        .persisted
        .log
        .has_faulty_above(state.volatile.commit_index)
    {
        return;
    }
    let membership = state.persisted.log.latest_membership();
    if !may_lead(state) {
        return;
    }
    let base = if state.volatile.pre_vote_base_term > state.volatile.staged_term {
        state.volatile.pre_vote_base_term
    } else {
        state.volatile.staged_term
    };
    let next_t = next_owned_term(state.cfg.self_id, base, MAX_PEERS);
    // Fail closed if u64 term space is exhausted (prevents disjoint-term saturation collisions).
    if next_t <= base
        || (next_t.saturating_sub(1) % (MAX_PEERS as u64))
            != ((state.cfg.self_id.saturating_sub(1)) as u64 % (MAX_PEERS as u64))
    {
        return;
    }
    state.volatile.role = Role::PreCandidate;
    state.volatile.current_leader = 0;
    state.volatile.pre_vote_term = next_t;
    state.volatile.pre_vote_bypass_stickiness = bypass_stickiness;
    state.volatile.pre_votes_granted = NodeSet::EMPTY.insert(state.cfg.self_id);

    // Singleton immediate promotion to real election
    if membership.is_quorum(state.volatile.pre_votes_granted) {
        start_real_election(state, next_t, bypass_stickiness, out);
        return;
    }

    let req = NetMsg::PreVoteReq {
        term: next_t,
        last_log_term: state.persisted.log.last_term(),
        last_log_idx: state.persisted.log.last_index(),
        bypass_leader_stickiness: bypass_stickiness,
    };
    broadcast_to_voters(state, membership, true, req, out);
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        old(out).spec_wf(),
        old(out).spec_len() + MAX_PEERS as int + 1 <= MAX_STEP_EFFECTS as int,
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(out).spec_wf(),
        old(state).persisted.log.spec_wave1_clean() ==> (
            (!old(state).persisted.log.spec_anchor().membership.spec_all_voters().spec_contains(old(state).cfg.self_id)
                || target_term <= old(state).volatile.staged_term) ==> (
                *final(state) == *old(state)
                && final(out).spec_effects() == old(out).spec_effects()
            )
        ),
        old(state).persisted.log.spec_wave1_clean()
        && old(state).persisted.log.spec_anchor().membership.spec_all_voters().spec_contains(old(state).cfg.self_id)
        && target_term > old(state).volatile.staged_term ==> (
            final(state).volatile.vol_log == old(state).persisted.log
            && final(state).volatile.role == Role::Candidate
            && final(state).volatile.staged_term == target_term
            && final(state).volatile.staged_voted_for == old(state).cfg.self_id
            && final(state).volatile.votes_granted == NodeSet::spec_empty().spec_insert(old(state).cfg.self_id)
            && final(state).volatile.commit_index == old(state).volatile.commit_index
            && final(state).volatile.spec_staged_leader_commit() == old(state).volatile.commit_index
            && final(state).volatile.applied_index == old(state).volatile.applied_index
            && final(state).volatile.spec_pending_wal_writes_len() == 0
            && final(state).volatile.spec_pending_sends_len() <= MAX_PEERS as int
            && final(state).volatile.next_persist_id == (if old(state).volatile.next_persist_id < u64::MAX {
                (old(state).volatile.next_persist_id + 1) as u64
            } else {
                u64::MAX
            })
            && final(state).volatile.observed_max_clock == old(state).volatile.observed_max_clock
            && final(state).volatile.peers == old(state).volatile.peers
            && final(state).volatile.dedup == old(state).volatile.dedup
            && final(state).volatile.halted == old(state).volatile.halted
            && final(state).volatile.removal_latch == old(state).volatile.removal_latch
            && final(state).volatile.end_lease_proposed_term == old(state).volatile.end_lease_proposed_term
            && final(state).volatile.end_lease_committed_term == old(state).volatile.end_lease_committed_term
            && final(state).volatile.spec_staged_snapshot_id() == 0
            && final(state).volatile.spec_staged_compaction_index() == 0
            && final(state).volatile.ctrl_query == old(state).volatile.ctrl_query
            && final(state).volatile.pending_departed_commit == old(state).volatile.pending_departed_commit
            && final(out).spec_effects() == old(out).spec_effects().push(Effect::PersistHardState {
                persist_id: old(state).volatile.next_persist_id,
                term: target_term,
                voted_for: old(state).cfg.self_id,
            })
            && (forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==> {
                let ps = #[trigger] final(state).volatile.spec_pending_sends()[k];
                ps.persist_id == old(state).volatile.next_persist_id
                && ps.min_persisted_term == target_term
                && ps.to != old(state).cfg.self_id
                && old(state).persisted.log.spec_anchor().membership.spec_all_voters().spec_contains(ps.to)
                && ps.msg == (NetMsg::VoteReq {
                    term: target_term,
                    last_log_term: old(state).persisted.log.spec_last_term(),
                    last_log_idx: old(state).persisted.log.spec_last_index(),
                    force_transfer,
                })
            })
        ),
))]
pub(crate) fn start_real_election(
    state: &mut NodeState,
    target_term: Term,
    force_transfer: bool,
    out: &mut StepEffects,
) {
    let membership = state.persisted.log.latest_membership();
    if !may_lead(state) || target_term <= state.volatile.staged_term {
        return;
    }
    // D-3: Drop unpersisted vol_log suffix (e.g., staged LeaveJoint) and clear stale
    // pending_sends so election quorum uses durable membership and VoteReqs never drop!
    // The host still writes the repairs of damaged slots, and they stay good (see `become_follower`).
    let held = state.volatile.vol_log;
    state.volatile.vol_log = state.persisted.log;
    state
        .volatile
        .vol_log
        .keep_repairs_of(&held, state.persisted.term);
    state.volatile.staged_leader_commit = state.volatile.commit_index;
    clear_pending_sends(state);
    clear_pending_wal_writes(state);
    // Bug 3c: Cancel any in-flight staged snapshot so a candidate's log cannot shrink
    // after emitting VoteReq (safe because Bug 13 ignores late PersistAck for cancelled snapshots!).
    state.volatile.staged_snapshot_id = 0;
    state.volatile.staged_snapshot_from = 0;
    state.volatile.staged_compaction_index = 0;
    state.volatile.pre_vote_bypass_stickiness = false;

    state.volatile.role = Role::Candidate;
    state.volatile.current_leader = 0;
    state.volatile.staged_term = target_term;
    state.volatile.staged_voted_for = state.cfg.self_id;
    state.volatile.votes_granted = NodeSet::EMPTY.insert(state.cfg.self_id);
    state.volatile.pre_vote_term = 0;

    let persist_id = alloc_persist_id(state);
    out.push(Effect::PersistHardState {
        persist_id,
        term: target_term,
        voted_for: state.cfg.self_id,
    });

    #[cfg(feature = "fault-injection")]
    let unsynced_vote = state.mutants.unsynced_vote;
    #[cfg(not(feature = "fault-injection"))]
    let unsynced_vote = false;

    let req = NetMsg::VoteReq {
        term: target_term,
        last_log_term: state.persisted.log.last_term(),
        last_log_idx: state.persisted.log.last_index(),
        force_transfer,
    };

    let all_v = membership.all_voters();
    let mut id: NodeId = 1;
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        invariant
            1 <= id <= (MAX_PEERS as u16) + 1,
            !unsynced_vote,
            persist_id == old(state).volatile.next_persist_id,
            state.cfg == old(state).cfg,
            state.persisted == old(state).persisted,
            state.volatile.vol_log.spec_wf(),
            old(state).persisted.log.spec_wave1_clean() ==>
                state.volatile.vol_log == old(state).persisted.log,
            state.volatile.role == Role::Candidate,
            state.volatile.staged_term == target_term,
            state.volatile.staged_voted_for == old(state).cfg.self_id,
            state.volatile.votes_granted == NodeSet::spec_empty().spec_insert(old(state).cfg.self_id),
            state.volatile.commit_index == old(state).volatile.commit_index,
            state.volatile.spec_staged_leader_commit() == old(state).volatile.commit_index,
            state.volatile.applied_index == old(state).volatile.applied_index,
            state.volatile.spec_pending_wal_writes_len() == 0,
            state.volatile.spec_pending_sends_len() <= (id - 1) as int,
            state.volatile.next_persist_id == (if old(state).volatile.next_persist_id < u64::MAX {
                (old(state).volatile.next_persist_id + 1) as u64
            } else {
                u64::MAX
            }),
            state.volatile.observed_max_clock == old(state).volatile.observed_max_clock,
            state.volatile.peers == old(state).volatile.peers,
            state.volatile.dedup == old(state).volatile.dedup,
            state.volatile.halted == old(state).volatile.halted,
            state.volatile.removal_latch == old(state).volatile.removal_latch,
            state.volatile.end_lease_proposed_term == old(state).volatile.end_lease_proposed_term,
            state.volatile.end_lease_committed_term == old(state).volatile.end_lease_committed_term,
            state.volatile.spec_staged_snapshot_id() == 0,
            state.volatile.spec_staged_compaction_index() == 0,
            state.volatile.ctrl_query == old(state).volatile.ctrl_query,
            state.volatile.pending_departed_commit == old(state).volatile.pending_departed_commit,
            out.spec_wf(),
            out.spec_effects() == old(out).spec_effects().push(Effect::PersistHardState {
                persist_id: old(state).volatile.next_persist_id,
                term: target_term,
                voted_for: old(state).cfg.self_id,
            }),
            old(state).persisted.log.spec_wave1_clean() ==> all_v == old(state).persisted.log.spec_anchor().membership.spec_all_voters(),
            req == (NetMsg::VoteReq {
                term: target_term,
                last_log_term: old(state).persisted.log.spec_last_term(),
                last_log_idx: old(state).persisted.log.spec_last_index(),
                force_transfer,
            }),
            forall|k: int| 0 <= k < state.volatile.spec_pending_sends_len() ==> {
                let ps = #[trigger] state.volatile.spec_pending_sends()[k];
                ps.persist_id == persist_id
                && ps.min_persisted_term == target_term
                && ps.to != old(state).cfg.self_id
                && all_v.spec_contains(ps.to)
                && ps.msg == req
            },
        decreases (MAX_PEERS as int) + 1 - (id as int),
    ))]
    while (id as usize) <= MAX_PEERS {
        if id != state.cfg.self_id && all_v.contains(id) {
            if unsynced_vote {
                // NC1 mutant (`etcd#551`): emit VoteReq BEFORE PersistAck!
                out.push(Effect::NetSendControl { to: id, msg: req });
            } else {
                // Rule P1: hold VoteReq strictly until PersistAck(HardState)!
                queue_pending_send(state, persist_id, id, true, req);
            }
        }
        id += 1;
    }

    // Singleton quorum check waits for PersistAck unless unsynced_vote
    if unsynced_vote && membership.is_quorum(state.volatile.votes_granted) {
        become_leader(state, state.volatile.observed_max_clock, out);
    }

    #[cfg(feature = "trace")]
    {
        out.push_trace(make_trace(state, "StartElection", target_term, 0));
    }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        old(out).spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.vol_log.spec_wf(),
        final(state).volatile.vol_log.spec_anchor() == old(state).persisted.log.spec_anchor(),
        old(state).persisted.log.spec_faulty_bits() == 0u64 ==>
            final(state).volatile.vol_log == old(state).persisted.log,
        final(state).volatile.role == Role::Leader,
        final(state).volatile.staged_term == old(state).volatile.staged_term,
        final(state).volatile.staged_voted_for == old(state).volatile.staged_voted_for,
        final(state).volatile.commit_index == old(state).volatile.commit_index,
        final(state).volatile.spec_staged_leader_commit() == old(state).volatile.commit_index,
        final(state).volatile.applied_index == old(state).volatile.applied_index,
        final(state).volatile.votes_granted == old(state).volatile.votes_granted,
        final(state).volatile.next_persist_id == old(state).volatile.next_persist_id,
        final(state).volatile.spec_pending_wal_writes_len() == 0,
        final(state).volatile.spec_pending_sends_len() <= old(state).volatile.spec_pending_sends_len(),
        forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
            old(state).volatile.spec_pending_sends().contains(final(state).volatile.spec_pending_sends()[k]),
        forall|ps: PendingSend|
            old(state).volatile.spec_pending_sends().contains(ps)
            && (forall|w: int| 0 <= w < old(state).volatile.spec_pending_wal_writes_len() ==>
                old(state).volatile.spec_pending_wal_writes()[w].persist_id == 0
                || old(state).volatile.spec_pending_wal_writes()[w].persist_id != ps.persist_id)
            ==> final(state).volatile.spec_pending_sends().contains(ps),
        forall|k: int| 0 <= k < MAX_PEERS as int ==>
            final(state).volatile.peers[k].match_index
                == (if (k + 1) as u16 == old(state).cfg.self_id { old(state).persisted.log.spec_last_index() } else { 0u64 }),
        final(state).volatile.observed_max_clock == old(state).volatile.observed_max_clock,
        final(state).volatile.dedup == old(state).volatile.dedup,
        final(state).volatile.halted == old(state).volatile.halted,
        final(state).volatile.removal_latch == old(state).volatile.removal_latch,
        final(state).volatile.end_lease_proposed_term == old(state).volatile.end_lease_proposed_term,
        final(state).volatile.end_lease_committed_term == old(state).volatile.end_lease_committed_term,
        final(state).volatile.spec_staged_snapshot_id() == 0,
        final(state).volatile.spec_staged_compaction_index() == 0,
        final(state).volatile.ctrl_query == old(state).volatile.ctrl_query,
        old(state).persisted.log.spec_wave1_clean() ==>
            final(state).volatile.pending_departed_commit == old(state).volatile.pending_departed_commit,
        final(out).spec_wf(),
        old(out).spec_len() <= final(out).spec_len() <= old(out).spec_len() + MAX_PEERS as int,
        forall|k: int| 0 <= k < old(out).spec_len() ==> final(out).spec_effects()[k] == old(out).spec_effects()[k],
        old(state).persisted.log.spec_wave1_clean() ==> (
            forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> match #[trigger] final(out).spec_effects()[k] {
                Effect::NetSendControl { to, msg } =>
                    to != old(state).cfg.self_id
                    && old(state).persisted.log.spec_anchor().membership.spec_all_members().spec_contains(to)
                    && msg == (NetMsg::AppendReq {
                        term: old(state).volatile.staged_term,
                        prev_idx: old(state).persisted.log.spec_last_index(),
                        prev_term: old(state).persisted.log.spec_last_term(),
                        prev_hash: old(state).persisted.log.spec_last_hash(),
                        entry: None,
                        leader_commit: old(state).volatile.commit_index,
                    }),
                _ => false,
            }
        ),
))]
fn become_leader(state: &mut NodeState, now: u64, out: &mut StepEffects) {
    clear_pending_wal_writes(state);
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        assert forall|k: int| 0 <= k < state.volatile.pending_sends_len as int implies
            old(state).volatile.spec_pending_sends().contains(state.volatile.pending_sends[k]) by {
            assert(state.volatile.spec_pending_sends()[k] == state.volatile.pending_sends[k]);
        }
        assert forall|ps: PendingSend|
            old(state).volatile.spec_pending_sends().contains(ps)
            && (forall|w: int| 0 <= w < old(state).volatile.spec_pending_wal_writes_len() ==>
                old(state).volatile.spec_pending_wal_writes()[w].persist_id == 0
                || old(state).volatile.spec_pending_wal_writes()[w].persist_id != ps.persist_id)
            implies exists|m: int| 0 <= m < state.volatile.pending_sends_len as int && state.volatile.pending_sends[m] == ps by {
            let m = choose|m: int| 0 <= m < state.volatile.spec_pending_sends_len() && state.volatile.spec_pending_sends()[m] == ps;
            assert(state.volatile.pending_sends[m] == ps);
        }
    }
    state.volatile.staged_snapshot_id = 0;
    state.volatile.staged_snapshot_from = 0;
    state.volatile.staged_compaction_index = 0;
    // The host still writes the repairs of damaged slots, and they stay good (see `become_follower`).
    let held = state.volatile.vol_log;
    state.volatile.vol_log = state.persisted.log;
    state
        .volatile
        .vol_log
        .keep_repairs_of(&held, state.persisted.term);
    state.volatile.staged_leader_commit = state.volatile.commit_index;
    restore_departure_notices(state);
    let membership = state.volatile.vol_log.latest_membership();
    state.volatile.role = Role::Leader;
    state.volatile.current_leader = state.cfg.self_id;
    state.volatile.last_leader_contact_tick = now;
    state.volatile.last_quorum_ack_tick = now;
    state.volatile.max_lsu = state.volatile.current_lsu;
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        assert forall|k: int| 0 <= k < state.volatile.spec_pending_sends_len() implies
            old(state).volatile.spec_pending_sends().contains(state.volatile.spec_pending_sends()[k]) by {
            assert(state.volatile.spec_pending_sends()[k] == state.volatile.pending_sends[k]);
        }
        assert forall|ps: PendingSend|
            old(state).volatile.spec_pending_sends().contains(ps)
            && (forall|w: int| 0 <= w < old(state).volatile.spec_pending_wal_writes_len() ==>
                old(state).volatile.spec_pending_wal_writes()[w].persist_id == 0
                || old(state).volatile.spec_pending_wal_writes()[w].persist_id != ps.persist_id)
            implies state.volatile.spec_pending_sends().contains(ps) by {
            let m = choose|m: int| 0 <= m < state.volatile.pending_sends_len as int && state.volatile.pending_sends[m] == ps;
            assert(state.volatile.spec_pending_sends()[m] == ps);
        }
    }

    let last_idx = state.persisted.log.last_index();
    let mut id: NodeId = 1;
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        invariant
            1 <= id <= (MAX_PEERS as u16) + 1,
            last_idx == old(state).persisted.log.spec_last_index(),
            state.cfg == old(state).cfg,
            state.persisted == old(state).persisted,
            state.volatile.vol_log.spec_wf(),
            state.volatile.vol_log.spec_anchor() == old(state).persisted.log.spec_anchor(),
            old(state).persisted.log.spec_faulty_bits() == 0u64 ==>
                state.volatile.vol_log == old(state).persisted.log,
            state.volatile.role == Role::Leader,
            state.volatile.staged_term == old(state).volatile.staged_term,
            state.volatile.staged_voted_for == old(state).volatile.staged_voted_for,
            state.volatile.commit_index == old(state).volatile.commit_index,
            state.volatile.spec_staged_leader_commit() == old(state).volatile.commit_index,
            state.volatile.applied_index == old(state).volatile.applied_index,
            state.volatile.votes_granted == old(state).volatile.votes_granted,
            state.volatile.next_persist_id == old(state).volatile.next_persist_id,
            state.volatile.spec_pending_wal_writes_len() == 0,
            state.volatile.spec_pending_sends_len() <= old(state).volatile.spec_pending_sends_len(),
            forall|k: int| 0 <= k < state.volatile.spec_pending_sends_len() ==>
                old(state).volatile.spec_pending_sends().contains(state.volatile.spec_pending_sends()[k]),
            forall|ps: PendingSend|
                old(state).volatile.spec_pending_sends().contains(ps)
                && (forall|w: int| 0 <= w < old(state).volatile.spec_pending_wal_writes_len() ==>
                    old(state).volatile.spec_pending_wal_writes()[w].persist_id == 0
                    || old(state).volatile.spec_pending_wal_writes()[w].persist_id != ps.persist_id)
                ==> state.volatile.spec_pending_sends().contains(ps),
            forall|k: int| 0 <= k < (id - 1) as int ==>
                state.volatile.peers[k].match_index
                    == (if (k + 1) as u16 == old(state).cfg.self_id { last_idx } else { 0u64 }),
            state.volatile.observed_max_clock == old(state).volatile.observed_max_clock,
            state.volatile.dedup == old(state).volatile.dedup,
            state.volatile.halted == old(state).volatile.halted,
            state.volatile.removal_latch == old(state).volatile.removal_latch,
            state.volatile.end_lease_proposed_term == old(state).volatile.end_lease_proposed_term,
            state.volatile.end_lease_committed_term == old(state).volatile.end_lease_committed_term,
            state.volatile.spec_staged_snapshot_id() == 0,
            state.volatile.spec_staged_compaction_index() == 0,
            state.volatile.ctrl_query == old(state).volatile.ctrl_query,
            old(state).persisted.log.spec_wave1_clean() ==>
                state.volatile.pending_departed_commit == old(state).volatile.pending_departed_commit,
        decreases (MAX_PEERS as int) + 1 - (id as int),
    ))]
    while (id as usize) <= MAX_PEERS {
        let idx = (id - 1) as usize;
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof_decl! { let ghost prev_sends = state.volatile.spec_pending_sends(); }
        state.volatile.peers[idx] = PeerProgress {
            match_index: if id == state.cfg.self_id { last_idx } else { 0 },
            next_index: last_idx.saturating_add(1),
            inflight_msgs: 0,
            inflight_bytes: 0,
            last_ack_tick: now,
            probing: false,
        };
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            assert(state.volatile.spec_pending_sends() =~= prev_sends);
        }
        id += 1;
    }

    // Send initial heartbeat to assert leadership and propagate commit_index
    let hb = NetMsg::AppendReq {
        term: state.volatile.staged_term,
        prev_idx: state.volatile.vol_log.last_index(),
        prev_term: state.volatile.vol_log.last_term(),
        prev_hash: state.volatile.vol_log.last_hash(),
        entry: None,
        leader_commit: state.volatile.commit_index,
    };
    broadcast_to_all_members(state, membership, true, hb, out);
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires old(out).spec_wf(),
    ensures
        final(out).spec_wf(),
        old(out).spec_len() <= final(out).spec_len() <= old(out).spec_len() + MAX_PEERS as int,
        forall|k: int| 0 <= k < old(out).spec_len() ==> final(out).spec_effects()[k] == old(out).spec_effects()[k],
        forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> ({
            let eff = #[trigger] final(out).spec_effects()[k];
            if is_control {
                match eff {
                    Effect::NetSendControl { to, msg: m } =>
                        to != state.cfg.self_id && membership.spec_all_voters().spec_contains(to) && m == msg,
                    _ => false,
                }
            } else {
                match eff {
                    Effect::NetSendData { to, msg: m } =>
                        to != state.cfg.self_id && membership.spec_all_voters().spec_contains(to) && m == msg,
                    _ => false,
                }
            }
        }),
))]
fn broadcast_to_voters(
    state: &NodeState,
    membership: Membership,
    is_control: bool,
    msg: NetMsg,
    out: &mut StepEffects,
) {
    let voters = membership.all_voters();
    let mut id: NodeId = 1;
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        invariant
            1 <= id <= (MAX_PEERS as u16) + 1,
            voters == membership.spec_all_voters(),
            out.spec_wf(),
            old(out).spec_len() <= out.spec_len() <= old(out).spec_len() + (id - 1) as int,
            forall|k: int| 0 <= k < old(out).spec_len() ==> out.spec_effects()[k] == old(out).spec_effects()[k],
            forall|k: int| old(out).spec_len() <= k < out.spec_len() ==> ({
                let eff = #[trigger] out.spec_effects()[k];
                if is_control {
                    match eff {
                        Effect::NetSendControl { to, msg: m } =>
                            to != state.cfg.self_id && voters.spec_contains(to) && m == msg,
                        _ => false,
                    }
                } else {
                    match eff {
                        Effect::NetSendData { to, msg: m } =>
                            to != state.cfg.self_id && voters.spec_contains(to) && m == msg,
                        _ => false,
                    }
                }
            }),
        decreases (MAX_PEERS as int) + 1 - (id as int),
    ))]
    while (id as usize) <= MAX_PEERS {
        if id != state.cfg.self_id && voters.contains(id) {
            if is_control {
                out.push(Effect::NetSendControl { to: id, msg });
            } else {
                out.push(Effect::NetSendData { to: id, msg });
            }
        }
        id += 1;
    }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires old(out).spec_wf(),
    ensures
        final(out).spec_wf(),
        old(out).spec_len() <= final(out).spec_len() <= old(out).spec_len() + MAX_PEERS as int,
        forall|k: int| 0 <= k < old(out).spec_len() ==> final(out).spec_effects()[k] == old(out).spec_effects()[k],
        forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> ({
            let eff = #[trigger] final(out).spec_effects()[k];
            if is_control {
                match eff {
                    Effect::NetSendControl { to, msg: m } =>
                        to != state.cfg.self_id && membership.spec_all_members().spec_contains(to) && m == msg,
                    _ => false,
                }
            } else {
                match eff {
                    Effect::NetSendData { to, msg: m } =>
                        to != state.cfg.self_id && membership.spec_all_members().spec_contains(to) && m == msg,
                    _ => false,
                }
            }
        }),
))]
fn broadcast_to_all_members(
    state: &NodeState,
    membership: Membership,
    is_control: bool,
    msg: NetMsg,
    out: &mut StepEffects,
) {
    let members = membership.all_members();
    let mut id: NodeId = 1;
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        invariant
            1 <= id <= (MAX_PEERS as u16) + 1,
            members == membership.spec_all_members(),
            out.spec_wf(),
            old(out).spec_len() <= out.spec_len() <= old(out).spec_len() + (id - 1) as int,
            forall|k: int| 0 <= k < old(out).spec_len() ==> out.spec_effects()[k] == old(out).spec_effects()[k],
            forall|k: int| old(out).spec_len() <= k < out.spec_len() ==> ({
                let eff = #[trigger] out.spec_effects()[k];
                if is_control {
                    match eff {
                        Effect::NetSendControl { to, msg: m } =>
                            to != state.cfg.self_id && members.spec_contains(to) && m == msg,
                        _ => false,
                    }
                } else {
                    match eff {
                        Effect::NetSendData { to, msg: m } =>
                            to != state.cfg.self_id && members.spec_contains(to) && m == msg,
                        _ => false,
                    }
                }
            }),
        decreases (MAX_PEERS as int) + 1 - (id as int),
    ))]
    while (id as usize) <= MAX_PEERS {
        if id != state.cfg.self_id && members.contains(id) {
            if is_control {
                out.push(Effect::NetSendControl { to: id, msg });
            } else {
                out.push(Effect::NetSendData { to: id, msg });
            }
        }
        id += 1;
    }
}

// Explicit `bool` literal branches prevent Aeneas from inferring Lean `Prop`
// instead of `Bool` for short-circuit disjunctions.
#[allow(clippy::if_same_then_else, clippy::needless_bool)]
#[inline]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r => ensures r == (inflight == 0 || inflight < max_bytes),
))]
const fn inflight_bytes_ok(inflight: u64, max_bytes: u64) -> bool {
    if inflight == 0 {
        true
    } else if inflight < max_bytes {
        true
    } else {
        false
    }
}

#[allow(clippy::if_same_then_else, clippy::needless_bool)]
#[inline]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r => ensures r == (voted_for == 0 || voted_for == cand),
))]
const fn can_grant_vote(voted_for: NodeId, cand: NodeId) -> bool {
    if voted_for == 0 {
        true
    } else if voted_for == cand {
        true
    } else {
        false
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(state).persisted.log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_anchor() == old(state).persisted.log.spec_anchor(),
        old(state).volatile.vol_log.spec_anchor().membership.voters_new.spec_bits() == 0u16,
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_voters().spec_contains(old(state).cfg.self_id),
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_members().spec_contains(old(state).cfg.self_id),
        old(state).volatile.role == Role::Leader,
        old(state).volatile.end_lease_committed_term == 0,
        old(state).volatile.ctrl_query.target_index == 0,
        forall|k: int| 0 <= k < MAX_PEERS as int ==> old(state).volatile.pending_departed_commit[k] == 0u64,
        old(state).volatile.dedup.spec_wf(),
        old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        forall|k: int| 0 <= k < old(state).volatile.spec_pending_wal_writes_len() ==>
            old(state).volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64,
        old(out).spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.vol_log.spec_wave1_clean(),
        final(state).volatile.vol_log.spec_anchor() == old(state).volatile.vol_log.spec_anchor(),
        final(state).volatile.staged_term == old(state).volatile.staged_term,
        final(state).volatile.staged_voted_for == old(state).volatile.staged_voted_for,
        final(state).volatile.spec_staged_leader_commit() == old(state).volatile.spec_staged_leader_commit()
            || (final(state).volatile.role == Role::Follower && final(state).volatile.spec_staged_leader_commit() == old(state).volatile.commit_index),
        final(state).volatile.next_persist_id == old(state).volatile.next_persist_id,
        final(state).volatile.observed_max_clock == old(state).volatile.observed_max_clock,
        final(state).volatile.halted == old(state).volatile.halted,
        final(state).volatile.removal_latch == old(state).volatile.removal_latch,
        final(state).volatile.end_lease_proposed_term == old(state).volatile.end_lease_proposed_term,
        final(state).volatile.end_lease_committed_term == old(state).volatile.end_lease_committed_term,
        final(state).volatile.spec_staged_snapshot_id() == old(state).volatile.spec_staged_snapshot_id()
            || final(state).volatile.spec_staged_snapshot_id() == 0,
        final(state).volatile.spec_staged_compaction_index() == old(state).volatile.spec_staged_compaction_index()
            || final(state).volatile.spec_staged_compaction_index() == 0,
        final(state).volatile.ctrl_query == old(state).volatile.ctrl_query,
        forall|k: int| 0 <= k < MAX_PEERS as int ==> final(state).volatile.pending_departed_commit[k] == 0u64,
        final(state).volatile.dedup.spec_wf(),
        final(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        final(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        forall|k: int| 0 <= k < final(state).volatile.spec_pending_wal_writes_len() ==>
            final(state).volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64
            && old(state).volatile.spec_pending_wal_writes().contains(final(state).volatile.spec_pending_wal_writes()[k]),
        forall|k: int| 0 <= k < MAX_PEERS as int ==>
            final(state).volatile.peers[k].match_index == old(state).volatile.peers[k].match_index,
        final(state).volatile.role == Role::Leader || final(state).volatile.role == Role::Follower,
        final(state).volatile.role == Role::Follower ==> (
            final(state).volatile.vol_log == old(state).persisted.log
            && final(state).volatile.commit_index == old(state).volatile.commit_index
            && final(state).volatile.spec_staged_leader_commit() == old(state).volatile.commit_index
            && final(state).volatile.votes_granted == NodeSet::spec_empty()
            && (forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
                old(state).volatile.spec_pending_sends().contains(final(state).volatile.spec_pending_sends()[k]))
            && final(state).volatile.spec_pending_wal_writes_len() == 0
            && (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==>
                (#[trigger] final(out).spec_effects()[k]) is PersistWalEntry
                || final(out).spec_effects()[k] is ApplyCommitted)
        ),
        final(state).volatile.role == Role::Leader ==> (
            final(state).volatile.vol_log == old(state).volatile.vol_log
            && final(state).volatile.spec_staged_leader_commit() == old(state).volatile.spec_staged_leader_commit()
            && final(state).volatile.votes_granted == old(state).volatile.votes_granted
            && final(state).volatile.commit_index >= old(state).volatile.commit_index
            && (forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
                old(state).volatile.spec_pending_sends().contains(final(state).volatile.spec_pending_sends()[k]))
            && (old(state).volatile.spec_pending_wal_writes_len() == 0 ==> (
                final(state).volatile.spec_pending_sends() == old(state).volatile.spec_pending_sends()
                && final(state).volatile.spec_pending_sends_len() == old(state).volatile.spec_pending_sends_len()
                && final(state).volatile.spec_pending_wal_writes_len() == 0
            ))
            && (final(state).volatile.commit_index > old(state).volatile.commit_index ==> ({
                let nc = final(state).volatile.commit_index;
                let voters = old(state).volatile.vol_log.spec_anchor().membership.voters_old;
                &&& 1 <= nc as int <= old(state).volatile.vol_log.spec_len()
                &&& old(state).volatile.vol_log.spec_entries()[nc as int - 1].term == old(state).volatile.staged_term
                &&& (exists|rep: NodeSet|
                    old(state).volatile.vol_log.spec_anchor().membership.spec_is_quorum(rep)
                    && (forall|id: NodeId| #[trigger] rep.spec_contains(id) ==>
                        voters.spec_contains(id) && old(state).volatile.peers[(id - 1) as int].match_index >= nc))
                &&& match old(state).cfg.clock_mode {
                    ClockMode::BoundedUncertainty =>
                        forall|k: int| 0 <= k < old(state).volatile.vol_log.spec_len()
                            && old(state).volatile.vol_log.spec_entries()[k].term < old(state).volatile.staged_term ==>
                                (old(state).volatile.vol_log.spec_entries()[k].ts.latest as int) + (old(state).cfg.lease_delta as int) < now.earliest as int,
                    ClockMode::LocalMonotonic =>
                        forall|k: int| 0 <= k < old(state).volatile.vol_log.spec_len()
                            && old(state).volatile.vol_log.spec_entries()[k].term < old(state).volatile.staged_term ==>
                                (old(state).volatile.vol_log.spec_local_ts()[k] as int) + (old(state).cfg.lease_delta as int) < now.earliest as int,
                }
            }))
            && (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> match #[trigger] final(out).spec_effects()[k] {
                Effect::PersistWalEntry { .. } | Effect::ApplyCommitted { .. } => true,
                Effect::NetSendData { to, msg } =>
                    to != old(state).cfg.self_id
                    && old(state).volatile.vol_log.spec_anchor().membership.spec_all_members().spec_contains(to)
                    && match msg {
                        NetMsg::AppendReq { term, prev_idx, prev_term, prev_hash, entry: Some(e), leader_commit } =>
                            term == old(state).volatile.staged_term
                            && 1 <= e.index as int <= old(state).volatile.vol_log.spec_len()
                            && e == old(state).volatile.vol_log.spec_entries()[e.index as int - 1]
                            && prev_idx == (e.index - 1) as u64
                            && old(state).volatile.vol_log.spec_term_of(prev_idx) == Some(prev_term)
                            && old(state).volatile.vol_log.spec_hash_of(prev_idx) == Some(prev_hash)
                            && leader_commit == final(state).volatile.commit_index,
                        _ => false,
                    },
                Effect::NetSendControl { to, msg } =>
                    to != old(state).cfg.self_id
                    && old(state).volatile.vol_log.spec_anchor().membership.spec_all_members().spec_contains(to)
                    && msg == (NetMsg::AppendReq {
                        term: old(state).volatile.staged_term,
                        prev_idx: old(state).volatile.vol_log.spec_last_index(),
                        prev_term: old(state).volatile.vol_log.spec_last_term(),
                        prev_hash: old(state).volatile.vol_log.spec_last_hash(),
                        entry: None,
                        leader_commit: final(state).volatile.commit_index,
                    }),
                _ => false,
            })
        ),
        final(out).spec_wf(),
        old(out).spec_len() <= final(out).spec_len(),
        forall|k: int| 0 <= k < old(out).spec_len() ==> final(out).spec_effects()[k] == old(out).spec_effects()[k],
))]
pub(crate) fn handle_tick(
    state: &mut NodeState,
    now: ClockInterval,
    retry_jitter: u64,
    out: &mut StepEffects,
) {
    // Bug 19 defense-in-depth: retry flushing any deferred WAL writes once persisted.term caught up.
    flush_pending_wal_writes(state, out);
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        assert forall|k: int| 0 <= k < state.volatile.pending_sends_len as int implies
            old(state).volatile.spec_pending_sends().contains(state.volatile.pending_sends[k]) by {
            assert(state.volatile.spec_pending_sends()[k] == state.volatile.pending_sends[k]);
        }
        assert forall|k: int| 0 <= k < state.volatile.pending_wal_writes_len as int implies
            state.volatile.pending_wal_writes[k].entry.index <= MAX_LOG_WINDOW as u64 by {
            assert(state.volatile.spec_pending_wal_writes()[k] == state.volatile.pending_wal_writes[k]);
            let orig = old(state).volatile.spec_pending_wal_writes();
            let pw = state.volatile.spec_pending_wal_writes()[k];
            assert(orig.contains(pw));
            let j = choose|j: int| 0 <= j < orig.len() && orig[j] == pw;
            assert(orig[j].entry.index <= MAX_LOG_WINDOW as u64);
        }
        assert forall|k: int| 0 <= k < MAX_PEERS as int implies
            state.volatile.pending_departed_commit[k] == 0u64 by {
            assert(state.volatile.spec_pending_departed_commit()[k] == state.volatile.pending_departed_commit[k]);
        }
    }

    let membership = state.volatile.vol_log.latest_membership();

    match state.volatile.role {
        Role::Leader => {
            // Rule: CheckQuorum (closes KAFKA-15489 asymmetric partition deadlock; D-27 no double-count)
            #[cfg(feature = "fault-injection")]
            let disable_cq = state.mutants.disable_check_quorum;
            #[cfg(not(feature = "fault-injection"))]
            let disable_cq = false;

            if !disable_cq {
                let mut alive = NodeSet::EMPTY.insert(state.cfg.self_id);
                let mut id: NodeId = 1;
                #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
                    invariant
                        1 <= id <= MAX_PEERS + 1,
                    decreases MAX_PEERS + 1 - id,
                ))]
                while (id as usize) <= MAX_PEERS {
                    if id != state.cfg.self_id && membership.all_voters().contains(id) {
                        let p = state.volatile.peers[(id - 1) as usize];
                        if now.earliest.saturating_sub(p.last_ack_tick) < state.cfg.detect_ticks {
                            alive = alive.insert(id);
                        }
                    }
                    id += 1;
                }
                let mut handover_expired = false;
                if state.volatile.end_lease_proposed_term == state.volatile.staged_term {
                    // The `EndLease` entry cannot commit while an older lease holds, so the
                    // handover cannot finish yet. Count down from the end of that lease instead.
                    if !can_commit_under_lease_guard(state, now) {
                        state.volatile.election_deadline_tick =
                            now.earliest.saturating_add(state.cfg.detect_ticks);
                    } else if now.earliest >= state.volatile.election_deadline_tick {
                        handover_expired = true;
                    }
                }
                if bool_and(membership.is_quorum(alive), !handover_expired) {
                    state.volatile.last_quorum_ack_tick = now.earliest;
                    state.volatile.last_leader_contact_tick = now.earliest;
                    #[cfg(verus_keep_ghost)]
                    vstd::prelude::proof! {
                        assert forall|k: int| 0 <= k < state.volatile.spec_pending_sends_len() implies
                            old(state).volatile.spec_pending_sends().contains(state.volatile.spec_pending_sends()[k]) by {
                            assert(state.volatile.spec_pending_sends()[k] == state.volatile.pending_sends[k]);
                        }
                        assert forall|k: int| 0 <= k < state.volatile.spec_pending_wal_writes_len() implies
                            state.volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64 by {
                            assert(state.volatile.spec_pending_wal_writes()[k] == state.volatile.pending_wal_writes[k]);
                        }
                        assert forall|k: int| 0 <= k < MAX_PEERS as int implies
                            state.volatile.spec_pending_departed_commit()[k] == 0u64 by {
                            assert(state.volatile.spec_pending_departed_commit()[k] == state.volatile.pending_departed_commit[k]);
                        }
                    }
                } else {
                    become_follower(state, state.volatile.staged_term, 0, now.earliest);
                    drain_committed_applies(state, out);
                    return;
                }
            }

            // Re-try deferred commit advancement (defer apply draining to end of handle_tick: D-28!)
            try_advance_commit_and_apply_inner(state, now, out, false);

            // P1-5 & D-24: Retry AutoLeave if EnterJoint is already committed and LSU == MaxLSU
            if state.volatile.role == Role::Leader
                && state.persisted.term == state.volatile.staged_term
                && state.volatile.end_lease_proposed_term != state.volatile.staged_term
                && !lsu_blocks_reconfig(
                    state.cfg.liveness_fabric_enabled,
                    state.volatile.current_lsu,
                    state.volatile.max_lsu,
                )
                && !state
                    .persisted
                    .log
                    .has_faulty_above(state.volatile.commit_index)
            {
                let cur_m = state.volatile.vol_log.latest_membership();
                if cur_m.is_joint()
                    && !state
                        .volatile
                        .vol_log
                        .has_conf_change_after(state.volatile.commit_index)
                {
                    handle_propose(
                        state,
                        0,
                        0,
                        0,
                        0,
                        0,
                        EntryKind::LeaveJoint(cur_m.leave_joint()),
                        now,
                        out,
                    );
                }
            }

            // D-11a: Retry CTRL repair for any committed faulty slot on Leader too
            if state.volatile.ctrl_query.target_index > 0 {
                let req = NetMsg::CtrlRepairReq {
                    term: state.volatile.staged_term,
                    index: state.volatile.ctrl_query.target_index,
                };
                broadcast_to_voters(state, membership, true, req, out);
            }

            // Catch-up replication for lagging/probing followers + heartbeat + dropped-inflight recovery
            let live_members = replication_members(state);
            let mut id: NodeId = 1;
            #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
                invariant
                    1 <= id <= MAX_PEERS + 1,
                    state.cfg == old(state).cfg,
                    state.persisted == old(state).persisted,
                    state.persisted.log.spec_wave1_clean(),
                    state.volatile.vol_log == old(state).volatile.vol_log,
                    state.volatile.vol_log.spec_wave1_clean(),
                    old(state).volatile.vol_log.spec_wave1_clean(),
                    old(state).volatile.vol_log.spec_anchor() == old(state).persisted.log.spec_anchor(),
                    old(state).volatile.vol_log.spec_anchor().membership.voters_new.spec_bits() == 0u16,
                    old(state).volatile.vol_log.spec_anchor().membership.spec_all_voters().spec_contains(old(state).cfg.self_id),
                    old(state).volatile.vol_log.spec_anchor().membership.spec_all_members().spec_contains(old(state).cfg.self_id),
                    state.volatile.role == Role::Leader,
                    state.volatile.staged_term == old(state).volatile.staged_term,
                    state.volatile.staged_voted_for == old(state).volatile.staged_voted_for,
                    state.volatile.spec_staged_leader_commit() == old(state).volatile.spec_staged_leader_commit(),
                    state.volatile.next_persist_id == old(state).volatile.next_persist_id,
                    state.volatile.observed_max_clock == old(state).volatile.observed_max_clock,
                    state.volatile.votes_granted == old(state).volatile.votes_granted,
                    state.volatile.halted == old(state).volatile.halted,
                    state.volatile.removal_latch == old(state).volatile.removal_latch,
                    state.volatile.end_lease_proposed_term == old(state).volatile.end_lease_proposed_term,
                    state.volatile.end_lease_committed_term == old(state).volatile.end_lease_committed_term,
                    state.volatile.spec_staged_snapshot_id() == old(state).volatile.spec_staged_snapshot_id(),
                    state.volatile.spec_staged_compaction_index() == old(state).volatile.spec_staged_compaction_index(),
                    state.volatile.ctrl_query == old(state).volatile.ctrl_query,
                    forall|k: int| 0 <= k < MAX_PEERS as int ==> state.volatile.pending_departed_commit[k] == 0u64,
                    state.volatile.dedup.spec_wf(),
                    state.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
                    forall|k: int| 0 <= k < state.volatile.spec_pending_sends_len() ==>
                        old(state).volatile.spec_pending_sends().contains(state.volatile.spec_pending_sends()[k]),
                    old(state).volatile.spec_pending_wal_writes_len() == 0 ==> (
                        state.volatile.spec_pending_sends() == old(state).volatile.spec_pending_sends()
                        && state.volatile.spec_pending_sends_len() == old(state).volatile.spec_pending_sends_len()
                        && state.volatile.spec_pending_wal_writes_len() == 0
                    ),
                    state.volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
                    forall|k: int| 0 <= k < state.volatile.spec_pending_wal_writes_len() ==>
                        state.volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64
                        && old(state).volatile.spec_pending_wal_writes().contains(state.volatile.spec_pending_wal_writes()[k]),
                    forall|k: int| 0 <= k < MAX_PEERS as int ==>
                        state.volatile.peers[k].match_index == old(state).volatile.peers[k].match_index,
                    live_members == old(state).volatile.vol_log.spec_anchor().membership.spec_all_members(),
                    state.volatile.commit_index >= old(state).volatile.commit_index,
                    state.volatile.commit_index > old(state).volatile.commit_index ==> ({
                        let nc = state.volatile.commit_index;
                        let voters = old(state).volatile.vol_log.spec_anchor().membership.voters_old;
                        &&& 1 <= nc as int <= old(state).volatile.vol_log.spec_len()
                        &&& old(state).volatile.vol_log.spec_entries()[nc as int - 1].term == old(state).volatile.staged_term
                        &&& (exists|rep: NodeSet|
                            old(state).volatile.vol_log.spec_anchor().membership.spec_is_quorum(rep)
                            && (forall|pid: NodeId| #[trigger] rep.spec_contains(pid) ==>
                                voters.spec_contains(pid) && old(state).volatile.peers[(pid - 1) as int].match_index >= nc))
                        &&& match old(state).cfg.clock_mode {
                            ClockMode::BoundedUncertainty =>
                                forall|k: int| 0 <= k < old(state).volatile.vol_log.spec_len()
                                    && old(state).volatile.vol_log.spec_entries()[k].term < old(state).volatile.staged_term ==>
                                        (old(state).volatile.vol_log.spec_entries()[k].ts.latest as int) + (old(state).cfg.lease_delta as int) < now.earliest as int,
                            ClockMode::LocalMonotonic =>
                                forall|k: int| 0 <= k < old(state).volatile.vol_log.spec_len()
                                    && old(state).volatile.vol_log.spec_entries()[k].term < old(state).volatile.staged_term ==>
                                        (old(state).volatile.vol_log.spec_local_ts()[k] as int) + (old(state).cfg.lease_delta as int) < now.earliest as int,
                        }
                    }),
                    out.spec_wf(),
                    old(out).spec_wf(),
                    old(out).spec_len() <= out.spec_len(),
                    forall|k: int| 0 <= k < old(out).spec_len() ==> out.spec_effects()[k] == old(out).spec_effects()[k],
                    forall|k: int| old(out).spec_len() <= k < out.spec_len() ==> match #[trigger] out.spec_effects()[k] {
                        Effect::PersistWalEntry { .. } | Effect::ApplyCommitted { .. } => true,
                        Effect::NetSendData { to, msg } =>
                            to != old(state).cfg.self_id
                            && old(state).volatile.vol_log.spec_anchor().membership.spec_all_members().spec_contains(to)
                            && match msg {
                                NetMsg::AppendReq { term, prev_idx, prev_term, prev_hash, entry: Some(e), leader_commit } =>
                                    term == old(state).volatile.staged_term
                                    && 1 <= e.index as int <= old(state).volatile.vol_log.spec_len()
                                    && e == old(state).volatile.vol_log.spec_entries()[e.index as int - 1]
                                    && prev_idx == (e.index - 1) as u64
                                    && old(state).volatile.vol_log.spec_term_of(prev_idx) == Some(prev_term)
                                    && old(state).volatile.vol_log.spec_hash_of(prev_idx) == Some(prev_hash)
                                    && leader_commit == state.volatile.commit_index,
                                _ => false,
                            },
                        Effect::NetSendControl { to, msg } =>
                            to != old(state).cfg.self_id
                            && old(state).volatile.vol_log.spec_anchor().membership.spec_all_members().spec_contains(to)
                            && msg == (NetMsg::AppendReq {
                                term: old(state).volatile.staged_term,
                                prev_idx: old(state).volatile.vol_log.spec_last_index(),
                                prev_term: old(state).volatile.vol_log.spec_last_term(),
                                prev_hash: old(state).volatile.vol_log.spec_last_hash(),
                                entry: None,
                                leader_commit: state.volatile.commit_index,
                            }),
                        _ => false,
                    },
                decreases MAX_PEERS + 1 - id,
            ))]
            while (id as usize) <= MAX_PEERS {
                #[cfg(verus_keep_ghost)]
                vstd::prelude::proof! {
                    assert(state.volatile.spec_pending_departed_commit()[(id - 1) as int]
                        == state.volatile.pending_departed_commit[(id - 1) as int]);
                }
                let removal_index = state.volatile.pending_departure(id);
                if bool_and(
                    id != state.cfg.self_id,
                    live_members.contains(id) || removal_index != 0,
                ) {
                    // A departing replica still needs the entries up to its removal and that
                    // commit index, or it never learns that it left. It can have heard of a later
                    // commit index before, so name what it is known to hold of the later ones too.
                    let is_departed = !live_members.contains(id);
                    #[cfg(verus_keep_ghost)]
                    vstd::prelude::proof! {
                        assert(removal_index == 0);
                        assert(!is_departed);
                    }
                    let p_idx = (id - 1) as usize;
                    let peer_leader_commit = if is_departed {
                        state.volatile.peers[p_idx]
                            .match_index
                            .min(state.volatile.commit_index)
                            .max(removal_index)
                    } else {
                        leader_commit_for_peer(state, id)
                    };
                    // Layer 1 dropped-inflight recovery: if peer has been silent while full, drop to Probe
                    if state.volatile.peers[p_idx].inflight_msgs > 0
                        && now
                            .earliest
                            .saturating_sub(state.volatile.peers[p_idx].last_ack_tick)
                            >= (state.cfg.detect_ticks / 3).max(2)
                    {
                        state.volatile.peers[p_idx].probing = true;
                        state.volatile.peers[p_idx].inflight_msgs = 0;
                        state.volatile.peers[p_idx].inflight_bytes = 0;
                        state.volatile.peers[p_idx].next_index =
                            state.volatile.peers[p_idx].match_index.saturating_add(1);
                    }

                    let next_i = state.volatile.peers[p_idx].next_index;
                    let anchor_i = state.volatile.vol_log.anchor.index;
                    // The departing replica can hold an older uncommitted change that adds it again.
                    // Only the leader's entry for that slot removes it, so later entries go out too.
                    // Send them one by one: a replica that knows of its removal does not answer.
                    let last_idx =
                        if bool_and(is_departed, state.volatile.peers[p_idx].inflight_msgs > 0) {
                            removal_index.max(anchor_i)
                        } else {
                            state.volatile.vol_log.last_index()
                        };
                    if next_i <= anchor_i && anchor_i > 0 {
                        let mut anchor = state.volatile.vol_log.anchor;
                        // An entry after the snapshot can add this voter, and may need its vote to
                        // commit. The voter would take a snapshot without it for its own removal,
                        // so name it there as a learner.
                        if bool_and(
                            membership.all_voters().contains(id),
                            !anchor.membership.all_members().contains(id),
                        ) {
                            anchor.membership.learners = anchor.membership.learners.insert(id);
                        }
                        // A removed replica behind the snapshot can only hear of the removal from
                        // one, so compact past the removal when the snapshot does not carry it.
                        if bool_and(is_departed, removal_index > anchor_i) {
                            stage_departure_snapshot(state, removal_index, out);
                        }
                        if bool_or(
                            anchor.membership.all_members().contains(id),
                            bool_and(is_departed, removal_index <= anchor_i),
                        ) {
                            out.push(Effect::NetSendData {
                                to: id,
                                msg: NetMsg::InstallSnapshot {
                                    term: state.volatile.staged_term,
                                    anchor,
                                },
                            });
                        }
                    } else if next_i <= last_idx {
                        // D-11b: Never replicate corrupt/faulty slot metadata to followers!
                        let entry_opt = if state.volatile.vol_log.has_faulty_upto(next_i) {
                            None
                        } else {
                            state.volatile.vol_log.get(next_i)
                        };
                        if let Some(entry) = entry_opt {
                            let prev_idx = next_i.saturating_sub(1);
                            let prev_term = state.volatile.vol_log.term_of(prev_idx).unwrap_or(0);
                            let prev_hash = state.volatile.vol_log.hash_of(prev_idx).unwrap_or(0);
                            let p = &mut state.volatile.peers[p_idx];
                            let count_ok = p.inflight_msgs < state.cfg.max_inflight_msgs;
                            let bytes_ok =
                                inflight_bytes_ok(p.inflight_bytes, state.cfg.max_inflight_bytes);
                            if count_ok && bytes_ok {
                                p.inflight_msgs = p.inflight_msgs.saturating_add(1);
                                p.inflight_bytes =
                                    p.inflight_bytes.saturating_add(entry.payload_bytes as u64);
                                if !p.probing {
                                    p.next_index = next_i.saturating_add(1);
                                }
                                #[cfg(verus_keep_ghost)]
                                vstd::prelude::proof! {
                                    assert(!is_departed);
                                    assert(peer_leader_commit == state.volatile.commit_index);
                                    assert(1 <= next_i as int <= state.volatile.vol_log.spec_len());
                                    assert(entry == state.volatile.vol_log.spec_entries()[(next_i - 1) as int]);
                                    assert(entry.index == next_i);
                                    assert(prev_idx == (entry.index - 1) as u64);
                                    assert(state.volatile.vol_log.spec_term_of(prev_idx) == Some(prev_term));
                                    assert(state.volatile.vol_log.spec_hash_of(prev_idx) == Some(prev_hash));
                                }
                                out.push(Effect::NetSendData {
                                    to: id,
                                    msg: NetMsg::AppendReq {
                                        term: state.volatile.staged_term,
                                        prev_idx,
                                        prev_term,
                                        prev_hash,
                                        entry: Some(entry),
                                        leader_commit: peer_leader_commit,
                                    },
                                });
                                #[cfg(feature = "trace")]
                                {
                                    out.push_trace(make_trace(
                                        state,
                                        "ReplicateExisting",
                                        next_i,
                                        0,
                                    ));
                                }
                            }
                        }
                    } else {
                        let hb_prev_term = state.volatile.vol_log.term_of(last_idx).unwrap_or(0);
                        let hb_prev_hash = state.volatile.vol_log.hash_of(last_idx).unwrap_or(0);
                        #[cfg(verus_keep_ghost)]
                        vstd::prelude::proof! {
                            assert(!is_departed);
                            assert(peer_leader_commit == state.volatile.commit_index);
                            assert(last_idx == state.volatile.vol_log.spec_last_index());
                            assert(state.volatile.vol_log.spec_term_of(last_idx) == Some(state.volatile.vol_log.spec_last_term()));
                            assert(state.volatile.vol_log.spec_hash_of(last_idx) == Some(state.volatile.vol_log.spec_last_hash()));
                            assert(hb_prev_term == state.volatile.vol_log.spec_last_term());
                            assert(hb_prev_hash == state.volatile.vol_log.spec_last_hash());
                        }
                        out.push(Effect::NetSendControl {
                            to: id,
                            msg: NetMsg::AppendReq {
                                term: state.volatile.staged_term,
                                prev_idx: last_idx,
                                prev_term: hb_prev_term,
                                prev_hash: hb_prev_hash,
                                entry: None,
                                leader_commit: peer_leader_commit,
                            },
                        });
                    }
                }
                #[cfg(verus_keep_ghost)]
                vstd::prelude::proof! {
                    assert forall|k: int| 0 <= k < state.volatile.spec_pending_sends_len() implies
                        old(state).volatile.spec_pending_sends().contains(state.volatile.spec_pending_sends()[k]) by {
                        assert(state.volatile.spec_pending_sends()[k] == state.volatile.pending_sends[k]);
                    }
                    assert forall|k: int| 0 <= k < state.volatile.spec_pending_wal_writes_len() implies
                        state.volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64 by {
                        assert(state.volatile.spec_pending_wal_writes()[k] == state.volatile.pending_wal_writes[k]);
                    }
                    assert forall|k: int| 0 <= k < MAX_PEERS as int implies
                        state.volatile.spec_pending_departed_commit()[k] == 0u64 by {
                        assert(state.volatile.spec_pending_departed_commit()[k] == state.volatile.pending_departed_commit[k]);
                    }
                }
                id += 1;
            }
            stage_membership_snapshot(state, out);
        }
        Role::Follower | Role::PreCandidate | Role::Candidate => {
            // D-11a: Retry CTRL repair for committed faulty slots on Follower as well
            if state.volatile.ctrl_query.target_index > 0 {
                let req = NetMsg::CtrlRepairReq {
                    term: state.volatile.staged_term,
                    index: state.volatile.ctrl_query.target_index,
                };
                broadcast_to_voters(state, membership, true, req, out);
            }
            // A candidate asks for votes once its own vote is on disk. Giving up before that would
            // leave a higher term behind, which deposes the leader for nothing.
            let vote_not_stored = bool_and(
                state.volatile.role == Role::Candidate,
                state.persisted.term < state.volatile.staged_term,
            );
            if now.earliest >= state.volatile.election_deadline_tick {
                state.volatile.election_attempt = state.volatile.election_attempt.saturating_add(1);
                reset_election_deadline(state, now.earliest, retry_jitter);
                if !vote_not_stored {
                    start_pre_vote(state, now.earliest, false, out);
                }
            }
        }
        Role::RecoveringHead => {
            // Re-issue CTRL repair query for lowest faulty slot
            if state.volatile.ctrl_query.target_index > 0 {
                // The lowest slot comes last: a full control lane drops the older message.
                query_one_more_damaged_slot(state, membership, now, out);
                let req = NetMsg::CtrlRepairReq {
                    term: state.volatile.staged_term,
                    index: state.volatile.ctrl_query.target_index,
                };
                broadcast_to_voters(state, membership, true, req, out);
            }
        }
    }

    // P0-0 & D-28: Drain deferred committed applies strictly AFTER critical persistence/control
    // effects so >= MAX_STEP_EFFECTS pending applies NEVER starve PersistHardState/PersistWalEntry!
    drain_committed_applies(state, out);
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        old(out).spec_wf(),
        old(state).persisted.log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_wave1_clean(),
        matches!(kind, EntryKind::Data | EntryKind::NoOp),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.vol_log.spec_wave1_clean(),
        final(state).volatile.vol_log.spec_anchor() == old(state).volatile.vol_log.spec_anchor(),
        final(state).volatile.role == old(state).volatile.role,
        final(state).volatile.staged_term == old(state).volatile.staged_term,
        final(state).volatile.staged_voted_for == old(state).volatile.staged_voted_for,
        final(state).volatile.commit_index == old(state).volatile.commit_index,
        final(state).volatile.spec_staged_leader_commit() == old(state).volatile.spec_staged_leader_commit(),
        final(state).volatile.applied_index == old(state).volatile.applied_index,
        final(state).volatile.votes_granted == old(state).volatile.votes_granted,
        final(state).volatile.spec_pending_sends() == old(state).volatile.spec_pending_sends(),
        final(state).volatile.spec_pending_sends_len() == old(state).volatile.spec_pending_sends_len(),
        final(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        old(out).spec_len() < MAX_STEP_EFFECTS as int ==> (
            final(state).volatile.spec_pending_wal_writes() == old(state).volatile.spec_pending_wal_writes()
            && final(state).volatile.spec_pending_wal_writes_len() == old(state).volatile.spec_pending_wal_writes_len()
        ),
        final(state).volatile.next_persist_id == (if final(state).volatile.vol_log.spec_len() != old(state).volatile.vol_log.spec_len() {
            if old(state).volatile.next_persist_id < u64::MAX {
                (old(state).volatile.next_persist_id + 1) as u64
            } else {
                u64::MAX
            }
        } else {
            old(state).volatile.next_persist_id
        }),
        final(state).volatile.observed_max_clock == old(state).volatile.observed_max_clock,
        final(state).volatile.dedup == old(state).volatile.dedup,
        final(state).volatile.halted == old(state).volatile.halted,
        final(state).volatile.removal_latch == old(state).volatile.removal_latch,
        final(state).volatile.end_lease_proposed_term == old(state).volatile.end_lease_proposed_term,
        final(state).volatile.end_lease_committed_term == old(state).volatile.end_lease_committed_term,
        final(state).volatile.spec_staged_snapshot_id() == old(state).volatile.spec_staged_snapshot_id(),
        final(state).volatile.spec_staged_compaction_index() == old(state).volatile.spec_staged_compaction_index(),
        final(state).volatile.ctrl_query == old(state).volatile.ctrl_query,
        final(state).volatile.pending_departed_commit == old(state).volatile.pending_departed_commit,
        forall|k: int| 0 <= k < MAX_PEERS as int ==>
            final(state).volatile.peers[k].match_index == old(state).volatile.peers[k].match_index,
        final(out).spec_wf(),
        old(out).spec_len() <= final(out).spec_len(),
        forall|k: int| 0 <= k < old(out).spec_len() ==> final(out).spec_effects()[k] == old(out).spec_effects()[k],
        (final(state).volatile.vol_log.spec_len() == old(state).volatile.vol_log.spec_len() ==> (
            *final(state) == *old(state)
            && (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==>
                final(out).spec_effects()[k] is ProposeRejected)
        )),
        (final(state).volatile.vol_log.spec_len() != old(state).volatile.vol_log.spec_len() ==> ({
            let old_len = old(state).volatile.vol_log.spec_len();
            let prev_idx = old(state).volatile.vol_log.spec_last_index();
            let prev_term = old(state).volatile.vol_log.spec_last_term();
            let prev_hash = old(state).volatile.vol_log.spec_last_hash();
            let e = final(state).volatile.vol_log.spec_entries()[old_len];
            &&& old(state).volatile.role == Role::Leader
            &&& old(state).persisted.term == old(state).volatile.staged_term
            &&& !old(state).volatile.removal_latch
            &&& final(state).volatile.vol_log.spec_len() == old_len + 1
            &&& final(state).volatile.vol_log.spec_entries() == old(state).volatile.vol_log.spec_entries().push(e)
            &&& final(state).volatile.vol_log.spec_abs_log()
                == old(state).volatile.vol_log.spec_abs_log().push(LogWindow::spec_abs_entry(e))
            &&& e.index == (prev_idx + 1) as u64
            &&& e.term == old(state).volatile.staged_term
            &&& e.ts == now
            &&& e.key_hint == key_hint
            &&& e.kind == kind
            &&& (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> match #[trigger] final(out).spec_effects()[k] {
                Effect::PersistWalEntry { entry: we, .. } => we == e,
                Effect::NetSendData { to, msg } =>
                    to != old(state).cfg.self_id
                    && old(state).volatile.vol_log.spec_anchor().membership.spec_all_members().spec_contains(to)
                    && msg == (NetMsg::AppendReq {
                        term: old(state).volatile.staged_term,
                        prev_idx,
                        prev_term,
                        prev_hash,
                        entry: Some(e),
                        leader_commit: old(state).volatile.commit_index,
                    }),
                _ => false,
            })
        })),
))]
pub(crate) fn handle_propose(
    state: &mut NodeState,
    client_id: ClientId,
    seq_no: SeqNo,
    key_hint: KeyId,
    payload_digest: u128,
    payload_bytes: u32,
    kind: EntryKind,
    now: ClockInterval,
    out: &mut StepEffects,
) {
    if state.volatile.removal_latch {
        out.push(Effect::ProposeRejected {
            client_id,
            seq_no,
            reason: ProposeError::Removed,
        });
        return;
    }
    #[cfg(feature = "fault-injection")]
    let allow_unsynced_term = state.mutants.unsynced_vote;
    #[cfg(not(feature = "fault-injection"))]
    let allow_unsynced_term = false;

    if state.volatile.role != Role::Leader
        || (!allow_unsynced_term && state.persisted.term != state.volatile.staged_term)
        || (state.volatile.end_lease_proposed_term == state.volatile.staged_term
            && state.volatile.staged_term > 0)
    {
        out.push(Effect::ProposeRejected {
            client_id,
            seq_no,
            reason: ProposeError::NotLeader,
        });
        return;
    }
    if state
        .persisted
        .log
        .has_faulty_above(state.volatile.commit_index)
    {
        out.push(Effect::ProposeRejected {
            client_id,
            seq_no,
            reason: ProposeError::FaultyUncommitted,
        });
        return;
    }

    // A newly elected leader with no entry in its current term needs one slot
    // (for NoOp or a bounded client Data proposal) to confirm prior-term history
    // (Raft Fig. 8) and unblock compaction after a restart.
    let needs_term_barrier = state.volatile.vol_log.last_term() < state.volatile.staged_term;
    let data_barrier_fits_budget = (payload_bytes as u64) <= state.cfg.max_uncommitted_bytes;

    // Layer 2: 2-of-3 quorum-paced uncommitted byte cap (0-byte control entries and
    // a new leader's first bounded Data commit barrier exempt!).
    let is_control_exempt =
        matches!(
            kind,
            EntryKind::NoOp | EntryKind::EndLease | EntryKind::LeaveJoint(_)
        ) || (needs_term_barrier && matches!(kind, EntryKind::Data) && data_barrier_fits_budget);
    let uncommitted = state
        .volatile
        .vol_log
        .uncommitted_payload_bytes(state.volatile.commit_index);
    if !is_control_exempt
        && uncommitted > 0
        && uncommitted.saturating_add(payload_bytes as u64) > state.cfg.max_uncommitted_bytes
    {
        out.push(Effect::ProposeRejected {
            client_id,
            seq_no,
            reason: ProposeError::Backpressure,
        });
        return;
    }

    // Reserve headroom in the fixed log window so client writes and EnterJoint
    // reconfigurations never fill the last slots needed for a new leader's
    // current-term commit barrier, AutoLeave (LeaveJoint), or EndLease.
    let max_window_for_proposal = match kind {
        EntryKind::LeaveJoint(_) | EntryKind::EndLease => MAX_LOG_WINDOW,
        EntryKind::NoOp if needs_term_barrier => MAX_LOG_WINDOW,
        EntryKind::Data if needs_term_barrier && data_barrier_fits_budget => MAX_LOG_WINDOW,
        EntryKind::Data | EntryKind::NoOp | EntryKind::EnterJoint(_) => {
            MAX_LOG_WINDOW - LOG_WINDOW_CONTROL_HEADROOM
        }
    };
    if state.volatile.vol_log.window_len() >= max_window_for_proposal {
        out.push(Effect::ProposeRejected {
            client_id,
            seq_no,
            reason: ProposeError::Backpressure,
        });
        return;
    }

    let prev_idx = state.volatile.vol_log.last_index();
    let prev_term = state.volatile.vol_log.last_term();
    let prev_hash = state.volatile.vol_log.last_hash();
    let new_idx = prev_idx.saturating_add(1);
    let entry_hash = EntryMeta::compute_full_hash(
        new_idx,
        state.volatile.staged_term,
        prev_hash,
        payload_digest,
        payload_bytes,
        now,
        key_hint,
        client_id,
        seq_no,
        kind,
    );
    let entry = EntryMeta {
        index: new_idx,
        term: state.volatile.staged_term,
        parent_hash: prev_hash,
        entry_hash,
        payload_digest,
        payload_bytes,
        ts: now,
        key_hint,
        client_id,
        seq_no,
        kind,
    };

    match state.volatile.vol_log.push_new(entry, now.earliest) {
        Ok(_) => {}
        Err(_) => {
            out.push(Effect::ProposeRejected {
                client_id,
                seq_no,
                reason: ProposeError::Backpressure,
            });
            return;
        }
    }

    // P0-1: Proposing EndLease immediately revokes this leader's own read lease and
    // blocks further proposals in the same term before EndLease even replicates!
    if matches!(kind, EntryKind::EndLease) {
        state.volatile.end_lease_proposed_term = state.volatile.staged_term;
        // The handover must finish within one election timeout. `handle_tick` steps this
        // leader down at the deadline, or it would keep leading a group that cannot write.
        state.volatile.election_deadline_tick = now.earliest.saturating_add(state.cfg.detect_ticks);
    }

    // NC6 mutant (`etcd#12257`): advance leader self-match BEFORE local WAL PersistAck
    #[cfg(feature = "fault-injection")]
    if state.mutants.self_count_before_sync && NodeSet::valid_id(state.cfg.self_id) {
        state.volatile.peers[(state.cfg.self_id - 1) as usize].match_index = new_idx;
    }

    // Rule P2: Emit local WAL persist AND forward AppendReq to peers concurrently!
    let persist_id = alloc_persist_id(state);
    if allow_unsynced_term {
        out.push(Effect::PersistWalEntry {
            persist_id,
            entry,
            truncate_suffix: false,
        });
    } else {
        emit_or_defer_wal_write(state, persist_id, entry, false, out);
    }

    let members = replication_members(state);
    let mut id: NodeId = 1;
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        invariant
            1 <= id <= (MAX_PEERS as u16) + 1,
            state.cfg == old(state).cfg,
            state.persisted == old(state).persisted,
            state.volatile.vol_log.spec_wave1_clean(),
            state.volatile.vol_log.spec_anchor() == old(state).volatile.vol_log.spec_anchor(),
            state.volatile.vol_log.spec_len() == old(state).volatile.vol_log.spec_len() + 1,
            state.volatile.vol_log.spec_entries() == old(state).volatile.vol_log.spec_entries().push(entry),
            state.volatile.vol_log.spec_abs_log() == old(state).volatile.vol_log.spec_abs_log().push(LogWindow::spec_abs_entry(entry)),
            state.volatile.role == Role::Leader,
            state.volatile.staged_term == old(state).volatile.staged_term,
            state.volatile.staged_voted_for == old(state).volatile.staged_voted_for,
            state.volatile.commit_index == old(state).volatile.commit_index,
            state.volatile.spec_staged_leader_commit() == old(state).volatile.spec_staged_leader_commit(),
            state.volatile.applied_index == old(state).volatile.applied_index,
            state.volatile.votes_granted == old(state).volatile.votes_granted,
            state.volatile.spec_pending_sends() == old(state).volatile.spec_pending_sends(),
            state.volatile.spec_pending_sends_len() == old(state).volatile.spec_pending_sends_len(),
            state.volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
            old(out).spec_len() < MAX_STEP_EFFECTS as int ==> (
                state.volatile.spec_pending_wal_writes() == old(state).volatile.spec_pending_wal_writes()
                && state.volatile.spec_pending_wal_writes_len() == old(state).volatile.spec_pending_wal_writes_len()
            ),
            state.volatile.next_persist_id == (if old(state).volatile.next_persist_id < u64::MAX {
                (old(state).volatile.next_persist_id + 1) as u64
            } else {
                u64::MAX
            }),
            state.volatile.observed_max_clock == old(state).volatile.observed_max_clock,
            state.volatile.halted == old(state).volatile.halted,
            state.volatile.removal_latch == old(state).volatile.removal_latch,
            state.volatile.end_lease_proposed_term == old(state).volatile.end_lease_proposed_term,
            state.volatile.end_lease_committed_term == old(state).volatile.end_lease_committed_term,
            state.volatile.spec_staged_snapshot_id() == old(state).volatile.spec_staged_snapshot_id(),
            state.volatile.spec_staged_compaction_index() == old(state).volatile.spec_staged_compaction_index(),
            state.volatile.ctrl_query == old(state).volatile.ctrl_query,
            state.volatile.pending_departed_commit == old(state).volatile.pending_departed_commit,
            forall|k: int| 0 <= k < MAX_PEERS as int ==>
                state.volatile.peers[k].match_index == old(state).volatile.peers[k].match_index,
            members == old(state).volatile.vol_log.spec_anchor().membership.spec_all_members(),
            out.spec_wf(),
            old(out).spec_len() <= out.spec_len(),
            forall|k: int| 0 <= k < old(out).spec_len() ==> out.spec_effects()[k] == old(out).spec_effects()[k],
            forall|k: int| old(out).spec_len() <= k < out.spec_len() ==> match #[trigger] out.spec_effects()[k] {
                Effect::PersistWalEntry { entry: we, .. } => we == entry,
                Effect::NetSendData { to, msg } =>
                    to != old(state).cfg.self_id
                    && members.spec_contains(to)
                    && msg == (NetMsg::AppendReq {
                        term: old(state).volatile.staged_term,
                        prev_idx,
                        prev_term,
                        prev_hash,
                        entry: Some(entry),
                        leader_commit: old(state).volatile.commit_index,
                    }),
                _ => false,
            },
        decreases (MAX_PEERS as int) + 1 - (id as int),
    ))]
    while (id as usize) <= MAX_PEERS {
        if id != state.cfg.self_id && members.contains(id) {
            let peer_leader_commit = leader_commit_for_peer(state, id);
            let p = &mut state.volatile.peers[(id - 1) as usize];
            // Layer 1: Dual-bounded Inflights (count + soft byte floor)
            let count_ok = p.inflight_msgs < state.cfg.max_inflight_msgs;
            let bytes_ok = inflight_bytes_ok(p.inflight_bytes, state.cfg.max_inflight_bytes);
            if !p.probing && count_ok && bytes_ok {
                p.inflight_msgs = p.inflight_msgs.saturating_add(1);
                p.inflight_bytes = p.inflight_bytes.saturating_add(payload_bytes as u64);
                p.next_index = new_idx.saturating_add(1);
                let msg = NetMsg::AppendReq {
                    term: state.volatile.staged_term,
                    prev_idx,
                    prev_term,
                    prev_hash,
                    entry: Some(entry),
                    leader_commit: peer_leader_commit,
                };
                out.push(Effect::NetSendData { to: id, msg });
            }
        }
        id += 1;
    }

    #[cfg(feature = "trace")]
    {
        out.push_trace(make_trace(state, "ProposeAndForward", key_hint, seq_no));
    }
}

fn handle_propose_reconfig(
    state: &mut NodeState,
    target_voters: NodeSet,
    target_learners: NodeSet,
    now: ClockInterval,
    out: &mut StepEffects,
) {
    if state.volatile.role != Role::Leader || state.persisted.term != state.volatile.staged_term {
        out.push(Effect::ProposeRejected {
            client_id: 0,
            seq_no: 0,
            reason: ProposeError::NotLeader,
        });
        return;
    }
    if target_voters.is_empty() || !target_voters.intersect(target_learners).is_empty() {
        out.push(Effect::ProposeRejected {
            client_id: 0,
            seq_no: 0,
            reason: ProposeError::InvalidMembership,
        });
        return;
    }

    let cur = state.volatile.vol_log.latest_membership();
    if cur.is_joint() {
        out.push(Effect::ProposeRejected {
            client_id: 0,
            seq_no: 0,
            reason: ProposeError::ConfigChangeBlocked,
        });
        return;
    }

    // Ongaro R3 + `etcd#558`: require current-term commit AND zero pending conf changes in log
    let commit_term = state
        .volatile
        .vol_log
        .term_of(state.volatile.commit_index)
        .unwrap_or(0);
    if state.volatile.commit_index == 0
        || commit_term != state.volatile.staged_term
        || state
            .volatile
            .vol_log
            .has_conf_change_after(state.volatile.commit_index)
    {
        out.push(Effect::ProposeRejected {
            client_id: 0,
            seq_no: 0,
            reason: ProposeError::ConfigChangeBlocked,
        });
        return;
    }

    // CockroachDB SIGMOD '26 §3.3.5: require LSU == MaxLSU when Liveness Fabric enabled
    if lsu_blocks_reconfig(
        state.cfg.liveness_fabric_enabled,
        state.volatile.current_lsu,
        state.volatile.max_lsu,
    ) {
        out.push(Effect::ProposeRejected {
            client_id: 0,
            seq_no: 0,
            reason: ProposeError::ConfigChangeBlocked,
        });
        return;
    }

    // Holt #3 / `etcd#12359`: forbid direct `Voter -> None` removal; demoted voters
    // MUST remain in `learners` during the joint transition unless mutant enabled.
    #[cfg(feature = "fault-injection")]
    let allow_direct = state.mutants.allow_direct_voter_removal;
    #[cfg(not(feature = "fault-injection"))]
    let allow_direct = false;

    let outgoing_voters = NodeSet::from_raw(cur.voters_old.raw() & !target_voters.raw());
    if !allow_direct && (outgoing_voters.raw() & !target_learners.raw()) != 0 {
        out.push(Effect::ProposeRejected {
            client_id: 0,
            seq_no: 0,
            reason: ProposeError::InvalidMembership,
        });
        return;
    }

    // SPEC §6: When the leader has compacted (`anchor.index > 0`), a brand-new
    // voter cannot catch up by log replay and the leader must not emit a stale snapshot
    // omitting it before `EnterJoint` commits (Bug 20). Require `None -> Learner` first,
    // followed by a snapshot refresh naming the learner in `anchor.membership`, before
    // promoting that learner to voter!
    if state.volatile.vol_log.anchor.index > 0 {
        let added_direct_voters = NodeSet::from_raw(target_voters.raw() & !cur.all_members().raw());
        if !added_direct_voters.is_empty() {
            out.push(Effect::ProposeRejected {
                client_id: 0,
                seq_no: 0,
                reason: ProposeError::InvalidMembership,
            });
            return;
        }
        let promoted_voters = NodeSet::from_raw(target_voters.raw() & !cur.voters_old.raw());
        let anchor_members = state.volatile.vol_log.anchor.membership.all_members();
        if (promoted_voters.raw() & !anchor_members.raw()) != 0 {
            out.push(Effect::ProposeRejected {
                client_id: 0,
                seq_no: 0,
                reason: ProposeError::ConfigChangeBlocked,
            });
            let applied_members = state
                .volatile
                .vol_log
                .membership_at(state.volatile.applied_index)
                .all_members();
            if (promoted_voters.intersect(applied_members).raw() & !anchor_members.raw()) != 0 {
                stage_membership_snapshot(state, out);
            }
            return;
        }
    }

    let outgoing_learners =
        NodeSet::from_raw(cur.learners.raw() & !target_learners.union(target_voters).raw());
    let joint = Membership {
        voters_old: cur.voters_old,
        voters_new: target_voters,
        learners: target_learners.union(outgoing_learners),
        outgoing_learners,
    };
    handle_propose(state, 0, 0, 0, 0, 0, EntryKind::EnterJoint(joint), now, out);
}

fn handle_takeover_handoff_request(state: &mut NodeState, target: NodeId, out: &mut StepEffects) {
    if state.volatile.role != Role::Leader || target == state.cfg.self_id {
        return;
    }
    let membership = state.volatile.vol_log.latest_membership();
    if !membership.all_voters().contains(target) {
        return;
    }
    let peer = state.volatile.peers[(target - 1) as usize];
    let commit_index = state.volatile.commit_index;
    // A target that has yet to store the change that adds it must not learn the commit index. It
    // can follow the removal of an older replica with the same id, and would take it for its own.
    if peer.match_index < commit_index || leader_commit_for_peer(state, target) != commit_index {
        return;
    }
    // The target must hold every entry of this log. One that still has an older entry where this
    // leader has a newer one would depose this leader and then lose the election, because the
    // other voters hold the newer entries.
    if peer.match_index < state.volatile.vol_log.last_index() {
        return;
    }
    // The target must know that an `EndLease` committed before it campaigns. Otherwise it waits
    // out a lease that has already ended. Both messages use the control lane, so they stay in
    // this order.
    if let (Some(prev_term), Some(prev_hash)) = (
        state.volatile.vol_log.term_of(commit_index),
        state.volatile.vol_log.hash_of(commit_index),
    ) {
        out.push(Effect::NetSendControl {
            to: target,
            msg: NetMsg::AppendReq {
                term: state.volatile.staged_term,
                prev_idx: commit_index,
                prev_term,
                prev_hash,
                entry: None,
                leader_commit: commit_index,
            },
        });
    }
    out.push(Effect::NetSendControl {
        to: target,
        msg: NetMsg::TakeoverHandoff {
            term: state.volatile.staged_term,
            target,
            last_log_idx: state.volatile.vol_log.last_index(),
        },
    });
}

/// Checks whether appending `entry` into a follower's reserved control headroom
/// should be rejected with `WindowFull` to keep space for a future leader's
/// current-term commit barrier.
///
/// Inside `headroom_floor..MAX_LOG_WINDOW`:
/// - Matching duplicates and repairs of `.faulty` slots are always permitted.
/// - `LeaveJoint`, `EndLease`, and a current-term commit barrier
///   (`entry.term == rpc_term && entry.term > prev_term`) are permitted up to
///   `MAX_LOG_WINDOW`.
/// - Historical catch-up (`entry.term < rpc_term`) below the final slot is
///   permitted ONLY when neither the leader nor local state has committed
///   entries above `log.anchor.index`; otherwise the follower rejects with
///   `WindowFull` (advancing `commit_index` from verified `prev_idx`) so it
///   compacts first instead of filling headroom with historical streaming.
/// - Same-term normal streaming (`entry.term == rpc_term && entry.term == prev_term`)
///   is rejected with `WindowFull` so an early-compacting leader cannot fill an
///   uncompacted follower's headroom.
#[allow(clippy::if_same_then_else, clippy::needless_bool)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        log.spec_wf(),
))]
fn follower_headroom_blocks_append(
    log: &LogWindow,
    rpc_term: Term,
    leader_commit: LogIndex,
    commit_index: LogIndex,
    prev_idx: LogIndex,
    prev_term: Term,
    entry: EntryMeta,
) -> bool {
    if entry.index <= log.anchor.index || prev_idx > log.last_index() {
        return false;
    }
    if entry.index != prev_idx.saturating_add(1) || entry.term < prev_term {
        return false;
    }
    if prev_idx > log.anchor.index && log.has_faulty_upto(prev_idx) {
        return false;
    }
    if !opt_u64_eq_val(log.term_of(prev_idx), prev_term)
        || !opt_u128_eq_val(log.hash_of(prev_idx), entry.parent_hash)
    {
        return false;
    }
    let diff = entry.index - log.anchor.index - 1;
    if diff >= MAX_LOG_WINDOW as u64 {
        return false;
    }
    let offset = diff as usize;
    let headroom_floor = MAX_LOG_WINDOW - LOG_WINDOW_CONTROL_HEADROOM;
    if offset < headroom_floor {
        return false;
    }
    let is_last_slot = offset + 1 == MAX_LOG_WINDOW;
    if offset < log.window_len() {
        if log.is_faulty(entry.index) {
            return false;
        }
        match log.get(entry.index) {
            Some(existing) if existing.term == entry.term => return false,
            _ => {}
        }
        if !is_last_slot {
            return false;
        }
    }
    let has_compaction_progress =
        if leader_commit > log.anchor.index || commit_index > log.anchor.index {
            true
        } else {
            false
        };
    let allow_hist = if entry.term < rpc_term && !is_last_slot && !has_compaction_progress {
        true
    } else {
        false
    };
    let allow_barrier = if entry.term == rpc_term && entry.term > prev_term {
        true
    } else {
        false
    };
    let allow_headroom = match entry.kind {
        EntryKind::LeaveJoint(_) | EntryKind::EndLease => true,
        EntryKind::NoOp | EntryKind::Data => bool_or(allow_barrier, allow_hist),
        EntryKind::EnterJoint(_) => allow_hist,
    };
    if allow_headroom { false } else { true }
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(state).persisted.log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_anchor() == old(state).persisted.log.spec_anchor(),
        old(state).volatile.vol_log.spec_anchor().membership.voters_new.spec_bits() == 0u16,
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_voters().spec_contains(old(state).cfg.self_id),
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_members().spec_contains(old(state).cfg.self_id),
        old(state).volatile.role != Role::RecoveringHead,
        old(state).volatile.role != Role::PreCandidate,
        old(state).volatile.halted is None,
        old(state).volatile.end_lease_committed_term == 0,
        forall|k: int| 0 <= k < MAX_PEERS as int ==> old(state).volatile.pending_departed_commit[k] == 0u64,
        old(state).volatile.dedup.spec_wf(),
        old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        1 <= old(state).volatile.next_persist_id < u64::MAX - 1,
        forall|k: int| 0 <= k < old(state).volatile.spec_pending_wal_writes_len() ==>
            old(state).volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64
            && 1 <= old(state).volatile.spec_pending_wal_writes()[k].persist_id < old(state).volatile.next_persist_id,
        old(out).spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.vol_log.spec_wave1_clean(),
        final(state).volatile.vol_log.spec_anchor() == old(state).volatile.vol_log.spec_anchor(),
        final(state).volatile.role != Role::RecoveringHead,
        final(state).volatile.role != Role::PreCandidate,
        final(state).volatile.removal_latch == old(state).volatile.removal_latch,
        final(state).volatile.end_lease_proposed_term == old(state).volatile.end_lease_proposed_term,
        final(state).volatile.end_lease_committed_term == old(state).volatile.end_lease_committed_term,
        final(state).volatile.observed_max_clock == old(state).volatile.observed_max_clock,
        old(state).volatile.ctrl_query.target_index == 0 ==> final(state).volatile.ctrl_query.target_index == 0,
        forall|k: int| 0 <= k < MAX_PEERS as int ==> final(state).volatile.pending_departed_commit[k] == 0u64,
        final(state).volatile.dedup.spec_wf(),
        final(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        final(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        old(state).volatile.next_persist_id <= final(state).volatile.next_persist_id <= old(state).volatile.next_persist_id + 1,
        forall|k: int| 0 <= k < final(state).volatile.spec_pending_wal_writes_len() ==>
            final(state).volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64
            && 1 <= final(state).volatile.spec_pending_wal_writes()[k].persist_id < final(state).volatile.next_persist_id,
        final(out).spec_wf(),
        old(out).spec_len() <= final(out).spec_len(),
        forall|k: int| 0 <= k < old(out).spec_len() ==> final(out).spec_effects()[k] == old(out).spec_effects()[k],
        ({
            let leader_fresh = old(state).volatile.role == Role::Leader
                || (old(state).volatile.current_leader != 0
                    && old(state).volatile.current_leader != from
                    && (if now.earliest >= old(state).volatile.last_leader_contact_tick {
                        (now.earliest - old(state).volatile.last_leader_contact_tick) as u64
                    } else {
                        0u64
                    }) < old(state).cfg.detect_ticks);
            let early_reject = old(state).volatile.removal_latch
                || (!force_transfer && leader_fresh)
                || term < old(state).volatile.staged_term;
            if early_reject {
                *final(state) == *old(state)
                && final(out).spec_len() <= old(out).spec_len() + 1
                && (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==>
                    !old(state).volatile.removal_latch
                    && old(state).persisted.term >= term
                    && match #[trigger] final(out).spec_effects()[k] {
                        Effect::NetSendControl { to, msg: m } =>
                            to == from
                            && m == (NetMsg::VoteResp {
                                term: old(state).persisted.term,
                                granted: false,
                                voter_clock: old(state).volatile.observed_max_clock,
                            }),
                        _ => false,
                    })
            } else {
                let term_changed = term > old(state).volatile.staged_term;
                let base_vote: NodeId = if term_changed { 0 } else { old(state).volatile.staged_voted_for };
                let granted = (base_vote == 0 || base_vote == from)
                    && crate::reflex_spec::log_at_least_as_up_to_date(
                        last_log_term as nat,
                        last_log_idx as nat,
                        old(state).persisted.log.spec_last_term() as nat,
                        old(state).persisted.log.spec_last_index() as nat,
                    );
                let new_vote: NodeId = if granted { from } else { base_vote };
                let pid = old(state).volatile.next_persist_id;
                let resp = NetMsg::VoteResp {
                    term,
                    granted,
                    voter_clock: old(state).volatile.observed_max_clock,
                };
                let base_sends = if term_changed { Seq::<PendingSend>::empty() } else { old(state).volatile.spec_pending_sends() };
                &&& final(state).volatile.next_persist_id == old(state).volatile.next_persist_id + 1
                &&& final(state).volatile.spec_pending_wal_writes() == (if term_changed {
                    Seq::<PendingWalWrite>::empty()
                } else {
                    old(state).volatile.spec_pending_wal_writes()
                })
                &&& final(state).volatile.role == (if term_changed { Role::Follower } else { old(state).volatile.role })
                &&& final(state).volatile.staged_term == term
                &&& final(state).volatile.staged_voted_for == new_vote
                &&& final(state).volatile.vol_log == (if term_changed { old(state).persisted.log } else { old(state).volatile.vol_log })
                &&& final(state).volatile.commit_index == old(state).volatile.commit_index
                &&& final(state).volatile.spec_staged_leader_commit() == (if term_changed { old(state).volatile.commit_index } else { old(state).volatile.spec_staged_leader_commit() })
                &&& final(state).volatile.votes_granted == (if term_changed { NodeSet::spec_empty() } else { old(state).volatile.votes_granted })
                &&& final(state).volatile.halted == old(state).volatile.halted
                &&& (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                    final(state).volatile.peers[k].match_index == old(state).volatile.peers[k].match_index)
                &&& (forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
                    base_sends.contains(final(state).volatile.spec_pending_sends()[k])
                    || final(state).volatile.spec_pending_sends()[k] == (PendingSend {
                        persist_id: pid,
                        min_persisted_term: term,
                        to: from,
                        is_control: true,
                        msg: resp,
                    }))
                &&& (!term_changed ==> forall|k: int| 0 <= k < old(state).volatile.spec_pending_sends_len() ==>
                    final(state).volatile.spec_pending_sends().contains(old(state).volatile.spec_pending_sends()[k]))
                &&& (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==>
                    (#[trigger] final(out).spec_effects()[k]) == (Effect::PersistHardState {
                        persist_id: pid,
                        term,
                        voted_for: new_vote,
                    }))
            }
        }),
))]
pub(crate) fn handle_net_vote_req(
    state: &mut NodeState,
    from: NodeId,
    term: Term,
    last_log_term: Term,
    last_log_idx: LogIndex,
    force_transfer: bool,
    now: ClockInterval,
    out: &mut StepEffects,
) {
    if state.volatile.removal_latch
        || state.volatile.role == Role::RecoveringHead
        || state
            .persisted
            .log
            .has_faulty_above(state.volatile.commit_index)
    {
        return;
    }
    // CheckQuorum anti-disruption (D-27): active Leader or fresh Follower ignores
    // unsolicited VoteReq from removed/partitioned nodes unless cooperative handoff.
    let leader_fresh = is_leader_fresh(
        state.volatile.role,
        state.volatile.current_leader,
        from,
        now.earliest,
        state.volatile.last_leader_contact_tick,
        state.cfg.detect_ticks,
    );
    let active_leader = !force_transfer && leader_fresh;
    if active_leader || term < state.volatile.staged_term {
        // D-6 / Rule P1: never advertise an unpersisted staged_term on the wire.
        if state.persisted.term >= term {
            out.push(Effect::NetSendControl {
                to: from,
                msg: NetMsg::VoteResp {
                    term: state.persisted.term,
                    granted: false,
                    voter_clock: state.volatile.observed_max_clock,
                },
            });
        }
        return;
    }

    if term > state.volatile.staged_term {
        become_follower(state, term, 0, now.earliest);
    }

    let can_vote = can_grant_vote(state.volatile.staged_voted_for, from);
    let up_to_date = log_at_least_as_up_to_date(
        last_log_term,
        last_log_idx,
        state.persisted.log.last_term(),
        state.persisted.log.last_index(),
    );
    let granted = can_vote && up_to_date;
    if granted {
        state.volatile.staged_voted_for = from;
        state.volatile.last_leader_contact_tick = now.earliest;
    }
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        let base_sends = if term > old(state).volatile.staged_term {
            Seq::<PendingSend>::empty()
        } else {
            old(state).volatile.spec_pending_sends()
        };
        let base_wal = if term > old(state).volatile.staged_term {
            Seq::<PendingWalWrite>::empty()
        } else {
            old(state).volatile.spec_pending_wal_writes()
        };
        assert(state.volatile.spec_pending_sends() =~= base_sends);
        assert(state.volatile.spec_pending_wal_writes() =~= base_wal);
        assert forall|k: int| 0 <= k < state.volatile.spec_pending_wal_writes_len() implies
            state.volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64
            && 1 <= state.volatile.spec_pending_wal_writes()[k].persist_id < state.volatile.next_persist_id by {
            assert(state.volatile.spec_pending_wal_writes()[k] == state.volatile.pending_wal_writes[k]);
            assert(old(state).volatile.spec_pending_wal_writes()[k] == old(state).volatile.pending_wal_writes[k]);
        }
    }

    // Rule P1: persist HardState BEFORE emitting VoteResp!
    let persist_id = alloc_persist_id(state);
    out.push(Effect::PersistHardState {
        persist_id,
        term: state.volatile.staged_term,
        voted_for: state.volatile.staged_voted_for,
    });
    queue_pending_send(
        state,
        persist_id,
        from,
        true,
        NetMsg::VoteResp {
            term: state.volatile.staged_term,
            granted,
            voter_clock: state.volatile.observed_max_clock,
        },
    );
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        if !(term > old(state).volatile.staged_term) {
            assert forall|k: int| 0 <= k < old(state).volatile.spec_pending_sends_len() implies
                state.volatile.spec_pending_sends().contains(old(state).volatile.spec_pending_sends()[k]) by {
                assert(state.volatile.spec_pending_sends()[k] == old(state).volatile.spec_pending_sends()[k]);
            }
        }
    }

    // Note: HandleVoteReq trace is emitted at atomic PersistAck(HardState)
    // when VoteResp leaves, matching UnanimeBase.tla 1-to-1.
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(state).persisted.log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_anchor() == old(state).persisted.log.spec_anchor(),
        old(state).volatile.vol_log.spec_anchor().membership.voters_new.spec_bits() == 0u16,
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_voters().spec_contains(old(state).cfg.self_id),
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_members().spec_contains(old(state).cfg.self_id),
        old(state).volatile.role != Role::RecoveringHead,
        old(state).volatile.role != Role::PreCandidate,
        old(state).volatile.halted is None,
        old(state).volatile.end_lease_committed_term == 0,
        forall|k: int| 0 <= k < MAX_PEERS as int ==> old(state).volatile.pending_departed_commit[k] == 0u64,
        old(state).volatile.dedup.spec_wf(),
        old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        1 <= old(state).volatile.next_persist_id < u64::MAX - 1,
        forall|k: int| 0 <= k < old(state).volatile.spec_pending_wal_writes_len() ==>
            old(state).volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64
            && 1 <= old(state).volatile.spec_pending_wal_writes()[k].persist_id < old(state).volatile.next_persist_id,
        old(out).spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.vol_log.spec_wave1_clean(),
        final(state).volatile.vol_log.spec_anchor() == old(state).volatile.vol_log.spec_anchor(),
        final(state).volatile.role != Role::RecoveringHead,
        final(state).volatile.role != Role::PreCandidate,
        final(state).volatile.removal_latch == old(state).volatile.removal_latch,
        final(state).volatile.end_lease_proposed_term == old(state).volatile.end_lease_proposed_term,
        final(state).volatile.end_lease_committed_term == old(state).volatile.end_lease_committed_term,
        final(state).volatile.observed_max_clock >= old(state).volatile.observed_max_clock,
        old(state).volatile.ctrl_query.target_index == 0 ==> final(state).volatile.ctrl_query.target_index == 0,
        forall|k: int| 0 <= k < MAX_PEERS as int ==> final(state).volatile.pending_departed_commit[k] == 0u64,
        final(state).volatile.dedup.spec_wf(),
        final(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        final(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        old(state).volatile.next_persist_id <= final(state).volatile.next_persist_id <= old(state).volatile.next_persist_id + 1,
        forall|k: int| 0 <= k < final(state).volatile.spec_pending_wal_writes_len() ==>
            final(state).volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64
            && 1 <= final(state).volatile.spec_pending_wal_writes()[k].persist_id < final(state).volatile.next_persist_id,
        final(out).spec_wf(),
        old(out).spec_len() <= final(out).spec_len(),
        forall|k: int| 0 <= k < old(out).spec_len() ==> final(out).spec_effects()[k] == old(out).spec_effects()[k],
        if term > old(state).volatile.staged_term {
            let pid = old(state).volatile.next_persist_id;
            &&& final(state).volatile.next_persist_id == old(state).volatile.next_persist_id + 1
            &&& final(state).volatile.role == Role::Follower
            &&& final(state).volatile.staged_term == term
            &&& final(state).volatile.staged_voted_for == 0
            &&& final(state).volatile.vol_log == old(state).persisted.log
            &&& final(state).volatile.commit_index == old(state).volatile.commit_index
            &&& final(state).volatile.spec_staged_leader_commit() == old(state).volatile.commit_index
            &&& final(state).volatile.votes_granted == NodeSet::spec_empty()
            &&& final(state).volatile.spec_pending_sends_len() == 0
            &&& final(state).volatile.spec_pending_wal_writes_len() == 0
            &&& final(state).volatile.halted == old(state).volatile.halted
            &&& (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                final(state).volatile.peers[k].match_index == old(state).volatile.peers[k].match_index)
            &&& (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==>
                (#[trigger] final(out).spec_effects()[k]) == (Effect::PersistHardState {
                    persist_id: pid,
                    term,
                    voted_for: 0,
                }))
        } else if old(state).volatile.role == Role::Candidate && term == old(state).volatile.staged_term && granted {
            let new_votes = old(state).volatile.votes_granted.spec_insert(from);
            let promote = old(state).volatile.vol_log.spec_anchor().membership.spec_is_quorum(new_votes)
                && old(state).persisted.term == old(state).volatile.staged_term;
            &&& final(state).volatile.next_persist_id == old(state).volatile.next_persist_id
            &&& final(state).volatile.staged_term == old(state).volatile.staged_term
            &&& final(state).volatile.staged_voted_for == old(state).volatile.staged_voted_for
            &&& final(state).volatile.votes_granted == new_votes
            &&& final(state).volatile.commit_index == old(state).volatile.commit_index
            &&& final(state).volatile.halted == old(state).volatile.halted
            &&& (!promote ==> (
                final(state).volatile.role == Role::Candidate
                && final(state).volatile.vol_log == old(state).volatile.vol_log
                && final(state).volatile.spec_staged_leader_commit() == old(state).volatile.spec_staged_leader_commit()
                && final(state).volatile.spec_pending_sends() == old(state).volatile.spec_pending_sends()
                && final(state).volatile.spec_pending_wal_writes() == old(state).volatile.spec_pending_wal_writes()
                && (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                    final(state).volatile.peers[k].match_index == old(state).volatile.peers[k].match_index)
                && final(out).spec_effects() == old(out).spec_effects()
            ))
            &&& (promote ==> (
                final(state).volatile.role == Role::Leader
                && final(state).volatile.vol_log == old(state).persisted.log
                && final(state).volatile.spec_staged_leader_commit() == old(state).volatile.commit_index
                && final(state).volatile.spec_pending_wal_writes_len() == 0
                && (forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
                    old(state).volatile.spec_pending_sends().contains(final(state).volatile.spec_pending_sends()[k]))
                && spec_preserves_non_wal_sends(
                    old(state).volatile.spec_pending_sends(),
                    old(state).volatile.spec_pending_wal_writes(),
                    final(state).volatile.spec_pending_sends(),
                )
                && (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                    final(state).volatile.peers[k].match_index == (if k + 1 == old(state).cfg.self_id as int {
                        old(state).persisted.log.spec_last_index()
                    } else {
                        0u64
                    }))
                && (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> match #[trigger] final(out).spec_effects()[k] {
                    Effect::NetSendControl { to, msg: m } =>
                        to != old(state).cfg.self_id
                        && old(state).persisted.log.spec_anchor().membership.spec_all_members().spec_contains(to)
                        && m == (NetMsg::AppendReq {
                            term: old(state).volatile.staged_term,
                            prev_idx: old(state).persisted.log.spec_last_index(),
                            prev_term: old(state).persisted.log.spec_last_term(),
                            prev_hash: old(state).persisted.log.spec_last_hash(),
                            entry: None,
                            leader_commit: old(state).volatile.commit_index,
                        }),
                    _ => false,
                })
            ))
        } else {
            final(state).volatile.next_persist_id == old(state).volatile.next_persist_id
            && final(state).volatile.role == old(state).volatile.role
            && final(state).volatile.staged_term == old(state).volatile.staged_term
            && final(state).volatile.staged_voted_for == old(state).volatile.staged_voted_for
            && final(state).volatile.vol_log == old(state).volatile.vol_log
            && final(state).volatile.commit_index == old(state).volatile.commit_index
            && final(state).volatile.spec_staged_leader_commit() == old(state).volatile.spec_staged_leader_commit()
            && final(state).volatile.votes_granted == old(state).volatile.votes_granted
            && final(state).volatile.spec_pending_sends() == old(state).volatile.spec_pending_sends()
            && final(state).volatile.spec_pending_wal_writes() == old(state).volatile.spec_pending_wal_writes()
            && final(state).volatile.halted == old(state).volatile.halted
            && (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                final(state).volatile.peers[k].match_index == old(state).volatile.peers[k].match_index)
            && final(out).spec_effects() == old(out).spec_effects()
        },
))]
pub(crate) fn handle_net_vote_resp(
    state: &mut NodeState,
    from: NodeId,
    term: Term,
    granted: bool,
    voter_clock: u64,
    now: ClockInterval,
    out: &mut StepEffects,
) {
    // CockroachDB Theorem 4.7: advance local HLC past voter's clock before leading
    advance_observed_clock(state, voter_clock);
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        assert(state.volatile.spec_pending_sends() =~= old(state).volatile.spec_pending_sends());
        assert(state.volatile.spec_pending_wal_writes() =~= old(state).volatile.spec_pending_wal_writes());
    }
    if term > state.volatile.staged_term {
        become_follower(state, term, 0, now.earliest);
        let pid = alloc_persist_id(state);
        out.push(Effect::PersistHardState {
            persist_id: pid,
            term: state.volatile.staged_term,
            voted_for: state.volatile.staged_voted_for,
        });
        return;
    }
    if state.volatile.role != Role::Candidate || term != state.volatile.staged_term {
        return;
    }
    if granted {
        state.volatile.votes_granted = state.volatile.votes_granted.insert(from);
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            assert(state.volatile.spec_pending_sends() =~= old(state).volatile.spec_pending_sends());
            assert(state.volatile.spec_pending_wal_writes() =~= old(state).volatile.spec_pending_wal_writes());
        }
        let membership = state.volatile.vol_log.latest_membership();
        if membership.is_quorum(state.volatile.votes_granted) {
            // Only assume leadership once own HardState is durable (unless NC1 mutant)
            #[cfg(feature = "fault-injection")]
            let unsynced = state.mutants.unsynced_vote;
            #[cfg(not(feature = "fault-injection"))]
            let unsynced = false;
            if unsynced || state.persisted.term == state.volatile.staged_term {
                become_leader(state, now.earliest, out);
            }
        }
        #[cfg(feature = "trace")]
        {
            out.push_trace(make_trace(state, "HandleVoteResp", from as u64, 1));
        }
    }
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(state).persisted.log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_anchor() == old(state).persisted.log.spec_anchor(),
        old(state).volatile.vol_log.spec_anchor().membership.voters_new.spec_bits() == 0u16,
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_voters().spec_contains(old(state).cfg.self_id),
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_members().spec_contains(old(state).cfg.self_id),
        old(state).volatile.role == Role::Follower,
        old(state).volatile.staged_term == term,
        old(state).volatile.end_lease_committed_term == 0,
        forall|k: int| 0 <= k < MAX_PEERS as int ==> old(state).volatile.pending_departed_commit[k] == 0u64,
        old(state).volatile.dedup.spec_wf(),
        old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        1 <= old(state).volatile.next_persist_id < u64::MAX,
        forall|k: int| 0 <= k < old(state).volatile.spec_pending_wal_writes_len() ==>
            old(state).volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64
            && 1 <= old(state).volatile.spec_pending_wal_writes()[k].persist_id < old(state).volatile.next_persist_id,
        old(out).spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.vol_log == old(state).volatile.vol_log,
        final(state).volatile.role == Role::Follower,
        final(state).volatile.staged_term == term,
        final(state).volatile.staged_voted_for == old(state).volatile.staged_voted_for,
        final(state).volatile.votes_granted == old(state).volatile.votes_granted,
        final(state).volatile.spec_staged_leader_commit() == old(state).volatile.spec_staged_leader_commit(),
        final(state).volatile.halted == old(state).volatile.halted,
        final(state).volatile.removal_latch == old(state).volatile.removal_latch,
        final(state).volatile.end_lease_proposed_term == old(state).volatile.end_lease_proposed_term,
        final(state).volatile.end_lease_committed_term == old(state).volatile.end_lease_committed_term,
        final(state).volatile.observed_max_clock == old(state).volatile.observed_max_clock,
        final(state).volatile.ctrl_query == old(state).volatile.ctrl_query,
        forall|k: int| 0 <= k < MAX_PEERS as int ==> final(state).volatile.pending_departed_commit[k] == 0u64,
        final(state).volatile.dedup.spec_wf(),
        final(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        final(state).volatile.spec_pending_wal_writes_len() == old(state).volatile.spec_pending_wal_writes_len(),
        final(state).volatile.spec_pending_wal_writes() == old(state).volatile.spec_pending_wal_writes(),
        final(state).volatile.next_persist_id == old(state).volatile.next_persist_id,
        hs_pid == 0 ==> final(state).volatile.spec_pending_sends() == old(state).volatile.spec_pending_sends(),
        forall|k: int| 0 <= k < MAX_PEERS as int ==>
            final(state).volatile.peers[k].match_index == old(state).volatile.peers[k].match_index,
        final(out).spec_wf(),
        old(out).spec_len() <= final(out).spec_len(),
        spec_at_most_one_net_send(final(out).spec_effects(), old(out).spec_len(), final(out).spec_len()),
        forall|k: int| 0 <= k < old(out).spec_len() ==> final(out).spec_effects()[k] == old(out).spec_effects()[k],
        ({
            let prev_ok = prev_idx <= old(state).persisted.log.spec_last_index()
                && old(state).persisted.log.spec_term_of(prev_idx) == Some(prev_term)
                && old(state).persisted.log.spec_hash_of(prev_idx) == Some(prev_hash);
            let new_c = if prev_ok && leader_commit > old(state).volatile.commit_index {
                let c_cap = if leader_commit < prev_idx { leader_commit } else { prev_idx };
                if c_cap > old(state).volatile.commit_index { c_cap } else { old(state).volatile.commit_index }
            } else {
                old(state).volatile.commit_index
            };
            &&& final(state).volatile.commit_index == new_c
            &&& (forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
                old(state).volatile.spec_pending_sends().contains(final(state).volatile.spec_pending_sends()[k])
                || (hs_pid != 0 && {
                    let ps = final(state).volatile.spec_pending_sends()[k];
                    ps.persist_id == hs_pid
                    && ps.min_persisted_term == term
                    && ps.to == from
                    && match ps.msg {
                        NetMsg::AppendResp { term: rt, success, match_idx, .. } =>
                            rt == term
                            && success == prev_ok
                            && match_idx == (if prev_ok { prev_idx } else { 0u64 }),
                        _ => false,
                    }
                }))
            &&& (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> match #[trigger] final(out).spec_effects()[k] {
                Effect::ApplyCommitted { .. } => true,
                Effect::NetSendControl { to, msg: m } =>
                    hs_pid == 0
                    && to == from
                    && match m {
                        NetMsg::AppendResp { term: rt, success, match_idx, .. } =>
                            rt == term
                            && success == prev_ok
                            && match_idx == (if prev_ok { prev_idx } else { 0u64 }),
                        _ => false,
                    },
                _ => false,
            })
        }),
))]
fn handle_net_append_heartbeat(
    state: &mut NodeState,
    from: NodeId,
    term: Term,
    prev_idx: LogIndex,
    prev_term: Term,
    prev_hash: crate::types::Digest,
    leader_commit: LogIndex,
    hs_pid: PersistId,
    out: &mut StepEffects,
) {
    let _ = term;
    // Heartbeat / commit propagation (P1-8 & D-40c: verify term, prev_hash, and zero faulty prefix)
    let prev_ok = prev_idx <= state.persisted.log.last_index()
        && opt_u64_eq_val(state.persisted.log.term_of(prev_idx), prev_term)
        && opt_u128_eq_val(state.persisted.log.hash_of(prev_idx), prev_hash)
        && !state.persisted.log.has_faulty_upto(prev_idx);
    let mut commit_advanced = false;
    if prev_ok && leader_commit > state.volatile.commit_index {
        // Raft Fig. 2 Rule 5 (`D-7b`): a heartbeat only verifies log match up to
        // `prev_idx`, NEVER unverified suffix entries above `prev_idx`!
        let cap = prev_idx;
        let new_c = if leader_commit < cap {
            leader_commit
        } else {
            cap
        };
        if new_c > state.volatile.commit_index {
            state.volatile.commit_index = new_c;
            commit_advanced = true;
        }
    }
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        assert(state.volatile.spec_pending_sends() =~= old(state).volatile.spec_pending_sends());
        assert(state.volatile.spec_pending_wal_writes() =~= old(state).volatile.spec_pending_wal_writes());
    }
    // D-14b: If heartbeat failed due to a `.faulty` slot <= prev_idx, report
    // lowest_faulty_index so leader backtracks to InstallSnapshot when compacted!
    let (conflict_idx, conflict_term) = if !prev_ok && state.persisted.log.has_faulty_upto(prev_idx)
    {
        match state.persisted.log.lowest_faulty_index() {
            Some(fi) if fi <= prev_idx => (fi, 0),
            _ => (
                state.persisted.log.last_index(),
                state.persisted.log.last_term(),
            ),
        }
    } else {
        (
            state.persisted.log.last_index(),
            state.persisted.log.last_term(),
        )
    };
    let resp = NetMsg::AppendResp {
        term: state.volatile.staged_term,
        success: prev_ok,
        match_idx: if prev_ok { prev_idx } else { 0 },
        conflict_idx,
        conflict_term,
    };
    // D-28: Emit AppendResp BEFORE drain_committed_applies so >= 32 applies never drop it!
    if hs_pid != 0 {
        queue_pending_send(state, hs_pid, from, true, resp);
    } else {
        out.push(Effect::NetSendControl {
            to: from,
            msg: resp,
        });
    }
    if commit_advanced {
        drain_committed_applies(state, out);
    }
}

#[allow(clippy::too_many_arguments, unused_variables)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r =>
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(state).persisted.log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_anchor() == old(state).persisted.log.spec_anchor(),
        old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        forall|k: int| 0 <= k < old(state).volatile.spec_pending_wal_writes_len() ==>
            old(state).volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64
            && 1 <= old(state).volatile.spec_pending_wal_writes()[k].persist_id < old(state).volatile.next_persist_id
            && (hs_pid == 0 || old(state).volatile.spec_pending_wal_writes()[k].persist_id != hs_pid),
        1 <= old(state).volatile.next_persist_id < u64::MAX,
        hs_pid == 0 || hs_pid < old(state).volatile.next_persist_id,
        1 <= e.index <= old(state).volatile.vol_log.spec_last_index(),
        old(out).spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.vol_log == old(state).volatile.vol_log,
        final(state).volatile.role == old(state).volatile.role,
        final(state).volatile.staged_term == old(state).volatile.staged_term,
        final(state).volatile.staged_voted_for == old(state).volatile.staged_voted_for,
        final(state).volatile.commit_index == old(state).volatile.commit_index,
        final(state).volatile.spec_staged_leader_commit() == old(state).volatile.spec_staged_leader_commit(),
        final(state).volatile.applied_index == old(state).volatile.applied_index,
        final(state).volatile.votes_granted == old(state).volatile.votes_granted,
        final(state).volatile.halted == old(state).volatile.halted,
        final(state).volatile.removal_latch == old(state).volatile.removal_latch,
        final(state).volatile.end_lease_proposed_term == old(state).volatile.end_lease_proposed_term,
        final(state).volatile.end_lease_committed_term == old(state).volatile.end_lease_committed_term,
        final(state).volatile.observed_max_clock == old(state).volatile.observed_max_clock,
        final(state).volatile.ctrl_query == old(state).volatile.ctrl_query,
        final(state).volatile.pending_departed_commit == old(state).volatile.pending_departed_commit,
        final(state).volatile.dedup == old(state).volatile.dedup,
        final(state).volatile.peers == old(state).volatile.peers,
        final(state).volatile.spec_pending_sends_len() <= old(state).volatile.spec_pending_sends_len(),
        final(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        old(state).volatile.next_persist_id <= final(state).volatile.next_persist_id <= old(state).volatile.next_persist_id + 1,
        forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
            old(state).volatile.spec_pending_sends().contains(final(state).volatile.spec_pending_sends()[k]),
        spec_preserves_non_wal_sends(
            old(state).volatile.spec_pending_sends(),
            old(state).volatile.spec_pending_wal_writes(),
            final(state).volatile.spec_pending_sends(),
        ),
        forall|k: int| 0 <= k < final(state).volatile.spec_pending_wal_writes_len() ==>
            final(state).volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64
            && 1 <= final(state).volatile.spec_pending_wal_writes()[k].persist_id < final(state).volatile.next_persist_id
            && (old(state).volatile.spec_pending_wal_writes().contains(final(state).volatile.spec_pending_wal_writes()[k])
                || (final(state).volatile.spec_pending_wal_writes()[k].persist_id == r
                    && final(state).volatile.spec_pending_wal_writes()[k].entry == e)),
        1 <= r < final(state).volatile.next_persist_id && r != hs_pid,
        (r == old(state).volatile.next_persist_id
            && final(state).volatile.next_persist_id == old(state).volatile.next_persist_id + 1)
        || (final(state).volatile.next_persist_id == old(state).volatile.next_persist_id
            && exists|w: int| 0 <= w < old(state).volatile.spec_pending_wal_writes_len()
                && old(state).volatile.spec_pending_wal_writes()[w].persist_id == r
                && old(state).volatile.spec_pending_wal_writes()[w].entry.index == e.index
                && old(state).volatile.spec_pending_wal_writes()[w].entry.term == e.term),
        final(out).spec_wf(),
        old(out).spec_len() <= final(out).spec_len(),
        forall|k: int| 0 <= k < old(out).spec_len() ==> final(out).spec_effects()[k] == old(out).spec_effects()[k],
        forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==>
            (#[trigger] final(out).spec_effects()[k]) is PersistWalEntry,
))]
fn stage_follower_wal_persist_id(
    state: &mut NodeState,
    e: EntryMeta,
    hs_pid: PersistId,
    was_matching_duplicate: bool,
    truncated_conflict: bool,
    truncate_suffix: bool,
    out: &mut StepEffects,
) -> PersistId {
    if truncated_conflict {
        prune_pending_wal_writes(state);
    }
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof_decl! {
        let ghost mid_sends = state.volatile.spec_pending_sends();
        let ghost mid_wal = state.volatile.spec_pending_wal_writes();
    }
    let existing_pid = if was_matching_duplicate {
        find_pending_wal_write(state, e)
    } else {
        None
    };
    let persist_id = match existing_pid {
        Some(pid) => pid,
        None => {
            let pid = alloc_persist_id(state);
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                assert(state.volatile.spec_pending_sends() =~= mid_sends);
                assert(state.volatile.spec_pending_wal_writes() =~= mid_wal);
            }
            emit_or_defer_wal_write(state, pid, e, truncate_suffix, out);
            pid
        }
    };
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        assert(state.volatile.spec_pending_sends() =~= mid_sends);
        assert forall|k: int| 0 <= k < state.volatile.spec_pending_sends_len() implies
            old(state).volatile.spec_pending_sends().contains(state.volatile.spec_pending_sends()[k]) by {
            assert(state.volatile.spec_pending_sends()[k] == mid_sends[k]);
            assert(old(state).volatile.spec_pending_sends().contains(mid_sends[k]));
        }
        assert(1 <= persist_id < state.volatile.next_persist_id && persist_id != hs_pid) by {
            if let Some(pid) = existing_pid {
                let k = choose|k: int| 0 <= k < state.volatile.spec_pending_wal_writes_len()
                    && state.volatile.spec_pending_wal_writes()[k].persist_id == pid
                    && state.volatile.spec_pending_wal_writes()[k].entry.index == e.index
                    && state.volatile.spec_pending_wal_writes()[k].entry.term == e.term;
                let pw = state.volatile.spec_pending_wal_writes()[k];
                assert(mid_wal.contains(pw));
                let j0 = choose|j0: int| 0 <= j0 < mid_wal.len() && mid_wal[j0] == pw;
                assert(old(state).volatile.spec_pending_wal_writes().contains(mid_wal[j0]));
                let j = choose|j: int| 0 <= j < old(state).volatile.spec_pending_wal_writes_len()
                    && old(state).volatile.spec_pending_wal_writes()[j] == pw;
                assert(1 <= pw.persist_id < state.volatile.next_persist_id && (hs_pid == 0 || pw.persist_id != hs_pid));
                assert(old(state).volatile.spec_pending_wal_writes()[j].persist_id == pid
                    && old(state).volatile.spec_pending_wal_writes()[j].entry.index == e.index
                    && old(state).volatile.spec_pending_wal_writes()[j].entry.term == e.term);
            }
        }
        assert forall|k: int| 0 <= k < state.volatile.spec_pending_wal_writes_len() implies
            state.volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64
            && 1 <= state.volatile.spec_pending_wal_writes()[k].persist_id < state.volatile.next_persist_id
            && (old(state).volatile.spec_pending_wal_writes().contains(state.volatile.spec_pending_wal_writes()[k])
                || (state.volatile.spec_pending_wal_writes()[k].persist_id == persist_id
                    && state.volatile.spec_pending_wal_writes()[k].entry == e)) by {
            let pw = state.volatile.spec_pending_wal_writes()[k];
            if k < mid_wal.len() {
                assert(pw == mid_wal[k]);
                assert(old(state).volatile.spec_pending_wal_writes().contains(mid_wal[k]));
                let j = choose|j: int| 0 <= j < old(state).volatile.spec_pending_wal_writes_len()
                    && old(state).volatile.spec_pending_wal_writes()[j] == pw;
                assert(pw.entry.index <= MAX_LOG_WINDOW as u64);
            } else {
                assert(pw.entry == e);
                assert(pw.persist_id == persist_id);
                assert(e.index <= state.volatile.vol_log.spec_last_index());
                assert(e.index <= MAX_LOG_WINDOW as u64);
            }
        }
    }
    persist_id
}

#[allow(clippy::too_many_arguments, unused_variables)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(state).persisted.log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_anchor() == old(state).persisted.log.spec_anchor(),
        old(state).persisted.log.spec_anchor().membership.spec_all_members().spec_contains(old(state).cfg.self_id),
        old(state).volatile.role == Role::Follower,
        old(state).volatile.staged_term == term,
        old(state).volatile.end_lease_committed_term == 0,
        forall|k: int| 0 <= k < MAX_PEERS as int ==> old(state).volatile.pending_departed_commit[k] == 0u64,
        old(state).volatile.dedup.spec_wf(),
        old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        forall|k: int| 0 <= k < old(state).volatile.spec_pending_wal_writes_len() ==>
            old(state).volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64
            && 1 <= old(state).volatile.spec_pending_wal_writes()[k].persist_id < old(state).volatile.next_persist_id
            && (hs_pid == 0 || old(state).volatile.spec_pending_wal_writes()[k].persist_id != hs_pid),
        1 <= old(state).volatile.next_persist_id,
        old(state).volatile.next_persist_id < u64::MAX,
        hs_pid == 0 || hs_pid < old(state).volatile.next_persist_id,
        e.index == prev_idx + 1,
        1 <= e.index <= old(state).volatile.vol_log.spec_last_index(),
        old(out).spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.vol_log == old(state).volatile.vol_log,
        final(state).volatile.role == Role::Follower,
        final(state).volatile.staged_term == term,
        final(state).volatile.staged_voted_for == old(state).volatile.staged_voted_for,
        final(state).volatile.votes_granted == old(state).volatile.votes_granted,
        final(state).volatile.halted == old(state).volatile.halted,
        final(state).volatile.removal_latch == old(state).volatile.removal_latch,
        final(state).volatile.end_lease_proposed_term == old(state).volatile.end_lease_proposed_term,
        final(state).volatile.end_lease_committed_term == old(state).volatile.end_lease_committed_term,
        final(state).volatile.observed_max_clock == old(state).volatile.observed_max_clock,
        final(state).volatile.ctrl_query == old(state).volatile.ctrl_query,
        forall|k: int| 0 <= k < MAX_PEERS as int ==> final(state).volatile.pending_departed_commit[k] == 0u64,
        final(state).volatile.dedup.spec_wf(),
        final(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        final(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        old(state).volatile.next_persist_id <= final(state).volatile.next_persist_id <= old(state).volatile.next_persist_id + 1,
        forall|k: int| 0 <= k < final(state).volatile.spec_pending_wal_writes_len() ==>
            final(state).volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64
            && 1 <= final(state).volatile.spec_pending_wal_writes()[k].persist_id < final(state).volatile.next_persist_id,
        spec_preserves_non_wal_sends(
            old(state).volatile.spec_pending_sends(),
            old(state).volatile.spec_pending_wal_writes(),
            final(state).volatile.spec_pending_sends(),
        ),
        spec_wal_stage_ok(
            old(state).volatile.spec_pending_sends(),
            old(state).volatile.spec_pending_wal_writes(),
            old(state).volatile.next_persist_id,
            final(state).volatile.spec_pending_sends(),
            final(state).volatile.spec_pending_wal_writes(),
            final(state).volatile.next_persist_id,
            from,
            term,
            hs_pid,
            e,
        ),
        final(state).volatile.peers == old(state).volatile.peers,
        final(out).spec_wf(),
        old(out).spec_len() <= final(out).spec_len(),
        forall|k: int| 0 <= k < old(out).spec_len() ==> final(out).spec_effects()[k] == old(out).spec_effects()[k],
        ({
            let prev_durable = prev_idx <= old(state).persisted.log.spec_last_index()
                && old(state).persisted.log.spec_term_of(prev_idx) == Some(prev_term);
            &&& final(state).volatile.commit_index == (if leader_commit > old(state).volatile.commit_index && prev_durable {
                let nc = if leader_commit < prev_idx { leader_commit } else { prev_idx };
                if nc > old(state).volatile.commit_index { nc } else { old(state).volatile.commit_index }
            } else {
                old(state).volatile.commit_index
            })
            &&& final(state).volatile.spec_staged_leader_commit() == (if leader_commit > old(state).volatile.commit_index {
                let sc = if leader_commit < e.index { leader_commit } else { e.index };
                if sc > old(state).volatile.spec_staged_leader_commit() { sc } else { old(state).volatile.spec_staged_leader_commit() }
            } else {
                old(state).volatile.spec_staged_leader_commit()
            })
            &&& (forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
                old(state).volatile.spec_pending_sends().contains(final(state).volatile.spec_pending_sends()[k])
                || {
                    let ps = final(state).volatile.spec_pending_sends()[k];
                    ps.persist_id != 0
                    && ps.persist_id != hs_pid
                    && ps.min_persisted_term == term
                    && ps.to == from
                    && ps.msg == (NetMsg::AppendResp {
                        term,
                        success: true,
                        match_idx: e.index,
                        conflict_idx: 0,
                        conflict_term: 0,
                    })
                })
            &&& (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==>
                (#[trigger] final(out).spec_effects()[k]) is PersistWalEntry
                || final(out).spec_effects()[k] is ApplyCommitted)
        }),
))]
fn handle_net_append_entry_stage_wal(
    state: &mut NodeState,
    from: NodeId,
    term: Term,
    prev_idx: LogIndex,
    prev_term: Term,
    e: EntryMeta,
    leader_commit: LogIndex,
    hs_pid: PersistId,
    was_matching_duplicate: bool,
    truncated_conflict: bool,
    out: &mut StepEffects,
) {
    // D-1: Only advance commit_index immediately up to durable verified
    // `prev_idx`; defer advancing through `e.index` until PersistAck(Wal)
    // so `become_follower` can never expose an uncommitted conflicting slot!
    let mut commit_advanced = false;
    if leader_commit > state.volatile.commit_index {
        let prev_durable = prev_idx <= state.persisted.log.last_index()
            && !state.persisted.log.has_faulty_upto(prev_idx)
            && opt_u64_eq_val(state.persisted.log.term_of(prev_idx), prev_term);
        if prev_durable {
            let prev_c = if leader_commit < prev_idx {
                leader_commit
            } else {
                prev_idx
            };
            if prev_c > state.volatile.commit_index {
                state.volatile.commit_index = prev_c;
                commit_advanced = true;
            }
        }
        let staged_c = if leader_commit < e.index {
            leader_commit
        } else {
            e.index
        };
        if staged_c > state.volatile.staged_leader_commit {
            state.volatile.staged_leader_commit = staged_c;
        }
    }
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        assert(state.volatile.spec_pending_sends() =~= old(state).volatile.spec_pending_sends());
        assert(state.volatile.spec_pending_wal_writes() =~= old(state).volatile.spec_pending_wal_writes());
    }
    // Bug 4 + P0-2: Set `truncate_suffix` ONLY when `!was_matching_duplicate`
    // AND `e.index == vol_log.last_index()` AND either `vol_log` truncated a
    // conflicting entry OR `persisted.log` holds an intact entry of a
    // different term at `e.index`. Never request truncation on matching
    // duplicates, appends below an existing vol_log tail, or CTRL repairs!
    let pers_conflict = bool_and(
        !state.persisted.log.is_faulty(e.index),
        opt_u64_ne_val(state.persisted.log.term_of(e.index), e.term),
    );
    let truncate_suffix =
        if !was_matching_duplicate && e.index == state.volatile.vol_log.last_index() {
            bool_or(truncated_conflict, pers_conflict)
        } else {
            false
        };
    let persist_id = stage_follower_wal_persist_id(
        state,
        e,
        hs_pid,
        was_matching_duplicate,
        truncated_conflict,
        truncate_suffix,
        out,
    );
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof_decl! {
        let ghost mid_sends = state.volatile.spec_pending_sends();
    }
    queue_pending_send(
        state,
        persist_id,
        from,
        true,
        NetMsg::AppendResp {
            term: state.volatile.staged_term,
            success: true,
            match_idx: e.index,
            conflict_idx: 0,
            conflict_term: 0,
        },
    );
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        assert forall|k: int| 0 <= k < state.volatile.spec_pending_sends_len() implies
            old(state).volatile.spec_pending_sends().contains(state.volatile.spec_pending_sends()[k])
            || {
                let ps = state.volatile.spec_pending_sends()[k];
                ps.persist_id != 0
                && ps.persist_id != hs_pid
                && ps.min_persisted_term == term
                && ps.to == from
                && ps.msg == (NetMsg::AppendResp {
                    term,
                    success: true,
                    match_idx: e.index,
                    conflict_idx: 0,
                    conflict_term: 0,
                })
            } by {
            let ps = state.volatile.spec_pending_sends()[k];
            if mid_sends.contains(ps) {
                let j = choose|j: int| 0 <= j < mid_sends.len() && mid_sends[j] == ps;
                assert(old(state).volatile.spec_pending_sends().contains(mid_sends[j]));
            }
        }
        assert forall|ps: PendingSend|
            #[trigger] old(state).volatile.spec_pending_sends().contains(ps)
            && (forall|w: int| 0 <= w < old(state).volatile.spec_pending_wal_writes_len() ==>
                old(state).volatile.spec_pending_wal_writes()[w].persist_id == 0
                || old(state).volatile.spec_pending_wal_writes()[w].persist_id != ps.persist_id)
            implies state.volatile.spec_pending_sends().contains(ps) by {
            assert(mid_sends.contains(ps));
            let j = choose|j: int| 0 <= j < mid_sends.len() && mid_sends[j] == ps;
            assert(state.volatile.spec_pending_sends()[j] == mid_sends[j]);
        }
        assert(1 <= persist_id < state.volatile.next_persist_id && persist_id != hs_pid);
        assert forall|k: int| 0 <= k < state.volatile.spec_pending_sends_len() implies
            old(state).volatile.spec_pending_sends().contains(state.volatile.spec_pending_sends()[k])
            || state.volatile.spec_pending_sends()[k] == (PendingSend {
                persist_id,
                min_persisted_term: term,
                to: from,
                is_control: true,
                msg: NetMsg::AppendResp {
                    term,
                    success: true,
                    match_idx: e.index,
                    conflict_idx: 0,
                    conflict_term: 0,
                },
            }) by {
            let ps = state.volatile.spec_pending_sends()[k];
            if mid_sends.contains(ps) {
                let j = choose|j: int| 0 <= j < mid_sends.len() && mid_sends[j] == ps;
                assert(old(state).volatile.spec_pending_sends().contains(mid_sends[j]));
            }
        }
    }
    if commit_advanced {
        drain_committed_applies(state, out);
    }
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        assert(spec_wal_stage_with_pid(
            persist_id,
            old(state).volatile.spec_pending_sends(),
            old(state).volatile.spec_pending_wal_writes(),
            old(state).volatile.next_persist_id,
            state.volatile.spec_pending_sends(),
            state.volatile.spec_pending_wal_writes(),
            state.volatile.next_persist_id,
            from,
            term,
            hs_pid,
            e,
        ));
    }
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(60))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(state).persisted.log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_anchor() == old(state).persisted.log.spec_anchor(),
        old(state).volatile.vol_log.spec_anchor().membership.voters_new.spec_bits() == 0u16,
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_voters().spec_contains(old(state).cfg.self_id),
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_members().spec_contains(old(state).cfg.self_id),
        old(state).volatile.role == Role::Follower,
        old(state).volatile.halted is None,
        old(state).volatile.staged_term == term,
        old(state).volatile.end_lease_committed_term == 0,
        forall|k: int| 0 <= k < MAX_PEERS as int ==> old(state).volatile.pending_departed_commit[k] == 0u64,
        old(state).volatile.dedup.spec_wf(),
        old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        1 <= old(state).volatile.next_persist_id < u64::MAX,
        hs_pid == 0 || hs_pid < old(state).volatile.next_persist_id,
        forall|k: int| 0 <= k < old(state).volatile.spec_pending_wal_writes_len() ==>
            old(state).volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64
            && 1 <= old(state).volatile.spec_pending_wal_writes()[k].persist_id < old(state).volatile.next_persist_id
            && (hs_pid == 0 || old(state).volatile.spec_pending_wal_writes()[k].persist_id != hs_pid),
        matches!(e.kind, EntryKind::Data | EntryKind::NoOp),
        old(out).spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.vol_log.spec_wave1_clean(),
        final(state).volatile.vol_log.spec_anchor() == old(state).volatile.vol_log.spec_anchor(),
        final(state).volatile.role == Role::Follower,
        final(state).volatile.staged_term == term,
        final(state).volatile.staged_voted_for == old(state).volatile.staged_voted_for,
        final(state).volatile.votes_granted == old(state).volatile.votes_granted,
        final(state).volatile.removal_latch == old(state).volatile.removal_latch,
        final(state).volatile.end_lease_proposed_term == old(state).volatile.end_lease_proposed_term,
        final(state).volatile.end_lease_committed_term == old(state).volatile.end_lease_committed_term,
        final(state).volatile.observed_max_clock == old(state).volatile.observed_max_clock,
        final(state).volatile.ctrl_query == old(state).volatile.ctrl_query,
        forall|k: int| 0 <= k < MAX_PEERS as int ==> final(state).volatile.pending_departed_commit[k] == 0u64,
        final(state).volatile.dedup.spec_wf(),
        final(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        final(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        old(state).volatile.next_persist_id <= final(state).volatile.next_persist_id <= old(state).volatile.next_persist_id + 1,
        forall|k: int| 0 <= k < final(state).volatile.spec_pending_wal_writes_len() ==>
            final(state).volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64
            && 1 <= final(state).volatile.spec_pending_wal_writes()[k].persist_id < final(state).volatile.next_persist_id,
        forall|k: int| 0 <= k < MAX_PEERS as int ==>
            final(state).volatile.peers[k].match_index == old(state).volatile.peers[k].match_index,
        final(out).spec_wf(),
        old(out).spec_len() <= final(out).spec_len(),
        spec_at_most_one_net_send(final(out).spec_effects(), old(out).spec_len(), final(out).spec_len()),
        forall|k: int| 0 <= k < old(out).spec_len() ==> final(out).spec_effects()[k] == old(out).spec_effects()[k],
        ({
            let base_log = old(state).volatile.vol_log;
            let base_staged = old(state).volatile.spec_staged_leader_commit();
            let base_sends = old(state).volatile.spec_pending_sends();
            let prev_ok = e.index == prev_idx + 1
                && (prev_idx == 0 || (prev_idx as int <= base_log.spec_len() && base_log.spec_entries()[prev_idx as int - 1].term == prev_term));
            let prev_durable = prev_idx <= old(state).persisted.log.spec_last_index()
                && old(state).persisted.log.spec_term_of(prev_idx) == Some(prev_term);
            let already_matches = e.index == prev_idx + 1
                && (e.index as int) <= base_log.spec_len()
                && base_log.spec_entries()[prev_idx as int].term == e.term;
            (final(state).volatile.halted != old(state).volatile.halted ==> (
                final(state).volatile.vol_log == base_log
                && final(state).volatile.commit_index == old(state).volatile.commit_index
                && final(state).volatile.spec_staged_leader_commit() == base_staged
                && final(state).volatile.spec_pending_sends() == base_sends
                && final(state).volatile.spec_pending_wal_writes() == old(state).volatile.spec_pending_wal_writes()
                && final(state).volatile.next_persist_id == old(state).volatile.next_persist_id
                && (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==>
                    (#[trigger] final(out).spec_effects()[k]) is SafeHalt)
            ))
            && (final(state).volatile.halted == old(state).volatile.halted ==> (
                (
                    // Case (a): Fast-durable duplicate
                    prev_ok
                    && already_matches
                    && (e.index as int) <= old(state).persisted.log.spec_len()
                    && old(state).persisted.log.spec_term_of(e.index) == Some(e.term)
                    && old(state).persisted.log.spec_hash_of(e.index) == Some(e.entry_hash)
                    && final(state).volatile.vol_log == base_log
                    && final(state).volatile.spec_staged_leader_commit() == base_staged
                    && final(state).volatile.spec_pending_wal_writes() == old(state).volatile.spec_pending_wal_writes()
                    && final(state).volatile.next_persist_id == old(state).volatile.next_persist_id
                    && (hs_pid == 0 ==> final(state).volatile.spec_pending_sends() == base_sends)
                    && final(state).volatile.commit_index == (if leader_commit > old(state).volatile.commit_index {
                        let nc = if leader_commit < e.index { leader_commit } else { e.index };
                        if nc > old(state).volatile.commit_index { nc } else { old(state).volatile.commit_index }
                    } else {
                        old(state).volatile.commit_index
                    })
                    && (forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
                        base_sends.contains(final(state).volatile.spec_pending_sends()[k])
                        || (hs_pid != 0 && final(state).volatile.spec_pending_sends()[k] == (PendingSend {
                            persist_id: hs_pid,
                            min_persisted_term: term,
                            to: from,
                            is_control: true,
                            msg: NetMsg::AppendResp {
                                term,
                                success: true,
                                match_idx: e.index,
                                conflict_idx: 0,
                                conflict_term: 0,
                            },
                        })))
                    && (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> match #[trigger] final(out).spec_effects()[k] {
                        Effect::ApplyCommitted { .. } => true,
                        Effect::NetSendControl { to, msg: m } =>
                            hs_pid == 0 && to == from && m == (NetMsg::AppendResp {
                                term,
                                success: true,
                                match_idx: e.index,
                                conflict_idx: 0,
                                conflict_term: 0,
                            }),
                        _ => false,
                    })
                ) || (
                    // Case (b): Accepted & queued behind WAL (zero NetSend emitted now!)
                    prev_ok
                    && final(state).volatile.vol_log.spec_entries() == (if already_matches {
                        base_log.spec_entries()
                    } else {
                        base_log.spec_entries().take(prev_idx as int).push(e)
                    })
                    && final(state).volatile.vol_log.spec_abs_log() == (if already_matches {
                        base_log.spec_abs_log()
                    } else {
                        base_log.spec_abs_log().take(prev_idx as int).push(LogWindow::spec_abs_entry(e))
                    })
                    && spec_preserves_non_wal_sends(
                        base_sends,
                        old(state).volatile.spec_pending_wal_writes(),
                        final(state).volatile.spec_pending_sends(),
                    )
                    && spec_wal_stage_ok(
                        base_sends,
                        old(state).volatile.spec_pending_wal_writes(),
                        old(state).volatile.next_persist_id,
                        final(state).volatile.spec_pending_sends(),
                        final(state).volatile.spec_pending_wal_writes(),
                        final(state).volatile.next_persist_id,
                        from,
                        term,
                        hs_pid,
                        e,
                    )
                    && final(state).volatile.commit_index == (if leader_commit > old(state).volatile.commit_index && prev_durable {
                        let nc = if leader_commit < prev_idx { leader_commit } else { prev_idx };
                        if nc > old(state).volatile.commit_index { nc } else { old(state).volatile.commit_index }
                    } else {
                        old(state).volatile.commit_index
                    })
                    && final(state).volatile.spec_staged_leader_commit() == (if leader_commit > old(state).volatile.commit_index {
                        let sc = if leader_commit < e.index { leader_commit } else { e.index };
                        if sc > base_staged { sc } else { base_staged }
                    } else {
                        base_staged
                    })
                    && (forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
                        base_sends.contains(final(state).volatile.spec_pending_sends()[k])
                        || {
                            let ps = final(state).volatile.spec_pending_sends()[k];
                            ps.persist_id != 0
                            && ps.persist_id != hs_pid
                            && ps.min_persisted_term == term
                            && ps.to == from
                            && ps.msg == (NetMsg::AppendResp {
                                term,
                                success: true,
                                match_idx: e.index,
                                conflict_idx: 0,
                                conflict_term: 0,
                            })
                        })
                    && (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==>
                        (#[trigger] final(out).spec_effects()[k]) is PersistWalEntry
                        || final(out).spec_effects()[k] is ApplyCommitted)
                ) || (
                    // Case (c): Rejected (PrevMismatch, WindowFull, or WAL queue full)
                    final(state).volatile.vol_log == base_log
                    && final(state).volatile.spec_staged_leader_commit() == base_staged
                    && final(state).volatile.spec_pending_wal_writes() == old(state).volatile.spec_pending_wal_writes()
                    && final(state).volatile.next_persist_id == old(state).volatile.next_persist_id
                    && (hs_pid == 0 ==> final(state).volatile.spec_pending_sends() == base_sends)
                    && (final(state).volatile.commit_index == old(state).volatile.commit_index
                        || (leader_commit > old(state).volatile.commit_index
                            && prev_durable
                            && old(state).persisted.log.spec_hash_of(prev_idx) == Some(prev_hash)
                            && final(state).volatile.commit_index == (if leader_commit < prev_idx { leader_commit } else { prev_idx })
                            && final(state).volatile.commit_index > old(state).volatile.commit_index))
                    && (forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
                        base_sends.contains(final(state).volatile.spec_pending_sends()[k])
                        || (hs_pid != 0 && {
                            let ps = final(state).volatile.spec_pending_sends()[k];
                            ps.persist_id == hs_pid
                            && ps.min_persisted_term == term
                            && ps.to == from
                            && match ps.msg {
                                NetMsg::AppendResp { term: rt, success, match_idx, .. } =>
                                    rt == term && !success && match_idx == 0,
                                _ => false,
                            }
                        }))
                    && (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> match #[trigger] final(out).spec_effects()[k] {
                        Effect::ApplyCommitted { .. } => true,
                        Effect::NetSendControl { to, msg: m } =>
                            hs_pid == 0 && to == from && match m {
                                NetMsg::AppendResp { term: rt, success, match_idx, .. } =>
                                    rt == term && !success && match_idx == 0,
                                _ => false,
                            },
                        _ => false,
                    })
                )
            ))
        }),
))]
fn handle_net_append_entry(
    state: &mut NodeState,
    from: NodeId,
    term: Term,
    prev_idx: LogIndex,
    prev_term: Term,
    prev_hash: crate::types::Digest,
    e: EntryMeta,
    leader_commit: LogIndex,
    hs_pid: PersistId,
    now: ClockInterval,
    out: &mut StepEffects,
) {
    // P0-#2 / D-15: If entry is already covered by our durable snapshot anchor,
    // NEVER emit PersistWalEntry; reply idempotently with match_idx = anchor.index!
    if e.index > 0 && e.index <= state.persisted.log.anchor.index {
        let resp = NetMsg::AppendResp {
            term: state.volatile.staged_term,
            success: true,
            match_idx: state.persisted.log.anchor.index,
            conflict_idx: 0,
            conflict_term: 0,
        };
        if hs_pid != 0 {
            queue_pending_send(state, hs_pid, from, true, resp);
        } else {
            out.push(Effect::NetSendControl {
                to: from,
                msg: resp,
            });
        }
    } else if prev_idx > state.persisted.log.anchor.index
        && state.persisted.log.has_faulty_upto(prev_idx)
    {
        // D-5: Never acknowledge or persist past a `.faulty` slot in persisted.log!
        let fault_idx = match state.persisted.log.lowest_faulty_index() {
            Some(fi) if fi <= prev_idx => fi,
            _ => prev_idx,
        };
        let resp = NetMsg::AppendResp {
            term: state.volatile.staged_term,
            success: false,
            match_idx: 0,
            conflict_idx: fault_idx,
            conflict_term: 0,
        };
        if hs_pid != 0 {
            queue_pending_send(state, hs_pid, from, true, resp);
        } else {
            out.push(Effect::NetSendControl {
                to: from,
                msg: resp,
            });
        }
    } else if state.persisted.term < e.term
        && state.volatile.pending_wal_writes_len >= MAX_PENDING_WAL
    {
        // Bug 19 backpressure: HardState persist is still in flight and deferred
        // WAL queue is full; reject cleanly so leader retries once HardState syncs!
        let resp = NetMsg::AppendResp {
            term: state.volatile.staged_term,
            success: false,
            match_idx: 0,
            conflict_idx: state.persisted.log.last_index(),
            conflict_term: state.persisted.log.last_term(),
        };
        if hs_pid != 0 {
            queue_pending_send(state, hs_pid, from, true, resp);
        } else {
            out.push(Effect::NetSendControl {
                to: from,
                msg: resp,
            });
        }
    } else {
        #[cfg(feature = "fault-injection")]
        let bug_trunc = state.mutants.truncate_on_matching_append;
        #[cfg(not(feature = "fault-injection"))]
        let bug_trunc = false;

        let outcome = if follower_headroom_blocks_append(
            &state.volatile.vol_log,
            term,
            leader_commit,
            state.volatile.commit_index,
            prev_idx,
            prev_term,
            e,
        ) {
            AppendOutcome::WindowFull
        } else {
            state.volatile.vol_log.apply_append_entry_inner(
                prev_idx,
                prev_term,
                e,
                now.earliest,
                bug_trunc,
            )
        };
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            assert(state.volatile.spec_pending_sends() =~= old(state).volatile.spec_pending_sends());
            assert(state.volatile.spec_pending_wal_writes() =~= old(state).volatile.spec_pending_wal_writes());
        }
        match outcome {
            AppendOutcome::Accepted {
                was_matching_duplicate,
                truncated_conflict,
                ..
            } => {
                let already_durable = was_matching_duplicate
                    && !state.persisted.log.has_faulty_upto(e.index)
                    && opt_u64_eq_val(state.persisted.log.term_of(e.index), e.term)
                    && opt_u128_eq_val(state.persisted.log.hash_of(e.index), e.entry_hash);
                if already_durable {
                    // Exact entry + prefix is already durably intact on disk:
                    // skip redundant PersistWalEntry (D-19 defense-in-depth)!
                    let mut commit_advanced = false;
                    if leader_commit > state.volatile.commit_index {
                        let new_c = if leader_commit < e.index {
                            leader_commit
                        } else {
                            e.index
                        };
                        if new_c > state.volatile.commit_index {
                            state.volatile.commit_index = new_c;
                            commit_advanced = true;
                        }
                    }
                    #[cfg(verus_keep_ghost)]
                    vstd::prelude::proof! {
                        assert(state.volatile.spec_pending_sends() =~= old(state).volatile.spec_pending_sends());
                        assert(state.volatile.spec_pending_wal_writes() =~= old(state).volatile.spec_pending_wal_writes());
                    }
                    let resp = NetMsg::AppendResp {
                        term: state.volatile.staged_term,
                        success: true,
                        match_idx: e.index,
                        conflict_idx: 0,
                        conflict_term: 0,
                    };
                    if hs_pid != 0 {
                        queue_pending_send(state, hs_pid, from, true, resp);
                    } else {
                        out.push(Effect::NetSendControl {
                            to: from,
                            msg: resp,
                        });
                    }
                    if commit_advanced {
                        drain_committed_applies(state, out);
                    }
                } else {
                    handle_net_append_entry_stage_wal(
                        state,
                        from,
                        term,
                        prev_idx,
                        prev_term,
                        e,
                        leader_commit,
                        hs_pid,
                        was_matching_duplicate,
                        truncated_conflict,
                        out,
                    );
                }
            }
            AppendOutcome::PrevMismatch {
                conflict_idx,
                conflict_term,
            } => {
                let resp = NetMsg::AppendResp {
                    term: state.volatile.staged_term,
                    success: false,
                    match_idx: 0,
                    conflict_idx,
                    conflict_term,
                };
                if hs_pid != 0 {
                    queue_pending_send(state, hs_pid, from, true, resp);
                } else {
                    out.push(Effect::NetSendControl {
                        to: from,
                        msg: resp,
                    });
                }
            }
            AppendOutcome::HashChainBroken => {
                let reason = SafeHaltReason::HashChainIntegrityError { index: e.index };
                state.volatile.halted = Some(reason);
                #[cfg(verus_keep_ghost)]
                vstd::prelude::proof! {
                    assert(state.volatile.spec_pending_sends() =~= old(state).volatile.spec_pending_sends());
                    assert(state.volatile.spec_pending_wal_writes() =~= old(state).volatile.spec_pending_wal_writes());
                }
                out.push(Effect::SafeHalt { reason });
            }
            AppendOutcome::WindowFull => {
                // Even when the new entry cannot fit yet, a matching durable
                // predecessor still proves committed prefix progress so the
                // follower can apply and compact to free window slots.
                let prev_ok = prev_idx <= state.persisted.log.last_index()
                    && opt_u64_eq_val(state.persisted.log.term_of(prev_idx), prev_term)
                    && opt_u128_eq_val(state.persisted.log.hash_of(prev_idx), prev_hash)
                    && !state.persisted.log.has_faulty_upto(prev_idx);
                let mut commit_advanced = false;
                if prev_ok && leader_commit > state.volatile.commit_index {
                    let new_c = if leader_commit < prev_idx {
                        leader_commit
                    } else {
                        prev_idx
                    };
                    if new_c > state.volatile.commit_index {
                        state.volatile.commit_index = new_c;
                        commit_advanced = true;
                    }
                }
                #[cfg(verus_keep_ghost)]
                vstd::prelude::proof! {
                    assert(state.volatile.spec_pending_sends() =~= old(state).volatile.spec_pending_sends());
                    assert(state.volatile.spec_pending_wal_writes() =~= old(state).volatile.spec_pending_wal_writes());
                }
                let resp = NetMsg::AppendResp {
                    term: state.volatile.staged_term,
                    success: false,
                    match_idx: 0,
                    conflict_idx: state.persisted.log.last_index(),
                    conflict_term: state.persisted.log.last_term(),
                };
                if hs_pid != 0 {
                    queue_pending_send(state, hs_pid, from, true, resp);
                } else {
                    out.push(Effect::NetSendControl {
                        to: from,
                        msg: resp,
                    });
                }
                if commit_advanced {
                    drain_committed_applies(state, out);
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(60))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(state).persisted.log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_anchor() == old(state).persisted.log.spec_anchor(),
        old(state).volatile.vol_log.spec_anchor().membership.voters_new.spec_bits() == 0u16,
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_voters().spec_contains(old(state).cfg.self_id),
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_members().spec_contains(old(state).cfg.self_id),
        old(state).volatile.role != Role::RecoveringHead,
        old(state).volatile.role != Role::PreCandidate,
        old(state).volatile.halted is None,
        old(state).volatile.end_lease_committed_term == 0,
        forall|k: int| 0 <= k < MAX_PEERS as int ==> old(state).volatile.pending_departed_commit[k] == 0u64,
        old(state).volatile.dedup.spec_wf(),
        old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        1 <= old(state).volatile.next_persist_id < u64::MAX - 1,
        forall|k: int| 0 <= k < old(state).volatile.spec_pending_wal_writes_len() ==>
            old(state).volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64
            && 1 <= old(state).volatile.spec_pending_wal_writes()[k].persist_id < old(state).volatile.next_persist_id,
        match entry {
            None => true,
            Some(e) => matches!(e.kind, EntryKind::Data | EntryKind::NoOp),
        },
        old(out).spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.vol_log.spec_wave1_clean(),
        final(state).volatile.vol_log.spec_anchor() == old(state).volatile.vol_log.spec_anchor(),
        final(state).volatile.role != Role::RecoveringHead,
        final(state).volatile.role != Role::PreCandidate,
        final(state).volatile.removal_latch == old(state).volatile.removal_latch,
        final(state).volatile.end_lease_proposed_term == old(state).volatile.end_lease_proposed_term,
        final(state).volatile.end_lease_committed_term == old(state).volatile.end_lease_committed_term,
        final(state).volatile.observed_max_clock == old(state).volatile.observed_max_clock,
        old(state).volatile.ctrl_query.target_index == 0 ==> final(state).volatile.ctrl_query.target_index == 0,
        forall|k: int| 0 <= k < MAX_PEERS as int ==> final(state).volatile.pending_departed_commit[k] == 0u64,
        final(state).volatile.dedup.spec_wf(),
        final(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        final(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        old(state).volatile.next_persist_id <= final(state).volatile.next_persist_id <= old(state).volatile.next_persist_id + 2,
        forall|k: int| 0 <= k < final(state).volatile.spec_pending_wal_writes_len() ==>
            final(state).volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64
            && 1 <= final(state).volatile.spec_pending_wal_writes()[k].persist_id < final(state).volatile.next_persist_id,
        final(out).spec_wf(),
        old(out).spec_len() <= final(out).spec_len(),
        spec_at_most_one_net_send(final(out).spec_effects(), old(out).spec_len(), final(out).spec_len()),
        forall|k: int| 0 <= k < old(out).spec_len() ==> final(out).spec_effects()[k] == old(out).spec_effects()[k],
        if term < old(state).volatile.staged_term {
            *final(state) == *old(state)
            && (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==>
                old(state).persisted.term >= term
                && match #[trigger] final(out).spec_effects()[k] {
                    Effect::NetSendControl { to, msg: m } =>
                        to == from
                        && m == (NetMsg::AppendResp {
                            term: old(state).persisted.term,
                            success: false,
                            match_idx: 0,
                            conflict_idx: 0,
                            conflict_term: 0,
                        }),
                    _ => false,
                })
        } else {
            let term_changed = term > old(state).volatile.staged_term;
            let became_f = term_changed || old(state).volatile.role != Role::Follower;
            let base_log = if became_f { old(state).persisted.log } else { old(state).volatile.vol_log };
            let base_vote: NodeId = if term_changed { 0 } else { old(state).volatile.staged_voted_for };
            let base_votes = if became_f { NodeSet::spec_empty() } else { old(state).volatile.votes_granted };
            let base_staged = if became_f { old(state).volatile.commit_index } else { old(state).volatile.spec_staged_leader_commit() };
            let base_sends = if term_changed { Seq::<PendingSend>::empty() } else { old(state).volatile.spec_pending_sends() };
            let base_wal = if became_f { Seq::<PendingWalWrite>::empty() } else { old(state).volatile.spec_pending_wal_writes() };
            let hs_needed = term_changed || old(state).persisted.term < term;
            let hs_pid = if hs_needed { old(state).volatile.next_persist_id } else { 0u64 };
            let mid_next_pid: PersistId = if hs_needed { (old(state).volatile.next_persist_id + 1) as PersistId } else { old(state).volatile.next_persist_id };
            &&& final(state).volatile.role == Role::Follower
            &&& final(state).volatile.staged_term == term
            &&& final(state).volatile.staged_voted_for == base_vote
            &&& final(state).volatile.votes_granted == base_votes
            &&& (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                final(state).volatile.peers[k].match_index == old(state).volatile.peers[k].match_index)
            &&& match entry {
                None => {
                    let prev_ok = prev_idx <= old(state).persisted.log.spec_last_index()
                        && old(state).persisted.log.spec_term_of(prev_idx) == Some(prev_term)
                        && old(state).persisted.log.spec_hash_of(prev_idx) == Some(prev_hash);
                    let new_c = if prev_ok && leader_commit > old(state).volatile.commit_index {
                        let c_cap = if leader_commit < prev_idx { leader_commit } else { prev_idx };
                        if c_cap > old(state).volatile.commit_index { c_cap } else { old(state).volatile.commit_index }
                    } else {
                        old(state).volatile.commit_index
                    };
                    &&& final(state).volatile.vol_log == base_log
                    &&& final(state).volatile.commit_index == new_c
                    &&& final(state).volatile.spec_staged_leader_commit() == base_staged
                    &&& final(state).volatile.halted == old(state).volatile.halted
                    &&& final(state).volatile.next_persist_id == mid_next_pid
                    &&& final(state).volatile.spec_pending_wal_writes() == base_wal
                    &&& (!hs_needed ==> spec_preserves_non_wal_sends(
                        base_sends,
                        old(state).volatile.spec_pending_wal_writes(),
                        final(state).volatile.spec_pending_sends(),
                    ))
                    &&& (forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
                        base_sends.contains(final(state).volatile.spec_pending_sends()[k])
                        || (hs_needed && {
                            let ps = final(state).volatile.spec_pending_sends()[k];
                            ps.persist_id == hs_pid
                            && ps.min_persisted_term == term
                            && ps.to == from
                            && match ps.msg {
                                NetMsg::AppendResp { term: rt, success, match_idx, .. } =>
                                    rt == term
                                    && success == prev_ok
                                    && match_idx == (if prev_ok { prev_idx } else { 0u64 }),
                                _ => false,
                            }
                        }))
                    &&& (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> match #[trigger] final(out).spec_effects()[k] {
                        Effect::PersistHardState { persist_id, term: ht, voted_for: hv } =>
                            hs_needed && persist_id == hs_pid && ht == term && hv == base_vote,
                        Effect::ApplyCommitted { .. } => true,
                        Effect::NetSendControl { to, msg: m } =>
                            !hs_needed
                            && to == from
                            && match m {
                                NetMsg::AppendResp { term: rt, success, match_idx, .. } =>
                                    rt == term
                                    && success == prev_ok
                                    && match_idx == (if prev_ok { prev_idx } else { 0u64 }),
                                _ => false,
                            },
                        _ => false,
                    })
                },
                Some(e) => {
                    let prev_ok = e.index == prev_idx + 1
                        && (prev_idx == 0 || (prev_idx as int <= base_log.spec_len() && base_log.spec_entries()[prev_idx as int - 1].term == prev_term));
                    let prev_durable = prev_idx <= old(state).persisted.log.spec_last_index()
                        && old(state).persisted.log.spec_term_of(prev_idx) == Some(prev_term);
                    let already_matches = e.index == prev_idx + 1
                        && (e.index as int) <= base_log.spec_len()
                        && base_log.spec_entries()[prev_idx as int].term == e.term;
                    (final(state).volatile.halted != old(state).volatile.halted ==> (
                        final(state).volatile.vol_log == base_log
                        && final(state).volatile.commit_index == old(state).volatile.commit_index
                        && final(state).volatile.spec_staged_leader_commit() == base_staged
                        && final(state).volatile.next_persist_id == mid_next_pid
                        && final(state).volatile.spec_pending_wal_writes() == base_wal
                        && (forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
                            base_sends.contains(final(state).volatile.spec_pending_sends()[k]))
                        && (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> match #[trigger] final(out).spec_effects()[k] {
                            Effect::PersistHardState { persist_id, term: ht, voted_for: hv } =>
                                hs_needed && persist_id == hs_pid && ht == term && hv == base_vote,
                            Effect::SafeHalt { .. } => true,
                            _ => false,
                        })
                    ))
                    && (final(state).volatile.halted == old(state).volatile.halted ==> (
                        (
                            prev_ok
                            && already_matches
                            && (e.index as int) <= old(state).persisted.log.spec_len()
                            && old(state).persisted.log.spec_term_of(e.index) == Some(e.term)
                            && old(state).persisted.log.spec_hash_of(e.index) == Some(e.entry_hash)
                            && final(state).volatile.vol_log == base_log
                            && final(state).volatile.spec_staged_leader_commit() == base_staged
                            && final(state).volatile.next_persist_id == mid_next_pid
                            && final(state).volatile.spec_pending_wal_writes() == base_wal
                            && (!hs_needed ==> spec_preserves_non_wal_sends(
                                base_sends,
                                old(state).volatile.spec_pending_wal_writes(),
                                final(state).volatile.spec_pending_sends(),
                            ))
                            && final(state).volatile.commit_index == (if leader_commit > old(state).volatile.commit_index {
                                let nc = if leader_commit < e.index { leader_commit } else { e.index };
                                if nc > old(state).volatile.commit_index { nc } else { old(state).volatile.commit_index }
                            } else {
                                old(state).volatile.commit_index
                            })
                            && (forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
                                base_sends.contains(final(state).volatile.spec_pending_sends()[k])
                                || (hs_needed && final(state).volatile.spec_pending_sends()[k] == (PendingSend {
                                    persist_id: hs_pid,
                                    min_persisted_term: term,
                                    to: from,
                                    is_control: true,
                                    msg: NetMsg::AppendResp {
                                        term,
                                        success: true,
                                        match_idx: e.index,
                                        conflict_idx: 0,
                                        conflict_term: 0,
                                    },
                                })))
                            && (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> match #[trigger] final(out).spec_effects()[k] {
                                Effect::PersistHardState { persist_id, term: ht, voted_for: hv } =>
                                    hs_needed && persist_id == hs_pid && ht == term && hv == base_vote,
                                Effect::ApplyCommitted { .. } => true,
                                Effect::NetSendControl { to, msg: m } =>
                                    !hs_needed && to == from && m == (NetMsg::AppendResp {
                                        term,
                                        success: true,
                                        match_idx: e.index,
                                        conflict_idx: 0,
                                        conflict_term: 0,
                                    }),
                                _ => false,
                            })
                        ) || (
                            prev_ok
                            && final(state).volatile.vol_log.spec_entries() == (if already_matches {
                                base_log.spec_entries()
                            } else {
                                base_log.spec_entries().take(prev_idx as int).push(e)
                            })
                            && final(state).volatile.vol_log.spec_abs_log() == (if already_matches {
                                base_log.spec_abs_log()
                            } else {
                                base_log.spec_abs_log().take(prev_idx as int).push(LogWindow::spec_abs_entry(e))
                            })
                            && spec_preserves_non_wal_sends(
                                base_sends,
                                old(state).volatile.spec_pending_wal_writes(),
                                final(state).volatile.spec_pending_sends(),
                            )
                            && spec_wal_stage_ok(
                                base_sends,
                                base_wal,
                                mid_next_pid,
                                final(state).volatile.spec_pending_sends(),
                                final(state).volatile.spec_pending_wal_writes(),
                                final(state).volatile.next_persist_id,
                                from,
                                term,
                                hs_pid,
                                e,
                            )
                            && final(state).volatile.commit_index == (if leader_commit > old(state).volatile.commit_index && prev_durable {
                                let nc = if leader_commit < prev_idx { leader_commit } else { prev_idx };
                                if nc > old(state).volatile.commit_index { nc } else { old(state).volatile.commit_index }
                            } else {
                                old(state).volatile.commit_index
                            })
                            && final(state).volatile.spec_staged_leader_commit() == (if leader_commit > old(state).volatile.commit_index {
                                let sc = if leader_commit < e.index { leader_commit } else { e.index };
                                if sc > base_staged { sc } else { base_staged }
                            } else {
                                base_staged
                            })
                            && (forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
                                base_sends.contains(final(state).volatile.spec_pending_sends()[k])
                                || {
                                    let ps = final(state).volatile.spec_pending_sends()[k];
                                    ps.persist_id != 0
                                    && ps.persist_id != hs_pid
                                    && ps.min_persisted_term == term
                                    && ps.to == from
                                    && ps.msg == (NetMsg::AppendResp {
                                        term,
                                        success: true,
                                        match_idx: e.index,
                                        conflict_idx: 0,
                                        conflict_term: 0,
                                    })
                                })
                            && (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> match #[trigger] final(out).spec_effects()[k] {
                                Effect::PersistHardState { persist_id, term: ht, voted_for: hv } =>
                                    hs_needed && persist_id == hs_pid && ht == term && hv == base_vote,
                                Effect::PersistWalEntry { .. } | Effect::ApplyCommitted { .. } => true,
                                _ => false,
                            })
                        ) || (
                            final(state).volatile.vol_log == base_log
                            && final(state).volatile.spec_staged_leader_commit() == base_staged
                            && final(state).volatile.next_persist_id == mid_next_pid
                            && final(state).volatile.spec_pending_wal_writes() == base_wal
                            && (!hs_needed ==> spec_preserves_non_wal_sends(
                                base_sends,
                                old(state).volatile.spec_pending_wal_writes(),
                                final(state).volatile.spec_pending_sends(),
                            ))
                            && (final(state).volatile.commit_index == old(state).volatile.commit_index
                                || (leader_commit > old(state).volatile.commit_index
                                    && prev_durable
                                    && old(state).persisted.log.spec_hash_of(prev_idx) == Some(prev_hash)
                                    && final(state).volatile.commit_index == (if leader_commit < prev_idx { leader_commit } else { prev_idx })
                                    && final(state).volatile.commit_index > old(state).volatile.commit_index))
                            && (forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
                                base_sends.contains(final(state).volatile.spec_pending_sends()[k])
                                || (hs_needed && {
                                    let ps = final(state).volatile.spec_pending_sends()[k];
                                    ps.persist_id == hs_pid
                                    && ps.min_persisted_term == term
                                    && ps.to == from
                                    && match ps.msg {
                                        NetMsg::AppendResp { term: rt, success, match_idx, .. } =>
                                            rt == term && !success && match_idx == 0,
                                        _ => false,
                                    }
                                }))
                            && (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> match #[trigger] final(out).spec_effects()[k] {
                                Effect::PersistHardState { persist_id, term: ht, voted_for: hv } =>
                                    hs_needed && persist_id == hs_pid && ht == term && hv == base_vote,
                                Effect::ApplyCommitted { .. } => true,
                                Effect::NetSendControl { to, msg: m } =>
                                    !hs_needed && to == from && match m {
                                        NetMsg::AppendResp { term: rt, success, match_idx, .. } =>
                                            rt == term && !success && match_idx == 0,
                                        _ => false,
                                    },
                                _ => false,
                            })
                        )
                    ))
                },
            }
        },
))]
pub(crate) fn handle_net_append_req(
    state: &mut NodeState,
    from: NodeId,
    term: Term,
    prev_idx: LogIndex,
    prev_term: Term,
    prev_hash: crate::types::Digest,
    entry: Option<EntryMeta>,
    leader_commit: LogIndex,
    now: ClockInterval,
    out: &mut StepEffects,
) {
    if term < state.volatile.staged_term {
        // D-6 / Rule P1: never advertise an unpersisted staged_term on the wire.
        if state.persisted.term >= term {
            out.push(Effect::NetSendControl {
                to: from,
                msg: NetMsg::AppendResp {
                    term: state.persisted.term,
                    success: false,
                    match_idx: 0,
                    conflict_idx: 0,
                    conflict_term: 0,
                },
            });
        }
        return;
    }

    let term_changed = term > state.volatile.staged_term;
    // Bug 17: While running a canary PreVote (`pre_vote_bypass_stickiness == true`),
    // do NOT let the slow leader's same-term heartbeats abort our PreCandidate probe!
    if !term_changed
        && state.volatile.role == Role::PreCandidate
        && state.volatile.pre_vote_bypass_stickiness
    {
        return;
    }
    // D-4: Do NOT call `become_follower` (which resets vol_log = persisted.log) on a
    // same-term AppendReq while in `RecoveringHead`!
    if term_changed || !is_follower_or_recovering(state.volatile.role) {
        become_follower(state, term, from, now.earliest);
    } else {
        state.volatile.current_leader = from;
        state.volatile.last_leader_contact_tick = now.earliest;
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            assert(state.volatile.spec_pending_sends() =~= old(state).volatile.spec_pending_sends());
            assert(state.volatile.spec_pending_wal_writes() =~= old(state).volatile.spec_pending_wal_writes());
        }
        reset_election_deadline(state, now.earliest, 0);
    }

    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof_decl! {
        let ghost mid_sends = state.volatile.spec_pending_sends();
        let ghost mid_wal = state.volatile.spec_pending_wal_writes();
    }

    let hs_pid = if term_changed || state.persisted.term < state.volatile.staged_term {
        let pid = alloc_persist_id(state);
        out.push(Effect::PersistHardState {
            persist_id: pid,
            term: state.volatile.staged_term,
            voted_for: state.volatile.staged_voted_for,
        });
        pid
    } else {
        0
    };

    // Bug 8: Track highest uncapped `leader_commit` observed from valid leaders so
    // historical `LeaveJoint` entries applied during catch-up never trip `removal_latch`.
    if leader_commit > state.volatile.known_leader_commit {
        state.volatile.known_leader_commit = leader_commit;
    }
    let leader_commit = state
        .volatile
        .vol_log
        .commit_limit_for(state.cfg.self_id, leader_commit);
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        let became_f = term_changed || old(state).volatile.role != Role::Follower;
        let base_sends = if term_changed {
            Seq::<PendingSend>::empty()
        } else {
            old(state).volatile.spec_pending_sends()
        };
        let base_wal = if became_f {
            Seq::<PendingWalWrite>::empty()
        } else {
            old(state).volatile.spec_pending_wal_writes()
        };
        assert(mid_wal =~= base_wal);
        assert(state.volatile.spec_pending_sends() =~= mid_sends);
        assert(state.volatile.spec_pending_wal_writes() =~= mid_wal);
        assert forall|k: int| 0 <= k < state.volatile.spec_pending_sends_len() implies
            base_sends.contains(state.volatile.spec_pending_sends()[k]) by {
            assert(state.volatile.spec_pending_sends()[k] == mid_sends[k]);
        }
        assert forall|k: int| 0 <= k < state.volatile.spec_pending_wal_writes_len() implies
            state.volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64
            && 1 <= state.volatile.spec_pending_wal_writes()[k].persist_id < state.volatile.next_persist_id
            && (hs_pid == 0 || state.volatile.spec_pending_wal_writes()[k].persist_id != hs_pid) by {
            assert(state.volatile.spec_pending_wal_writes()[k] == mid_wal[k]);
        }
    }

    match entry {
        None => {
            handle_net_append_heartbeat(
                state,
                from,
                term,
                prev_idx,
                prev_term,
                prev_hash,
                leader_commit,
                hs_pid,
                out,
            );
        }
        Some(e) => {
            // The leader has every committed entry, so this replica no longer needs its doubtful
            // copies. Dropping them any earlier could drop the last good copy of an entry.
            state.volatile.vol_log.distrust_behind_lost_slots(term);
            // If `vol_log` has no damaged slot left, every repair is on its way to the disk. Then
            // the entries behind them are proven, and dropping them here would only lose them.
            if state.volatile.vol_log.has_any_faulty() {
                state.persisted.log.distrust_behind_lost_slots(term);
            }
            handle_net_append_entry(
                state,
                from,
                term,
                prev_idx,
                prev_term,
                prev_hash,
                e,
                leader_commit,
                hs_pid,
                now,
                out,
            );
        }
    }
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        let base_sends = if term_changed {
            Seq::<PendingSend>::empty()
        } else {
            old(state).volatile.spec_pending_sends()
        };
        if spec_preserves_non_wal_sends(mid_sends, mid_wal, state.volatile.spec_pending_sends()) {
            assert(spec_preserves_non_wal_sends(
                base_sends,
                old(state).volatile.spec_pending_wal_writes(),
                state.volatile.spec_pending_sends(),
            )) by {
                assert forall|ps: PendingSend|
                    #[trigger] base_sends.contains(ps)
                    && (forall|w: int| 0 <= w < old(state).volatile.spec_pending_wal_writes_len() ==>
                        old(state).volatile.spec_pending_wal_writes()[w].persist_id == 0
                        || old(state).volatile.spec_pending_wal_writes()[w].persist_id != ps.persist_id)
                    implies state.volatile.spec_pending_sends().contains(ps) by {
                    assert(mid_sends.contains(ps));
                    assert(forall|w: int| 0 <= w < mid_wal.len() ==>
                        mid_wal[w].persist_id == 0 || mid_wal[w].persist_id != ps.persist_id);
                }
            }
        }
        if let Some(e) = entry {
            let hs_needed = term_changed || old(state).persisted.term < term;
            let mid_next_pid: PersistId = if hs_needed {
                (old(state).volatile.next_persist_id + 1) as PersistId
            } else {
                old(state).volatile.next_persist_id
            };
            if spec_wal_stage_ok(
                mid_sends,
                mid_wal,
                mid_next_pid,
                state.volatile.spec_pending_sends(),
                state.volatile.spec_pending_wal_writes(),
                state.volatile.next_persist_id,
                from,
                term,
                hs_pid,
                e,
            ) {
                let wal_pid = choose|wal_pid: PersistId| spec_wal_stage_with_pid(
                    wal_pid,
                    mid_sends,
                    mid_wal,
                    mid_next_pid,
                    state.volatile.spec_pending_sends(),
                    state.volatile.spec_pending_wal_writes(),
                    state.volatile.next_persist_id,
                    from,
                    term,
                    hs_pid,
                    e,
                );
                assert forall|k: int| 0 <= k < state.volatile.spec_pending_sends().len() implies
                    base_sends.contains(state.volatile.spec_pending_sends()[k])
                    || state.volatile.spec_pending_sends()[k] == (PendingSend {
                        persist_id: wal_pid,
                        min_persisted_term: term,
                        to: from,
                        is_control: true,
                        msg: NetMsg::AppendResp {
                            term,
                            success: true,
                            match_idx: e.index,
                            conflict_idx: 0,
                            conflict_term: 0,
                        },
                    }) by {
                    if mid_sends.contains(state.volatile.spec_pending_sends()[k]) {
                        let j = choose|j: int| 0 <= j < mid_sends.len() && mid_sends[j] == state.volatile.spec_pending_sends()[k];
                        assert(base_sends.contains(mid_sends[j]));
                    }
                }
                assert(spec_wal_stage_with_pid(
                    wal_pid,
                    base_sends,
                    mid_wal,
                    mid_next_pid,
                    state.volatile.spec_pending_sends(),
                    state.volatile.spec_pending_wal_writes(),
                    state.volatile.next_persist_id,
                    from,
                    term,
                    hs_pid,
                    e,
                ));
            }
        }
    }
    // Note: HandleAppendReq trace is emitted at atomic PersistAck(Wal)
    // when AppendResp leaves, matching UnanimeBase.tla 1-to-1.
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(state).persisted.log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_anchor() == old(state).persisted.log.spec_anchor(),
        old(state).volatile.vol_log.spec_anchor().membership.voters_new.spec_bits() == 0u16,
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_voters().spec_contains(old(state).cfg.self_id),
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_members().spec_contains(old(state).cfg.self_id),
        old(state).volatile.role != Role::RecoveringHead,
        old(state).volatile.role != Role::PreCandidate,
        old(state).volatile.end_lease_committed_term == 0,
        forall|k: int| 0 <= k < MAX_PEERS as int ==> old(state).volatile.pending_departed_commit[k] == 0u64,
        old(state).volatile.dedup.spec_wf(),
        old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        1 <= old(state).volatile.next_persist_id < u64::MAX - 1,
        forall|k: int| 0 <= k < old(state).volatile.spec_pending_wal_writes_len() ==>
            old(state).volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64
            && 1 <= old(state).volatile.spec_pending_wal_writes()[k].persist_id < old(state).volatile.next_persist_id,
        old(out).spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.vol_log.spec_wave1_clean(),
        final(state).volatile.vol_log.spec_anchor() == old(state).volatile.vol_log.spec_anchor(),
        final(state).volatile.role != Role::RecoveringHead,
        final(state).volatile.role != Role::PreCandidate,
        final(state).volatile.removal_latch == old(state).volatile.removal_latch,
        final(state).volatile.end_lease_proposed_term == old(state).volatile.end_lease_proposed_term,
        final(state).volatile.end_lease_committed_term == old(state).volatile.end_lease_committed_term,
        final(state).volatile.observed_max_clock == old(state).volatile.observed_max_clock,
        old(state).volatile.ctrl_query.target_index == 0 ==> final(state).volatile.ctrl_query.target_index == 0,
        forall|k: int| 0 <= k < MAX_PEERS as int ==> final(state).volatile.pending_departed_commit[k] == 0u64,
        final(state).volatile.dedup.spec_wf(),
        final(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        final(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        old(state).volatile.next_persist_id <= final(state).volatile.next_persist_id <= old(state).volatile.next_persist_id + 1,
        forall|k: int| 0 <= k < final(state).volatile.spec_pending_wal_writes_len() ==>
            final(state).volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64
            && 1 <= final(state).volatile.spec_pending_wal_writes()[k].persist_id < final(state).volatile.next_persist_id,
        final(out).spec_wf(),
        old(out).spec_len() <= final(out).spec_len(),
        forall|k: int| 0 <= k < old(out).spec_len() ==> final(out).spec_effects()[k] == old(out).spec_effects()[k],
        if from == old(state).cfg.self_id {
            *final(state) == *old(state)
            && final(out).spec_effects() == old(out).spec_effects()
        } else if term > old(state).volatile.staged_term {
            let pid = old(state).volatile.next_persist_id;
            &&& final(state).volatile.next_persist_id == old(state).volatile.next_persist_id + 1
            &&& final(state).volatile.role == Role::Follower
            &&& final(state).volatile.staged_term == term
            &&& final(state).volatile.staged_voted_for == 0
            &&& final(state).volatile.vol_log == old(state).persisted.log
            &&& final(state).volatile.commit_index == old(state).volatile.commit_index
            &&& final(state).volatile.spec_staged_leader_commit() == old(state).volatile.commit_index
            &&& final(state).volatile.votes_granted == NodeSet::spec_empty()
            &&& final(state).volatile.spec_pending_sends_len() == 0
            &&& final(state).volatile.spec_pending_wal_writes_len() == 0
            &&& final(state).volatile.halted == old(state).volatile.halted
            &&& (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                final(state).volatile.peers[k].match_index == old(state).volatile.peers[k].match_index)
            &&& (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==>
                (#[trigger] final(out).spec_effects()[k]) == (Effect::PersistHardState {
                    persist_id: pid,
                    term,
                    voted_for: 0,
                }))
        } else if old(state).volatile.role == Role::Leader
            && term == old(state).volatile.staged_term
            && NodeSet::spec_valid_id(from)
            && success
        {
            let fi = (from - 1) as int;
            let new_m = if match_idx > old(state).volatile.peers[fi].match_index {
                match_idx
            } else {
                old(state).volatile.peers[fi].match_index
            };
            &&& final(state).volatile.next_persist_id == old(state).volatile.next_persist_id
            &&& final(state).volatile.spec_pending_wal_writes() == old(state).volatile.spec_pending_wal_writes()
            &&& final(state).volatile.role == Role::Leader
            &&& final(state).volatile.staged_term == old(state).volatile.staged_term
            &&& final(state).volatile.staged_voted_for == old(state).volatile.staged_voted_for
            &&& final(state).volatile.vol_log == old(state).volatile.vol_log
            &&& final(state).volatile.spec_staged_leader_commit() == old(state).volatile.spec_staged_leader_commit()
            &&& final(state).volatile.votes_granted == old(state).volatile.votes_granted
            &&& final(state).volatile.spec_pending_sends() == old(state).volatile.spec_pending_sends()
            &&& final(state).volatile.halted == old(state).volatile.halted
            &&& final(state).volatile.peers[fi].match_index == new_m
            &&& (forall|k: int| 0 <= k < MAX_PEERS as int && k != fi ==>
                final(state).volatile.peers[k].match_index == old(state).volatile.peers[k].match_index)
            &&& final(state).volatile.commit_index >= old(state).volatile.commit_index
            &&& (final(state).volatile.commit_index > old(state).volatile.commit_index ==> ({
                let nc = final(state).volatile.commit_index;
                let voters = old(state).volatile.vol_log.spec_anchor().membership.voters_old;
                &&& 1 <= nc as int <= old(state).volatile.vol_log.spec_len()
                &&& old(state).volatile.vol_log.spec_entries()[nc as int - 1].term == old(state).volatile.staged_term
                &&& (exists|rep: NodeSet|
                    old(state).volatile.vol_log.spec_anchor().membership.spec_is_quorum(rep)
                    && (forall|id: NodeId| #[trigger] rep.spec_contains(id) ==>
                        voters.spec_contains(id) && final(state).volatile.peers[(id - 1) as int].match_index >= nc))
                &&& match old(state).cfg.clock_mode {
                    ClockMode::BoundedUncertainty =>
                        forall|k: int| 0 <= k < old(state).volatile.vol_log.spec_len()
                            && old(state).volatile.vol_log.spec_entries()[k].term < old(state).volatile.staged_term ==>
                                (old(state).volatile.vol_log.spec_entries()[k].ts.latest as int) + (old(state).cfg.lease_delta as int) < now.earliest as int,
                    ClockMode::LocalMonotonic =>
                        forall|k: int| 0 <= k < old(state).volatile.vol_log.spec_len()
                            && old(state).volatile.vol_log.spec_entries()[k].term < old(state).volatile.staged_term ==>
                                (old(state).volatile.vol_log.spec_local_ts()[k] as int) + (old(state).cfg.lease_delta as int) < now.earliest as int,
                }
            }))
            &&& (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==>
                (#[trigger] final(out).spec_effects()[k]) is ApplyCommitted)
        } else {
            final(state).volatile.next_persist_id == old(state).volatile.next_persist_id
            && final(state).volatile.spec_pending_wal_writes() == old(state).volatile.spec_pending_wal_writes()
            && final(state).volatile.role == old(state).volatile.role
            && final(state).volatile.staged_term == old(state).volatile.staged_term
            && final(state).volatile.staged_voted_for == old(state).volatile.staged_voted_for
            && final(state).volatile.vol_log == old(state).volatile.vol_log
            && final(state).volatile.commit_index == old(state).volatile.commit_index
            && final(state).volatile.spec_staged_leader_commit() == old(state).volatile.spec_staged_leader_commit()
            && final(state).volatile.votes_granted == old(state).volatile.votes_granted
            && final(state).volatile.spec_pending_sends() == old(state).volatile.spec_pending_sends()
            && final(state).volatile.halted == old(state).volatile.halted
            && (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                final(state).volatile.peers[k].match_index == old(state).volatile.peers[k].match_index)
            && final(out).spec_effects() == old(out).spec_effects()
        },
))]
pub(crate) fn handle_net_append_resp(
    state: &mut NodeState,
    from: NodeId,
    term: Term,
    success: bool,
    match_idx: LogIndex,
    conflict_idx: LogIndex,
    conflict_term: Term,
    now: ClockInterval,
    out: &mut StepEffects,
) {
    // Rule P2 defense-in-depth: ignore self-addressed AppendResp inside the kernel itself
    // so a misbehaving transport can never overwrite `peers[self_id - 1].match_index` or
    // trigger a spurious higher-term step-down from a loopback packet.
    if from == state.cfg.self_id {
        return;
    }
    if term > state.volatile.staged_term {
        // Versions before 0.1.7 answer an offered snapshot. In a newer term, a damaged replica could
        // not prove any more what it lost. If that term still has a leader, it will tell it.
        if state.volatile.role != Role::Leader && state.persisted.log.has_any_faulty() {
            return;
        }
        become_follower(state, term, 0, now.earliest);
        let pid = alloc_persist_id(state);
        out.push(Effect::PersistHardState {
            persist_id: pid,
            term: state.volatile.staged_term,
            voted_for: state.volatile.staged_voted_for,
        });
        return;
    }
    if state.volatile.role != Role::Leader || term != state.volatile.staged_term {
        return;
    }
    if !NodeSet::valid_id(from) {
        return;
    }
    let peer_idx = (from - 1) as usize;
    let log = &state.volatile.vol_log;
    let committed = log.membership_at(state.volatile.commit_index);
    let joining_voter = bool_and(
        log.latest_membership().all_voters().contains(from),
        !committed.all_members().contains(from),
    );
    let p = &mut state.volatile.peers[peer_idx];
    p.last_ack_tick = now.earliest;
    if success {
        p.probing = false;
        let old_match = p.match_index;
        let advanced = match_idx > old_match;
        if advanced {
            p.match_index = match_idx;
            let acked = match_idx.saturating_sub(old_match);
            let dec = if acked > (p.inflight_msgs as u64) {
                p.inflight_msgs
            } else {
                acked as u16
            };
            p.inflight_msgs = p.inflight_msgs.saturating_sub(dec);
        }
        let min_next = match_idx.saturating_add(1);
        if p.next_index < min_next {
            p.next_index = min_next;
        }
        if p.match_index.saturating_add(1) >= p.next_index {
            p.inflight_msgs = 0;
            p.inflight_bytes = 0;
        } else if p.inflight_msgs == 0 {
            p.inflight_bytes = 0;
        }
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            assert(state.volatile.spec_pending_sends() =~= old(state).volatile.spec_pending_sends());
            assert(state.volatile.spec_pending_wal_writes() =~= old(state).volatile.spec_pending_wal_writes());
        }
        #[cfg(feature = "trace")]
        if advanced {
            out.push_trace(make_trace(
                state,
                "HandleAppendResp",
                from as u64,
                match_idx,
            ));
        }
        try_advance_commit_and_apply(state, now, out);
    } else {
        p.probing = true;
        p.inflight_msgs = 0;
        p.inflight_bytes = 0;
        let anchor_idx = state.volatile.vol_log.anchor.index;
        let anchor_term = state.volatile.vol_log.anchor.term;
        let back = if conflict_idx == 0 {
            1
        } else if conflict_idx == anchor_idx && conflict_term == anchor_term {
            // P1-1: follower already matches at our compacted anchor; advance to anchor+1
            // instead of looping forever on InstallSnapshot(anchor)!
            conflict_idx.saturating_add(1)
        } else if bool_and(joining_voter, conflict_idx == p.match_index)
            && bool_and(anchor_idx > 0, anchor_idx < conflict_idx)
            && p.next_index == conflict_idx.saturating_add(1)
        {
            // It has every entry before the one that it rejected, so its log is full. If an older
            // change left it out, it cannot compact past that change, and only a snapshot makes
            // room for the entry that commits the change that adds it.
            anchor_idx
        } else if conflict_idx > anchor_idx
            && conflict_idx < p.next_index
            && opt_u64_eq_val(state.volatile.vol_log.term_of(conflict_idx), conflict_term)
        {
            let next_after = conflict_idx.saturating_add(1);
            if next_after < p.next_index {
                next_after
            } else {
                conflict_idx
            }
        } else if conflict_idx < p.next_index {
            conflict_idx
        } else {
            p.next_index.saturating_sub(1).max(1)
        };
        p.next_index = back;
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            assert(state.volatile.spec_pending_sends() =~= old(state).volatile.spec_pending_sends());
            assert(state.volatile.spec_pending_wal_writes() =~= old(state).volatile.spec_pending_wal_writes());
        }
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(state).persisted.log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_anchor() == old(state).persisted.log.spec_anchor(),
        old(state).volatile.vol_log.spec_anchor().membership.voters_new.spec_bits() == 0u16,
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_voters().spec_contains(old(state).cfg.self_id),
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_members().spec_contains(old(state).cfg.self_id),
        old(state).volatile.role != Role::RecoveringHead,
        old(state).volatile.role != Role::PreCandidate,
        old(state).volatile.halted is None,
        old(state).volatile.end_lease_committed_term == 0,
        forall|k: int| 0 <= k < MAX_PEERS as int ==> old(state).volatile.pending_departed_commit[k] == 0u64,
        old(state).volatile.dedup.spec_wf(),
        old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        1 <= old(state).volatile.next_persist_id < u64::MAX - 1,
        forall|k: int| 0 <= k < old(state).volatile.spec_pending_wal_writes_len() ==>
            old(state).volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64
            && 1 <= old(state).volatile.spec_pending_wal_writes()[k].persist_id < old(state).volatile.next_persist_id,
        old(out).spec_wf(),
        match msg {
            NetMsg::VoteReq { .. } => true,
            NetMsg::VoteResp { .. } => true,
            NetMsg::AppendReq { entry, .. } => match entry {
                None => true,
                Some(e) => matches!(e.kind, EntryKind::Data | EntryKind::NoOp),
            },
            NetMsg::AppendResp { .. } => true,
            _ => false,
        },
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.vol_log.spec_wave1_clean(),
        final(state).volatile.vol_log.spec_anchor() == old(state).volatile.vol_log.spec_anchor(),
        final(state).volatile.role != Role::RecoveringHead,
        final(state).volatile.role != Role::PreCandidate,
        final(state).volatile.removal_latch == old(state).volatile.removal_latch,
        final(state).volatile.end_lease_proposed_term == old(state).volatile.end_lease_proposed_term,
        final(state).volatile.end_lease_committed_term == old(state).volatile.end_lease_committed_term,
        forall|k: int| 0 <= k < MAX_PEERS as int ==> final(state).volatile.pending_departed_commit[k] == 0u64,
        final(state).volatile.dedup.spec_wf(),
        final(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        final(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        old(state).volatile.next_persist_id <= final(state).volatile.next_persist_id <= old(state).volatile.next_persist_id + 2,
        forall|k: int| 0 <= k < final(state).volatile.spec_pending_wal_writes_len() ==>
            final(state).volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64
            && 1 <= final(state).volatile.spec_pending_wal_writes()[k].persist_id < final(state).volatile.next_persist_id,
        final(out).spec_wf(),
        old(out).spec_len() <= final(out).spec_len(),
        forall|k: int| 0 <= k < old(out).spec_len() ==> final(out).spec_effects()[k] == old(out).spec_effects()[k],
        // 1. VoteReq
        match msg {
            NetMsg::VoteReq { term, last_log_term, last_log_idx, force_transfer } => {
                let leader_fresh = old(state).volatile.role == Role::Leader
                    || (old(state).volatile.current_leader != 0
                        && old(state).volatile.current_leader != from
                        && (if now.earliest >= old(state).volatile.last_leader_contact_tick {
                            (now.earliest - old(state).volatile.last_leader_contact_tick) as u64
                        } else {
                            0u64
                        }) < old(state).cfg.detect_ticks);
                let early_reject = old(state).volatile.removal_latch
                    || (!force_transfer && leader_fresh)
                    || term < old(state).volatile.staged_term;
                if early_reject {
                    *final(state) == *old(state)
                    && (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==>
                        !old(state).volatile.removal_latch
                        && old(state).persisted.term >= term
                        && match #[trigger] final(out).spec_effects()[k] {
                            Effect::NetSendControl { to, msg: m } =>
                                to == from
                                && m == (NetMsg::VoteResp {
                                    term: old(state).persisted.term,
                                    granted: false,
                                    voter_clock: old(state).volatile.observed_max_clock,
                                }),
                            _ => false,
                        })
                } else {
                    let term_changed = term > old(state).volatile.staged_term;
                    let base_vote: NodeId = if term_changed { 0 } else { old(state).volatile.staged_voted_for };
                    let granted = (base_vote == 0 || base_vote == from)
                        && crate::reflex_spec::log_at_least_as_up_to_date(
                            last_log_term as nat,
                            last_log_idx as nat,
                            old(state).persisted.log.spec_last_term() as nat,
                            old(state).persisted.log.spec_last_index() as nat,
                        );
                    let new_vote: NodeId = if granted { from } else { base_vote };
                    let pid = old(state).volatile.next_persist_id;
                    let resp = NetMsg::VoteResp {
                        term,
                        granted,
                        voter_clock: old(state).volatile.observed_max_clock,
                    };
                    let base_sends = if term_changed { Seq::<PendingSend>::empty() } else { old(state).volatile.spec_pending_sends() };
                    &&& final(state).volatile.role == (if term_changed { Role::Follower } else { old(state).volatile.role })
                    &&& final(state).volatile.staged_term == term
                    &&& final(state).volatile.staged_voted_for == new_vote
                    &&& final(state).volatile.vol_log == (if term_changed { old(state).persisted.log } else { old(state).volatile.vol_log })
                    &&& final(state).volatile.commit_index == old(state).volatile.commit_index
                    &&& final(state).volatile.spec_staged_leader_commit() == (if term_changed { old(state).volatile.commit_index } else { old(state).volatile.spec_staged_leader_commit() })
                    &&& final(state).volatile.votes_granted == (if term_changed { NodeSet::spec_empty() } else { old(state).volatile.votes_granted })
                    &&& final(state).volatile.halted == old(state).volatile.halted
                    &&& (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                        final(state).volatile.peers[k].match_index == old(state).volatile.peers[k].match_index)
                    &&& (forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
                        base_sends.contains(final(state).volatile.spec_pending_sends()[k])
                        || final(state).volatile.spec_pending_sends()[k] == (PendingSend {
                            persist_id: pid,
                            min_persisted_term: term,
                            to: from,
                            is_control: true,
                            msg: resp,
                        }))
                    &&& (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==>
                        (#[trigger] final(out).spec_effects()[k]) == (Effect::PersistHardState {
                            persist_id: pid,
                            term,
                            voted_for: new_vote,
                        }))
                }
            },
            // 2. VoteResp
            NetMsg::VoteResp { term, granted, .. } => {
                if term > old(state).volatile.staged_term {
                    let pid = old(state).volatile.next_persist_id;
                    &&& final(state).volatile.role == Role::Follower
                    &&& final(state).volatile.staged_term == term
                    &&& final(state).volatile.staged_voted_for == 0
                    &&& final(state).volatile.vol_log == old(state).persisted.log
                    &&& final(state).volatile.commit_index == old(state).volatile.commit_index
                    &&& final(state).volatile.spec_staged_leader_commit() == old(state).volatile.commit_index
                    &&& final(state).volatile.votes_granted == NodeSet::spec_empty()
                    &&& final(state).volatile.spec_pending_sends_len() == 0
                    &&& final(state).volatile.spec_pending_wal_writes_len() == 0
                    &&& final(state).volatile.halted == old(state).volatile.halted
                    &&& (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                        final(state).volatile.peers[k].match_index == old(state).volatile.peers[k].match_index)
                    &&& (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==>
                        (#[trigger] final(out).spec_effects()[k]) == (Effect::PersistHardState {
                            persist_id: pid,
                            term,
                            voted_for: 0,
                        }))
                } else if old(state).volatile.role == Role::Candidate && term == old(state).volatile.staged_term && granted {
                    let new_votes = old(state).volatile.votes_granted.spec_insert(from);
                    let promote = old(state).volatile.vol_log.spec_anchor().membership.spec_is_quorum(new_votes)
                        && old(state).persisted.term == old(state).volatile.staged_term;
                    &&& final(state).volatile.staged_term == old(state).volatile.staged_term
                    &&& final(state).volatile.staged_voted_for == old(state).volatile.staged_voted_for
                    &&& final(state).volatile.votes_granted == new_votes
                    &&& final(state).volatile.commit_index == old(state).volatile.commit_index
                    &&& final(state).volatile.halted == old(state).volatile.halted
                    &&& (!promote ==> (
                        final(state).volatile.role == Role::Candidate
                        && final(state).volatile.vol_log == old(state).volatile.vol_log
                        && final(state).volatile.spec_staged_leader_commit() == old(state).volatile.spec_staged_leader_commit()
                        && final(state).volatile.spec_pending_sends() == old(state).volatile.spec_pending_sends()
                        && (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                            final(state).volatile.peers[k].match_index == old(state).volatile.peers[k].match_index)
                        && final(out).spec_effects() == old(out).spec_effects()
                    ))
                    &&& (promote ==> (
                        final(state).volatile.role == Role::Leader
                        && final(state).volatile.vol_log == old(state).persisted.log
                        && final(state).volatile.spec_staged_leader_commit() == old(state).volatile.commit_index
                        && final(state).volatile.spec_pending_wal_writes_len() == 0
                        && (forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
                            old(state).volatile.spec_pending_sends().contains(final(state).volatile.spec_pending_sends()[k]))
                        && (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                            final(state).volatile.peers[k].match_index == (if k + 1 == old(state).cfg.self_id as int {
                                old(state).persisted.log.spec_last_index()
                            } else {
                                0u64
                            }))
                        && (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> match #[trigger] final(out).spec_effects()[k] {
                            Effect::NetSendControl { to, msg: m } =>
                                to != old(state).cfg.self_id
                                && old(state).persisted.log.spec_anchor().membership.spec_all_members().spec_contains(to)
                                && m == (NetMsg::AppendReq {
                                    term: old(state).volatile.staged_term,
                                    prev_idx: old(state).persisted.log.spec_last_index(),
                                    prev_term: old(state).persisted.log.spec_last_term(),
                                    prev_hash: old(state).persisted.log.spec_last_hash(),
                                    entry: None,
                                    leader_commit: old(state).volatile.commit_index,
                                }),
                            _ => false,
                        })
                    ))
                } else {
                    final(state).volatile.role == old(state).volatile.role
                    && final(state).volatile.staged_term == old(state).volatile.staged_term
                    && final(state).volatile.staged_voted_for == old(state).volatile.staged_voted_for
                    && final(state).volatile.vol_log == old(state).volatile.vol_log
                    && final(state).volatile.commit_index == old(state).volatile.commit_index
                    && final(state).volatile.spec_staged_leader_commit() == old(state).volatile.spec_staged_leader_commit()
                    && final(state).volatile.votes_granted == old(state).volatile.votes_granted
                    && final(state).volatile.spec_pending_sends() == old(state).volatile.spec_pending_sends()
                    && final(state).volatile.halted == old(state).volatile.halted
                    && (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                        final(state).volatile.peers[k].match_index == old(state).volatile.peers[k].match_index)
                    && final(out).spec_effects() == old(out).spec_effects()
                }
            },
            // 3. AppendReq (Heartbeat or Entry)
            NetMsg::AppendReq { term, prev_idx, prev_term, prev_hash, entry, leader_commit } => {
                if term < old(state).volatile.staged_term {
                    *final(state) == *old(state)
                    && (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==>
                        old(state).persisted.term >= term
                        && match #[trigger] final(out).spec_effects()[k] {
                            Effect::NetSendControl { to, msg: m } =>
                                to == from
                                && m == (NetMsg::AppendResp {
                                    term: old(state).persisted.term,
                                    success: false,
                                    match_idx: 0,
                                    conflict_idx: 0,
                                    conflict_term: 0,
                                }),
                            _ => false,
                        })
                } else {
                    let term_changed = term > old(state).volatile.staged_term;
                    let became_f = term_changed || old(state).volatile.role != Role::Follower;
                    let base_log = if became_f { old(state).persisted.log } else { old(state).volatile.vol_log };
                    let base_vote: NodeId = if term_changed { 0 } else { old(state).volatile.staged_voted_for };
                    let base_votes = if became_f { NodeSet::spec_empty() } else { old(state).volatile.votes_granted };
                    let base_staged = if became_f { old(state).volatile.commit_index } else { old(state).volatile.spec_staged_leader_commit() };
                    let base_sends = if term_changed { Seq::<PendingSend>::empty() } else { old(state).volatile.spec_pending_sends() };
                    let hs_needed = term_changed || old(state).persisted.term < term;
                    let hs_pid = if hs_needed { old(state).volatile.next_persist_id } else { 0u64 };
                    &&& final(state).volatile.role == Role::Follower
                    &&& final(state).volatile.staged_term == term
                    &&& final(state).volatile.staged_voted_for == base_vote
                    &&& final(state).volatile.votes_granted == base_votes
                    &&& (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                        final(state).volatile.peers[k].match_index == old(state).volatile.peers[k].match_index)
                    &&& match entry {
                        None => {
                            let prev_ok = prev_idx <= old(state).persisted.log.spec_last_index()
                                && old(state).persisted.log.spec_term_of(prev_idx) == Some(prev_term)
                                && old(state).persisted.log.spec_hash_of(prev_idx) == Some(prev_hash);
                            let new_c = if prev_ok && leader_commit > old(state).volatile.commit_index {
                                let c_cap = if leader_commit < prev_idx { leader_commit } else { prev_idx };
                                if c_cap > old(state).volatile.commit_index { c_cap } else { old(state).volatile.commit_index }
                            } else {
                                old(state).volatile.commit_index
                            };
                            &&& final(state).volatile.vol_log == base_log
                            &&& final(state).volatile.commit_index == new_c
                            &&& final(state).volatile.spec_staged_leader_commit() == base_staged
                            &&& final(state).volatile.halted == old(state).volatile.halted
                            &&& (forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
                                base_sends.contains(final(state).volatile.spec_pending_sends()[k])
                                || (hs_needed && {
                                    let ps = final(state).volatile.spec_pending_sends()[k];
                                    ps.persist_id == hs_pid
                                    && ps.min_persisted_term == term
                                    && ps.to == from
                                    && match ps.msg {
                                        NetMsg::AppendResp { term: rt, success, match_idx, .. } =>
                                            rt == term
                                            && success == prev_ok
                                            && match_idx == (if prev_ok { prev_idx } else { 0u64 }),
                                        _ => false,
                                    }
                                }))
                            &&& (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> match #[trigger] final(out).spec_effects()[k] {
                                Effect::PersistHardState { persist_id, term: ht, voted_for: hv } =>
                                    hs_needed && persist_id == hs_pid && ht == term && hv == base_vote,
                                Effect::ApplyCommitted { .. } => true,
                                Effect::NetSendControl { to, msg: m } =>
                                    !hs_needed
                                    && to == from
                                    && match m {
                                        NetMsg::AppendResp { term: rt, success, match_idx, .. } =>
                                            rt == term
                                            && success == prev_ok
                                            && match_idx == (if prev_ok { prev_idx } else { 0u64 }),
                                        _ => false,
                                    },
                                _ => false,
                            })
                        },
                        Some(e) => {
                            let prev_ok = e.index == prev_idx + 1
                                && (prev_idx == 0 || (prev_idx as int <= base_log.spec_len() && base_log.spec_entries()[prev_idx as int - 1].term == prev_term));
                            let prev_durable = prev_idx <= old(state).persisted.log.spec_last_index()
                                && old(state).persisted.log.spec_term_of(prev_idx) == Some(prev_term);
                            let already_matches = e.index == prev_idx + 1
                                && (e.index as int) <= base_log.spec_len()
                                && base_log.spec_entries()[prev_idx as int].term == e.term;
                            // Four clean outcomes:
                            // (a) Fast-durable duplicate
                            // (b) Accepted & staged for WAL
                            // (c) Rejected (PrevMismatch / WindowFull / backpressure)
                            // (d) HashChainBroken (halted, no NetSend)
                            (final(state).volatile.halted != old(state).volatile.halted ==> (
                                final(state).volatile.vol_log == base_log
                                && final(state).volatile.commit_index == old(state).volatile.commit_index
                                && final(state).volatile.spec_staged_leader_commit() == base_staged
                                && (forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
                                    base_sends.contains(final(state).volatile.spec_pending_sends()[k]))
                                && (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> match #[trigger] final(out).spec_effects()[k] {
                                    Effect::PersistHardState { persist_id, term: ht, voted_for: hv } =>
                                        hs_needed && persist_id == hs_pid && ht == term && hv == base_vote,
                                    Effect::SafeHalt { .. } => true,
                                    _ => false,
                                })
                            ))
                            && (final(state).volatile.halted == old(state).volatile.halted ==> (
                                (
                                    // Case (a): Fast-durable duplicate
                                    prev_ok
                                    && already_matches
                                    && (e.index as int) <= old(state).persisted.log.spec_len()
                                    && old(state).persisted.log.spec_term_of(e.index) == Some(e.term)
                                    && old(state).persisted.log.spec_hash_of(e.index) == Some(e.entry_hash)
                                    && final(state).volatile.vol_log == base_log
                                    && final(state).volatile.spec_staged_leader_commit() == base_staged
                                    && final(state).volatile.commit_index == (if leader_commit > old(state).volatile.commit_index {
                                        let nc = if leader_commit < e.index { leader_commit } else { e.index };
                                        if nc > old(state).volatile.commit_index { nc } else { old(state).volatile.commit_index }
                                    } else {
                                        old(state).volatile.commit_index
                                    })
                                    && (forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
                                        base_sends.contains(final(state).volatile.spec_pending_sends()[k])
                                        || (hs_needed && final(state).volatile.spec_pending_sends()[k] == (PendingSend {
                                            persist_id: hs_pid,
                                            min_persisted_term: term,
                                            to: from,
                                            is_control: true,
                                            msg: NetMsg::AppendResp {
                                                term,
                                                success: true,
                                                match_idx: e.index,
                                                conflict_idx: 0,
                                                conflict_term: 0,
                                            },
                                        })))
                                    && (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> match #[trigger] final(out).spec_effects()[k] {
                                        Effect::PersistHardState { persist_id, term: ht, voted_for: hv } =>
                                            hs_needed && persist_id == hs_pid && ht == term && hv == base_vote,
                                        Effect::ApplyCommitted { .. } => true,
                                        Effect::NetSendControl { to, msg: m } =>
                                            !hs_needed && to == from && m == (NetMsg::AppendResp {
                                                term,
                                                success: true,
                                                match_idx: e.index,
                                                conflict_idx: 0,
                                                conflict_term: 0,
                                            }),
                                        _ => false,
                                    })
                                ) || (
                                    // Case (b): Accepted & queued behind WAL (zero NetSend emitted now!)
                                    prev_ok
                                    && final(state).volatile.vol_log.spec_abs_log() == (if already_matches {
                                        base_log.spec_abs_log()
                                    } else {
                                        base_log.spec_abs_log().take(prev_idx as int).push(LogWindow::spec_abs_entry(e))
                                    })
                                    && final(state).volatile.commit_index == (if leader_commit > old(state).volatile.commit_index && prev_durable {
                                        let nc = if leader_commit < prev_idx { leader_commit } else { prev_idx };
                                        if nc > old(state).volatile.commit_index { nc } else { old(state).volatile.commit_index }
                                    } else {
                                        old(state).volatile.commit_index
                                    })
                                    && final(state).volatile.spec_staged_leader_commit() == (if leader_commit > old(state).volatile.commit_index {
                                        let sc = if leader_commit < e.index { leader_commit } else { e.index };
                                        if sc > base_staged { sc } else { base_staged }
                                    } else {
                                        base_staged
                                    })
                                    && (forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
                                        base_sends.contains(final(state).volatile.spec_pending_sends()[k])
                                        || {
                                            let ps = final(state).volatile.spec_pending_sends()[k];
                                            ps.persist_id != 0
                                            && ps.persist_id != hs_pid
                                            && ps.min_persisted_term == term
                                            && ps.to == from
                                            && ps.msg == (NetMsg::AppendResp {
                                                term,
                                                success: true,
                                                match_idx: e.index,
                                                conflict_idx: 0,
                                                conflict_term: 0,
                                            })
                                        })
                                    && (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> match #[trigger] final(out).spec_effects()[k] {
                                        Effect::PersistHardState { persist_id, term: ht, voted_for: hv } =>
                                            hs_needed && persist_id == hs_pid && ht == term && hv == base_vote,
                                        Effect::PersistWalEntry { .. } | Effect::ApplyCommitted { .. } => true,
                                        _ => false,
                                    })
                                ) || (
                                    // Case (c): Rejected (PrevMismatch, WindowFull, or WAL queue full)
                                    final(state).volatile.vol_log == base_log
                                    && final(state).volatile.spec_staged_leader_commit() == base_staged
                                    && (final(state).volatile.commit_index == old(state).volatile.commit_index
                                        || (leader_commit > old(state).volatile.commit_index
                                            && prev_durable
                                            && old(state).persisted.log.spec_hash_of(prev_idx) == Some(prev_hash)
                                            && final(state).volatile.commit_index == (if leader_commit < prev_idx { leader_commit } else { prev_idx })
                                            && final(state).volatile.commit_index > old(state).volatile.commit_index))
                                    && (forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
                                        base_sends.contains(final(state).volatile.spec_pending_sends()[k])
                                        || (hs_needed && {
                                            let ps = final(state).volatile.spec_pending_sends()[k];
                                            ps.persist_id == hs_pid
                                            && ps.min_persisted_term == term
                                            && ps.to == from
                                            && match ps.msg {
                                                NetMsg::AppendResp { term: rt, success, match_idx, .. } =>
                                                    rt == term && !success && match_idx == 0,
                                                _ => false,
                                            }
                                        }))
                                    && (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> match #[trigger] final(out).spec_effects()[k] {
                                        Effect::PersistHardState { persist_id, term: ht, voted_for: hv } =>
                                            hs_needed && persist_id == hs_pid && ht == term && hv == base_vote,
                                        Effect::ApplyCommitted { .. } => true,
                                        Effect::NetSendControl { to, msg: m } =>
                                            !hs_needed && to == from && match m {
                                                NetMsg::AppendResp { term: rt, success, match_idx, .. } =>
                                                    rt == term && !success && match_idx == 0,
                                                _ => false,
                                            },
                                        _ => false,
                                    })
                                )
                            ))
                        },
                    }
                }
            },
            // 4. AppendResp
            NetMsg::AppendResp { term, success, match_idx, .. } => {
                if from == old(state).cfg.self_id {
                    *final(state) == *old(state)
                    && final(out).spec_effects() == old(out).spec_effects()
                } else if term > old(state).volatile.staged_term {
                    let pid = old(state).volatile.next_persist_id;
                    &&& final(state).volatile.role == Role::Follower
                    &&& final(state).volatile.staged_term == term
                    &&& final(state).volatile.staged_voted_for == 0
                    &&& final(state).volatile.vol_log == old(state).persisted.log
                    &&& final(state).volatile.commit_index == old(state).volatile.commit_index
                    &&& final(state).volatile.spec_staged_leader_commit() == old(state).volatile.commit_index
                    &&& final(state).volatile.votes_granted == NodeSet::spec_empty()
                    &&& final(state).volatile.spec_pending_sends_len() == 0
                    &&& final(state).volatile.spec_pending_wal_writes_len() == 0
                    &&& final(state).volatile.halted == old(state).volatile.halted
                    &&& (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                        final(state).volatile.peers[k].match_index == old(state).volatile.peers[k].match_index)
                    &&& (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==>
                        (#[trigger] final(out).spec_effects()[k]) == (Effect::PersistHardState {
                            persist_id: pid,
                            term,
                            voted_for: 0,
                        }))
                } else if old(state).volatile.role == Role::Leader
                    && term == old(state).volatile.staged_term
                    && NodeSet::spec_valid_id(from)
                    && success
                {
                    let fi = (from - 1) as int;
                    let new_m = if match_idx > old(state).volatile.peers[fi].match_index {
                        match_idx
                    } else {
                        old(state).volatile.peers[fi].match_index
                    };
                    &&& final(state).volatile.role == Role::Leader
                    &&& final(state).volatile.staged_term == old(state).volatile.staged_term
                    &&& final(state).volatile.staged_voted_for == old(state).volatile.staged_voted_for
                    &&& final(state).volatile.vol_log == old(state).volatile.vol_log
                    &&& final(state).volatile.spec_staged_leader_commit() == old(state).volatile.spec_staged_leader_commit()
                    &&& final(state).volatile.votes_granted == old(state).volatile.votes_granted
                    &&& final(state).volatile.spec_pending_sends() == old(state).volatile.spec_pending_sends()
                    &&& final(state).volatile.halted == old(state).volatile.halted
                    &&& final(state).volatile.peers[fi].match_index == new_m
                    &&& (forall|k: int| 0 <= k < MAX_PEERS as int && k != fi ==>
                        final(state).volatile.peers[k].match_index == old(state).volatile.peers[k].match_index)
                    &&& final(state).volatile.commit_index >= old(state).volatile.commit_index
                    &&& (final(state).volatile.commit_index > old(state).volatile.commit_index ==> ({
                        let nc = final(state).volatile.commit_index;
                        let voters = old(state).volatile.vol_log.spec_anchor().membership.voters_old;
                        &&& 1 <= nc as int <= old(state).volatile.vol_log.spec_len()
                        &&& old(state).volatile.vol_log.spec_entries()[nc as int - 1].term == old(state).volatile.staged_term
                        &&& (exists|rep: NodeSet|
                            old(state).volatile.vol_log.spec_anchor().membership.spec_is_quorum(rep)
                            && (forall|id: NodeId| #[trigger] rep.spec_contains(id) ==>
                                voters.spec_contains(id) && final(state).volatile.peers[(id - 1) as int].match_index >= nc))
                        &&& match old(state).cfg.clock_mode {
                            ClockMode::BoundedUncertainty =>
                                forall|k: int| 0 <= k < old(state).volatile.vol_log.spec_len()
                                    && old(state).volatile.vol_log.spec_entries()[k].term < old(state).volatile.staged_term ==>
                                        (old(state).volatile.vol_log.spec_entries()[k].ts.latest as int) + (old(state).cfg.lease_delta as int) < now.earliest as int,
                            ClockMode::LocalMonotonic =>
                                forall|k: int| 0 <= k < old(state).volatile.vol_log.spec_len()
                                    && old(state).volatile.vol_log.spec_entries()[k].term < old(state).volatile.staged_term ==>
                                        (old(state).volatile.vol_log.spec_local_ts()[k] as int) + (old(state).cfg.lease_delta as int) < now.earliest as int,
                        }
                    }))
                    &&& (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==>
                        (#[trigger] final(out).spec_effects()[k]) is ApplyCommitted)
                } else {
                    final(state).volatile.role == old(state).volatile.role
                    && final(state).volatile.staged_term == old(state).volatile.staged_term
                    && final(state).volatile.staged_voted_for == old(state).volatile.staged_voted_for
                    && final(state).volatile.vol_log == old(state).volatile.vol_log
                    && final(state).volatile.commit_index == old(state).volatile.commit_index
                    && final(state).volatile.spec_staged_leader_commit() == old(state).volatile.spec_staged_leader_commit()
                    && final(state).volatile.votes_granted == old(state).volatile.votes_granted
                    && final(state).volatile.spec_pending_sends() == old(state).volatile.spec_pending_sends()
                    && final(state).volatile.halted == old(state).volatile.halted
                    && (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                        final(state).volatile.peers[k].match_index == old(state).volatile.peers[k].match_index)
                    && final(out).spec_effects() == old(out).spec_effects()
                }
            },
            _ => true,
        },
))]
pub(crate) fn handle_net_recv(
    state: &mut NodeState,
    from: NodeId,
    msg: NetMsg,
    now: ClockInterval,
    out: &mut StepEffects,
) {
    match msg {
        NetMsg::PreVoteReq {
            term,
            last_log_term,
            last_log_idx,
            bypass_leader_stickiness,
        } => {
            // D-27 & Bug 17: An active Leader MUST NEVER grant PreVote against itself
            // (even when `bypass_leader_stickiness == true`), whereas followers with a fresh
            // leader bypass stickiness for canary/takeover PreVotes!
            let leader_fresh = is_leader_fresh(
                state.volatile.role,
                state.volatile.current_leader,
                0,
                now.earliest,
                state.volatile.last_leader_contact_tick,
                state.cfg.detect_ticks,
            );
            let has_active_leader = pre_vote_has_active_leader(
                state.volatile.role,
                bypass_leader_stickiness,
                leader_fresh,
            );
            let my_term = state.persisted.log.last_term();
            let my_idx = state.persisted.log.last_index();
            let cand_ok = log_at_least_as_up_to_date(last_log_term, last_log_idx, my_term, my_idx);
            // Bug 9: Only advertise `log_more_up_to_date` (which causes the candidate to yield)
            // if this replica may start an election itself (no damaged slot AND may lead)!
            let can_lead = bool_and(
                !state.volatile.removal_latch && state.volatile.role != Role::RecoveringHead,
                !state.persisted.log.has_any_faulty() && may_lead(state),
            );
            let log_more_up_to_date = bool_and(!cand_ok, can_lead);
            let fresh_term = term > state.volatile.staged_term
                || (term == state.volatile.staged_term && state.volatile.staged_voted_for == 0);
            let faulty_block = state
                .persisted
                .log
                .has_faulty_above(state.volatile.commit_index);
            let granted = !state.volatile.removal_latch
                && !has_active_leader
                && !faulty_block
                && fresh_term
                && cand_ok;

            out.push(Effect::NetSendControl {
                to: from,
                msg: NetMsg::PreVoteResp {
                    term: state.volatile.staged_term,
                    granted,
                    has_active_leader,
                    log_more_up_to_date,
                },
            });

            // `RATIS-1265` instant lagging-primary handoff:
            // If leader is dead (or stickiness bypassed by canary) and OUR log is strictly
            // fresher AND we may lead, cancel stagger and probe NOW!
            if !has_active_leader
                && log_more_up_to_date
                && state.volatile.role == Role::Follower
                && !faulty_block
            {
                if term > state.volatile.pre_vote_base_term {
                    state.volatile.pre_vote_base_term = term;
                }
                start_pre_vote(state, now.earliest, bypass_leader_stickiness, out);
            }
        }
        NetMsg::PreVoteResp {
            term,
            granted,
            has_active_leader,
            log_more_up_to_date,
        } => {
            if state.volatile.role != Role::PreCandidate {
                return;
            }
            if granted {
                state.volatile.pre_votes_granted = state.volatile.pre_votes_granted.insert(from);
                let membership = state.volatile.vol_log.latest_membership();
                if membership.is_quorum(state.volatile.pre_votes_granted) {
                    let target_term = state.volatile.pre_vote_term;
                    // Bug 17: Propagate canary stickiness bypass into VoteReq.force_transfer!
                    let force = state.volatile.pre_vote_bypass_stickiness;
                    start_real_election(state, target_term, force, out);
                }
            } else if !has_active_leader && log_more_up_to_date {
                // Lagging candidate yields immediately
                state.volatile.role = Role::Follower;
                state.volatile.pre_vote_term = 0;
                state.volatile.pre_vote_bypass_stickiness = false;
                state.volatile.election_attempt = state.volatile.election_attempt.saturating_add(1);
                reset_election_deadline(state, now.earliest, state.cfg.detect_ticks);
            } else if !has_active_leader && term >= state.volatile.pre_vote_term {
                // Burned-term escape: advance volatile base without mutating durable term
                if term > state.volatile.pre_vote_base_term {
                    state.volatile.pre_vote_base_term = term;
                }
            }
        }
        NetMsg::VoteReq {
            term,
            last_log_term,
            last_log_idx,
            force_transfer,
        } => {
            handle_net_vote_req(
                state,
                from,
                term,
                last_log_term,
                last_log_idx,
                force_transfer,
                now,
                out,
            );
        }
        NetMsg::VoteResp {
            term,
            granted,
            voter_clock,
        } => {
            handle_net_vote_resp(state, from, term, granted, voter_clock, now, out);
        }
        NetMsg::AppendReq {
            term,
            prev_idx,
            prev_term,
            prev_hash,
            entry,
            leader_commit,
        } => {
            handle_net_append_req(
                state,
                from,
                term,
                prev_idx,
                prev_term,
                prev_hash,
                entry,
                leader_commit,
                now,
                out,
            );
        }
        NetMsg::AppendResp {
            term,
            success,
            match_idx,
            conflict_idx,
            conflict_term,
        } => {
            handle_net_append_resp(
                state,
                from,
                term,
                success,
                match_idx,
                conflict_idx,
                conflict_term,
                now,
                out,
            );
        }
        NetMsg::TakeoverHandoff {
            term,
            target,
            last_log_idx,
        } => {
            // P1-7: enforce removal_latch, RecoveringHead, and zero faulty slots before takeover
            if target == state.cfg.self_id
                && !state.volatile.removal_latch
                && state.volatile.role != Role::RecoveringHead
                && term >= state.volatile.staged_term
                && state.persisted.log.last_index() >= last_log_idx
                && !state.persisted.log.has_any_faulty()
                && state
                    .persisted
                    .log
                    .latest_membership()
                    .all_voters()
                    .contains(state.cfg.self_id)
            {
                let next_t = next_owned_term(state.cfg.self_id, term, MAX_PEERS);
                if next_t > term
                    && (next_t.saturating_sub(1) % (MAX_PEERS as u64))
                        == ((state.cfg.self_id.saturating_sub(1)) as u64 % (MAX_PEERS as u64))
                {
                    start_real_election(state, next_t, true, out);
                }
            }
        }
        NetMsg::InstallSnapshot { term, anchor } => {
            if term == 0 {
                handle_offered_snapshot(state, from, anchor, now, out);
                return;
            }
            if term < state.volatile.staged_term {
                if state.persisted.term >= term {
                    out.push(Effect::NetSendControl {
                        to: from,
                        msg: NetMsg::AppendResp {
                            term: state.persisted.term,
                            success: false,
                            match_idx: 0,
                            conflict_idx: 0,
                            conflict_term: 0,
                        },
                    });
                }
                return;
            }
            let snap_term_changed = term > state.volatile.staged_term;
            if !snap_term_changed
                && state.volatile.role == Role::PreCandidate
                && state.volatile.pre_vote_bypass_stickiness
            {
                return;
            }
            if snap_term_changed || !is_follower_or_recovering(state.volatile.role) {
                become_follower(state, term, from, now.earliest);
            } else {
                // D-16a: Refresh leader liveness & election timer during snapshot transfer
                state.volatile.current_leader = from;
                state.volatile.last_leader_contact_tick = now.earliest;
                reset_election_deadline(state, now.earliest, 0);
            }
            let hs_pid = if snap_term_changed || state.persisted.term < state.volatile.staged_term {
                let pid = alloc_persist_id(state);
                out.push(Effect::PersistHardState {
                    persist_id: pid,
                    term: state.volatile.staged_term,
                    voted_for: state.volatile.staged_voted_for,
                });
                pid
            } else {
                0
            };
            if !anchor.membership.all_members().contains(state.cfg.self_id) {
                // A snapshot can notify a current member of a compacted removal.
                // Older snapshots must never fence an incoming or re-added member.
                let committed = state
                    .persisted
                    .log
                    .membership_at(state.volatile.commit_index);
                let advances = bool_and(
                    anchor.index > state.volatile.commit_index,
                    anchor.index >= state.volatile.known_leader_commit,
                );
                // If the snapshot contradicts the entry it ends at, no entry from there on is
                // committed, so a later change in this log does not count.
                let covers_config = bool_or(
                    anchor.index >= state.volatile.vol_log.last_conf_change_index(),
                    contradicts_entry(&state.volatile.vol_log, &anchor),
                );
                let removal_snapshot = bool_and(
                    bool_and(advances, covers_config),
                    bool_and(
                        committed.all_members().contains(state.cfg.self_id),
                        anchor.membership.all_voters().contains(from),
                    ),
                );
                if !removal_snapshot {
                    // The replica may hold the snapshot's last entry and, above it, an older
                    // change that it has not committed. Say where it matches, so the leader
                    // sends the entries above the snapshot and they replace that change.
                    let holds_anchor = bool_and(
                        opt_u64_eq_val(state.persisted.log.term_of(anchor.index), anchor.term),
                        opt_u128_eq_val(
                            state.persisted.log.hash_of(anchor.index),
                            anchor.entry_hash,
                        ),
                    );
                    if bool_and(
                        holds_anchor,
                        !state.persisted.log.has_faulty_upto(anchor.index),
                    ) {
                        let resp = NetMsg::AppendResp {
                            term: state.volatile.staged_term,
                            success: false,
                            match_idx: 0,
                            conflict_idx: anchor.index,
                            conflict_term: anchor.term,
                        };
                        if hs_pid != 0 {
                            queue_pending_send(state, hs_pid, from, true, resp);
                        } else {
                            out.push(Effect::NetSendControl {
                                to: from,
                                msg: resp,
                            });
                        }
                    }
                    return;
                }
            }
            // P1-1, D-14a & Bug 3b (`SPEC.md:198`):
            // - If follower already holds an intact durable prefix through `anchor.index`,
            //   short-circuit and reply `match_idx: anchor.index`.
            // - If `anchor.index < commit_index` (outdated snapshot with a damaged slot at/below
            //   `anchor.index`), NEVER stage a snapshot that would drop committed entries above it!
            if anchor.index <= state.volatile.commit_index {
                if anchor.index <= state.persisted.log.last_index()
                    && !state.persisted.log.has_faulty_upto(anchor.index)
                {
                    let resp = NetMsg::AppendResp {
                        term: state.volatile.staged_term,
                        success: true,
                        match_idx: anchor.index,
                        conflict_idx: 0,
                        conflict_term: 0,
                    };
                    if hs_pid != 0 {
                        queue_pending_send(state, hs_pid, from, true, resp);
                    } else {
                        out.push(Effect::NetSendControl {
                            to: from,
                            msg: resp,
                        });
                    }
                    return;
                }
                if anchor.index < state.volatile.commit_index
                    && !state.persisted.log.snapshot_compatible_with_suffix(&anchor)
                {
                    return;
                }
            }
            // The host already has a newer state, and no entry is applied twice. A snapshot of that
            // state contains the damaged slot too.
            let applied_index = state.volatile.applied_index;
            if anchor.index <= applied_index {
                stage_departure_snapshot(state, applied_index, out);
                return;
            }
            // D-13: Do NOT overwrite an in-flight staged InstallSnapshot covering >= anchor.index
            // (prevents duplicate per-tick resends from corrupting staged_snapshot_id!).
            if state.volatile.staged_snapshot_id != 0
                && state.volatile.staged_snapshot_anchor.index >= anchor.index
            {
                return;
            }
            // P0-4 & crash-safe persistence order (`etcd#10219`): stage exact received anchor
            // and emit PersistSnapshot BEFORE mutating in-memory log!
            let persist_id = alloc_persist_id(state);
            // This snapshot can remove a lost slot and keep doubtful entries above it. The term
            // can change before the snapshot is durable, so check them now.
            state.persisted.log.distrust_behind_lost_slots(term);
            state.volatile.vol_log.distrust_behind_lost_slots(term);
            // The host cuts what these drop before it stores the snapshot. A crash between the two
            // would leave entries on disk that look damaged.
            if anchor.index > state.volatile.commit_index {
                state.persisted.log.drop_tail_that_conflicts_with(&anchor);
                state
                    .volatile
                    .vol_log
                    .drop_tail_that_conflicts_with(&anchor);
                prune_pending_wal_writes(state);
            }
            state.volatile.staged_snapshot_id = persist_id;
            state.volatile.staged_snapshot_anchor = anchor;
            state.volatile.staged_snapshot_from = from;
            out.push(Effect::PersistSnapshot { persist_id, anchor });
        }
        NetMsg::CtrlRepairReq { term: _, index } => {
            // P0-3 & D-10: NEVER return false Nack for compacted (<= anchor.index) or staged
            // vol_log slots, and do NOT report a transiently unsynced vol_log slot as Faulty
            // (defer reply so peer retries once WAL fsync finishes instead of SafeHalting!).
            if waits_for_its_write(state, index) {
                return;
            }
            let status = if index <= state.persisted.log.anchor.index {
                CtrlSlotStatus::Compacted
            } else if state.persisted.log.is_faulty(index)
                || state.volatile.vol_log.is_faulty(index)
            {
                CtrlSlotStatus::Faulty
            } else if let Some(e) = state.persisted.log.get(index) {
                CtrlSlotStatus::Present(e)
            } else {
                CtrlSlotStatus::Nack
            };
            out.push(Effect::NetSendControl {
                to: from,
                msg: NetMsg::CtrlRepairResp {
                    term: state.persisted.term,
                    index,
                    status,
                },
            });
            if matches!(status, CtrlSlotStatus::Compacted) {
                offer_snapshot(state, from, now, out);
            }
        }
        NetMsg::CtrlRepairResp {
            term,
            index,
            status,
        } => {
            let target = state.volatile.ctrl_query.target_index;
            if target == 0 || index < target {
                return;
            }
            let membership = state.persisted.log.latest_membership();
            if from == state.cfg.self_id || !membership.all_voters().contains(from) {
                return;
            }
            if index > target {
                // Only a copy of the entry counts here. The other answers decide something for
                // the slot of the current query alone.
                match status {
                    CtrlSlotStatus::Present(e) if e.index == index => {
                        fill_damaged_slot(state, e, now, out);
                    }
                    _ => {}
                }
                return;
            }
            match status {
                CtrlSlotStatus::Compacted => {
                    // Bug 10: A peer already compacted this committed slot. If THIS node is the
                    // Leader holding the damaged slot (and hasn't compacted locally), step down so
                    // a healthy peer can lead and deliver `InstallSnapshot` — never wedge with a
                    // full log window!
                    if state.volatile.role == Role::Leader {
                        become_follower(state, state.volatile.staged_term, 0, now.earliest);
                    }
                    // The snapshot can need the same proof as a copy of the entry.
                    query_highest_damaged_slot(state, from, out);
                }
                CtrlSlotStatus::Present(e) => {
                    if e.index == index && !fill_damaged_slot(state, e, now, out) {
                        query_highest_damaged_slot(state, from, out);
                    }
                }
                CtrlSlotStatus::Nack => {
                    // Bug 2 + P0-1 (3-node AND 5/7-node safe): Require `nack.term > min_term`,
                    // where `min_term` is the highest entry term at or above `index` (or
                    // `staged_term` if any of those slots has a lost header). Whenever
                    // `min_term` advances above the query's stored floor, clear previously
                    // accumulated NACKs so stale lower-floor NACKs can never complete a quorum!
                    let min_term = ctrl_query_min_term(state, index);
                    if min_term > state.volatile.ctrl_query.min_term {
                        state.volatile.ctrl_query.nack_peers = NodeSet::EMPTY;
                        state.volatile.ctrl_query.min_term = min_term;
                    }
                    if term > min_term {
                        state.volatile.ctrl_query.nack_peers =
                            state.volatile.ctrl_query.nack_peers.insert(from);
                        if index > state.volatile.commit_index
                            && membership.is_nack_quorum(state.volatile.ctrl_query.nack_peers)
                        {
                            // Proven uncommitted by joint-aware quorum_nack_prepare -> safe to truncate!
                            state
                                .persisted
                                .log
                                .truncate_tail_to(index.saturating_sub(1));
                            state
                                .volatile
                                .vol_log
                                .truncate_tail_to(index.saturating_sub(1));
                            prune_pending_wal_writes(state);
                            refresh_recovery_role(state);
                        } else {
                            let all_v = membership.all_voters();
                            let replied = state
                                .volatile
                                .ctrl_query
                                .nack_peers
                                .union(state.volatile.ctrl_query.faulty_peers)
                                .insert(state.cfg.self_id);
                            if !waits_for_its_write(state, index)
                                && replied.intersect(all_v) == all_v
                                && !membership.is_nack_quorum(state.volatile.ctrl_query.nack_peers)
                            {
                                let reason = SafeHaltReason::CtrlUnrecoverableCorruption { index };
                                state.volatile.halted = Some(reason);
                                out.push(Effect::SafeHalt { reason });
                            }
                        }
                    } else {
                        // D-8: A lower-term Nack CANNOT count toward truncation `nack_quorum`,
                        // but if enough voters already reported `Faulty` that no `nack_quorum`
                        // can ever exist AND all voters have replied, fail closed (`SafeHalt`).
                        let all_v = membership.all_voters();
                        let non_faulty = NodeSet::from_raw(
                            all_v.raw() & !state.volatile.ctrl_query.faulty_peers.raw(),
                        );
                        let replied = state
                            .volatile
                            .ctrl_query
                            .nack_peers
                            .union(state.volatile.ctrl_query.faulty_peers)
                            .insert(from)
                            .insert(state.cfg.self_id);
                        if !waits_for_its_write(state, index)
                            && replied.intersect(all_v) == all_v
                            && !membership.is_nack_quorum(non_faulty)
                        {
                            let reason = SafeHaltReason::CtrlUnrecoverableCorruption { index };
                            state.volatile.halted = Some(reason);
                            out.push(Effect::SafeHalt { reason });
                        }
                    }
                }
                CtrlSlotStatus::Faulty => {
                    state.volatile.ctrl_query.faulty_peers =
                        state.volatile.ctrl_query.faulty_peers.insert(from);
                    // Check if all voters replied with neither Present nor a nack quorum
                    let all_v = membership.all_voters();
                    let replied = state
                        .volatile
                        .ctrl_query
                        .nack_peers
                        .union(state.volatile.ctrl_query.faulty_peers)
                        .insert(state.cfg.self_id);
                    if !waits_for_its_write(state, index)
                        && replied.intersect(all_v) == all_v
                        && !membership.is_nack_quorum(state.volatile.ctrl_query.nack_peers)
                    {
                        let reason = SafeHaltReason::CtrlUnrecoverableCorruption { index };
                        state.volatile.halted = Some(reason);
                        out.push(Effect::SafeHalt { reason });
                    }
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(state).persisted.log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_anchor() == old(state).persisted.log.spec_anchor(),
        old(state).volatile.vol_log.spec_anchor().membership.voters_new.spec_bits() == 0u16,
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_voters().spec_contains(old(state).cfg.self_id),
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_members().spec_contains(old(state).cfg.self_id),
        old(state).volatile.role != Role::RecoveringHead,
        old(state).volatile.role != Role::PreCandidate,
        old(state).volatile.end_lease_committed_term == 0,
        forall|k: int| 0 <= k < MAX_PEERS as int ==> old(state).volatile.pending_departed_commit[k] == 0u64,
        old(state).volatile.dedup.spec_wf(),
        old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        forall|k: int| 0 <= k < old(state).volatile.spec_pending_wal_writes_len() ==>
            old(state).volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64,
        old(out).spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted.log.spec_wave1_clean(),
        final(state).volatile.vol_log.spec_wave1_clean(),
        final(state).persisted.log.spec_anchor() == old(state).persisted.log.spec_anchor(),
        final(state).volatile.vol_log.spec_anchor() == old(state).volatile.vol_log.spec_anchor(),
        final(state).volatile.role != Role::RecoveringHead,
        final(state).volatile.role != Role::PreCandidate,
        final(state).volatile.staged_term == old(state).volatile.staged_term,
        final(state).volatile.staged_voted_for == old(state).volatile.staged_voted_for,
        final(state).volatile.votes_granted == old(state).volatile.votes_granted,
        final(state).volatile.halted == old(state).volatile.halted,
        final(state).volatile.removal_latch == old(state).volatile.removal_latch,
        final(state).volatile.end_lease_proposed_term == old(state).volatile.end_lease_proposed_term,
        final(state).volatile.end_lease_committed_term == old(state).volatile.end_lease_committed_term,
        final(state).volatile.next_persist_id == old(state).volatile.next_persist_id,
        final(state).volatile.observed_max_clock == old(state).volatile.observed_max_clock,
        final(state).volatile.ctrl_query == old(state).volatile.ctrl_query,
        forall|k: int| 0 <= k < MAX_PEERS as int ==> final(state).volatile.pending_departed_commit[k] == 0u64,
        final(state).volatile.dedup.spec_wf(),
        final(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        final(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        forall|k: int| 0 <= k < final(state).volatile.spec_pending_wal_writes_len() ==>
            final(state).volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64
            && old(state).volatile.spec_pending_wal_writes().contains(final(state).volatile.spec_pending_wal_writes()[k]),
        final(out).spec_wf(),
        old(out).spec_len() <= final(out).spec_len(),
        forall|k: int| 0 <= k < old(out).spec_len() ==> final(out).spec_effects()[k] == old(out).spec_effects()[k],
        ({
            let new_pt = if term > old(state).persisted.term { term } else { old(state).persisted.term };
            let new_pv = if term > old(state).persisted.term {
                voted_for
            } else if term == old(state).persisted.term && old(state).persisted.voted_for == 0 && voted_for != 0 {
                voted_for
            } else {
                old(state).persisted.voted_for
            };
            let promote = old(state).volatile.role == Role::Candidate
                && new_pt == old(state).volatile.staged_term
                && old(state).volatile.vol_log.spec_anchor().membership.spec_is_quorum(old(state).volatile.votes_granted);
            &&& final(state).persisted.term == new_pt
            &&& final(state).persisted.voted_for == new_pv
            &&& final(state).persisted.log == old(state).persisted.log
            &&& final(state).volatile.commit_index == old(state).volatile.commit_index
            &&& (forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
                old(state).volatile.spec_pending_sends().contains(final(state).volatile.spec_pending_sends()[k]))
            &&& (!promote ==> (
                final(state).volatile.role == old(state).volatile.role
                && final(state).volatile.vol_log == old(state).volatile.vol_log
                && final(state).volatile.spec_staged_leader_commit() == old(state).volatile.spec_staged_leader_commit()
                && (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                    final(state).volatile.peers[k].match_index == old(state).volatile.peers[k].match_index)
                && (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> {
                    let eff = #[trigger] final(out).spec_effects()[k];
                    eff is PersistWalEntry
                    || exists|j: int| 0 <= j < old(state).volatile.spec_pending_sends_len() && {
                        let ps = #[trigger] old(state).volatile.spec_pending_sends()[j];
                        (ps.persist_id == persist_id || ps.persist_id == 0)
                        && new_pt >= ps.min_persisted_term
                        && eff == spec_pending_send_effect(ps)
                    }
                })
            ))
            &&& (promote ==> (
                final(state).volatile.role == Role::Leader
                && final(state).volatile.vol_log == old(state).persisted.log
                && final(state).volatile.spec_staged_leader_commit() == old(state).volatile.commit_index
                && final(state).volatile.spec_pending_wal_writes_len() == 0
                && (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                    final(state).volatile.peers[k].match_index == (if k + 1 == old(state).cfg.self_id as int {
                        old(state).persisted.log.spec_last_index()
                    } else {
                        0u64
                    }))
                && (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> {
                    let eff = #[trigger] final(out).spec_effects()[k];
                    eff is PersistWalEntry
                    || (exists|j: int| 0 <= j < old(state).volatile.spec_pending_sends_len() && {
                        let ps = #[trigger] old(state).volatile.spec_pending_sends()[j];
                        (ps.persist_id == persist_id || ps.persist_id == 0)
                        && new_pt >= ps.min_persisted_term
                        && eff == spec_pending_send_effect(ps)
                    })
                    || match eff {
                        Effect::NetSendControl { to, msg: m } =>
                            to != old(state).cfg.self_id
                            && old(state).persisted.log.spec_anchor().membership.spec_all_members().spec_contains(to)
                            && m == (NetMsg::AppendReq {
                                term: old(state).volatile.staged_term,
                                prev_idx: old(state).persisted.log.spec_last_index(),
                                prev_term: old(state).persisted.log.spec_last_term(),
                                prev_hash: old(state).persisted.log.spec_last_hash(),
                                entry: None,
                                leader_commit: old(state).volatile.commit_index,
                            }),
                        _ => false,
                    }
                })
            ))
        }),
))]
pub(crate) fn handle_persist_ack_hardstate(
    state: &mut NodeState,
    persist_id: PersistId,
    term: Term,
    voted_for: NodeId,
    now: ClockInterval,
    out: &mut StepEffects,
) {
    // D-7a: Monotonic HardState lattice — never overwrite a persisted vote with 0
    // on an out-of-order same-term PersistHardState completion.
    if term > state.persisted.term {
        state.persisted.term = term;
        state.persisted.voted_for = voted_for;
    } else if term == state.persisted.term && state.persisted.voted_for == 0 && voted_for != 0 {
        state.persisted.voted_for = voted_for;
    }
    // Bug 19 (Rule P5): Release deferred WAL writes now that `persisted.term` updated!
    flush_pending_wal_writes(state, out);
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof_decl! { let ghost mid_sends = state.volatile.spec_pending_sends(); }
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        assert forall|k: int| 0 <= k < state.volatile.spec_pending_wal_writes_len() implies
            state.volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64 by {
            let pw = state.volatile.spec_pending_wal_writes()[k];
            let j = choose|j: int| 0 <= j < old(state).volatile.spec_pending_wal_writes_len()
                && old(state).volatile.spec_pending_wal_writes()[j] == pw;
            assert(old(state).volatile.spec_pending_wal_writes()[j].entry.index <= MAX_LOG_WINDOW as u64);
        }
    }
    // P0-6: Release HardState-bound messages AND any WAL-cleared messages now that
    // persisted.term >= min_persisted_term!
    flush_pending_sends_after_hardstate(state, persist_id, out);
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        lemma_spec_hs_kept_contains(mid_sends, persist_id, state.persisted.term);
        assert forall|k: int| 0 <= k < state.volatile.spec_pending_sends_len() implies
            old(state).volatile.spec_pending_sends().contains(state.volatile.spec_pending_sends()[k]) by {
            let ps = state.volatile.spec_pending_sends()[k];
            assert(mid_sends.contains(ps));
            let j = choose|j: int| 0 <= j < mid_sends.len() && mid_sends[j] == ps;
            assert(old(state).volatile.spec_pending_sends().contains(mid_sends[j]));
        }
    }

    #[cfg(feature = "trace")]
    let trace_action = if state.volatile.role == Role::Candidate {
        Some("PersistHardState")
    } else if state.volatile.role == Role::Follower && voted_for != 0 {
        Some("HandleVoteReq")
    } else {
        None
    };

    // If Candidate already collected a quorum while HardState was syncing, lead now!
    if state.volatile.role == Role::Candidate && state.persisted.term == state.volatile.staged_term
    {
        let membership = state.volatile.vol_log.latest_membership();
        if membership.is_quorum(state.volatile.votes_granted) {
            become_leader(state, now.earliest, out);
        }
    }
    #[cfg(feature = "trace")]
    if let Some(act) = trace_action {
        out.push_trace(make_trace(state, act, term, voted_for as u64));
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r =>
    requires
        pers_log.spec_wave1_clean(),
        vol_log.spec_wave1_clean(),
        scan_limit <= pers_log.spec_last_index(),
        scan_limit <= vol_log.spec_last_index(),
    ensures
        match r {
            None => forall|j: int| 0 <= j < scan_limit as int ==>
                pers_log.spec_entries()[j].term == vol_log.spec_entries()[j].term
                && pers_log.spec_entries()[j].entry_hash == vol_log.spec_entries()[j].entry_hash,
            Some(d) => 1 <= d <= scan_limit
                && (forall|j: int| 0 <= j < (d - 1) as int ==>
                    pers_log.spec_entries()[j].term == vol_log.spec_entries()[j].term
                    && pers_log.spec_entries()[j].entry_hash == vol_log.spec_entries()[j].entry_hash)
                && (pers_log.spec_entries()[(d - 1) as int].term
                    != vol_log.spec_entries()[(d - 1) as int].term
                    || pers_log.spec_entries()[(d - 1) as int].entry_hash
                        != vol_log.spec_entries()[(d - 1) as int].entry_hash),
        },
))]
fn find_persisted_divergence(
    pers_log: &LogWindow,
    vol_log: &LogWindow,
    scan_limit: LogIndex,
) -> Option<LogIndex> {
    let mut scan = pers_log.anchor.index.saturating_add(1);
    let mut diverge_at: Option<LogIndex> = None;
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        assert(pers_log.spec_anchor().index == 0);
        assert(scan == 1);
    }
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        invariant
            pers_log.spec_wave1_clean(),
            vol_log.spec_wave1_clean(),
            scan_limit <= pers_log.spec_last_index(),
            scan_limit <= vol_log.spec_last_index(),
            forall|j: int| 0 <= j < (scan - 1) as int ==>
                pers_log.spec_entries()[j].term == vol_log.spec_entries()[j].term
                && pers_log.spec_entries()[j].entry_hash == vol_log.spec_entries()[j].entry_hash,
        invariant_except_break
            1 <= scan <= scan_limit + 1,
            diverge_at is None,
        ensures
            match diverge_at {
                None => scan == scan_limit + 1
                    && (forall|j: int| 0 <= j < scan_limit as int ==>
                        pers_log.spec_entries()[j].term == vol_log.spec_entries()[j].term
                        && pers_log.spec_entries()[j].entry_hash == vol_log.spec_entries()[j].entry_hash),
                Some(d) => 1 <= d <= scan_limit
                    && (forall|j: int| 0 <= j < (d - 1) as int ==>
                        pers_log.spec_entries()[j].term == vol_log.spec_entries()[j].term
                        && pers_log.spec_entries()[j].entry_hash == vol_log.spec_entries()[j].entry_hash)
                    && (pers_log.spec_entries()[(d - 1) as int].term
                        != vol_log.spec_entries()[(d - 1) as int].term
                        || pers_log.spec_entries()[(d - 1) as int].entry_hash
                            != vol_log.spec_entries()[(d - 1) as int].entry_hash),
            },
        decreases scan_limit + 1 - scan,
    ))]
    while scan <= scan_limit {
        let pt = pers_log.term_of(scan);
        let vt = vol_log.term_of(scan);
        let ph = pers_log.hash_of(scan);
        let vh = vol_log.hash_of(scan);
        if !opt_u64_eq(pt, vt) || !opt_u128_eq(ph, vh) {
            let is_pending_compatible_repair =
                if pers_log.is_faulty(scan) && !vol_log.is_faulty(scan) {
                    match vol_log.get(scan) {
                        Some(ve) => pers_log.can_repair_faulty_slot(ve),
                        None => false,
                    }
                } else {
                    false
                };
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                assert(!is_pending_compatible_repair);
            }
            if !is_pending_compatible_repair {
                diverge_at = Some(scan);
                break;
            }
        }
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            assert(pers_log.spec_entries()[(scan - 1) as int].term
                == vol_log.spec_entries()[(scan - 1) as int].term);
            assert(pers_log.spec_entries()[(scan - 1) as int].entry_hash
                == vol_log.spec_entries()[(scan - 1) as int].entry_hash);
        }
        scan += 1;
    }
    diverge_at
}

#[cfg(verus_keep_ghost)]
vstd::prelude::verus! {
    /// Entry-provenance predicate: every entry in `pers` came verbatim from `old_pers` or `old_vol`.
    pub open(crate) spec fn spec_pers_entries_from(
        pers: LogWindow,
        old_pers: LogWindow,
        old_vol: LogWindow,
    ) -> bool {
        forall|j: int| 0 <= j < pers.spec_len() ==>
            (j < old_pers.spec_len() && (#[trigger] pers.spec_entries()[j]) == old_pers.spec_entries()[j])
            || (j < old_vol.spec_len() && pers.spec_entries()[j] == old_vol.spec_entries()[j])
    }

    /// True iff `e` is a wire-sending effect (`NetSendControl` or `NetSendData`).
    pub open(crate) spec fn spec_effect_is_net_send(e: Effect) -> bool {
        matches!(e, Effect::NetSendControl { .. } | Effect::NetSendData { .. })
    }

    /// At most one `NetSendControl`/`NetSendData` appears in `effs[lo..hi]`.
    pub open(crate) spec fn spec_at_most_one_net_send(effs: Seq<Effect>, lo: int, hi: int) -> bool {
        forall|k1: int, k2: int| lo <= k1 < k2 < hi ==>
            !(spec_effect_is_net_send(#[trigger] effs[k1]) && spec_effect_is_net_send(#[trigger] effs[k2]))
    }

    /// Every `PendingSend` in `old_sends` whose `persist_id` is not bound to any entry in `old_pww`
    /// remains present in `new_sends`.
    pub open(crate) spec fn spec_preserves_non_wal_sends(
        old_sends: Seq<PendingSend>,
        old_pww: Seq<PendingWalWrite>,
        new_sends: Seq<PendingSend>,
    ) -> bool {
        forall|ps: PendingSend|
            #[trigger] old_sends.contains(ps)
            && (forall|w: int| 0 <= w < old_pww.len() ==>
                old_pww[w].persist_id == 0 || old_pww[w].persist_id != ps.persist_id)
            ==> new_sends.contains(ps)
    }

    /// Per-pid predicate for Follower WAL staging (`stage_follower_wal_persist_id` + `queue_pending_send`).
    pub open(crate) spec fn spec_wal_stage_with_pid(
        wal_pid: PersistId,
        base_sends: Seq<PendingSend>,
        base_wal: Seq<PendingWalWrite>,
        mid_next_pid: PersistId,
        new_sends: Seq<PendingSend>,
        new_wal: Seq<PendingWalWrite>,
        new_next_pid: PersistId,
        from: NodeId,
        term: Term,
        hs_pid: PersistId,
        e: EntryMeta,
    ) -> bool {
        1 <= wal_pid < new_next_pid
        && wal_pid != hs_pid
        && ((wal_pid == mid_next_pid && new_next_pid == mid_next_pid + 1)
            || (new_next_pid == mid_next_pid
                && exists|w: int| 0 <= w < base_wal.len()
                    && base_wal[w].persist_id == wal_pid
                    && base_wal[w].entry.index == e.index
                    && base_wal[w].entry.term == e.term))
        && (forall|k: int| 0 <= k < new_sends.len() ==>
            base_sends.contains(new_sends[k])
            || new_sends[k] == (PendingSend {
                persist_id: wal_pid,
                min_persisted_term: term,
                to: from,
                is_control: true,
                msg: NetMsg::AppendResp {
                    term,
                    success: true,
                    match_idx: e.index,
                    conflict_idx: 0,
                    conflict_term: 0,
                },
            }))
        && (forall|k: int| 0 <= k < new_wal.len() ==>
            base_wal.contains(new_wal[k])
            || (new_wal[k].persist_id == wal_pid && new_wal[k].entry == e))
    }

    /// Ground-atom witness for Follower WAL staging (`stage_follower_wal_persist_id` + `queue_pending_send`).
    pub open(crate) spec fn spec_wal_stage_ok(
        base_sends: Seq<PendingSend>,
        base_wal: Seq<PendingWalWrite>,
        mid_next_pid: PersistId,
        new_sends: Seq<PendingSend>,
        new_wal: Seq<PendingWalWrite>,
        new_next_pid: PersistId,
        from: NodeId,
        term: Term,
        hs_pid: PersistId,
        e: EntryMeta,
    ) -> bool {
        exists|wal_pid: PersistId| #[trigger] spec_wal_stage_with_pid(
            wal_pid,
            base_sends,
            base_wal,
            mid_next_pid,
            new_sends,
            new_wal,
            new_next_pid,
            from,
            term,
            hs_pid,
            e,
        )
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(pers_log).spec_wave1_clean(),
        vol_log.spec_wave1_clean(),
        vol_log.spec_anchor() == old(pers_log).spec_anchor(),
        forall|j: int|
            0 <= j < old(pers_log).spec_len()
            && j < vol_log.spec_len()
            && old(pers_log).spec_entries()[j].term == vol_log.spec_entries()[j].term
            ==> old(pers_log).spec_entries()[j].entry_hash == vol_log.spec_entries()[j].entry_hash,
    ensures
        final(pers_log).spec_wave1_clean(),
        final(pers_log).spec_anchor() == old(pers_log).spec_anchor(),
        final(pers_log).spec_abs_log() == crate::reflex_spec::follower_wal_pers_log(
            old(pers_log).spec_abs_log(),
            vol_log.spec_abs_log(),
            durable_index as nat,
        ),
        forall|j: int|
            0 <= j < final(pers_log).spec_len()
            && j < vol_log.spec_len()
            && final(pers_log).spec_entries()[j].term == vol_log.spec_entries()[j].term
            ==> final(pers_log).spec_entries()[j].entry_hash == vol_log.spec_entries()[j].entry_hash,
        spec_pers_entries_from(*final(pers_log), *old(pers_log), *vol_log),
))]
fn sync_persisted_log_to_wal(
    pers_log: &mut LogWindow,
    vol_log: &LogWindow,
    durable_index: LogIndex,
    now: ClockInterval,
) {
    // Mirror conflict truncation & durable WAL prefix from `vol_log` up to `durable_index`.
    // Only truncate `persisted.log` past `vol_last` when `durable_index >= vol_last`
    // (so an out-of-order earlier WAL ack cannot prematurely discard un-overwritten durable slots).
    let vol_last = vol_log.last_index();
    if vol_last < pers_log.last_index() && durable_index >= vol_last {
        pers_log.truncate_tail_to(vol_last);
    }
    // P0-#1 & P1-#3: Apply in-place CTRL `.faulty` slot repair BEFORE the D-8 divergence
    // scan so repairing a placeholder (`term=0`) slot NEVER truncates intact suffix entries!
    let pre_repair_cand = if pers_log.is_faulty(durable_index) && !vol_log.is_faulty(durable_index)
    {
        vol_log.get(durable_index)
    } else {
        None
    };
    if let Some(e) = pre_repair_cand {
        let local_t = vol_log.local_ts_of(durable_index).unwrap_or(now.latest);
        let _ = pers_log.repair_faulty_slot_with_ts(e, local_t);
    }
    let target = if durable_index < vol_last {
        durable_index
    } else {
        vol_last
    };
    // D-8 + P1-3: Truncate ANY genuinely conflicting suffix in persisted.log where term
    // diverged from vol_log within `..=target` (bounded by `durable_index` so an earlier
    // WAL ack never prematurely removes later durable entries), WITHOUT treating a pending
    // compatible repair of another `.faulty` placeholder slot as a conflict!
    let pers_last = pers_log.last_index();
    let scan_limit = if pers_last < target {
        pers_last
    } else {
        target
    };
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        assert(pre_repair_cand is None);
    }
    let diverge_at = find_persisted_divergence(pers_log, vol_log, scan_limit);
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        let p1 = pers_log.spec_abs_log();
        let vol_abs = vol_log.spec_abs_log();
        match diverge_at {
            Some(d) => {
                assert(pers_log.spec_entries()[(d - 1) as int] == old(pers_log).spec_entries()[(d - 1) as int]);
                assert(p1[(d - 1) as int].term != vol_abs[(d - 1) as int].term);
                lemma_first_term_diff_unique(p1, vol_abs, 0, scan_limit as nat, (d - 1) as nat);
            }
            None => {
                lemma_first_term_diff_unique(p1, vol_abs, 0, scan_limit as nat, scan_limit as nat);
            }
        }
    }
    if let Some(d) = diverge_at {
        pers_log.truncate_tail_to(d.saturating_sub(1));
    }
    let mut idx = pers_log.last_index().saturating_add(1);
    let mut sync_ok = true;
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        assert forall|j: int| 0 <= j < pers_log.spec_len() && j < target as int implies
            pers_log.spec_entries()[j].entry_hash == vol_log.spec_entries()[j].entry_hash by {
            assert(pers_log.spec_entries()[j] == old(pers_log).spec_entries()[j]);
            assert(old(pers_log).spec_entries()[j].term == vol_log.spec_entries()[j].term);
        }
        assert forall|j: int|
            0 <= j < pers_log.spec_len()
            && j < vol_log.spec_len()
            && pers_log.spec_entries()[j].term == vol_log.spec_entries()[j].term implies
            pers_log.spec_entries()[j].entry_hash == vol_log.spec_entries()[j].entry_hash by {
            assert(pers_log.spec_entries()[j] == old(pers_log).spec_entries()[j]);
        }
    }
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        invariant
            sync_ok,
            pers_log.spec_wave1_clean(),
            vol_log.spec_wave1_clean(),
            pers_log.spec_anchor() == old(pers_log).spec_anchor(),
            vol_log.spec_anchor() == old(pers_log).spec_anchor(),
            target == crate::reflex_spec::min_nat(durable_index as nat, vol_log.spec_abs_log().len()),
            idx == pers_log.spec_last_index() + 1,
            forall|j: int| 0 <= j < pers_log.spec_len() && j < target as int ==>
                (#[trigger] pers_log.spec_entries()[j]).entry_hash == vol_log.spec_entries()[j].entry_hash,
            forall|j: int|
                0 <= j < pers_log.spec_len()
                && j < vol_log.spec_len()
                && pers_log.spec_entries()[j].term == vol_log.spec_entries()[j].term
                ==> (#[trigger] pers_log.spec_entries()[j]).entry_hash == vol_log.spec_entries()[j].entry_hash,
            forall|j: int| 0 <= j < pers_log.spec_len() ==>
                (j < old(pers_log).spec_len() && (#[trigger] pers_log.spec_entries()[j]) == old(pers_log).spec_entries()[j])
                || (j < vol_log.spec_len() && pers_log.spec_entries()[j] == vol_log.spec_entries()[j]),
            ({
                let p1 = if vol_log.spec_abs_log().len() < old(pers_log).spec_abs_log().len()
                    && durable_index as nat >= vol_log.spec_abs_log().len()
                {
                    old(pers_log).spec_abs_log().take(vol_log.spec_abs_log().len() as int)
                } else {
                    old(pers_log).spec_abs_log()
                };
                let sl = crate::reflex_spec::min_nat(p1.len(), target as nat);
                let fd = crate::reflex_spec::first_term_diff_from(p1, vol_log.spec_abs_log(), 0, sl);
                let p2 = if fd < sl { p1.take(fd as int) } else { p1 };
                if p2.len() < target as nat {
                    p2.len() <= (idx - 1) as nat && (idx - 1) as nat <= target as nat
                    && pers_log.spec_abs_log()
                        == p2 + vol_log.spec_abs_log().subrange(p2.len() as int, (idx - 1) as int)
                } else {
                    (idx - 1) as nat == p2.len()
                    && pers_log.spec_abs_log() == p2
                }
            }),
        decreases (if idx <= target { (target - idx) as int + 1 } else { 0int }),
    ))]
    while idx <= target && sync_ok {
        if let Some(e) = vol_log.get(idx) {
            let local_t = vol_log.local_ts_of(idx).unwrap_or(now.earliest);
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                let k = (idx - 1) as int;
                assert(e == vol_log.spec_entries()[k]);
                assert(e.index == idx);
                if idx == 1 {
                    assert(vol_log.spec_entries()[0].parent_hash == vol_log.spec_anchor().entry_hash);
                    assert(pers_log.spec_last_hash() == pers_log.spec_anchor().entry_hash);
                } else {
                    assert(vol_log.spec_entries()[k].parent_hash == vol_log.spec_entries()[k - 1].entry_hash);
                    assert(pers_log.spec_entries()[k - 1].entry_hash == vol_log.spec_entries()[k - 1].entry_hash);
                    assert(pers_log.spec_last_hash() == pers_log.spec_entries()[k - 1].entry_hash);
                }
                assert(e.parent_hash == pers_log.spec_last_hash());
            }
            match pers_log.push_new(e, local_t) {
                Ok(_) => {}
                Err(_) => {
                    sync_ok = false;
                }
            }
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                assert(sync_ok);
                let p1 = if vol_log.spec_abs_log().len() < old(pers_log).spec_abs_log().len()
                    && durable_index as nat >= vol_log.spec_abs_log().len()
                {
                    old(pers_log).spec_abs_log().take(vol_log.spec_abs_log().len() as int)
                } else {
                    old(pers_log).spec_abs_log()
                };
                let sl = crate::reflex_spec::min_nat(p1.len(), target as nat);
                let fd = crate::reflex_spec::first_term_diff_from(p1, vol_log.spec_abs_log(), 0, sl);
                let p2 = if fd < sl { p1.take(fd as int) } else { p1 };
                assert(pers_log.spec_abs_log()
                    =~= p2 + vol_log.spec_abs_log().subrange(p2.len() as int, idx as int));
            }
        }
        idx += 1;
    }
    // Also sync any matching repaired/replaced slot at durable_index
    let post_repair_cand = if pers_log.is_faulty(durable_index) && !vol_log.is_faulty(durable_index)
    {
        vol_log.get(durable_index)
    } else {
        None
    };
    if let Some(e) = post_repair_cand {
        let local_t = vol_log.local_ts_of(durable_index).unwrap_or(now.latest);
        let _ = pers_log.repair_faulty_slot_with_ts(e, local_t);
    }
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        assert(post_repair_cand is None);
    }
}

/// Records the durable repair of the damaged slot `index` while an earlier slot is still damaged.
/// The replica must not acknowledge or commit anything past that earlier slot, but the repaired
/// entry can prove what belongs there. If a leader has replaced or cut entries in the meantime, the
/// log stays as it is.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_anchor() == old(state).persisted.log.spec_anchor(),
    ensures
        *final(state) == *old(state),
))]
fn record_repair_above_damaged_slot(state: &mut NodeState, index: LogIndex, now: ClockInterval) {
    if !state.persisted.log.is_faulty(index)
        || state.persisted.log.is_replaced_in(&state.volatile.vol_log)
    {
        return;
    }
    if let Some(e) = state.volatile.vol_log.get(index) {
        let local_t = state
            .volatile
            .vol_log
            .local_ts_of(index)
            .unwrap_or(now.latest);
        if state.persisted.log.repair_faulty_slot_with_ts(e, local_t) {
            refresh_recovery_role(state);
        }
    }
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(state).persisted.log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_anchor() == old(state).persisted.log.spec_anchor(),
        old(state).volatile.vol_log.spec_anchor().membership.voters_new.spec_bits() == 0u16,
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_voters().spec_contains(old(state).cfg.self_id),
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_members().spec_contains(old(state).cfg.self_id),
        old(state).volatile.role != Role::RecoveringHead,
        old(state).volatile.role != Role::PreCandidate,
        old(state).volatile.end_lease_committed_term == 0,
        forall|k: int| 0 <= k < MAX_PEERS as int ==> old(state).volatile.pending_departed_commit[k] == 0u64,
        old(state).volatile.dedup.spec_wf(),
        old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        forall|k: int| 0 <= k < old(state).volatile.spec_pending_wal_writes_len() ==>
            old(state).volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64,
        forall|j: int|
            0 <= j < old(state).persisted.log.spec_len()
            && j < old(state).volatile.vol_log.spec_len()
            && old(state).persisted.log.spec_entries()[j].term == old(state).volatile.vol_log.spec_entries()[j].term
            ==> old(state).persisted.log.spec_entries()[j].entry_hash == old(state).volatile.vol_log.spec_entries()[j].entry_hash,
        old(out).spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted.log.spec_wave1_clean(),
        final(state).volatile.vol_log.spec_wave1_clean(),
        final(state).persisted.log.spec_anchor() == old(state).persisted.log.spec_anchor(),
        final(state).volatile.vol_log.spec_anchor() == old(state).volatile.vol_log.spec_anchor(),
        forall|j: int|
            0 <= j < final(state).persisted.log.spec_len()
            && j < final(state).volatile.vol_log.spec_len()
            && final(state).persisted.log.spec_entries()[j].term == final(state).volatile.vol_log.spec_entries()[j].term
            ==> final(state).persisted.log.spec_entries()[j].entry_hash == final(state).volatile.vol_log.spec_entries()[j].entry_hash,
        spec_pers_entries_from(final(state).persisted.log, old(state).persisted.log, old(state).volatile.vol_log),
        final(state).volatile.role != Role::RecoveringHead,
        final(state).volatile.role != Role::PreCandidate,
        final(state).volatile.staged_term == old(state).volatile.staged_term,
        final(state).volatile.staged_voted_for == old(state).volatile.staged_voted_for,
        final(state).volatile.votes_granted == old(state).volatile.votes_granted,
        final(state).volatile.halted == old(state).volatile.halted,
        final(state).volatile.removal_latch == old(state).volatile.removal_latch,
        final(state).volatile.end_lease_proposed_term == old(state).volatile.end_lease_proposed_term,
        final(state).volatile.end_lease_committed_term == old(state).volatile.end_lease_committed_term,
        final(state).volatile.next_persist_id == old(state).volatile.next_persist_id,
        final(state).volatile.observed_max_clock == old(state).volatile.observed_max_clock,
        old(state).volatile.ctrl_query.target_index == 0 ==> final(state).volatile.ctrl_query.target_index == 0,
        forall|k: int| 0 <= k < MAX_PEERS as int ==> final(state).volatile.pending_departed_commit[k] == 0u64,
        final(state).volatile.dedup.spec_wf(),
        final(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        final(state).volatile.spec_pending_wal_writes_len() == old(state).volatile.spec_pending_wal_writes_len(),
        final(state).volatile.spec_pending_wal_writes() == old(state).volatile.spec_pending_wal_writes(),
        forall|k: int| 0 <= k < final(state).volatile.spec_pending_wal_writes_len() ==>
            final(state).volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64,
        final(out).spec_wf(),
        old(out).spec_len() <= final(out).spec_len(),
        forall|k: int| 0 <= k < old(out).spec_len() ==> final(out).spec_effects()[k] == old(out).spec_effects()[k],
        ({
            let stale = old(state).volatile.vol_log.spec_term_of(durable_index) != Some(durable_term);
            if stale {
                final(state).persisted == old(state).persisted
                && final(state).volatile.spec_same_except_pending_sends(old(state).volatile)
                && final(state).volatile.spec_pending_sends() == spec_drop_sends_exact(
                    old(state).volatile.spec_pending_sends(),
                    persist_id,
                )
                && final(out).spec_effects() == old(out).spec_effects()
            } else {
                let new_pers_abs = crate::reflex_spec::follower_wal_pers_log(
                    old(state).persisted.log.spec_abs_log(),
                    old(state).volatile.vol_log.spec_abs_log(),
                    durable_index as nat,
                );
                &&& final(state).persisted.term == old(state).persisted.term
                &&& final(state).persisted.voted_for == old(state).persisted.voted_for
                &&& final(state).persisted.log.spec_abs_log() == new_pers_abs
                &&& final(state).volatile.role == old(state).volatile.role
                &&& final(state).volatile.vol_log == old(state).volatile.vol_log
                &&& final(state).volatile.spec_staged_leader_commit() == old(state).volatile.spec_staged_leader_commit()
                &&& final(state).volatile.spec_pending_sends() == spec_wal_kept(
                    old(state).volatile.spec_pending_sends(),
                    persist_id,
                    old(state).persisted.term,
                )
                &&& (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> {
                    let eff = #[trigger] final(out).spec_effects()[k];
                    eff is ApplyCommitted
                    || exists|j: int| 0 <= j < old(state).volatile.spec_pending_sends_len() && {
                        let ps = #[trigger] old(state).volatile.spec_pending_sends()[j];
                        ps.persist_id == persist_id
                        && old(state).persisted.term >= ps.min_persisted_term
                        && eff == spec_pending_send_effect(ps)
                    }
                })
                &&& (old(state).volatile.role == Role::Leader ==> {
                    let si = (old(state).cfg.self_id - 1) as int;
                    let dur_last = final(state).persisted.log.spec_last_index();
                    let new_self_m = if dur_last > old(state).volatile.peers[si].match_index {
                        dur_last
                    } else {
                        old(state).volatile.peers[si].match_index
                    };
                    &&& final(state).volatile.peers[si].match_index == new_self_m
                    &&& (forall|k: int| 0 <= k < MAX_PEERS as int && k != si ==>
                        final(state).volatile.peers[k].match_index == old(state).volatile.peers[k].match_index)
                    &&& final(state).volatile.commit_index >= old(state).volatile.commit_index
                    &&& (final(state).volatile.commit_index > old(state).volatile.commit_index ==> ({
                        let nc = final(state).volatile.commit_index;
                        let voters = old(state).volatile.vol_log.spec_anchor().membership.voters_old;
                        &&& 1 <= nc as int <= old(state).volatile.vol_log.spec_len()
                        &&& old(state).volatile.vol_log.spec_entries()[nc as int - 1].term == old(state).volatile.staged_term
                        &&& (exists|rep: NodeSet|
                            old(state).volatile.vol_log.spec_anchor().membership.spec_is_quorum(rep)
                            && (forall|id: NodeId| #[trigger] rep.spec_contains(id) ==>
                                voters.spec_contains(id) && final(state).volatile.peers[(id - 1) as int].match_index >= nc))
                        &&& match old(state).cfg.clock_mode {
                            ClockMode::BoundedUncertainty =>
                                forall|k: int| 0 <= k < old(state).volatile.vol_log.spec_len()
                                    && old(state).volatile.vol_log.spec_entries()[k].term < old(state).volatile.staged_term ==>
                                        (old(state).volatile.vol_log.spec_entries()[k].ts.latest as int) + (old(state).cfg.lease_delta as int) < now.earliest as int,
                            ClockMode::LocalMonotonic =>
                                forall|k: int| 0 <= k < old(state).volatile.vol_log.spec_len()
                                    && old(state).volatile.vol_log.spec_entries()[k].term < old(state).volatile.staged_term ==>
                                        (old(state).volatile.vol_log.spec_local_ts()[k] as int) + (old(state).cfg.lease_delta as int) < now.earliest as int,
                        }
                    }))
                })
                &&& (old(state).volatile.role != Role::Leader ==> {
                    let dur_last = final(state).persisted.log.spec_last_index();
                    let cap = if durable_index < dur_last { durable_index } else { dur_last };
                    let sc = old(state).volatile.spec_staged_leader_commit();
                    let new_c = if sc > old(state).volatile.commit_index {
                        let cand = if sc < cap { sc } else { cap };
                        if cand > old(state).volatile.commit_index { cand } else { old(state).volatile.commit_index }
                    } else {
                        old(state).volatile.commit_index
                    };
                    &&& final(state).volatile.commit_index == new_c
                    &&& (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                        final(state).volatile.peers[k].match_index == old(state).volatile.peers[k].match_index)
                })
            }
        }),
))]
pub(crate) fn handle_persist_ack_wal(
    state: &mut NodeState,
    persist_id: PersistId,
    durable_index: LogIndex,
    durable_term: Term,
    now: ClockInterval,
    out: &mut StepEffects,
) {
    // Reject stale WAL completions whose (index, term) no longer matches vol_log, or
    // where `vol_log[durable_index]` was reverted back to a `.faulty` placeholder
    // by an intervening `become_follower`.
    // P1-4: Free any pending_sends bound to this stale persist_id so slots never leak.
    if !opt_u64_eq_val(state.volatile.vol_log.term_of(durable_index), durable_term)
        || state.volatile.vol_log.is_faulty(durable_index)
    {
        drop_pending_sends_exact(state, persist_id);
        return;
    }
    // P0-1 / D-5: Never advance or ack past a strictly earlier `.faulty` slot in `persisted.log`!
    if durable_index > state.persisted.log.anchor.index
        && state
            .persisted
            .log
            .has_faulty_upto(durable_index.saturating_sub(1))
    {
        record_repair_above_damaged_slot(state, durable_index, now);
        drop_pending_sends_exact(state, persist_id);
        return;
    }
    sync_persisted_log_to_wal(
        &mut state.persisted.log,
        &state.volatile.vol_log,
        durable_index,
        now,
    );
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof_decl! { let ghost synced_pers = state.persisted.log; }
    // P1-3: Recompute RecoveringHead role & lowest faulty slot strictly AFTER WAL sync!
    refresh_recovery_role(state);
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        assert(state.persisted.log == synced_pers);
    }

    // P0-6: Release follower AppendResp(ok) ONLY if persisted.term >= msg.term;
    // otherwise clear persist_id=0 so PersistAck(HardState) releases it!
    flush_pending_sends_after_wal(state, persist_id, out);

    if state.volatile.role == Role::Leader && NodeSet::valid_id(state.cfg.self_id) {
        let actual_durable = state.persisted.log.last_index();
        let self_peer = &mut state.volatile.peers[(state.cfg.self_id - 1) as usize];
        let advanced = actual_durable > self_peer.match_index;
        if advanced {
            self_peer.match_index = actual_durable;
        }
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            assert(state.volatile.spec_pending_sends() =~= spec_wal_kept(
                old(state).volatile.spec_pending_sends(),
                persist_id,
                old(state).persisted.term,
            ));
            assert(state.volatile.spec_pending_wal_writes() =~= old(state).volatile.spec_pending_wal_writes());
        }
        #[cfg(feature = "trace")]
        if advanced {
            out.push_trace(make_trace(state, "PersistLeaderWal", durable_index, 0));
        }
        try_advance_commit_and_apply(state, now, out);
    } else {
        // D-1: Advance follower commit_index up to staged_leader_commit ONLY now that
        // persisted.log has durably applied through durable_index!
        if state.volatile.staged_leader_commit > state.volatile.commit_index {
            let dur_last = state.persisted.log.last_index();
            let cap = if durable_index < dur_last {
                durable_index
            } else {
                dur_last
            };
            let new_c = if state.volatile.staged_leader_commit < cap {
                state.volatile.staged_leader_commit
            } else {
                cap
            };
            if new_c > state.volatile.commit_index && !state.persisted.log.has_faulty_upto(new_c) {
                state.volatile.commit_index = new_c;
            }
        }
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            assert(state.volatile.spec_pending_sends() =~= spec_wal_kept(
                old(state).volatile.spec_pending_sends(),
                persist_id,
                old(state).persisted.term,
            ));
            assert(state.volatile.spec_pending_wal_writes() =~= old(state).volatile.spec_pending_wal_writes());
        }
        #[cfg(feature = "trace")]
        {
            out.push_trace(make_trace(state, "HandleAppendReq", durable_index, 0));
        }
        drain_committed_applies(state, out);
    }
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        assert(state.persisted.log == synced_pers);
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(state).persisted.log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_anchor() == old(state).persisted.log.spec_anchor(),
        old(state).volatile.vol_log.spec_anchor().membership.voters_new.spec_bits() == 0u16,
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_voters().spec_contains(old(state).cfg.self_id),
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_members().spec_contains(old(state).cfg.self_id),
        old(state).volatile.role != Role::RecoveringHead,
        old(state).volatile.role != Role::PreCandidate,
        old(state).volatile.end_lease_committed_term == 0,
        forall|k: int| 0 <= k < MAX_PEERS as int ==> old(state).volatile.pending_departed_commit[k] == 0u64,
        old(state).volatile.dedup.spec_wf(),
        old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        forall|k: int| 0 <= k < old(state).volatile.spec_pending_wal_writes_len() ==>
            old(state).volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64,
        old(out).spec_wf(),
        !(kind is Snapshot),
        forall|j: int|
            0 <= j < old(state).persisted.log.spec_len()
            && j < old(state).volatile.vol_log.spec_len()
            && old(state).persisted.log.spec_entries()[j].term == old(state).volatile.vol_log.spec_entries()[j].term
            ==> old(state).persisted.log.spec_entries()[j].entry_hash == old(state).volatile.vol_log.spec_entries()[j].entry_hash,
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted.log.spec_wave1_clean(),
        final(state).volatile.vol_log.spec_wave1_clean(),
        final(state).persisted.log.spec_anchor() == old(state).persisted.log.spec_anchor(),
        final(state).volatile.vol_log.spec_anchor() == old(state).volatile.vol_log.spec_anchor(),
        forall|j: int|
            0 <= j < final(state).persisted.log.spec_len()
            && j < final(state).volatile.vol_log.spec_len()
            && final(state).persisted.log.spec_entries()[j].term == final(state).volatile.vol_log.spec_entries()[j].term
            ==> final(state).persisted.log.spec_entries()[j].entry_hash == final(state).volatile.vol_log.spec_entries()[j].entry_hash,
        spec_pers_entries_from(final(state).persisted.log, old(state).persisted.log, old(state).volatile.vol_log),
        final(state).volatile.role != Role::RecoveringHead,
        final(state).volatile.role != Role::PreCandidate,
        final(state).volatile.staged_term == old(state).volatile.staged_term,
        final(state).volatile.staged_voted_for == old(state).volatile.staged_voted_for,
        final(state).volatile.votes_granted == old(state).volatile.votes_granted,
        final(state).volatile.halted == old(state).volatile.halted,
        final(state).volatile.removal_latch == old(state).volatile.removal_latch,
        final(state).volatile.end_lease_proposed_term == old(state).volatile.end_lease_proposed_term,
        final(state).volatile.end_lease_committed_term == old(state).volatile.end_lease_committed_term,
        final(state).volatile.next_persist_id == old(state).volatile.next_persist_id,
        final(state).volatile.observed_max_clock == old(state).volatile.observed_max_clock,
        old(state).volatile.ctrl_query.target_index == 0 ==> final(state).volatile.ctrl_query.target_index == 0,
        forall|k: int| 0 <= k < MAX_PEERS as int ==> final(state).volatile.pending_departed_commit[k] == 0u64,
        final(state).volatile.dedup.spec_wf(),
        final(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        final(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        forall|k: int| 0 <= k < final(state).volatile.spec_pending_wal_writes_len() ==>
            final(state).volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64
            && old(state).volatile.spec_pending_wal_writes().contains(final(state).volatile.spec_pending_wal_writes()[k]),
        final(out).spec_wf(),
        old(out).spec_len() <= final(out).spec_len(),
        forall|k: int| 0 <= k < old(out).spec_len() ==> final(out).spec_effects()[k] == old(out).spec_effects()[k],
        match kind {
            PersistAckKind::HardState { term, voted_for } => {
                let new_pt = if term > old(state).persisted.term { term } else { old(state).persisted.term };
                let new_pv = if term > old(state).persisted.term {
                    voted_for
                } else if term == old(state).persisted.term && old(state).persisted.voted_for == 0 && voted_for != 0 {
                    voted_for
                } else {
                    old(state).persisted.voted_for
                };
                let promote = old(state).volatile.role == Role::Candidate
                    && new_pt == old(state).volatile.staged_term
                    && old(state).volatile.vol_log.spec_anchor().membership.spec_is_quorum(old(state).volatile.votes_granted);
                &&& final(state).persisted.term == new_pt
                &&& final(state).persisted.voted_for == new_pv
                &&& final(state).persisted.log == old(state).persisted.log
                &&& final(state).volatile.commit_index == old(state).volatile.commit_index
                &&& (forall|k: int| 0 <= k < final(state).volatile.spec_pending_sends_len() ==>
                    old(state).volatile.spec_pending_sends().contains(final(state).volatile.spec_pending_sends()[k]))
                &&& (!promote ==> (
                    final(state).volatile.role == old(state).volatile.role
                    && final(state).volatile.vol_log == old(state).volatile.vol_log
                    && final(state).volatile.spec_staged_leader_commit() == old(state).volatile.spec_staged_leader_commit()
                    && (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                        final(state).volatile.peers[k].match_index == old(state).volatile.peers[k].match_index)
                    && (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> {
                        let eff = #[trigger] final(out).spec_effects()[k];
                        eff is PersistWalEntry
                        || exists|j: int| 0 <= j < old(state).volatile.spec_pending_sends_len() && {
                            let ps = #[trigger] old(state).volatile.spec_pending_sends()[j];
                            (ps.persist_id == persist_id || ps.persist_id == 0)
                            && new_pt >= ps.min_persisted_term
                            && eff == spec_pending_send_effect(ps)
                        }
                    })
                ))
                &&& (promote ==> (
                    final(state).volatile.role == Role::Leader
                    && final(state).volatile.vol_log == old(state).persisted.log
                    && final(state).volatile.spec_staged_leader_commit() == old(state).volatile.commit_index
                    && final(state).volatile.spec_pending_wal_writes_len() == 0
                    && (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                        final(state).volatile.peers[k].match_index == (if k + 1 == old(state).cfg.self_id as int {
                            old(state).persisted.log.spec_last_index()
                        } else {
                            0u64
                        }))
                    && (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> {
                        let eff = #[trigger] final(out).spec_effects()[k];
                        eff is PersistWalEntry
                        || (exists|j: int| 0 <= j < old(state).volatile.spec_pending_sends_len() && {
                            let ps = #[trigger] old(state).volatile.spec_pending_sends()[j];
                            (ps.persist_id == persist_id || ps.persist_id == 0)
                            && new_pt >= ps.min_persisted_term
                            && eff == spec_pending_send_effect(ps)
                        })
                        || match eff {
                            Effect::NetSendControl { to, msg: m } =>
                                to != old(state).cfg.self_id
                                && old(state).persisted.log.spec_anchor().membership.spec_all_members().spec_contains(to)
                                && m == (NetMsg::AppendReq {
                                    term: old(state).volatile.staged_term,
                                    prev_idx: old(state).persisted.log.spec_last_index(),
                                    prev_term: old(state).persisted.log.spec_last_term(),
                                    prev_hash: old(state).persisted.log.spec_last_hash(),
                                    entry: None,
                                    leader_commit: old(state).volatile.commit_index,
                                }),
                            _ => false,
                        }
                    })
                ))
            },
            PersistAckKind::Wal { durable_index, durable_term } => {
                let stale = old(state).volatile.vol_log.spec_term_of(durable_index) != Some(durable_term);
                if stale {
                    final(state).persisted == old(state).persisted
                    && final(state).volatile.spec_same_except_pending_sends(old(state).volatile)
                    && final(state).volatile.spec_pending_sends() == spec_drop_sends_exact(
                        old(state).volatile.spec_pending_sends(),
                        persist_id,
                    )
                    && final(out).spec_effects() == old(out).spec_effects()
                } else {
                    let new_pers_abs = crate::reflex_spec::follower_wal_pers_log(
                        old(state).persisted.log.spec_abs_log(),
                        old(state).volatile.vol_log.spec_abs_log(),
                        durable_index as nat,
                    );
                    &&& final(state).persisted.term == old(state).persisted.term
                    &&& final(state).persisted.voted_for == old(state).persisted.voted_for
                    &&& final(state).persisted.log.spec_abs_log() == new_pers_abs
                    &&& final(state).volatile.role == old(state).volatile.role
                    &&& final(state).volatile.vol_log == old(state).volatile.vol_log
                    &&& final(state).volatile.spec_staged_leader_commit() == old(state).volatile.spec_staged_leader_commit()
                    &&& final(state).volatile.spec_pending_sends() == spec_wal_kept(
                        old(state).volatile.spec_pending_sends(),
                        persist_id,
                        old(state).persisted.term,
                    )
                    &&& (forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==> {
                        let eff = #[trigger] final(out).spec_effects()[k];
                        eff is ApplyCommitted
                        || exists|j: int| 0 <= j < old(state).volatile.spec_pending_sends_len() && {
                            let ps = #[trigger] old(state).volatile.spec_pending_sends()[j];
                            ps.persist_id == persist_id
                            && old(state).persisted.term >= ps.min_persisted_term
                            && eff == spec_pending_send_effect(ps)
                        }
                    })
                    &&& (old(state).volatile.role == Role::Leader ==> {
                        let si = (old(state).cfg.self_id - 1) as int;
                        let dur_last = final(state).persisted.log.spec_last_index();
                        let new_self_m = if dur_last > old(state).volatile.peers[si].match_index {
                            dur_last
                        } else {
                            old(state).volatile.peers[si].match_index
                        };
                        &&& final(state).volatile.peers[si].match_index == new_self_m
                        &&& (forall|k: int| 0 <= k < MAX_PEERS as int && k != si ==>
                            final(state).volatile.peers[k].match_index == old(state).volatile.peers[k].match_index)
                        &&& final(state).volatile.commit_index >= old(state).volatile.commit_index
                        &&& (final(state).volatile.commit_index > old(state).volatile.commit_index ==> ({
                            let nc = final(state).volatile.commit_index;
                            let voters = old(state).volatile.vol_log.spec_anchor().membership.voters_old;
                            &&& 1 <= nc as int <= old(state).volatile.vol_log.spec_len()
                            &&& old(state).volatile.vol_log.spec_entries()[nc as int - 1].term == old(state).volatile.staged_term
                            &&& (exists|rep: NodeSet|
                                old(state).volatile.vol_log.spec_anchor().membership.spec_is_quorum(rep)
                                && (forall|id: NodeId| #[trigger] rep.spec_contains(id) ==>
                                    voters.spec_contains(id) && final(state).volatile.peers[(id - 1) as int].match_index >= nc))
                            &&& match old(state).cfg.clock_mode {
                                ClockMode::BoundedUncertainty =>
                                    forall|k: int| 0 <= k < old(state).volatile.vol_log.spec_len()
                                        && old(state).volatile.vol_log.spec_entries()[k].term < old(state).volatile.staged_term ==>
                                            (old(state).volatile.vol_log.spec_entries()[k].ts.latest as int) + (old(state).cfg.lease_delta as int) < now.earliest as int,
                                ClockMode::LocalMonotonic =>
                                    forall|k: int| 0 <= k < old(state).volatile.vol_log.spec_len()
                                        && old(state).volatile.vol_log.spec_entries()[k].term < old(state).volatile.staged_term ==>
                                            (old(state).volatile.vol_log.spec_local_ts()[k] as int) + (old(state).cfg.lease_delta as int) < now.earliest as int,
                            }
                        }))
                    })
                    &&& (old(state).volatile.role != Role::Leader ==> {
                        let dur_last = final(state).persisted.log.spec_last_index();
                        let cap = if durable_index < dur_last { durable_index } else { dur_last };
                        let sc = old(state).volatile.spec_staged_leader_commit();
                        let new_c = if sc > old(state).volatile.commit_index {
                            let cand = if sc < cap { sc } else { cap };
                            if cand > old(state).volatile.commit_index { cand } else { old(state).volatile.commit_index }
                        } else {
                            old(state).volatile.commit_index
                        };
                        &&& final(state).volatile.commit_index == new_c
                        &&& (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                            final(state).volatile.peers[k].match_index == old(state).volatile.peers[k].match_index)
                    })
                }
            },
            PersistAckKind::Snapshot { .. } => true,
        },
))]
pub(crate) fn handle_persist_ack(
    state: &mut NodeState,
    persist_id: PersistId,
    kind: PersistAckKind,
    now: ClockInterval,
    out: &mut StepEffects,
) {
    match kind {
        PersistAckKind::HardState { term, voted_for } => {
            handle_persist_ack_hardstate(state, persist_id, term, voted_for, now, out);
        }
        PersistAckKind::Wal {
            durable_index,
            durable_term,
        } => {
            handle_persist_ack_wal(state, persist_id, durable_index, durable_term, now, out);
        }
        PersistAckKind::Snapshot { anchor_index } => {
            #[cfg(feature = "fault-injection")]
            let bug_keep_tail = state.mutants.stale_snapshot_keep_tail;
            #[cfg(not(feature = "fault-injection"))]
            let bug_keep_tail = false;

            // P0-4, D-13, Bug 13, Bug 10 & Bug 6:
            // - If this ack matches the currently staged InstallSnapshot, install the exact
            //   received `SnapshotAnchor` verbatim.
            // - Otherwise (local compaction), IGNORE any confirmation for `anchor_index > applied_index`
            //   (Bug 13: a host compacts ONLY what it has applied!), allow compacting past committed
            //   & applied faulty slots with known metadata (Bug 10), and embed `dedup_ring` (Bug 6)!
            let (new_anchor, reply_to) = if persist_id == state.volatile.staged_snapshot_id
                && state.volatile.staged_snapshot_id != 0
                && state.volatile.staged_snapshot_anchor.index == anchor_index
            {
                let a = state.volatile.staged_snapshot_anchor;
                let from = state.volatile.staged_snapshot_from;
                state.volatile.staged_snapshot_id = 0;
                state.volatile.staged_snapshot_from = 0;
                (a, from)
            } else {
                match build_local_snapshot_anchor(state, anchor_index) {
                    Some(a) => (a, 0),
                    None => {
                        // Clear matching `staged_compaction_index` so a rejected or superseded
                        // local compaction ack cannot stick future Bug 20 snapshot refreshes.
                        if state.volatile.staged_compaction_index != 0
                            && anchor_index >= state.volatile.staged_compaction_index
                        {
                            state.volatile.staged_compaction_index = 0;
                        }
                        return;
                    }
                }
            };

            let prev_applied = state.volatile.applied_index;
            let prev_known_leader_commit = state.volatile.known_leader_commit;
            // Evaluate committed removal transition BEFORE `install_snapshot`
            // compacts away `LeaveJoint` from `persisted.log`, so local compaction can ONLY
            // close `removal_latch` after a genuine committed removal transition when caught up.
            let local_removal_ok = if reply_to == 0 {
                state
                    .persisted
                    .log
                    .committed_removal_transitioned_out(new_anchor.index, state.cfg.self_id)
            } else {
                false
            };
            // Bug 6 & P0-1: Restore client deduplication ring from snapshot anchor (replacing if
            // snapshot advances >= prev_applied, or starting from the older `new_anchor.dedup_ring`
            // and replaying newer `state.volatile.dedup` chronologically on top so newer entries
            // are NEVER evicted by older snapshot records!). Ignore stale snapshots that do not
            // advance `persisted.log.anchor.index`.
            if new_anchor.index > state.persisted.log.anchor.index {
                state.persisted.dedup = new_anchor.dedup_ring;
                if new_anchor.index >= prev_applied {
                    state.volatile.dedup = new_anchor.dedup_ring;
                } else if !new_anchor.dedup_ring.is_empty() {
                    let mut merged = new_anchor.dedup_ring;
                    let cur_dedup = state.volatile.dedup;
                    let start = if cur_dedup.len() == crate::types::MAX_DEDUP_ENTRIES {
                        cur_dedup.cursor()
                    } else {
                        0
                    };
                    let mut di = 0;
                    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
                        invariant
                            false,
                        decreases cur_dedup.spec_len() - di,
                    ))]
                    while di < cur_dedup.len() {
                        let idx = (start + di) % crate::types::MAX_DEDUP_ENTRIES;
                        if let Some(de) = cur_dedup.get(idx) {
                            merged.record(de.client_id, de.seq_no, de.applied_index);
                        }
                        di += 1;
                    }
                    state.volatile.dedup = merged;
                }
            }

            // Compact persisted.log and vol_log independently — never overwrite
            // vol_log = persisted.log (which would erase leader's forwarded suffix).
            state
                .persisted
                .log
                .install_snapshot_inner(new_anchor, bug_keep_tail, now.earliest);
            state
                .volatile
                .vol_log
                .install_snapshot_inner(new_anchor, bug_keep_tail, now.earliest);
            // P0-2: Drop any deferred WAL writes now compacted or superseded by the snapshot.
            prune_pending_wal_writes(state);
            if new_anchor.index >= state.volatile.staged_compaction_index {
                state.volatile.staged_compaction_index = 0;
            }
            if anchor_index > state.volatile.commit_index {
                state.volatile.commit_index = anchor_index;
            }
            if anchor_index > state.volatile.staged_leader_commit {
                state.volatile.staged_leader_commit = anchor_index;
            }
            if anchor_index > state.volatile.known_leader_commit {
                state.volatile.known_leader_commit = anchor_index;
            }
            if anchor_index > state.volatile.applied_index {
                state.volatile.applied_index = anchor_index;
            }
            // P1-3: Snapshot covering faulty slots clears RecoveringHead / advances target.
            refresh_recovery_role(state);

            // Close `etcd#22442`: truncate WAL strictly `idx <= anchor_index`
            let truncate_upto = if bug_keep_tail {
                anchor_index.saturating_sub(1)
            } else {
                anchor_index
            };
            out.push(Effect::TruncateWal {
                upto_index: truncate_upto,
            });
            if !new_anchor
                .membership
                .all_members()
                .contains(state.cfg.self_id)
                && !state
                    .volatile
                    .vol_log
                    .latest_membership()
                    .all_members()
                    .contains(state.cfg.self_id)
                && new_anchor.index >= prev_known_leader_commit
                && (reply_to != 0 || local_removal_ok)
                && !state.persisted.log.has_any_faulty()
            {
                state.volatile.removal_latch = true;
            }
            // P1-1 & P0-6: Acknowledge received InstallSnapshot to leader once durable!
            if reply_to != 0 {
                let resp = NetMsg::AppendResp {
                    term: state.volatile.staged_term,
                    success: true,
                    match_idx: anchor_index,
                    conflict_idx: 0,
                    conflict_term: 0,
                };
                if state.persisted.term >= state.volatile.staged_term {
                    out.push(Effect::NetSendControl {
                        to: reply_to,
                        msg: resp,
                    });
                } else {
                    queue_pending_send(state, 0, reply_to, true, resp);
                }
            }
        }
    }
}

fn handle_local_corrupt_slot(
    state: &mut NodeState,
    index: LogIndex,
    is_proven_torn_tail: bool,
    out: &mut StepEffects,
) {
    #[cfg(feature = "fault-injection")]
    let bug_trunc = state.mutants.truncate_corrupt_tail;
    #[cfg(not(feature = "fault-injection"))]
    let bug_trunc = false;

    // P0-5 & D-44c: Proven torn-tail truncation is ONLY legal at the exact tail
    // `index == persisted.log.last_index()` for uncommitted slots on non-Leaders!
    let allow_proven_trunc = is_proven_torn_tail
        && index == state.persisted.log.last_index()
        && index > state.volatile.commit_index
        && state.volatile.role != Role::Leader;

    if allow_proven_trunc || (bug_trunc && index == state.persisted.log.last_index()) {
        // Proven uncommitted torn tail (all 5 TigerBeetle conditions) OR NC2 mutant: truncate
        state
            .persisted
            .log
            .truncate_tail_to(index.saturating_sub(1));
        state
            .volatile
            .vol_log
            .truncate_tail_to(index.saturating_sub(1));
        prune_pending_wal_writes(state);
        if bug_trunc && state.volatile.commit_index >= index {
            state.volatile.commit_index = index.saturating_sub(1);
        }
        refresh_recovery_role(state);
        return;
    }

    // CTRL safe rule: mark `.faulty`, NEVER truncate locally, stop voting if uncommitted,
    // invalidate queued votes/append acks past the damaged slot, and query peers for
    // hash-verified repair or `quorum_nack_prepare`!
    // If the log already holds another entry in this slot, that one is not damaged: its write is
    // still on its way. A lost header (hash 0) does not tell which entry the slot held.
    let old_hash = state.persisted.log.hash_of(index);
    let is_replaced = match (old_hash, state.volatile.vol_log.hash_of(index)) {
        (Some(old), Some(new)) => old != 0 && new != old,
        _ => false,
    };
    if state.persisted.log.mark_faulty(index) {
        if !is_replaced {
            state.volatile.vol_log.mark_faulty(index);
        }
        prune_pending_wal_writes(state);
        drop_pending_append_acks_from(state, index);
        if index > state.volatile.commit_index {
            state.volatile.role = Role::RecoveringHead;
            state.volatile.pending_departed_commit = [0; MAX_PEERS];
            drop_pending_election_sends(state);
        }
        refresh_recovery_role(state);
        let target = state.volatile.ctrl_query.target_index;
        if target > 0 {
            let membership = state.persisted.log.latest_membership();
            broadcast_to_voters(
                state,
                membership,
                true,
                NetMsg::CtrlRepairReq {
                    term: state.volatile.staged_term,
                    index: target,
                },
                out,
            );
        }
    }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    r =>
    requires
        state.volatile.vol_log.spec_wf(),
    ensures
        state.volatile.vol_log.spec_anchor().index == 0
        && state.volatile.end_lease_committed_term == 0
        && r ==> match state.cfg.clock_mode {
            ClockMode::BoundedUncertainty =>
                forall|k: int| 0 <= k < state.volatile.vol_log.spec_len()
                    && state.volatile.vol_log.spec_entries()[k].term < state.volatile.staged_term ==>
                        (state.volatile.vol_log.spec_entries()[k].ts.latest as int) + (state.cfg.lease_delta as int) < now.earliest as int,
            ClockMode::LocalMonotonic =>
                forall|k: int| 0 <= k < state.volatile.vol_log.spec_len()
                    && state.volatile.vol_log.spec_entries()[k].term < state.volatile.staged_term ==>
                        (state.volatile.vol_log.spec_local_ts()[k] as int) + (state.cfg.lease_delta as int) < now.earliest as int,
        },
))]
fn can_commit_under_lease_guard(state: &NodeState, now: ClockInterval) -> bool {
    #[cfg(feature = "fault-injection")]
    if state.mutants.skip_lease_commit_deferral {
        return true;
    }
    let cur_term = state.volatile.staged_term;
    // Planned handover: skip the wait when the newest prior-term entry belongs to the term
    // whose `EndLease` committed. That leader stopped serving reads when it proposed the
    // entry, and waited out every older lease before committing it. An entry from any later
    // term means another leader may hold a lease, so the wait applies.
    let ended_term = state.volatile.end_lease_committed_term;
    if ended_term > 0 {
        let newest_prior = state.volatile.vol_log.last_prior_term_index(cur_term);
        let newest_prior_term = state.volatile.vol_log.term_of(newest_prior).unwrap_or(0);
        if newest_prior_term == ended_term {
            return true;
        }
    }
    match state.cfg.clock_mode {
        ClockMode::BoundedUncertainty => {
            match state.volatile.vol_log.max_prior_term_ts_latest(cur_term) {
                None => true,
                Some(max_ts) => max_ts.saturating_add(state.cfg.lease_delta) < now.earliest,
            }
        }
        ClockMode::LocalMonotonic => match state.volatile.vol_log.max_prior_term_local_ts(cur_term)
        {
            None => true,
            Some(max_local) => {
                let wait = state
                    .cfg
                    .lease_delta
                    .saturating_add(state.cfg.drift_epsilon);
                max_local.saturating_add(wait) < now.earliest
            }
        },
    }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(state).persisted.log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_anchor() == old(state).persisted.log.spec_anchor(),
        old(state).volatile.vol_log.spec_anchor().membership.voters_new.spec_bits() == 0u16,
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_voters().spec_contains(old(state).cfg.self_id),
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_members().spec_contains(old(state).cfg.self_id),
        old(state).volatile.end_lease_committed_term == 0,
        old(state).volatile.dedup.spec_wf(),
        old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        old(out).spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.vol_log == old(state).volatile.vol_log,
        final(state).volatile.role == old(state).volatile.role,
        final(state).volatile.staged_term == old(state).volatile.staged_term,
        final(state).volatile.staged_voted_for == old(state).volatile.staged_voted_for,
        final(state).volatile.spec_staged_leader_commit() == old(state).volatile.spec_staged_leader_commit(),
        final(state).volatile.votes_granted == old(state).volatile.votes_granted,
        final(state).volatile.peers == old(state).volatile.peers,
        final(state).volatile.spec_pending_sends() == old(state).volatile.spec_pending_sends(),
        final(state).volatile.spec_pending_sends_len() == old(state).volatile.spec_pending_sends_len(),
        final(state).volatile.spec_pending_wal_writes() == old(state).volatile.spec_pending_wal_writes(),
        final(state).volatile.spec_pending_wal_writes_len() == old(state).volatile.spec_pending_wal_writes_len(),
        final(state).volatile.next_persist_id == old(state).volatile.next_persist_id,
        final(state).volatile.observed_max_clock == old(state).volatile.observed_max_clock,
        final(state).volatile.halted == old(state).volatile.halted,
        final(state).volatile.removal_latch == old(state).volatile.removal_latch,
        final(state).volatile.end_lease_proposed_term == old(state).volatile.end_lease_proposed_term,
        final(state).volatile.end_lease_committed_term == old(state).volatile.end_lease_committed_term,
        final(state).volatile.spec_staged_snapshot_id() == old(state).volatile.spec_staged_snapshot_id(),
        final(state).volatile.spec_staged_compaction_index() == old(state).volatile.spec_staged_compaction_index(),
        final(state).volatile.ctrl_query == old(state).volatile.ctrl_query,
        final(state).volatile.pending_departed_commit == old(state).volatile.pending_departed_commit,
        final(state).volatile.dedup.spec_wf(),
        final(state).volatile.commit_index >= old(state).volatile.commit_index,
        final(state).volatile.commit_index > old(state).volatile.commit_index ==> ({
            let nc = final(state).volatile.commit_index;
            let voters = old(state).volatile.vol_log.spec_anchor().membership.voters_old;
            &&& old(state).volatile.role == Role::Leader
            &&& 1 <= nc as int <= old(state).volatile.vol_log.spec_len()
            &&& old(state).volatile.vol_log.spec_entries()[nc as int - 1].term == old(state).volatile.staged_term
            &&& (exists|rep: NodeSet|
                old(state).volatile.vol_log.spec_anchor().membership.spec_is_quorum(rep)
                && (forall|id: NodeId| #[trigger] rep.spec_contains(id) ==>
                    voters.spec_contains(id) && old(state).volatile.peers[(id - 1) as int].match_index >= nc))
            &&& match old(state).cfg.clock_mode {
                ClockMode::BoundedUncertainty =>
                    forall|k: int| 0 <= k < old(state).volatile.vol_log.spec_len()
                        && old(state).volatile.vol_log.spec_entries()[k].term < old(state).volatile.staged_term ==>
                            (old(state).volatile.vol_log.spec_entries()[k].ts.latest as int) + (old(state).cfg.lease_delta as int) < now.earliest as int,
                ClockMode::LocalMonotonic =>
                    forall|k: int| 0 <= k < old(state).volatile.vol_log.spec_len()
                        && old(state).volatile.vol_log.spec_entries()[k].term < old(state).volatile.staged_term ==>
                            (old(state).volatile.vol_log.spec_local_ts()[k] as int) + (old(state).cfg.lease_delta as int) < now.earliest as int,
            }
        }),
        final(out).spec_wf(),
        old(out).spec_len() <= final(out).spec_len(),
        forall|k: int| 0 <= k < old(out).spec_len() ==> final(out).spec_effects()[k] == old(out).spec_effects()[k],
        forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==>
            final(out).spec_effects()[k] is ApplyCommitted,
))]
fn try_advance_commit_and_apply(state: &mut NodeState, now: ClockInterval, out: &mut StepEffects) {
    try_advance_commit_and_apply_inner(state, now, out, true);
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(state).persisted.log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_anchor() == old(state).persisted.log.spec_anchor(),
        old(state).volatile.vol_log.spec_anchor().membership.voters_new.spec_bits() == 0u16,
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_voters().spec_contains(old(state).cfg.self_id),
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_members().spec_contains(old(state).cfg.self_id),
        old(state).volatile.end_lease_committed_term == 0,
        old(state).volatile.dedup.spec_wf(),
        old(state).volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        old(state).volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
        old(out).spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.vol_log == old(state).volatile.vol_log,
        final(state).volatile.role == old(state).volatile.role,
        final(state).volatile.staged_term == old(state).volatile.staged_term,
        final(state).volatile.staged_voted_for == old(state).volatile.staged_voted_for,
        final(state).volatile.spec_staged_leader_commit() == old(state).volatile.spec_staged_leader_commit(),
        final(state).volatile.votes_granted == old(state).volatile.votes_granted,
        final(state).volatile.peers == old(state).volatile.peers,
        final(state).volatile.spec_pending_sends() == old(state).volatile.spec_pending_sends(),
        final(state).volatile.spec_pending_sends_len() == old(state).volatile.spec_pending_sends_len(),
        final(state).volatile.spec_pending_wal_writes() == old(state).volatile.spec_pending_wal_writes(),
        final(state).volatile.spec_pending_wal_writes_len() == old(state).volatile.spec_pending_wal_writes_len(),
        final(state).volatile.next_persist_id == old(state).volatile.next_persist_id,
        final(state).volatile.observed_max_clock == old(state).volatile.observed_max_clock,
        final(state).volatile.halted == old(state).volatile.halted,
        final(state).volatile.removal_latch == old(state).volatile.removal_latch,
        final(state).volatile.end_lease_proposed_term == old(state).volatile.end_lease_proposed_term,
        final(state).volatile.end_lease_committed_term == old(state).volatile.end_lease_committed_term,
        final(state).volatile.spec_staged_snapshot_id() == old(state).volatile.spec_staged_snapshot_id(),
        final(state).volatile.spec_staged_compaction_index() == old(state).volatile.spec_staged_compaction_index(),
        final(state).volatile.ctrl_query == old(state).volatile.ctrl_query,
        final(state).volatile.pending_departed_commit == old(state).volatile.pending_departed_commit,
        final(state).volatile.dedup.spec_wf(),
        final(state).volatile.commit_index >= old(state).volatile.commit_index,
        final(state).volatile.commit_index > old(state).volatile.commit_index ==> ({
            let nc = final(state).volatile.commit_index;
            let voters = old(state).volatile.vol_log.spec_anchor().membership.voters_old;
            &&& old(state).volatile.role == Role::Leader
            &&& 1 <= nc as int <= old(state).volatile.vol_log.spec_len()
            &&& old(state).volatile.vol_log.spec_entries()[nc as int - 1].term == old(state).volatile.staged_term
            &&& (exists|rep: NodeSet|
                old(state).volatile.vol_log.spec_anchor().membership.spec_is_quorum(rep)
                && (forall|id: NodeId| #[trigger] rep.spec_contains(id) ==>
                    voters.spec_contains(id) && old(state).volatile.peers[(id - 1) as int].match_index >= nc))
            &&& match old(state).cfg.clock_mode {
                ClockMode::BoundedUncertainty =>
                    forall|k: int| 0 <= k < old(state).volatile.vol_log.spec_len()
                        && old(state).volatile.vol_log.spec_entries()[k].term < old(state).volatile.staged_term ==>
                            (old(state).volatile.vol_log.spec_entries()[k].ts.latest as int) + (old(state).cfg.lease_delta as int) < now.earliest as int,
                ClockMode::LocalMonotonic =>
                    forall|k: int| 0 <= k < old(state).volatile.vol_log.spec_len()
                        && old(state).volatile.vol_log.spec_entries()[k].term < old(state).volatile.staged_term ==>
                            (old(state).volatile.vol_log.spec_local_ts()[k] as int) + (old(state).cfg.lease_delta as int) < now.earliest as int,
            }
        }),
        final(out).spec_wf(),
        old(out).spec_len() <= final(out).spec_len(),
        forall|k: int| 0 <= k < old(out).spec_len() ==> final(out).spec_effects()[k] == old(out).spec_effects()[k],
        forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==>
            final(out).spec_effects()[k] is ApplyCommitted,
))]
fn try_advance_commit_and_apply_inner(
    state: &mut NodeState,
    now: ClockInterval,
    out: &mut StepEffects,
    drain_applies: bool,
) {
    if state.volatile.role != Role::Leader {
        return;
    }
    if !can_commit_under_lease_guard(state, now) {
        return;
    }

    let membership = state.volatile.vol_log.latest_membership();
    let last_idx = state.volatile.vol_log.last_index();
    let mut candidate_commit = state.volatile.commit_index;

    let mut idx = state.volatile.commit_index.saturating_add(1);
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        invariant
            *state == *old(state),
            *out == *old(out),
            state.persisted.log.spec_wave1_clean(),
            state.volatile.vol_log.spec_wave1_clean(),
            state.volatile.vol_log.spec_anchor() == state.persisted.log.spec_anchor(),
            membership == state.volatile.vol_log.spec_anchor().membership,
            membership.voters_new.spec_bits() == 0u16,
            last_idx == state.volatile.vol_log.spec_last_index(),
            last_idx <= MAX_LOG_WINDOW as u64,
            idx == state.volatile.commit_index.saturating_add(1) || idx > state.volatile.commit_index,
            idx <= last_idx ==> idx > state.volatile.commit_index,
            idx >= 1,
            candidate_commit >= state.volatile.commit_index,
            candidate_commit > state.volatile.commit_index ==> (
                1 <= candidate_commit as int <= state.volatile.vol_log.spec_len()
                && state.volatile.vol_log.spec_entries()[candidate_commit as int - 1].term == state.volatile.staged_term
                && (exists|rep: NodeSet|
                    membership.spec_is_quorum(rep)
                    && (forall|id: NodeId| #[trigger] rep.spec_contains(id) ==>
                        membership.voters_old.spec_contains(id) && state.volatile.peers[(id - 1) as int].match_index >= candidate_commit))
            ),
        decreases if idx <= last_idx { (last_idx - idx + 1) as int } else { 0int },
    ))]
    while idx <= last_idx {
        if opt_u64_eq_val(
            state.volatile.vol_log.term_of(idx),
            state.volatile.staged_term,
        ) {
            let mut replicated = NodeSet::EMPTY;
            let mut id: NodeId = 1;
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                assert forall|nid: NodeId| #[trigger] replicated.spec_contains(nid) implies
                    membership.voters_old.spec_contains(nid) && state.volatile.peers[(nid - 1) as int].match_index >= idx by {
                    NodeSet::lemma_empty_contains(nid);
                }
            }
            #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
                invariant
                    1 <= id <= (MAX_PEERS as u16) + 1,
                    membership.voters_new.spec_bits() == 0u16,
                    forall|nid: NodeId| #[trigger] replicated.spec_contains(nid) ==>
                        membership.voters_old.spec_contains(nid) && state.volatile.peers[(nid - 1) as int].match_index >= idx,
                decreases (MAX_PEERS as int) + 1 - (id as int),
            ))]
            while (id as usize) <= MAX_PEERS {
                if membership.all_voters().contains(id)
                    && state.volatile.peers[(id - 1) as usize].match_index >= idx
                {
                    #[cfg(verus_keep_ghost)]
                    vstd::prelude::proof! {
                        assert(membership.voters_old.spec_contains(id)) by {
                            let a = membership.voters_old.spec_bits();
                            assert((a | 0u16) == a) by (bit_vector);
                        }
                        assert forall|nid: NodeId| #[trigger] replicated.spec_insert(id).spec_contains(nid)
                        implies nid == id || replicated.spec_contains(nid) by {
                            replicated.lemma_insert_contains(id, nid);
                        }
                    }
                    replicated = replicated.insert(id);
                }
                id += 1;
            }
            if membership.is_quorum(replicated) {
                candidate_commit = idx;
            }
        }
        idx += 1;
    }

    if candidate_commit > state.volatile.commit_index {
        let old_commit = state.volatile.commit_index;
        state.volatile.commit_index = candidate_commit;
        if candidate_commit > state.volatile.known_leader_commit {
            state.volatile.known_leader_commit = candidate_commit;
        }

        #[cfg(feature = "trace")]
        {
            out.push_trace(make_trace(state, "AdvanceCommitIndex", candidate_commit, 0));
            out.push_trace(make_trace(state, "ReplicateExisting", candidate_commit, 0));
        }

        // P1-5 & Bug 7: Scan newly committed entries `(old_commit + 1)..=candidate_commit` for
        // EnterJoint / EndLease / LeaveJoint, and decide step-down & RemovalLatch strictly from
        // the NEWEST committed configuration (`membership_at(candidate_commit)`):
        // - Step down if not in `all_voters()`
        // - Close `removal_latch` ONLY if not in `all_members()` (demoted learners stay open!)
        let mut pending_leave: Option<Membership> = None;
        let mut scan = old_commit.saturating_add(1);
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                pending_leave is None,
                candidate_commit <= MAX_LOG_WINDOW as u64,
                scan >= 1,
                state.persisted.log.spec_wave1_clean(),
                state.volatile.vol_log.spec_wave1_clean(),
                state.cfg == old(state).cfg,
                state.persisted == old(state).persisted,
                state.volatile == (VolatileState {
                    commit_index: candidate_commit,
                    known_leader_commit: if candidate_commit > old(state).volatile.known_leader_commit {
                        candidate_commit
                    } else {
                        old(state).volatile.known_leader_commit
                    },
                    ..old(state).volatile
                }),
                *out == *old(out),
            decreases if scan <= candidate_commit { (candidate_commit - scan + 1) as int } else { 0int },
        ))]
        while scan <= candidate_commit {
            if let Some(e) = state.volatile.vol_log.get(scan) {
                #[cfg(verus_keep_ghost)]
                vstd::prelude::proof! {
                    assert(e == state.volatile.vol_log.spec_entries()[(scan - 1) as int]);
                }
                note_committed_config(state, e);
                match e.kind {
                    EntryKind::EnterJoint(joint_cfg) => {
                        pending_leave = Some(joint_cfg);
                    }
                    EntryKind::EndLease => {
                        state.volatile.end_lease_committed_term = e.term;
                    }
                    EntryKind::LeaveJoint(_) => {
                        pending_leave = None;
                    }
                    EntryKind::Data | EntryKind::NoOp => {}
                }
            }
            scan += 1;
        }

        let newest_committed_cfg = state.volatile.vol_log.membership_at(candidate_commit);
        let latest_cfg = state.volatile.vol_log.latest_membership();
        let should_step_down = bool_and(
            !newest_committed_cfg.is_joint(),
            !newest_committed_cfg
                .all_voters()
                .contains(state.cfg.self_id),
        );

        if should_step_down {
            // Bug 7: Demoted learner steps down from Leader but KEEPS RemovalLatch open!
            // Close RemovalLatch ONLY when absent from `all_members()` in both newest committed
            // and latest log configuration.
            if !newest_committed_cfg
                .all_members()
                .contains(state.cfg.self_id)
                && !latest_cfg.all_members().contains(state.cfg.self_id)
            {
                state.volatile.removal_latch = true;
            }
            become_follower(state, state.volatile.staged_term, 0, now.earliest);
        } else {
            // D-24: AutoLeave MUST enforce LSU == MaxLSU when Liveness Fabric is enabled!
            match pending_leave {
                Some(joint_cfg)
                    if state.volatile.vol_log.latest_membership().is_joint()
                        && !lsu_blocks_reconfig(
                            state.cfg.liveness_fabric_enabled,
                            state.volatile.current_lsu,
                            state.volatile.max_lsu,
                        ) =>
                {
                    handle_propose(
                        state,
                        0,
                        0,
                        0,
                        0,
                        0,
                        EntryKind::LeaveJoint(joint_cfg.leave_joint()),
                        now,
                        out,
                    );
                }
                _ => {}
            }
        }

        if drain_applies {
            drain_committed_applies(state, out);
        }
    }
}

/// Notes the replicas that a committed configuration entry removed or kept.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).volatile.vol_log.spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile == (VolatileState {
            pending_departed_commit: final(state).volatile.pending_departed_commit,
            ..old(state).volatile
        }),
        (e.kind is Data || e.kind is NoOp) ==> *final(state) == *old(state),
))]
fn note_committed_config(state: &mut NodeState, e: EntryMeta) {
    match e.kind {
        EntryKind::EnterJoint(joint_cfg) => {
            update_departure_notices(state, joint_cfg.all_members(), NodeSet::EMPTY, e.index);
        }
        EntryKind::LeaveJoint(new_cfg) => {
            let (_, departed) = state.volatile.vol_log.committed_departures(e.index);
            update_departure_notices(state, new_cfg.all_members(), departed, e.index);
        }
        EntryKind::Data | EntryKind::NoOp | EntryKind::EndLease => {}
    }
}

/// Rebuilds the removal notices from the committed part of the log.
///
/// The leader that committed a removal can stop before the removed replica hears of it. That
/// replica is no longer a member, so without this the next leader would never contact it.
/// A removal that is already compacted into the snapshot cannot be rebuilt.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).volatile.vol_log.spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile == (VolatileState {
            pending_departed_commit: final(state).volatile.pending_departed_commit,
            ..old(state).volatile
        }),
        old(state).volatile.vol_log.spec_wave1_clean() ==> *final(state) == *old(state),
))]
fn restore_departure_notices(state: &mut NodeState) {
    let last = state
        .volatile
        .commit_index
        .min(state.volatile.vol_log.last_index());
    let mut scan = state.volatile.vol_log.anchor.index;
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        invariant
            old(state).volatile.vol_log.spec_wf(),
            last <= old(state).volatile.vol_log.spec_last_index(),
            old(state).volatile.vol_log.spec_anchor().index <= scan,
            state.cfg == old(state).cfg,
            state.persisted == old(state).persisted,
            state.volatile == (VolatileState {
                pending_departed_commit: state.volatile.pending_departed_commit,
                ..old(state).volatile
            }),
            old(state).volatile.vol_log.spec_wave1_clean() ==> *state == *old(state),
        decreases if scan < last { (last - scan) as int } else { 0int },
    ))]
    while scan < last {
        scan += 1;
        if let Some(e) = state.volatile.vol_log.get(scan) {
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                if old(state).volatile.vol_log.spec_wave1_clean() {
                    assert(e == state.volatile.vol_log.spec_entries()[(scan - 1) as int]);
                }
            }
            note_committed_config(state, e);
        }
    }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile == (VolatileState {
            pending_departed_commit: final(state).volatile.pending_departed_commit,
            ..old(state).volatile
        }),
))]
fn update_departure_notices(
    state: &mut NodeState,
    members: NodeSet,
    departed: NodeSet,
    index: LogIndex,
) {
    let mut id: NodeId = 1;
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        invariant
            1 <= id <= (MAX_PEERS as u16) + 1,
            state.cfg == old(state).cfg,
            state.persisted == old(state).persisted,
            state.volatile == (VolatileState {
                pending_departed_commit: state.volatile.pending_departed_commit,
                ..old(state).volatile
            }),
        decreases (MAX_PEERS as int) + 1 - (id as int),
    ))]
    while (id as usize) <= MAX_PEERS {
        let peer_idx = (id - 1) as usize;
        if departed.contains(id) {
            state.volatile.pending_departed_commit[peer_idx] = index;
        } else if members.contains(id) {
            state.volatile.pending_departed_commit[peer_idx] = 0;
        }
        id += 1;
    }
}

/// Rule P4: Deliver committed entries to local state machine ONLY up to
/// `min(commit_index, persisted.log.last_index())`, with retry-invariant dedup.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
    requires
        old(state).persisted.log.spec_wf(),
        old(state).volatile.vol_log.spec_wf(),
        old(state).persisted.log.spec_wave1_clean(),
        old(state).volatile.vol_log.spec_wave1_clean(),
        old(state).persisted.log.spec_anchor().membership.spec_all_members().spec_contains(old(state).cfg.self_id),
        old(state).volatile.vol_log.spec_anchor().membership.spec_all_members().spec_contains(old(state).cfg.self_id),
        old(state).volatile.dedup.spec_wf(),
        old(out).spec_wf(),
    ensures
        final(state).cfg == old(state).cfg,
        final(state).persisted == old(state).persisted,
        final(state).volatile.vol_log == old(state).volatile.vol_log,
        final(state).volatile.role == old(state).volatile.role,
        final(state).volatile.staged_term == old(state).volatile.staged_term,
        final(state).volatile.staged_voted_for == old(state).volatile.staged_voted_for,
        final(state).volatile.commit_index == old(state).volatile.commit_index,
        final(state).volatile.spec_staged_leader_commit() == old(state).volatile.spec_staged_leader_commit(),
        final(state).volatile.votes_granted == old(state).volatile.votes_granted,
        final(state).volatile.peers == old(state).volatile.peers,
        final(state).volatile.spec_pending_sends() == old(state).volatile.spec_pending_sends(),
        final(state).volatile.spec_pending_sends_len() == old(state).volatile.spec_pending_sends_len(),
        final(state).volatile.spec_pending_wal_writes() == old(state).volatile.spec_pending_wal_writes(),
        final(state).volatile.spec_pending_wal_writes_len() == old(state).volatile.spec_pending_wal_writes_len(),
        final(state).volatile.next_persist_id == old(state).volatile.next_persist_id,
        final(state).volatile.observed_max_clock == old(state).volatile.observed_max_clock,
        final(state).volatile.halted == old(state).volatile.halted,
        final(state).volatile.removal_latch == old(state).volatile.removal_latch,
        final(state).volatile.end_lease_proposed_term == old(state).volatile.end_lease_proposed_term,
        final(state).volatile.end_lease_committed_term == old(state).volatile.end_lease_committed_term,
        final(state).volatile.spec_staged_snapshot_id() == old(state).volatile.spec_staged_snapshot_id(),
        final(state).volatile.spec_staged_compaction_index() == old(state).volatile.spec_staged_compaction_index(),
        final(state).volatile.ctrl_query == old(state).volatile.ctrl_query,
        final(state).volatile.pending_departed_commit == old(state).volatile.pending_departed_commit,
        final(state).volatile.dedup.spec_wf(),
        final(out).spec_wf(),
        old(out).spec_len() <= final(out).spec_len(),
        forall|k: int| 0 <= k < old(out).spec_len() ==> final(out).spec_effects()[k] == old(out).spec_effects()[k],
        forall|k: int| old(out).spec_len() <= k < final(out).spec_len() ==>
            final(out).spec_effects()[k] is ApplyCommitted,
))]
fn drain_committed_applies(state: &mut NodeState, out: &mut StepEffects) {
    let durable_cap = state.persisted.log.last_index();
    let target = if state.volatile.commit_index < durable_cap {
        state.volatile.commit_index
    } else {
        durable_cap
    };

    #[cfg(feature = "fault-injection")]
    let disable_dedup = state.mutants.disable_client_dedup;
    #[cfg(not(feature = "fault-injection"))]
    let disable_dedup = false;

    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        invariant
            target <= durable_cap <= MAX_LOG_WINDOW as u64,
            state.cfg == old(state).cfg,
            state.persisted == old(state).persisted,
            state.persisted.log.spec_wave1_clean(),
            state.volatile.vol_log.spec_wave1_clean(),
            state.persisted.log.spec_anchor().membership.spec_all_members().spec_contains(state.cfg.self_id),
            state.volatile.vol_log.spec_anchor().membership.spec_all_members().spec_contains(state.cfg.self_id),
            state.volatile.vol_log == old(state).volatile.vol_log,
            state.volatile.role == old(state).volatile.role,
            state.volatile.staged_term == old(state).volatile.staged_term,
            state.volatile.staged_voted_for == old(state).volatile.staged_voted_for,
            state.volatile.commit_index == old(state).volatile.commit_index,
            state.volatile.spec_staged_leader_commit() == old(state).volatile.spec_staged_leader_commit(),
            state.volatile.votes_granted == old(state).volatile.votes_granted,
            state.volatile.peers == old(state).volatile.peers,
            state.volatile.pending_sends == old(state).volatile.pending_sends,
            state.volatile.pending_sends_len == old(state).volatile.pending_sends_len,
            state.volatile.pending_wal_writes == old(state).volatile.pending_wal_writes,
            state.volatile.pending_wal_writes_len == old(state).volatile.pending_wal_writes_len,
            state.volatile.next_persist_id == old(state).volatile.next_persist_id,
            state.volatile.observed_max_clock == old(state).volatile.observed_max_clock,
            state.volatile.halted == old(state).volatile.halted,
            state.volatile.removal_latch == old(state).volatile.removal_latch,
            state.volatile.end_lease_proposed_term == old(state).volatile.end_lease_proposed_term,
            state.volatile.end_lease_committed_term == old(state).volatile.end_lease_committed_term,
            state.volatile.spec_staged_snapshot_id() == old(state).volatile.spec_staged_snapshot_id(),
            state.volatile.spec_staged_compaction_index() == old(state).volatile.spec_staged_compaction_index(),
            state.volatile.ctrl_query == old(state).volatile.ctrl_query,
            state.volatile.pending_departed_commit == old(state).volatile.pending_departed_commit,
            state.volatile.dedup.spec_wf(),
            out.spec_wf(),
            old(out).spec_wf(),
            old(out).spec_len() <= out.spec_len(),
            forall|k: int| 0 <= k < old(out).spec_len() ==> out.spec_effects()[k] == old(out).spec_effects()[k],
            forall|k: int| old(out).spec_len() <= k < out.spec_len() ==> out.spec_effects()[k] is ApplyCommitted,
        decreases if state.volatile.applied_index < target { (target - state.volatile.applied_index) as int } else { 0int },
    ))]
    while state.volatile.applied_index < target {
        if !out.has_room() {
            // P0-0: NEVER silently drop ApplyCommitted when StepEffects is full;
            // leave applied_index intact so subsequent ticks drain remaining entries.
            break;
        }
        let next = state.volatile.applied_index.saturating_add(1);
        if state.persisted.log.is_faulty(next) {
            // Never apply a corrupt slot; wait for CTRL repair
            break;
        }
        if let Some(entry) = state.persisted.log.get(next) {
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                assert(entry == state.persisted.log.spec_entries()[(next - 1) as int]);
            }
            // D-8 defense-in-depth: never apply a persisted slot whose term was already
            // superseded in `vol_log` while awaiting WAL persistence of the newer entry.
            if !opt_u64_eq_val(state.volatile.vol_log.term_of(next), entry.term) {
                break;
            }
            // D-22: A replayed post-snapshot entry at its own recorded `first_idx == next`
            // is NOT a duplicate; only a LATER index `next > first_idx` is a duplicate retry!
            let is_duplicate = if disable_dedup {
                false
            } else {
                opt_u64_lt(
                    state.volatile.dedup.lookup(entry.client_id, entry.seq_no),
                    next,
                )
            };
            if !is_duplicate && !disable_dedup {
                state
                    .volatile
                    .dedup
                    .record(entry.client_id, entry.seq_no, next);
            }
            match entry.kind {
                EntryKind::EndLease => {
                    // The commit scan can have seen a newer one, and a handover waits for it.
                    if entry.term > state.volatile.end_lease_committed_term {
                        state.volatile.end_lease_committed_term = entry.term;
                    }
                }
                EntryKind::Data
                | EntryKind::NoOp
                | EntryKind::EnterJoint(_)
                | EntryKind::LeaveJoint(_) => {}
            }
            state.volatile.applied_index = next;
            out.push(Effect::ApplyCommitted {
                entry,
                is_duplicate,
            });
        } else {
            break;
        }
    }

    // Bug 7, Bug 8 & P1-1: Close sticky RemovalLatch ONLY for the NEWEST configuration committed
    // by the leader once caught up (`applied_index == commit_index >= known_leader_commit`), AND
    // only when that committed `LeaveJoint` genuinely transitioned `self_id` from member -> non-member
    // (never for stale historical `LeaveJoint` entries replayed during late-joiner catch-up,
    // remove-and-readd, or multi-entry restart replay, and never for demoted learners!).
    if state.volatile.commit_index > 0
        && state.volatile.applied_index == state.volatile.commit_index
        && state.volatile.commit_index >= state.volatile.known_leader_commit
        && !state.persisted.log.has_any_faulty()
    {
        let committed_cfg = state
            .persisted
            .log
            .membership_at(state.volatile.commit_index);
        let latest_cfg = state.volatile.vol_log.latest_membership();
        if !committed_cfg.is_joint()
            && !committed_cfg.all_members().contains(state.cfg.self_id)
            && !latest_cfg.all_members().contains(state.cfg.self_id)
            && state
                .persisted
                .log
                .committed_removal_transitioned_out(state.volatile.commit_index, state.cfg.self_id)
        {
            state.volatile.removal_latch = true;
        }
    }
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        assert(state.volatile.spec_pending_sends() =~= old(state).volatile.spec_pending_sends());
        assert(state.volatile.spec_pending_wal_writes() =~= old(state).volatile.spec_pending_wal_writes());
    }
}

#[cfg(feature = "trace")]
fn make_trace(
    state: &NodeState,
    action: &'static str,
    arg1: u64,
    arg2: u64,
) -> crate::messages::TraceRecord {
    crate::messages::TraceRecord {
        action,
        node: state.cfg.self_id,
        arg1,
        arg2,
        pers_term: state.persisted.term,
        vol_term: state.volatile.staged_term,
        role: state.volatile.role,
        pers_log_len: state.persisted.log.last_index(),
        vol_log_len: state.volatile.vol_log.last_index(),
        commit_index: state.volatile.commit_index,
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    use crate::types::MAX_STEP_EFFECTS;

    pub open spec fn spec_gated_msg_term(msg: NetMsg) -> Term {
        match msg {
            NetMsg::VoteReq { term, .. }
            | NetMsg::VoteResp { term, .. }
            | NetMsg::AppendResp { term, .. } => term,
            _ => 0,
        }
    }

    pub open spec fn spec_pending_send_effect(ps: PendingSend) -> Effect {
        if ps.is_control {
            Effect::NetSendControl { to: ps.to, msg: ps.msg }
        } else {
            Effect::NetSendData { to: ps.to, msg: ps.msg }
        }
    }

    pub open spec fn spec_hs_kept(sends: Seq<PendingSend>, acked_id: PersistId, pers_term: Term) -> Seq<PendingSend>
        decreases sends.len(),
    {
        if sends.len() == 0 {
            Seq::empty()
        } else {
            let ps = sends.last();
            let prefix = spec_hs_kept(sends.drop_last(), acked_id, pers_term);
            if (ps.persist_id == acked_id || ps.persist_id == 0) && pers_term >= ps.min_persisted_term {
                prefix
            } else {
                prefix.push(ps)
            }
        }
    }

    pub proof fn lemma_spec_hs_kept_contains(sends: Seq<PendingSend>, acked_id: PersistId, pers_term: Term)
        ensures
            forall|k: int| 0 <= k < spec_hs_kept(sends, acked_id, pers_term).len() ==>
                sends.contains(#[trigger] spec_hs_kept(sends, acked_id, pers_term)[k]),
        decreases sends.len(),
    {
        if sends.len() > 0 {
            lemma_spec_hs_kept_contains(sends.drop_last(), acked_id, pers_term);
            let res = spec_hs_kept(sends, acked_id, pers_term);
            let prefix = spec_hs_kept(sends.drop_last(), acked_id, pers_term);
            assert forall|k: int| 0 <= k < res.len() implies sends.contains(#[trigger] res[k]) by {
                if k < prefix.len() {
                    assert(res[k] == prefix[k]);
                    assert(sends.drop_last().contains(prefix[k]));
                    let j = choose|j: int| 0 <= j < sends.drop_last().len() && sends.drop_last()[j] == prefix[k];
                    assert(sends[j] == prefix[k]);
                } else {
                    assert(res[k] == sends.last());
                    assert(sends[sends.len() - 1] == res[k]);
                }
            }
        }
    }

    pub open spec fn spec_hs_emitted(sends: Seq<PendingSend>, acked_id: PersistId, pers_term: Term) -> Seq<Effect>
        decreases sends.len(),
    {
        if sends.len() == 0 {
            Seq::empty()
        } else {
            let ps = sends.last();
            let prefix = spec_hs_emitted(sends.drop_last(), acked_id, pers_term);
            if (ps.persist_id == acked_id || ps.persist_id == 0) && pers_term >= ps.min_persisted_term {
                prefix.push(spec_pending_send_effect(ps))
            } else {
                prefix
            }
        }
    }

    pub open spec fn spec_wal_kept(sends: Seq<PendingSend>, acked_id: PersistId, pers_term: Term) -> Seq<PendingSend>
        decreases sends.len(),
    {
        if sends.len() == 0 {
            Seq::empty()
        } else {
            let ps = sends.last();
            let prefix = spec_wal_kept(sends.drop_last(), acked_id, pers_term);
            if ps.persist_id == acked_id {
                if pers_term >= ps.min_persisted_term {
                    prefix
                } else {
                    prefix.push(PendingSend { persist_id: 0, ..ps })
                }
            } else {
                prefix.push(ps)
            }
        }
    }

    pub open spec fn spec_wal_emitted(sends: Seq<PendingSend>, acked_id: PersistId, pers_term: Term) -> Seq<Effect>
        decreases sends.len(),
    {
        if sends.len() == 0 {
            Seq::empty()
        } else {
            let ps = sends.last();
            let prefix = spec_wal_emitted(sends.drop_last(), acked_id, pers_term);
            if ps.persist_id == acked_id && pers_term >= ps.min_persisted_term {
                prefix.push(spec_pending_send_effect(ps))
            } else {
                prefix
            }
        }
    }

    pub open spec fn spec_drop_sends_exact(sends: Seq<PendingSend>, stale_id: PersistId) -> Seq<PendingSend>
        decreases sends.len(),
    {
        if sends.len() == 0 {
            Seq::empty()
        } else {
            let ps = sends.last();
            let prefix = spec_drop_sends_exact(sends.drop_last(), stale_id);
            if ps.persist_id != stale_id {
                prefix.push(ps)
            } else {
                prefix
            }
        }
    }

    pub proof fn lemma_first_term_diff_unique(
        a: Seq<crate::reflex_spec::AbsEntry>,
        b: Seq<crate::reflex_spec::AbsEntry>,
        start: nat,
        limit: nat,
        d: nat,
    )
        requires
            start <= d <= limit,
            limit <= a.len(),
            limit <= b.len(),
            forall|j: int| start <= j < d ==> a[j].term == b[j].term,
            d < limit ==> a[d as int].term != b[d as int].term,
        ensures
            crate::reflex_spec::first_term_diff_from(a, b, start, limit) == d,
        decreases limit - start,
    {
        if start < d {
            assert(a[start as int].term == b[start as int].term);
            lemma_first_term_diff_unique(a, b, start + 1, limit, d);
        }
    }

    pub proof fn lemma_drop_sends_exact_props(sends: Seq<PendingSend>, stale_id: PersistId)
        ensures
            spec_drop_sends_exact(sends, stale_id).len() <= sends.len(),
            forall|k: int| 0 <= k < spec_drop_sends_exact(sends, stale_id).len() ==>
                sends.contains(spec_drop_sends_exact(sends, stale_id)[k]),
            forall|ps: PendingSend| sends.contains(ps) && ps.persist_id != stale_id ==>
                spec_drop_sends_exact(sends, stale_id).contains(ps),
        decreases sends.len(),
    {
        if sends.len() > 0 {
            let prev = sends.drop_last();
            lemma_drop_sends_exact_props(prev, stale_id);
            let res = spec_drop_sends_exact(sends, stale_id);
            let rprev = spec_drop_sends_exact(prev, stale_id);
            assert forall|k: int| 0 <= k < res.len() implies sends.contains(res[k]) by {
                if k < rprev.len() {
                    let j = choose|j: int| 0 <= j < prev.len() && prev[j] == rprev[k];
                    assert(sends[j] == prev[j]);
                } else {
                    assert(res[k] == sends.last());
                    assert(sends[sends.len() - 1] == sends.last());
                }
            }
            assert forall|ps: PendingSend| sends.contains(ps) && ps.persist_id != stale_id implies res.contains(ps) by {
                let j = choose|j: int| 0 <= j < sends.len() && sends[j] == ps;
                if j < prev.len() {
                    assert(prev[j] == ps);
                    assert(prev.contains(ps));
                    assert(rprev.contains(ps));
                    let m = choose|m: int| 0 <= m < rprev.len() && rprev[m] == ps;
                    assert(res[m] == rprev[m]);
                } else {
                    assert(ps == sends.last());
                    assert(res[rprev.len() as int] == ps);
                }
            }
        }
    }

    impl VolatileState {
        pub open(crate) spec fn spec_role(&self) -> Role {
            self.role
        }

        pub open(crate) spec fn spec_staged_term(&self) -> Term {
            self.staged_term
        }

        pub open(crate) spec fn spec_staged_voted_for(&self) -> NodeId {
            self.staged_voted_for
        }

        pub open(crate) spec fn spec_vol_log(&self) -> LogWindow {
            self.vol_log
        }

        pub open(crate) spec fn spec_commit_index(&self) -> LogIndex {
            self.commit_index
        }

        pub open(crate) spec fn spec_applied_index(&self) -> LogIndex {
            self.applied_index
        }

        pub open(crate) spec fn spec_next_persist_id(&self) -> PersistId {
            self.next_persist_id
        }

        pub open(crate) spec fn spec_votes_granted(&self) -> NodeSet {
            self.votes_granted
        }

        pub open(crate) spec fn spec_end_lease_proposed_term(&self) -> Term {
            self.end_lease_proposed_term
        }

        pub open(crate) spec fn spec_end_lease_committed_term(&self) -> Term {
            self.end_lease_committed_term
        }

        pub open(crate) spec fn spec_observed_max_clock(&self) -> u64 {
            self.observed_max_clock
        }

        pub open(crate) spec fn spec_halted(&self) -> Option<SafeHaltReason> {
            self.halted
        }

        pub open(crate) spec fn spec_removal_latch(&self) -> bool {
            self.removal_latch
        }

        pub open(crate) spec fn spec_ctrl_query(&self) -> CtrlQueryState {
            self.ctrl_query
        }

        pub open(crate) spec fn spec_dedup(&self) -> DedupRing {
            self.dedup
        }

        pub open(crate) spec fn spec_peers(&self) -> Seq<PeerProgress> {
            Seq::new(MAX_PEERS as nat, |i: int| self.peers[i])
        }

        pub open(crate) spec fn spec_pending_sends(&self) -> Seq<PendingSend> {
            Seq::new(self.pending_sends_len as nat, |i: int| self.pending_sends[i])
        }

        pub open(crate) spec fn spec_pending_sends_len(&self) -> int {
            self.pending_sends_len as int
        }

        pub open(crate) spec fn spec_pending_wal_writes(&self) -> Seq<PendingWalWrite> {
            Seq::new(self.pending_wal_writes_len as nat, |i: int| self.pending_wal_writes[i])
        }

        pub open(crate) spec fn spec_pending_wal_writes_len(&self) -> int {
            self.pending_wal_writes_len as int
        }

        pub open(crate) spec fn spec_staged_leader_commit(&self) -> u64 {
            self.staged_leader_commit
        }

        pub open(crate) spec fn spec_pending_departed_commit(&self) -> Seq<LogIndex> {
            Seq::new(MAX_PEERS as nat, |i: int| self.pending_departed_commit[i])
        }

        pub open(crate) spec fn spec_staged_snapshot_id(&self) -> PersistId {
            self.staged_snapshot_id
        }

        pub open(crate) spec fn spec_staged_compaction_index(&self) -> LogIndex {
            self.staged_compaction_index
        }

        pub(crate) open spec fn spec_same_except_pending_sends(self, other: Self) -> bool {
            self.role == other.role
            && self.staged_term == other.staged_term
            && self.staged_voted_for == other.staged_voted_for
            && self.vol_log == other.vol_log
            && self.pending_wal_writes == other.pending_wal_writes
            && self.pending_wal_writes_len == other.pending_wal_writes_len
            && self.spec_pending_wal_writes_len() == other.spec_pending_wal_writes_len()
            && self.spec_pending_wal_writes() == other.spec_pending_wal_writes()
            && self.next_persist_id == other.next_persist_id
            && self.commit_index == other.commit_index
            && self.spec_staged_leader_commit() == other.spec_staged_leader_commit()
            && self.known_leader_commit == other.known_leader_commit
            && self.applied_index == other.applied_index
            && self.peers == other.peers
            && self.pending_departed_commit == other.pending_departed_commit
            && self.votes_granted == other.votes_granted
            && self.pre_votes_granted == other.pre_votes_granted
            && self.pre_vote_term == other.pre_vote_term
            && self.pre_vote_bypass_stickiness == other.pre_vote_bypass_stickiness
            && self.pre_vote_base_term == other.pre_vote_base_term
            && self.election_deadline_tick == other.election_deadline_tick
            && self.election_attempt == other.election_attempt
            && self.last_leader_contact_tick == other.last_leader_contact_tick
            && self.last_quorum_ack_tick == other.last_quorum_ack_tick
            && self.current_leader == other.current_leader
            && self.removal_latch == other.removal_latch
            && self.end_lease_proposed_term == other.end_lease_proposed_term
            && self.end_lease_committed_term == other.end_lease_committed_term
            && self.spec_staged_snapshot_id() == other.spec_staged_snapshot_id()
            && self.spec_staged_compaction_index() == other.spec_staged_compaction_index()
            && self.current_lsu == other.current_lsu
            && self.max_lsu == other.max_lsu
            && self.observed_max_clock == other.observed_max_clock
            && self.dedup == other.dedup
            && self.ctrl_query == other.ctrl_query
            && self.halted == other.halted
        }

        pub(crate) open spec fn spec_same_except_pending_wal_writes(self, other: Self) -> bool {
            self.role == other.role
            && self.staged_term == other.staged_term
            && self.staged_voted_for == other.staged_voted_for
            && self.vol_log == other.vol_log
            && self.pending_sends == other.pending_sends
            && self.pending_sends_len == other.pending_sends_len
            && self.spec_pending_sends_len() == other.spec_pending_sends_len()
            && self.spec_pending_sends() == other.spec_pending_sends()
            && self.next_persist_id == other.next_persist_id
            && self.commit_index == other.commit_index
            && self.spec_staged_leader_commit() == other.spec_staged_leader_commit()
            && self.known_leader_commit == other.known_leader_commit
            && self.applied_index == other.applied_index
            && self.peers == other.peers
            && self.pending_departed_commit == other.pending_departed_commit
            && self.votes_granted == other.votes_granted
            && self.pre_votes_granted == other.pre_votes_granted
            && self.pre_vote_term == other.pre_vote_term
            && self.pre_vote_bypass_stickiness == other.pre_vote_bypass_stickiness
            && self.pre_vote_base_term == other.pre_vote_base_term
            && self.election_deadline_tick == other.election_deadline_tick
            && self.election_attempt == other.election_attempt
            && self.last_leader_contact_tick == other.last_leader_contact_tick
            && self.last_quorum_ack_tick == other.last_quorum_ack_tick
            && self.current_leader == other.current_leader
            && self.removal_latch == other.removal_latch
            && self.end_lease_proposed_term == other.end_lease_proposed_term
            && self.end_lease_committed_term == other.end_lease_committed_term
            && self.spec_staged_snapshot_id() == other.spec_staged_snapshot_id()
            && self.spec_staged_compaction_index() == other.spec_staged_compaction_index()
            && self.current_lsu == other.current_lsu
            && self.max_lsu == other.max_lsu
            && self.observed_max_clock == other.observed_max_clock
            && self.dedup == other.dedup
            && self.ctrl_query == other.ctrl_query
            && self.halted == other.halted
        }

        pub(crate) open spec fn spec_same_except_pending_queues(self, other: Self) -> bool {
            self.role == other.role
            && self.staged_term == other.staged_term
            && self.staged_voted_for == other.staged_voted_for
            && self.vol_log == other.vol_log
            && self.next_persist_id == other.next_persist_id
            && self.commit_index == other.commit_index
            && self.spec_staged_leader_commit() == other.spec_staged_leader_commit()
            && self.known_leader_commit == other.known_leader_commit
            && self.applied_index == other.applied_index
            && self.peers == other.peers
            && self.pending_departed_commit == other.pending_departed_commit
            && self.votes_granted == other.votes_granted
            && self.pre_votes_granted == other.pre_votes_granted
            && self.pre_vote_term == other.pre_vote_term
            && self.pre_vote_bypass_stickiness == other.pre_vote_bypass_stickiness
            && self.pre_vote_base_term == other.pre_vote_base_term
            && self.election_deadline_tick == other.election_deadline_tick
            && self.election_attempt == other.election_attempt
            && self.last_leader_contact_tick == other.last_leader_contact_tick
            && self.last_quorum_ack_tick == other.last_quorum_ack_tick
            && self.current_leader == other.current_leader
            && self.removal_latch == other.removal_latch
            && self.end_lease_proposed_term == other.end_lease_proposed_term
            && self.end_lease_committed_term == other.end_lease_committed_term
            && self.spec_staged_snapshot_id() == other.spec_staged_snapshot_id()
            && self.spec_staged_compaction_index() == other.spec_staged_compaction_index()
            && self.current_lsu == other.current_lsu
            && self.max_lsu == other.max_lsu
            && self.observed_max_clock == other.observed_max_clock
            && self.dedup == other.dedup
            && self.ctrl_query == other.ctrl_query
            && self.halted == other.halted
        }

        pub(crate) open spec fn spec_same_except_deadline(self, other: Self) -> bool {
            self.role == other.role
            && self.staged_term == other.staged_term
            && self.staged_voted_for == other.staged_voted_for
            && self.vol_log == other.vol_log
            && self.spec_pending_sends_len() == other.spec_pending_sends_len()
            && self.spec_pending_sends() == other.spec_pending_sends()
            && self.spec_pending_wal_writes_len() == other.spec_pending_wal_writes_len()
            && self.spec_pending_wal_writes() == other.spec_pending_wal_writes()
            && self.next_persist_id == other.next_persist_id
            && self.commit_index == other.commit_index
            && self.spec_staged_leader_commit() == other.spec_staged_leader_commit()
            && self.known_leader_commit == other.known_leader_commit
            && self.applied_index == other.applied_index
            && self.peers == other.peers
            && self.pending_departed_commit == other.pending_departed_commit
            && self.votes_granted == other.votes_granted
            && self.pre_votes_granted == other.pre_votes_granted
            && self.pre_vote_term == other.pre_vote_term
            && self.pre_vote_bypass_stickiness == other.pre_vote_bypass_stickiness
            && self.pre_vote_base_term == other.pre_vote_base_term
            && self.election_attempt == other.election_attempt
            && self.last_leader_contact_tick == other.last_leader_contact_tick
            && self.last_quorum_ack_tick == other.last_quorum_ack_tick
            && self.current_leader == other.current_leader
            && self.removal_latch == other.removal_latch
            && self.end_lease_proposed_term == other.end_lease_proposed_term
            && self.end_lease_committed_term == other.end_lease_committed_term
            && self.spec_staged_snapshot_id() == other.spec_staged_snapshot_id()
            && self.spec_staged_compaction_index() == other.spec_staged_compaction_index()
            && self.current_lsu == other.current_lsu
            && self.max_lsu == other.max_lsu
            && self.observed_max_clock == other.observed_max_clock
            && self.dedup == other.dedup
            && self.ctrl_query == other.ctrl_query
            && self.halted == other.halted
        }
    }
}
