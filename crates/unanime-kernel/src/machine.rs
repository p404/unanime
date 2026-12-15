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
    Term,
};
pub use crate::types::{DedupEntry, DedupRing};

/// Durable replica state persisted across crashes via 5-copy superblock + 2-ring WAL.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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

impl PersistedState {
    /// Creates an empty initial persisted state for a fresh cluster bootstrap.
    pub const fn bootstrap(initial_voters: NodeSet) -> Self {
        Self::bootstrap_with_learners(initial_voters, NodeSet::EMPTY)
    }

    /// Creates an empty initial persisted state naming both initial voters and initial
    /// non-voting learners (lets a joining learner start with an open `RemovalLatch`).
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
pub struct PendingWalWrite {
    /// Correlated persistence ID matching any `PendingSend` awaiting this WAL write.
    pub persist_id: PersistId,
    /// Entry metadata to persist once `persisted.term >= entry.term`.
    pub entry: EntryMeta,
    /// True only when `LogWindow` genuinely truncated a conflicting suffix.
    pub truncate_suffix: bool,
}

impl PendingWalWrite {
    const EMPTY: Self = Self {
        persist_id: 0,
        entry: EntryMeta::ZERO,
        truncate_suffix: false,
    };
}

/// Outbound message held strictly until `Input::PersistAck(persist_id)` completes
/// AND `persisted.term >= min_persisted_term`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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

impl PendingSend {
    const EMPTY: Self = Self {
        persist_id: 0,
        min_persisted_term: 0,
        to: 0,
        is_control: true,
        msg: NetMsg::CtrlRepairReq { term: 0, index: 0 },
    };
}

/// Per-peer replication progress & Layer-1 dual-bounded `Inflights` tracking.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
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

/// Active CTRL repair query tracker for an uncommitted `.faulty` slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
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

/// Volatile state reset cleanly on `crash_recover`.
#[derive(Copy, Debug, PartialEq, Eq)]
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
    pending_sends: [PendingSend; MAX_PENDING_SENDS],
    pending_sends_len: usize,
    /// Deferred WAL writes held until `persisted.term >= entry.term`.
    pending_wal_writes: [PendingWalWrite; MAX_PENDING_WAL],
    pending_wal_writes_len: usize,
    /// Monotonic generator for `PersistId`.
    pub next_persist_id: PersistId,
    /// Highest log index known committed by a quorum.
    pub commit_index: LogIndex,
    /// Pending follower `leader_commit` ceiling staged for `PersistAck(Wal)`.
    staged_leader_commit: LogIndex,
    /// Highest uncapped `leader_commit` observed from valid leaders (catch-up latch guard).
    pub known_leader_commit: LogIndex,
    /// Highest index delivered to local state machine (`<= min(commit_index, persisted.log.last_index())`).
    pub applied_index: LogIndex,
    /// Per-peer replication & Layer-1 flow-control state (`peers[id - 1]`).
    pub peers: [PeerProgress; MAX_PEERS],
    /// Committed removal boundaries awaiting notification during this leadership.
    pending_departed_commit: [LogIndex; MAX_PEERS],
    /// Peers sent a message capable of committing their pending removal.
    notified_departures: NodeSet,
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
    staged_snapshot_id: PersistId,
    /// Staged inbound snapshot anchor awaiting `PersistAck(Snapshot)`.
    staged_snapshot_anchor: SnapshotAnchor,
    /// Leader peer that sent the staged inbound snapshot (`0` = local compaction).
    staged_snapshot_from: NodeId,
    /// Highest index for which the leader has already emitted a local compaction request.
    staged_compaction_index: LogIndex,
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

impl VolatileState {
    /// Committed removal index still being advertised to `peer`, or zero.
    pub const fn pending_departure(&self, peer: NodeId) -> LogIndex {
        if NodeSet::valid_id(peer) {
            self.pending_departed_commit[(peer - 1) as usize]
        } else {
            0
        }
    }

    /// Number of WAL writes currently deferred inside the kernel behind `PersistAck(HardState)`.
    #[inline]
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
const fn sat_mul_u64(a: u64, b: u64) -> u64 {
    if b == 0 {
        0
    } else if a > u64::MAX / b {
        u64::MAX
    } else {
        a * b
    }
}

#[inline]
const fn opt_u64_eq_val(opt: Option<u64>, val: u64) -> bool {
    match opt {
        Some(v) => v == val,
        None => false,
    }
}

#[inline]
const fn opt_u128_eq_val(opt: Option<u128>, val: u128) -> bool {
    match opt {
        Some(v) => v == val,
        None => false,
    }
}

#[inline]
const fn opt_u64_eq(a: Option<u64>, b: Option<u64>) -> bool {
    match (a, b) {
        (Some(x), Some(y)) => x == y,
        (None, None) => true,
        _ => false,
    }
}

#[inline]
const fn is_follower_or_recovering(role: Role) -> bool {
    match role {
        Role::Follower | Role::RecoveringHead => true,
        Role::PreCandidate | Role::Candidate | Role::Leader => false,
    }
}

#[allow(clippy::needless_bool)]
#[inline]
const fn lsu_blocks_reconfig(enabled: bool, current_lsu: u64, max_lsu: u64) -> bool {
    if enabled && current_lsu < max_lsu {
        true
    } else {
        false
    }
}

#[allow(clippy::if_same_then_else, clippy::needless_bool)]
#[inline]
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
const fn bool_and(a: bool, b: bool) -> bool {
    if a && b { true } else { false }
}

#[inline]
const fn opt_u64_ne_val(opt: Option<u64>, val: u64) -> bool {
    match opt {
        Some(v) => v != val,
        None => false,
    }
}

#[inline]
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
        notified_departures: NodeSet::EMPTY,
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
 * Computes the next disjoint election term owned by `self_id` above `base`.
 * For distinct valid `a, b in 1..=MAX_PEERS`, `next_owned_term` returns a term
 * strictly greater than `base` with `(term - 1) % MAX_PEERS == (self_id - 1) % MAX_PEERS`,
 * making same-term split votes structurally impossible even after replica replacement.
 */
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
    if (applied_members.raw() & !anchor_members.raw()) != 0 {
        Some(state.volatile.applied_index)
    } else {
        None
    }
}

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

/// Standard Raft log-completeness predicate: `(t1, i1) >= (t2, i2)`.
#[inline]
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
            if let Some(commit_entry) = state.volatile.vol_log.get(commit_idx)
                && matches!(commit_entry.kind, EntryKind::EndLease)
            {
                return ReadAuth::NoLease;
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
            while i < limbo_len {
                if limbo_keys[i] == key {
                    return ReadAuth::LimboBlocked {
                        wait_term: state.volatile.staged_term,
                    };
                }
                i += 1;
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
fn advance_observed_clock(state: &mut NodeState, ts: u64) {
    if ts > state.volatile.observed_max_clock {
        state.volatile.observed_max_clock = ts;
    }
}

fn alloc_persist_id(state: &mut NodeState) -> PersistId {
    let id = state.volatile.next_persist_id;
    state.volatile.next_persist_id = state.volatile.next_persist_id.saturating_add(1);
    id
}

const fn gated_msg_term(msg: NetMsg) -> Term {
    match msg {
        NetMsg::VoteReq { term, .. }
        | NetMsg::VoteResp { term, .. }
        | NetMsg::AppendResp { term, .. } => term,
        _ => 0,
    }
}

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
    }
}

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
    while i < old_len {
        let ps = state.volatile.pending_sends[i];
        let barrier_met = hardstate_barrier_met(ps.persist_id, acked_id);
        let is_election_msg = matches!(ps.msg, NetMsg::VoteReq { .. } | NetMsg::VoteResp { .. });
        if block_elections && is_election_msg {
            // Drop queued vote messages once the replica enters recovery with an uncommitted faulty slot.
        } else if barrier_met && state.persisted.term >= ps.min_persisted_term {
            emit_pending_send(ps, out);
        } else {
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

/// Releases WAL-bound messages only if `state.persisted.term >= ps.min_persisted_term`;
/// otherwise clears `persist_id = 0` so `PersistAck(HardState)` releases them once durable!
fn flush_pending_sends_after_wal(
    state: &mut NodeState,
    acked_id: PersistId,
    out: &mut StepEffects,
) {
    let old_len = state.volatile.pending_sends_len;
    let mut kept_len = 0usize;
    let mut i = 0;
    while i < old_len {
        let mut ps = state.volatile.pending_sends[i];
        if ps.persist_id == acked_id {
            if state.persisted.term >= ps.min_persisted_term {
                emit_pending_send(ps, out);
            } else {
                ps.persist_id = 0;
                state.volatile.pending_sends[kept_len] = ps;
                kept_len += 1;
            }
        } else {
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

/// Frees `pending_sends` slots for stale WAL acks so slots never leak (in-place).
fn drop_pending_sends_exact(state: &mut NodeState, stale_id: PersistId) {
    let old_len = state.volatile.pending_sends_len;
    let mut kept_len = 0usize;
    let mut i = 0;
    while i < old_len {
        let ps = state.volatile.pending_sends[i];
        if ps.persist_id != stale_id {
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
/// to prove `index` uncommitted (accounts for intact higher-index suffix terms and
/// unbounded lost-header slots).
/**
 * @cc [owner:p404,label:safety] ctrl-nack-term-epoch-monotonicity
 * `ctrl_query_min_term` computes the maximum known entry term across both `persisted.log` and
 * `vol_log` at or above `index` (falling back to `staged_term` on unbounded lost headers).
 * Whenever this floor increases, accumulated `ctrl_query.nack_peers` must be cleared so stale
 * lower-epoch NACKs can never combine with later NACKs to truncate committed entries.
 */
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

/// Recomputes `RecoveringHead` role and next CTRL query target after any fault-bit change.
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

fn clear_pending_sends(state: &mut NodeState) {
    let mut i = 0;
    while i < state.volatile.pending_sends_len {
        state.volatile.pending_sends[i] = PendingSend::EMPTY;
        i += 1;
    }
    state.volatile.pending_sends_len = 0;
}

fn clear_pending_wal_writes(state: &mut NodeState) {
    let old_len = state.volatile.pending_wal_writes_len;
    let mut i = 0;
    while i < old_len {
        let pid = state.volatile.pending_wal_writes[i].persist_id;
        state.volatile.pending_wal_writes[i] = PendingWalWrite::EMPTY;
        if pid != 0 {
            drop_pending_sends_exact(state, pid);
        }
        i += 1;
    }
    state.volatile.pending_wal_writes_len = 0;
}

/// Returns the existing deferred `PersistId` if an identical entry is already queued
/// in `pending_wal_writes`, preventing duplicate deferred writes after newer slots.
fn find_pending_wal_write(state: &NodeState, entry: EntryMeta) -> Option<PersistId> {
    let mut i = 0;
    while i < state.volatile.pending_wal_writes_len {
        let pw = state.volatile.pending_wal_writes[i];
        if pw.entry.index == entry.index
            && pw.entry.term == entry.term
            && pw.entry.entry_hash == entry.entry_hash
        {
            return Some(pw.persist_id);
        }
        i += 1;
    }
    None
}

/// Emits `Effect::PersistWalEntry` only if `state.persisted.term >= entry.term`
/// (and `out` has room); otherwise queue in `pending_wal_writes` until `PersistAck(HardState)`
/// confirms the term is durable on disk!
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
    }
}

/// Checks whether a queued `PendingWalWrite` is still live (strictly above compacted anchor,
/// zero faulty predecessors in `persisted.log`, and matching the current intact `vol_log` slot).
fn pending_wal_write_is_live(state: &NodeState, pw: PendingWalWrite) -> bool {
    if pw.entry.index <= state.persisted.log.anchor.index {
        return false;
    }
    if state
        .persisted
        .log
        .has_faulty_upto(pw.entry.index.saturating_sub(1))
    {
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
fn prune_pending_wal_writes(state: &mut NodeState) {
    let old_len = state.volatile.pending_wal_writes_len;
    if old_len == 0 {
        return;
    }
    let mut kept_len = 0usize;
    let mut i = 0;
    while i < old_len {
        let pw = state.volatile.pending_wal_writes[i];
        if pending_wal_write_is_live(state, pw) {
            if kept_len != i {
                state.volatile.pending_wal_writes[kept_len] = pw;
            }
            kept_len += 1;
        } else if pw.persist_id != 0 {
            drop_pending_sends_exact(state, pw.persist_id);
        }
        i += 1;
    }
    let mut z = kept_len;
    while z < old_len {
        state.volatile.pending_wal_writes[z] = PendingWalWrite::EMPTY;
        z += 1;
    }
    state.volatile.pending_wal_writes_len = kept_len;
}

/// Flushes live deferred `PendingWalWrite` items whose `entry.term <= state.persisted.term`
/// once `PersistAck(HardState)` confirms term durability (in-place).
fn flush_pending_wal_writes(state: &mut NodeState, out: &mut StepEffects) {
    let old_len = state.volatile.pending_wal_writes_len;
    if old_len == 0 {
        return;
    }
    let mut kept_len = 0usize;
    let mut i = 0;
    while i < old_len {
        let pw = state.volatile.pending_wal_writes[i];
        if !pending_wal_write_is_live(state, pw) {
            // Drop stale, compacted, truncated, or corrupted deferred WAL write and its pending sends.
            if pw.persist_id != 0 {
                drop_pending_sends_exact(state, pw.persist_id);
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
        }
        i += 1;
    }
    let mut z = kept_len;
    while z < old_len {
        state.volatile.pending_wal_writes[z] = PendingWalWrite::EMPTY;
        z += 1;
    }
    state.volatile.pending_wal_writes_len = kept_len;
}

/// Computes the safe `leader_commit` to advertise to `peer` in `AppendReq`.
/// When `peer` is an incoming or re-added member present in uncommitted `vol_log.latest_membership()`
/// yet absent from committed `vol_log.membership_at(commit_index)`, advertise `0` until the
/// configuration entry adding `peer` commits so `peer` never trips `RemovalLatch` on an older
/// committed `LeaveJoint` while catching up to its own uncommitted `EnterJoint`.
fn leader_commit_for_peer(state: &NodeState, peer: NodeId) -> LogIndex {
    let commit_i = state.volatile.commit_index;
    if commit_i == 0 {
        return 0;
    }
    let committed_cfg = state.volatile.vol_log.membership_at(commit_i);
    if committed_cfg.all_members().contains(peer) {
        commit_i
    } else {
        0
    }
}

fn replication_members(state: &NodeState) -> NodeSet {
    let log = &state.volatile.vol_log;
    log.membership_at(state.volatile.commit_index)
        .all_members()
        .union(log.latest_membership().all_members())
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
    state.volatile.notified_departures = NodeSet::EMPTY;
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
    // Discard any unpersisted volatile entries beyond durable WAL upon stepping down
    clear_pending_wal_writes(state);
    state.volatile.vol_log = state.persisted.log;
    state.volatile.staged_leader_commit = state.volatile.commit_index;
    reset_election_deadline(state, now, 0);
}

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
    if !membership.all_voters().contains(state.cfg.self_id) {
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

fn start_real_election(
    state: &mut NodeState,
    target_term: Term,
    force_transfer: bool,
    out: &mut StepEffects,
) {
    let membership = state.persisted.log.latest_membership();
    if !membership.all_voters().contains(state.cfg.self_id)
        || target_term <= state.volatile.staged_term
    {
        return;
    }
    // D-3: Drop unpersisted vol_log suffix (e.g., staged LeaveJoint) and clear stale
    // pending_sends so election quorum uses durable membership and VoteReqs never drop!
    state.volatile.vol_log = state.persisted.log;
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

fn become_leader(state: &mut NodeState, now: u64, out: &mut StepEffects) {
    clear_pending_wal_writes(state);
    state.volatile.staged_snapshot_id = 0;
    state.volatile.staged_snapshot_from = 0;
    state.volatile.staged_compaction_index = 0;
    state.volatile.vol_log = state.persisted.log;
    state.volatile.staged_leader_commit = state.volatile.commit_index;
    let membership = state.volatile.vol_log.latest_membership();
    state.volatile.role = Role::Leader;
    state.volatile.current_leader = state.cfg.self_id;
    state.volatile.last_leader_contact_tick = now;
    state.volatile.last_quorum_ack_tick = now;
    state.volatile.max_lsu = state.volatile.current_lsu;

    let last_idx = state.persisted.log.last_index();
    let mut id: NodeId = 1;
    while (id as usize) <= MAX_PEERS {
        let idx = (id - 1) as usize;
        state.volatile.peers[idx] = PeerProgress {
            match_index: if id == state.cfg.self_id { last_idx } else { 0 },
            next_index: last_idx.saturating_add(1),
            inflight_msgs: 0,
            inflight_bytes: 0,
            last_ack_tick: now,
            probing: false,
        };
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

fn broadcast_to_voters(
    state: &NodeState,
    membership: Membership,
    is_control: bool,
    msg: NetMsg,
    out: &mut StepEffects,
) {
    let voters = membership.all_voters();
    let mut id: NodeId = 1;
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

fn broadcast_to_all_members(
    state: &NodeState,
    membership: Membership,
    is_control: bool,
    msg: NetMsg,
    out: &mut StepEffects,
) {
    let members = membership.all_members();
    let mut id: NodeId = 1;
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
const fn can_grant_vote(voted_for: NodeId, cand: NodeId) -> bool {
    if voted_for == 0 {
        true
    } else if voted_for == cand {
        true
    } else {
        false
    }
}

fn handle_tick(
    state: &mut NodeState,
    now: ClockInterval,
    retry_jitter: u64,
    out: &mut StepEffects,
) {
    // Bug 19 defense-in-depth: retry flushing any deferred WAL writes once persisted.term caught up.
    flush_pending_wal_writes(state, out);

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
                while (id as usize) <= MAX_PEERS {
                    if id != state.cfg.self_id && membership.all_voters().contains(id) {
                        let p = state.volatile.peers[(id - 1) as usize];
                        if now.earliest.saturating_sub(p.last_ack_tick) < state.cfg.detect_ticks {
                            alive = alive.insert(id);
                        }
                    }
                    id += 1;
                }
                if membership.is_quorum(alive) {
                    state.volatile.last_quorum_ack_tick = now.earliest;
                    state.volatile.last_leader_contact_tick = now.earliest;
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
            while (id as usize) <= MAX_PEERS {
                let removal_index = state.volatile.pending_departure(id);
                if bool_and(
                    id != state.cfg.self_id,
                    live_members.contains(id) || removal_index != 0,
                ) {
                    // A departing replica still needs the final entry and its commit
                    // notification. Limit its replication to the removal boundary.
                    let is_departed = !live_members.contains(id);
                    let last_idx = if is_departed {
                        removal_index
                    } else {
                        state.volatile.vol_log.last_index()
                    };
                    let peer_leader_commit = if is_departed {
                        removal_index
                    } else {
                        leader_commit_for_peer(state, id)
                    };
                    let p_idx = (id - 1) as usize;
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
                    if bool_and(is_departed, removal_index <= anchor_i) {
                        // The current durable snapshot now carries the removal in its
                        // membership. It also catches up peers missing the removed entry.
                        if out.push(Effect::NetSendData {
                            to: id,
                            msg: NetMsg::InstallSnapshot {
                                term: state.volatile.staged_term,
                                anchor: state.volatile.vol_log.anchor,
                            },
                        }) {
                            state.volatile.notified_departures =
                                state.volatile.notified_departures.insert(id);
                        }
                    } else if next_i <= anchor_i && anchor_i > 0 {
                        if state
                            .volatile
                            .vol_log
                            .anchor
                            .membership
                            .all_members()
                            .contains(id)
                        {
                            out.push(Effect::NetSendData {
                                to: id,
                                msg: NetMsg::InstallSnapshot {
                                    term: state.volatile.staged_term,
                                    anchor: state.volatile.vol_log.anchor,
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
                                let sent = out.push(Effect::NetSendData {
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
                                if bool_and(sent, bool_and(is_departed, next_i == removal_index)) {
                                    state.volatile.notified_departures =
                                        state.volatile.notified_departures.insert(id);
                                }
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
                        let sent = out.push(Effect::NetSendControl {
                            to: id,
                            msg: NetMsg::AppendReq {
                                term: state.volatile.staged_term,
                                prev_idx: last_idx,
                                prev_term: state.volatile.vol_log.term_of(last_idx).unwrap_or(0),
                                prev_hash: state.volatile.vol_log.hash_of(last_idx).unwrap_or(0),
                                entry: None,
                                leader_commit: peer_leader_commit,
                            },
                        });
                        if bool_and(sent, is_departed) {
                            state.volatile.notified_departures =
                                state.volatile.notified_departures.insert(id);
                        }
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
            if now.earliest >= state.volatile.election_deadline_tick {
                state.volatile.election_attempt = state.volatile.election_attempt.saturating_add(1);
                reset_election_deadline(state, now.earliest, retry_jitter);
                start_pre_vote(state, now.earliest, false, out);
            }
        }
        Role::RecoveringHead => {
            // Re-issue CTRL repair query for lowest faulty slot
            if state.volatile.ctrl_query.target_index > 0 {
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
fn handle_propose(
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
    if peer.match_index < state.volatile.commit_index {
        return;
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
    let offset = (entry.index - log.anchor.index - 1) as usize;
    let headroom_floor = MAX_LOG_WINDOW - LOG_WINDOW_CONTROL_HEADROOM;
    if offset < headroom_floor || offset >= MAX_LOG_WINDOW {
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

fn handle_net_recv(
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
            let membership = state.persisted.log.latest_membership();
            // Bug 9: Only advertise `log_more_up_to_date` (which causes the candidate to yield)
            // if this replica may start an election itself (no damaged slot AND is a voter)!
            let can_lead = bool_and(
                !state.volatile.removal_latch && state.volatile.role != Role::RecoveringHead,
                !state.persisted.log.has_any_faulty()
                    && membership.all_voters().contains(state.cfg.self_id),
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

            // Note: HandleVoteReq trace is emitted at atomic PersistAck(HardState)
            // when VoteResp leaves, matching UnanimeBase.tla 1-to-1.
        }
        NetMsg::VoteResp {
            term,
            granted,
            voter_clock,
        } => {
            // CockroachDB Theorem 4.7: advance local HLC past voter's clock before leading
            advance_observed_clock(state, voter_clock);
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
        NetMsg::AppendReq {
            term,
            prev_idx,
            prev_term,
            prev_hash,
            entry,
            leader_commit,
        } => {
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
                reset_election_deadline(state, now.earliest, 0);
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

            match entry {
                None => {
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
                    // D-14b: If heartbeat failed due to a `.faulty` slot <= prev_idx, report
                    // lowest_faulty_index so leader backtracks to InstallSnapshot when compacted!
                    let (conflict_idx, conflict_term) =
                        if !prev_ok && state.persisted.log.has_faulty_upto(prev_idx) {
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
                Some(e) => {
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
                        match outcome {
                            AppendOutcome::Accepted {
                                was_matching_duplicate,
                                truncated_conflict,
                                ..
                            } => {
                                let already_durable = was_matching_duplicate
                                    && !state.persisted.log.has_faulty_upto(e.index)
                                    && opt_u64_eq_val(state.persisted.log.term_of(e.index), e.term)
                                    && opt_u128_eq_val(
                                        state.persisted.log.hash_of(e.index),
                                        e.entry_hash,
                                    );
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
                                    // D-1: Only advance commit_index immediately up to durable verified
                                    // `prev_idx`; defer advancing through `e.index` until PersistAck(Wal)
                                    // so `become_follower` can never expose an uncommitted conflicting slot!
                                    let mut commit_advanced = false;
                                    if leader_commit > state.volatile.commit_index {
                                        let prev_durable = prev_idx
                                            <= state.persisted.log.last_index()
                                            && !state.persisted.log.has_faulty_upto(prev_idx)
                                            && opt_u64_eq_val(
                                                state.persisted.log.term_of(prev_idx),
                                                prev_term,
                                            );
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
                                    // Bug 4 + P0-2: Set `truncate_suffix` ONLY when `!was_matching_duplicate`
                                    // AND `e.index == vol_log.last_index()` AND either `vol_log` truncated a
                                    // conflicting entry OR `persisted.log` holds an intact entry of a
                                    // different term at `e.index`. Never request truncation on matching
                                    // duplicates, appends below an existing vol_log tail, or CTRL repairs!
                                    let pers_conflict = bool_and(
                                        !state.persisted.log.is_faulty(e.index),
                                        opt_u64_ne_val(
                                            state.persisted.log.term_of(e.index),
                                            e.term,
                                        ),
                                    );
                                    let truncate_suffix = if !was_matching_duplicate
                                        && e.index == state.volatile.vol_log.last_index()
                                    {
                                        bool_or(truncated_conflict, pers_conflict)
                                    } else {
                                        false
                                    };
                                    if truncated_conflict {
                                        prune_pending_wal_writes(state);
                                    }
                                    // Rule P3 & Rule P5 (Bug 19): Follower NEVER sends AppendResp(ok)
                                    // before local WAL PersistAck, AND NEVER emits PersistWalEntry before
                                    // `persisted.term >= e.term`! Coalesce identical already-deferred writes
                                    // so duplicate AppendReqs never enqueue trailing overwrites.
                                    let existing_pid = if was_matching_duplicate {
                                        find_pending_wal_write(state, e)
                                    } else {
                                        None
                                    };
                                    let persist_id = match existing_pid {
                                        Some(pid) => pid,
                                        None => {
                                            let pid = alloc_persist_id(state);
                                            emit_or_defer_wal_write(
                                                state,
                                                pid,
                                                e,
                                                truncate_suffix,
                                                out,
                                            );
                                            pid
                                        }
                                    };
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
                                    if commit_advanced {
                                        drain_committed_applies(state, out);
                                    }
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
                                let reason =
                                    SafeHaltReason::HashChainIntegrityError { index: e.index };
                                state.volatile.halted = Some(reason);
                                out.push(Effect::SafeHalt { reason });
                            }
                            AppendOutcome::WindowFull => {
                                // Even when the new entry cannot fit yet, a matching durable
                                // predecessor still proves committed prefix progress so the
                                // follower can apply and compact to free window slots.
                                let prev_ok = prev_idx <= state.persisted.log.last_index()
                                    && opt_u64_eq_val(
                                        state.persisted.log.term_of(prev_idx),
                                        prev_term,
                                    )
                                    && opt_u128_eq_val(
                                        state.persisted.log.hash_of(prev_idx),
                                        prev_hash,
                                    )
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
            }
            // Note: HandleAppendReq trace is emitted at atomic PersistAck(Wal)
            // when AppendResp leaves, matching UnanimeBase.tla 1-to-1.
        }
        NetMsg::AppendResp {
            term,
            success,
            match_idx,
            conflict_idx,
            conflict_term,
        } => {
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
            if state.volatile.role != Role::Leader || term != state.volatile.staged_term {
                return;
            }
            if !NodeSet::valid_id(from) {
                return;
            }
            let peer_idx = (from - 1) as usize;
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
                let removal_index = state.volatile.pending_departed_commit[peer_idx];
                if bool_and(
                    state.volatile.notified_departures.contains(from),
                    match_idx >= removal_index.max(state.volatile.vol_log.anchor.index),
                ) {
                    state.volatile.pending_departed_commit[peer_idx] = 0;
                    state.volatile.notified_departures =
                        state.volatile.notified_departures.remove(from);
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
            }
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
                // Idempotently acknowledge an already-installed removal snapshot so a leader
                // whose first AppendResp was dropped can retire its departure notice.
                if state.volatile.removal_latch
                    && anchor.index <= state.persisted.log.anchor.index
                    && anchor.membership.all_voters().contains(from)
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
                let covers_config = anchor.index >= state.volatile.vol_log.last_conf_change_index();
                let removal_snapshot = bool_and(
                    bool_and(advances, covers_config),
                    bool_and(
                        committed.all_members().contains(state.cfg.self_id),
                        anchor.membership.all_voters().contains(from),
                    ),
                );
                if !removal_snapshot {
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
            state.volatile.staged_snapshot_id = persist_id;
            state.volatile.staged_snapshot_anchor = anchor;
            state.volatile.staged_snapshot_from = from;
            out.push(Effect::PersistSnapshot { persist_id, anchor });
        }
        NetMsg::CtrlRepairReq { term: _, index } => {
            // P0-3 & D-10: NEVER return false Nack for compacted (<= anchor.index) or staged
            // vol_log slots, and do NOT report a transiently unsynced vol_log slot as Faulty
            // (defer reply so peer retries once WAL fsync finishes instead of SafeHalting!).
            if index > state.persisted.log.anchor.index
                && !state.persisted.log.is_faulty(index)
                && !state.volatile.vol_log.is_faulty(index)
                && state.persisted.log.get(index).is_none()
                && state.volatile.vol_log.get(index).is_some()
            {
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
        }
        NetMsg::CtrlRepairResp {
            term,
            index,
            status,
        } => {
            if index != state.volatile.ctrl_query.target_index {
                return;
            }
            let membership = state.persisted.log.latest_membership();
            if from == state.cfg.self_id || !membership.all_voters().contains(from) {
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
                }
                CtrlSlotStatus::Present(e) => {
                    if e.index != index || e.term == 0 {
                        return;
                    }
                    // Bug 1 & D-7b: NEVER let CTRL repair a faulty slot without known term and
                    // entry_hash (lost-header placeholder `(0, 0)`); only a leader `AppendReq` or
                    // `InstallSnapshot` may repair an unknown-header slot! Also check the ENTRY's
                    // own term and hash against the known header, never the sender's current term.
                    match state.persisted.log.get(index) {
                        Some(existing) if existing.term == 0 || existing.entry_hash == 0 => {
                            return;
                        }
                        Some(existing)
                            if e.term != existing.term || e.entry_hash != existing.entry_hash =>
                        {
                            return;
                        }
                        None => return,
                        _ => {}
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
                }
                CtrlSlotStatus::Nack => {
                    // Bug 2 + P0-1 (3-node AND 5/7-node safe): Require `nack.term > min_term`,
                    // where `min_term` is the highest entry term at or above `index` (or
                    // `staged_term` if the tail has an unbounded lost-header slot). Whenever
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
                            if replied.intersect(all_v) == all_v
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
                        if replied.intersect(all_v) == all_v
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
                    if replied.intersect(all_v) == all_v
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

fn handle_persist_ack(
    state: &mut NodeState,
    persist_id: PersistId,
    kind: PersistAckKind,
    now: ClockInterval,
    out: &mut StepEffects,
) {
    match kind {
        PersistAckKind::HardState { term, voted_for } => {
            // D-7a: Monotonic HardState lattice — never overwrite a persisted vote with 0
            // on an out-of-order same-term PersistHardState completion.
            if term > state.persisted.term {
                state.persisted.term = term;
                state.persisted.voted_for = voted_for;
            } else if term == state.persisted.term
                && state.persisted.voted_for == 0
                && voted_for != 0
            {
                state.persisted.voted_for = voted_for;
            }
            // Bug 19 (Rule P5): Release deferred WAL writes now that `persisted.term` updated!
            flush_pending_wal_writes(state, out);
            // P0-6: Release HardState-bound messages AND any WAL-cleared messages now that
            // persisted.term >= min_persisted_term!
            flush_pending_sends_after_hardstate(state, persist_id, out);

            #[cfg(feature = "trace")]
            let trace_action = if state.volatile.role == Role::Candidate {
                Some("PersistHardState")
            } else if state.volatile.role == Role::Follower && voted_for != 0 {
                Some("HandleVoteReq")
            } else {
                None
            };

            // If Candidate already collected a quorum while HardState was syncing, lead now!
            if state.volatile.role == Role::Candidate
                && state.persisted.term == state.volatile.staged_term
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
        PersistAckKind::Wal {
            durable_index,
            durable_term,
        } => {
            // Reject stale WAL completions whose (index, term) no longer matches vol_log,
            // where `vol_log[durable_index]` was reverted back to a `.faulty` placeholder
            // by an intervening `become_follower`, OR where a strictly earlier slot in
            // `persisted.log` is `.faulty` (P0-1 / D-5: never advance or ack past a faulty prefix!).
            // P1-4: Free any pending_sends bound to this stale persist_id so slots never leak.
            if !opt_u64_eq_val(state.volatile.vol_log.term_of(durable_index), durable_term)
                || state.volatile.vol_log.is_faulty(durable_index)
                || (durable_index > state.persisted.log.anchor.index
                    && state
                        .persisted
                        .log
                        .has_faulty_upto(durable_index.saturating_sub(1)))
            {
                drop_pending_sends_exact(state, persist_id);
                return;
            }
            // Mirror conflict truncation & durable WAL prefix from `vol_log` up to `durable_index`.
            // Only truncate `persisted.log` past `vol_last` when `durable_index >= vol_last`
            // (so an out-of-order earlier WAL ack cannot prematurely discard un-overwritten durable slots).
            let vol_last = state.volatile.vol_log.last_index();
            if vol_last < state.persisted.log.last_index() && durable_index >= vol_last {
                state.persisted.log.truncate_tail_to(vol_last);
            }
            // P0-#1 & P1-#3: Apply in-place CTRL `.faulty` slot repair BEFORE the D-8 divergence
            // scan so repairing a placeholder (`term=0`) slot NEVER truncates intact suffix entries!
            let pre_repair_cand = if state.persisted.log.is_faulty(durable_index)
                && !state.volatile.vol_log.is_faulty(durable_index)
            {
                state.volatile.vol_log.get(durable_index)
            } else {
                None
            };
            if let Some(e) = pre_repair_cand {
                let local_t = state
                    .volatile
                    .vol_log
                    .local_ts_of(durable_index)
                    .unwrap_or(now.latest);
                let _ = state.persisted.log.repair_faulty_slot_with_ts(e, local_t);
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
            let mut scan = state.persisted.log.anchor.index.saturating_add(1);
            let mut diverge_at: Option<LogIndex> = None;
            let pers_last = state.persisted.log.last_index();
            let scan_limit = if pers_last < target {
                pers_last
            } else {
                target
            };
            while scan <= scan_limit {
                let pt = state.persisted.log.term_of(scan);
                let vt = state.volatile.vol_log.term_of(scan);
                if !opt_u64_eq(pt, vt) {
                    let is_pending_compatible_repair = if state.persisted.log.is_faulty(scan)
                        && !state.volatile.vol_log.is_faulty(scan)
                    {
                        match state.volatile.vol_log.get(scan) {
                            Some(ve) => state.persisted.log.can_repair_faulty_slot(ve),
                            None => false,
                        }
                    } else {
                        false
                    };
                    if !is_pending_compatible_repair {
                        diverge_at = Some(scan);
                        break;
                    }
                }
                scan += 1;
            }
            if let Some(d) = diverge_at {
                state.persisted.log.truncate_tail_to(d.saturating_sub(1));
            }
            let mut idx = state.persisted.log.last_index().saturating_add(1);
            while idx <= target {
                if let Some(e) = state.volatile.vol_log.get(idx) {
                    let local_t = state
                        .volatile
                        .vol_log
                        .local_ts_of(idx)
                        .unwrap_or(now.earliest);
                    let _ = state.persisted.log.push_new(e, local_t);
                }
                idx += 1;
            }
            // Also sync any matching repaired/replaced slot at durable_index
            let post_repair_cand = if state.persisted.log.is_faulty(durable_index)
                && !state.volatile.vol_log.is_faulty(durable_index)
            {
                state.volatile.vol_log.get(durable_index)
            } else {
                None
            };
            if let Some(e) = post_repair_cand {
                let local_t = state
                    .volatile
                    .vol_log
                    .local_ts_of(durable_index)
                    .unwrap_or(now.latest);
                let _ = state.persisted.log.repair_faulty_slot_with_ts(e, local_t);
            }
            // P1-3: Recompute RecoveringHead role & lowest faulty slot strictly AFTER WAL sync!
            refresh_recovery_role(state);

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
                    if new_c > state.volatile.commit_index
                        && !state.persisted.log.has_faulty_upto(new_c)
                    {
                        state.volatile.commit_index = new_c;
                    }
                }
                #[cfg(feature = "trace")]
                {
                    out.push_trace(make_trace(state, "HandleAppendReq", durable_index, 0));
                }
                drain_committed_applies(state, out);
            }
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
    if state.persisted.log.mark_faulty(index) {
        state.volatile.vol_log.mark_faulty(index);
        prune_pending_wal_writes(state);
        drop_pending_append_acks_from(state, index);
        if index > state.volatile.commit_index {
            state.volatile.role = Role::RecoveringHead;
            state.volatile.pending_departed_commit = [0; MAX_PEERS];
            state.volatile.notified_departures = NodeSet::EMPTY;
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

fn can_commit_under_lease_guard(state: &NodeState, now: ClockInterval) -> bool {
    #[cfg(feature = "fault-injection")]
    if state.mutants.skip_lease_commit_deferral {
        return true;
    }
    let cur_term = state.volatile.staged_term;
    // Planned EndLease handover skips deferral wait
    if state.volatile.end_lease_committed_term.saturating_add(1) == cur_term
        && state.volatile.end_lease_committed_term > 0
    {
        return true;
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

fn try_advance_commit_and_apply(state: &mut NodeState, now: ClockInterval, out: &mut StepEffects) {
    try_advance_commit_and_apply_inner(state, now, out, true);
}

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
    while idx <= last_idx {
        if opt_u64_eq_val(
            state.volatile.vol_log.term_of(idx),
            state.volatile.staged_term,
        ) {
            let mut replicated = NodeSet::EMPTY;
            let mut id: NodeId = 1;
            while (id as usize) <= MAX_PEERS {
                if membership.all_voters().contains(id)
                    && state.volatile.peers[(id - 1) as usize].match_index >= idx
                {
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
        while scan <= candidate_commit {
            if let Some(e) = state.volatile.vol_log.get(scan) {
                match e.kind {
                    EntryKind::EnterJoint(joint_cfg) => {
                        pending_leave = Some(joint_cfg);
                        update_departure_notices(
                            state,
                            joint_cfg.all_members(),
                            NodeSet::EMPTY,
                            scan,
                        );
                    }
                    EntryKind::EndLease => {
                        state.volatile.end_lease_committed_term = e.term;
                    }
                    EntryKind::LeaveJoint(new_cfg) => {
                        pending_leave = None;
                        let (_, departed) = state.volatile.vol_log.committed_departures(scan);
                        update_departure_notices(state, new_cfg.all_members(), departed, scan);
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

fn update_departure_notices(
    state: &mut NodeState,
    members: NodeSet,
    departed: NodeSet,
    index: LogIndex,
) {
    let mut id: NodeId = 1;
    while (id as usize) <= MAX_PEERS {
        let peer_idx = (id - 1) as usize;
        if departed.contains(id) {
            state.volatile.pending_departed_commit[peer_idx] = index;
            state.volatile.notified_departures = state.volatile.notified_departures.remove(id);
        } else if members.contains(id) {
            state.volatile.pending_departed_commit[peer_idx] = 0;
            state.volatile.notified_departures = state.volatile.notified_departures.remove(id);
        }
        id += 1;
    }
}

/// Rule P4: Deliver committed entries to local state machine ONLY up to
/// `min(commit_index, persisted.log.last_index())`, with retry-invariant dedup.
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
                    state.volatile.end_lease_committed_term = entry.term;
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
