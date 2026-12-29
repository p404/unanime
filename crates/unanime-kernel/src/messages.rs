//! Pure `Copy` protocol messages, kernel inputs, outbound effects, and
//! O(1) TLA+ trace records for `unanime-kernel`.

#[cfg(feature = "trace")]
use crate::types::Role;
use crate::types::{
    ClientId, ClockInterval, Digest, EntryKind, EntryMeta, KeyId, LogIndex, MAX_STEP_EFFECTS,
    NodeId, PersistId, SeqNo, SnapshotAnchor, Term,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// CTRL repair response status for a single log slot.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CtrlSlotStatus {
    /// Peer holds an intact, hash-verified copy of the entry.
    Present(EntryMeta),
    /// Peer provably never durably persisted this entry (clean non-faulty NACK).
    Nack,
    /// Peer's own copy of this slot is `.faulty` (or unsynced volatile; indeterminate).
    Faulty,
    /// Peer has already compacted past this index into a snapshot (never treated as a NACK).
    Compacted,
}

/// Wire protocol messages exchanged between replicas (zero `protoc`, fixed-size `Copy`).
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
#[allow(clippy::large_enum_variant)]
#[derive(Copy, Debug, PartialEq, Eq, Hash)]
pub enum NetMsg {
    /// Non-disruptive Pre-Vote (mutates NO durable state).
    PreVoteReq {
        /// Candidate's proposed disjoint term (`term % N == from`).
        term: Term,
        /// Term of candidate's last durable log entry.
        last_log_term: Term,
        /// Index of candidate's last durable log entry.
        last_log_idx: LogIndex,
        /// True when triggered by explicit `TakeoverHandoff` or fail-slow proof.
        bypass_leader_stickiness: bool,
    },
    /// Reply to `PreVoteReq` carrying instant lagging-primary handoff & burned-term signals.
    PreVoteResp {
        /// Voter's current term.
        term: Term,
        /// True iff voter approves campaigning.
        granted: bool,
        /// True iff voter has observed an active healthy leader within `T_detect`.
        has_active_leader: bool,
        /// True iff voter's log is strictly more up-to-date than the candidate (`RATIS-1265` fix).
        log_more_up_to_date: bool,
    },
    /// Full election vote request (MUST NOT leave until HardState `PersistAck`!).
    VoteReq {
        /// Candidate's durable disjoint term.
        term: Term,
        /// Term of candidate's last durable log entry.
        last_log_term: Term,
        /// Index of candidate's last durable log entry.
        last_log_idx: LogIndex,
        /// True if authorized by cooperative leadership transfer.
        force_transfer: bool,
    },
    /// Reply to `VoteReq` (MUST NOT leave until voter's HardState `PersistAck`!).
    VoteResp {
        /// Voter's durable term.
        term: Term,
        /// True iff vote granted.
        granted: bool,
        /// Voter's HLC/clock timestamp (CockroachDB Theorem 4.7 Lease Disjointness).
        voter_clock: u64,
    },
    /// Log replication / heartbeat message (normal entries may forward before leader WAL sync).
    AppendReq {
        /// Leader's durable term.
        term: Term,
        /// Preceding entry index.
        prev_idx: LogIndex,
        /// Preceding entry term.
        prev_term: Term,
        /// Preceding entry hash-chain digest.
        prev_hash: Digest,
        /// Optional entry metadata (`None` = pure heartbeat / commit update).
        entry: Option<EntryMeta>,
        /// Leader's current `commit_index`.
        leader_commit: LogIndex,
    },
    /// Follower acknowledgement (MUST NOT leave until follower WAL `PersistAck`!).
    AppendResp {
        /// Follower's durable term.
        term: Term,
        /// True iff `prev_idx`/`prev_term` matched and entry persisted.
        success: bool,
        /// Highest durable index matched on follower (`0` on rejection).
        match_idx: LogIndex,
        /// Conflict hint index on rejection.
        conflict_idx: LogIndex,
        /// Conflict hint term on rejection.
        conflict_term: Term,
    },
    /// 1-message graceful leadership transfer (`TakeoverHandoff` / `TimeoutNow`).
    TakeoverHandoff {
        /// Outgoing leader's term.
        term: Term,
        /// Target replica authorized to campaign immediately.
        target: NodeId,
        /// Leader's latest log index (target must be caught up).
        last_log_idx: LogIndex,
    },
    /// Snapshot anchor installation request (bulk payload streamed out-of-band).
    InstallSnapshot {
        /// Leader's term.
        term: Term,
        /// Durable snapshot + hash-chain + LeaseGuard anchor.
        anchor: SnapshotAnchor,
    },
    /// CTRL peer repair / global-commitment query for a `.faulty` slot.
    CtrlRepairReq {
        /// Requester's current term.
        term: Term,
        /// Faulty slot index to repair or prove uncommitted (`nack_quorum`).
        index: LogIndex,
    },
    /// CTRL repair / NACK response.
    CtrlRepairResp {
        /// Responder's current term.
        term: Term,
        /// Queried slot index.
        index: LogIndex,
        /// Intact entry, clean NACK, or Faulty.
        status: CtrlSlotStatus,
    },
}

impl Clone for NetMsg {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

/// Persistence acknowledgement kind matching `Effect::Persist*`.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PersistAckKind {
    /// 5-copy superblock `HardState` persisted and verified (4/5 quorum).
    HardState {
        /// Durable term written to superblock.
        term: Term,
        /// Durable vote written to superblock (`0` = None).
        voted_for: NodeId,
    },
    /// 2-ring WAL entry `fdatasync` completed up through `(durable_index, durable_term)`.
    Wal {
        /// Highest log index now durable on local disk.
        durable_index: LogIndex,
        /// Term of the entry at `durable_index` (guards against stale post-stepdown acks).
        durable_term: Term,
    },
    /// Snapshot persisted + renamed + dir-fsynced + WAL metadata synced.
    Snapshot {
        /// Durable snapshot anchor index.
        anchor_index: LogIndex,
    },
}

/// Reason the kernel demands an explicit safe halt (never silent corruption).
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SafeHaltReason {
    /// Uncommitted/committed slot corrupted on enough replicas that neither
    /// `Present` nor `quorum_nack_prepare` can be satisfied.
    CtrlUnrecoverableCorruption {
        /// Unrecoverable log index.
        index: LogIndex,
    },
    /// Hash-chain integrity broken across durable snapshot/WAL boundary.
    HashChainIntegrityError {
        /// Offending log index.
        index: LogIndex,
    },
}

/// Proposal admission rejection reason (backpressure / not leader / config guard).
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ProposeError {
    /// Replica is not currently Leader (or lacks durable term).
    NotLeader,
    /// Replica has sticky `removal_latch` set.
    Removed,
    /// Replica holds unrepaired CTRL `.faulty` uncommitted slots.
    FaultyUncommitted,
    /// Leader `max_uncommitted_bytes` or hot window full (2-of-3 backpressure).
    Backpressure,
    /// Config change refused: requires `term(commit_index) == current_term`,
    /// no prior uncommitted config, and `LSU == MaxLSU` when Liveness Fabric enabled.
    ConfigChangeBlocked,
    /// Invalid target membership (e.g., direct `Voter -> None` removal forbidden).
    InvalidMembership,
}

impl core::fmt::Display for ProposeError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::NotLeader => write!(f, "replica is not an active leader with a durable term"),
            Self::Removed => write!(f, "replica has been removed from cluster membership"),
            Self::FaultyUncommitted => {
                write!(f, "replica has unrepaired faulty uncommitted log slots")
            }
            Self::Backpressure => {
                write!(f, "leader uncommitted byte budget or log window is full")
            }
            Self::ConfigChangeBlocked => {
                write!(f, "configuration change blocked until prerequisites commit")
            }
            Self::InvalidMembership => write!(f, "invalid target cluster membership"),
        }
    }
}

impl core::error::Error for ProposeError {}

/// All external events entering `unanime-kernel::step` (zero hidden nondeterminism!).
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Input {
    /// Periodic virtual/monotonic tick with current clock reading.
    Tick {
        /// Current clock reading (Mode A interval or Mode B monotonic).
        now: ClockInterval,
        /// Deterministic jitter draw in `[0, detect_ticks)` used only on retry attempts >= 1.
        retry_jitter: u64,
    },
    /// Client write / control proposal submitted to Leader.
    Propose {
        /// Retry-invariant client ID (`0` = internal control).
        client_id: ClientId,
        /// Retry-invariant per-client sequence number.
        seq_no: SeqNo,
        /// Key hint for LeaseGuard Mode A limbo tracking (`0` = wildcard).
        key_hint: KeyId,
        /// Bulk payload digest (payload bytes stay in `unanime-core`).
        payload_digest: Digest,
        /// Payload length in bytes.
        payload_bytes: u32,
        /// Entry kind (`Data`, `NoOp`, `EndLease`).
        kind: EntryKind,
        /// Proposal timestamp.
        now: ClockInterval,
    },
    /// Request a Joint Consensus membership transition (`C_old -> (C_old, new_voters)`).
    ProposeReconfig {
        /// Target simple voter set `C_new` (learners preserved/updated).
        target_voters: crate::types::NodeSet,
        /// Target non-voting learner set.
        target_learners: crate::types::NodeSet,
        /// Timestamp.
        now: ClockInterval,
    },
    /// Graceful leadership transfer request (Avicenna/ADR canary or planned maintenance).
    RequestTakeoverHandoff {
        /// Caught-up voter to receive leadership.
        target: NodeId,
    },
    /// Incoming network message from `from`.
    NetRecv {
        /// Sender replica ID.
        from: NodeId,
        /// Decoded protocol message.
        msg: NetMsg,
        /// Current clock reading.
        now: ClockInterval,
    },
    /// Completion of a prior `Effect::Persist*` barrier.
    PersistAck {
        /// Correlated persistence ID.
        persist_id: PersistId,
        /// What became durable on disk.
        kind: PersistAckKind,
        /// Current clock reading.
        now: ClockInterval,
    },
    /// Storage layer reports a corrupt disk slot detected on read/recovery.
    LocalCorruptSlot {
        /// Offending slot index.
        index: LogIndex,
        /// True ONLY if all 5 TigerBeetle `@TruncateTorn` conditions hold.
        is_proven_torn_tail: bool,
    },
    /// External signal that a peer's outbound data queue dropped (Layer 4 flow control).
    PeerUnreachable {
        /// Peer whose data send was dropped.
        peer: NodeId,
    },
    /// `LivenessProvider` tick update (CockroachDB SIGMOD '26 `LSU`).
    UpdateLiveness {
        /// Current computed `LeadSupportUntil`.
        lsu: u64,
    },
    /// Fail-slow canary rotation trigger on a follower: starts a
    /// stickiness-bypassing PreVote (and matching `force_transfer` VoteReq).
    TriggerCanaryRotation {
        /// Current clock reading.
        now: ClockInterval,
    },
}

/// Deterministic outbound effects emitted by `unanime-kernel::step`.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effect {
    /// Persist `HardState` to 5-copy superblock (`4/5` serial write-verify).
    PersistHardState {
        /// Correlated persistence ID.
        persist_id: PersistId,
        /// Durable term.
        term: Term,
        /// Durable vote (`0` = None).
        voted_for: NodeId,
    },
    /// Append entry to 2-ring WAL (`wal_prepares` then `wal_headers`) and `fdatasync`.
    /// Call `begin_wal_write` before you start this write.
    PersistWalEntry {
        /// Correlated persistence ID.
        persist_id: PersistId,
        /// Entry metadata (paired with bulk payload by `payload_digest`).
        entry: EntryMeta,
        /// True ONLY when `LogWindow` genuinely truncated/replaced a conflicting entry
        /// (`false` for appends, duplicates, and CTRL/AppendReq in-place repairs).
        truncate_suffix: bool,
    },
    /// Persist snapshot anchor + rename + dir-fsync + truncate WAL `<= anchor.index`.
    PersistSnapshot {
        /// Correlated persistence ID.
        persist_id: PersistId,
        /// Durable snapshot anchor.
        anchor: SnapshotAnchor,
    },
    /// Send high-priority control message (control lane: PreVote, Vote, Handoff, Repair, Heartbeat).
    NetSendControl {
        /// Recipient replica ID.
        to: NodeId,
        /// Protocol message.
        msg: NetMsg,
    },
    /// Send bulk data replication message (data lane: `AppendReq` with payload or `InstallSnapshot`).
    NetSendData {
        /// Recipient replica ID.
        to: NodeId,
        /// Protocol message.
        msg: NetMsg,
    },
    /// Deliver committed entry to deterministic state machine (only when locally durable!).
    ApplyCommitted {
        /// Committed entry metadata.
        entry: EntryMeta,
        /// True if `(client_id, seq_no)` was already applied (at-most-once dedup!).
        is_duplicate: bool,
    },
    /// Truncate WAL segments strictly `<= upto_index` (after snapshot persistence).
    TruncateWal {
        /// Inclusive truncation ceiling (`idx <= upto_index`, closing `etcd#22442`).
        upto_index: LogIndex,
    },
    /// Proposal rejected (backpressure / not leader / config guard).
    ProposeRejected {
        /// Client ID (or `0` for control/reconfig).
        client_id: ClientId,
        /// Sequence number.
        seq_no: SeqNo,
        /// Rejection reason.
        reason: ProposeError,
    },
    /// Fail-closed safe halt on unrecoverable storage corruption.
    SafeHalt {
        /// Root cause.
        reason: SafeHaltReason,
    },
}

/// O(1)-space structured trace record matching `specs/tla/UnanimeTrace.tla` 1-to-1.
#[cfg(feature = "trace")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TraceRecord {
    /// Action name matching `UnanimeBase.tla`.
    pub action: &'static str,
    /// Acting replica ID.
    pub node: NodeId,
    /// Auxiliary scalar argument 1 (e.g., key / index / peer).
    pub arg1: u64,
    /// Auxiliary scalar argument 2 (e.g., val / index).
    pub arg2: u64,
    /// Post-state durable term.
    pub pers_term: Term,
    /// Post-state volatile term.
    pub vol_term: Term,
    /// Post-state role.
    pub role: Role,
    /// Post-state durable WAL length.
    pub pers_log_len: LogIndex,
    /// Post-state volatile log length.
    pub vol_log_len: LogIndex,
    /// Post-state commit index.
    pub commit_index: LogIndex,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
const EMPTY_EFFECT: Effect = Effect::TruncateWal { upto_index: 0 };

/// Fixed-capacity effect buffer returned by `step()` (zero heap allocation!).
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
#[derive(Copy, Debug, PartialEq, Eq)]
pub struct StepEffects {
    effects: [Effect; MAX_STEP_EFFECTS],
    len: usize,
    #[cfg(feature = "trace")]
    traces: [Option<TraceRecord>; 3],
    #[cfg(feature = "trace")]
    traces_len: usize,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl StepEffects {
    /// Empty effect list.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures r.spec_wf(), r.spec_len() == 0, r.spec_effects() == Seq::<Effect>::empty()
    ))]
    pub const fn new() -> Self {
        Self {
            effects: [EMPTY_EFFECT; MAX_STEP_EFFECTS],
            len: 0,
            #[cfg(feature = "trace")]
            traces: [None; 3],
            #[cfg(feature = "trace")]
            traces_len: 0,
        }
    }

    /// True if `push` can accept at least one more effect without dropping.
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures r == (self.spec_len() < MAX_STEP_EFFECTS as int)
    ))]
    pub const fn has_room(&self) -> bool {
        self.len < MAX_STEP_EFFECTS
    }

    /// Appends an effect if within `MAX_STEP_EFFECTS`.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            r == (old(self).spec_len() < MAX_STEP_EFFECTS as int),
            r ==> final(self).spec_len() == old(self).spec_len() + 1,
            !r ==> final(self).spec_len() == old(self).spec_len(),
            r ==> final(self).spec_effects() == old(self).spec_effects().push(effect),
            !r ==> final(self).spec_effects() == old(self).spec_effects(),
    ))]
    pub fn push(&mut self, effect: Effect) -> bool {
        if self.len < MAX_STEP_EFFECTS {
            self.effects[self.len] = effect;
            self.len += 1;
            true
        } else {
            false
        }
    }

    /// Appends an O(1) TLA+ trace record emitted by this step.
    #[cfg(feature = "trace")]
    pub fn push_trace(&mut self, rec: TraceRecord) {
        if self.traces_len < 3 {
            self.traces[self.traces_len] = Some(rec);
            self.traces_len += 1;
        }
    }

    /// Number of emitted trace records.
    #[cfg(feature = "trace")]
    #[inline]
    pub const fn trace_count(&self) -> usize {
        self.traces_len
    }

    /// Indexed access to emitted trace records.
    #[cfg(feature = "trace")]
    #[inline]
    pub const fn trace_get(&self, idx: usize) -> Option<TraceRecord> {
        if idx < self.traces_len {
            self.traces[idx]
        } else {
            None
        }
    }

    /// Number of emitted effects.
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures r as int == self.spec_len()
    ))]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// True if no effects were emitted.
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures r == (self.spec_len() == 0)
    ))]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Indexed access without slice-iterator axioms (Aeneas/Kani-friendly).
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires self.spec_wf(),
        ensures
            (idx as int) < self.spec_len() ==> r == Some(self.spec_effects()[idx as int]),
            (idx as int) >= self.spec_len() ==> r is None,
    ))]
    pub const fn get(&self, idx: usize) -> Option<Effect> {
        if idx < self.len {
            Some(self.effects[idx])
        } else {
            None
        }
    }
}

impl Clone for StepEffects {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl Default for StepEffects {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    impl StepEffects {
        pub closed spec fn spec_len(&self) -> int {
            self.len as int
        }

        pub closed spec fn spec_effects(&self) -> Seq<Effect> {
            Seq::new(self.len as nat, |i: int| self.effects[i])
        }

        pub open spec fn spec_wf(&self) -> bool {
            0 <= self.spec_len() <= MAX_STEP_EFFECTS as int
            && self.spec_effects().len() == self.spec_len()
        }
    }
}
