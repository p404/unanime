//! Protocol messages, inputs, and the work a replica asks its host to perform.

#[cfg(feature = "trace")]
use crate::types::Role;
use crate::types::{
    ClientId, ClockInterval, Digest, EntryKind, EntryMeta, KeyId, LogIndex, MAX_STEP_EFFECTS,
    NodeId, PersistId, SeqNo, SnapshotAnchor, Term,
};

/// CTRL repair response status for a single log slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CtrlSlotStatus {
    /// Peer holds an intact, hash-verified copy of the entry.
    Present(EntryMeta),
    /// Peer provably never durably persisted this entry (clean non-faulty NACK).
    Nack,
    /// Peer's own copy of this slot is `.faulty` (or unsynced volatile; indeterminate).
    Faulty,
    /// Peer has already compacted past this index into a snapshot. This does not count as a negative acknowledgement.
    Compacted,
}

/// Wire protocol messages exchanged between replicas (zero `protoc`, fixed-size `Copy`).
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
        /// True for a requested handoff or a rotation triggered by a slow leader.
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
        /// True if the voter's log is more up to date than the candidate's log.
        log_more_up_to_date: bool,
    },
    /// Full election vote request (MUST NOT leave until HardState `PersistAck`).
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
    /// Reply to `VoteReq` (MUST NOT leave until voter's HardState `PersistAck`).
    VoteResp {
        /// Voter's durable term.
        term: Term,
        /// True iff vote granted.
        granted: bool,
        /// Voter's clock reading, used to advance the candidate's clock.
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
    /// Follower acknowledgement (MUST NOT leave until follower WAL `PersistAck`).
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
        /// Snapshot metadata with the log hash and lease time bound.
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
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ProposeError {
    /// Replica is not currently Leader (or lacks durable term).
    NotLeader,
    /// Replica has sticky `removal_latch` set.
    Removed,
    /// Replica holds unrepaired CTRL `.faulty` uncommitted slots.
    FaultyUncommitted,
    /// The uncommitted byte limit or the in-memory log window is full.
    Backpressure,
    /// Config change refused: requires `term(commit_index) == current_term`,
    /// no prior uncommitted config, and `LSU == MaxLSU` when Liveness Fabric enabled.
    ConfigChangeBlocked,
    /// Invalid target membership (e.g., direct `Voter -> None` removal forbidden).
    InvalidMembership,
}

/// Events handled by [`step`](crate::step).
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Input {
    /// Periodic tick supplied by the host.
    Tick {
        /// Current clock reading in the configured clock mode.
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
        /// Key affected by the proposal. Zero covers all keys.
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
    /// Requests a leadership transfer for maintenance or to replace a slow leader.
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
        /// Set only when storage has established that this is a torn write at the tail.
        is_proven_torn_tail: bool,
    },
    /// The transport dropped a message from a peer's data queue.
    PeerUnreachable {
        /// Peer whose data send was dropped.
        peer: NodeId,
    },
    /// `LivenessProvider` tick update.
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
    PersistWalEntry {
        /// Correlated persistence ID.
        persist_id: PersistId,
        /// Entry metadata (paired with bulk payload by `payload_digest`).
        entry: EntryMeta,
        /// True when `LogWindow` truncated or replaced a conflicting entry.
        /// This is `false` for appends, duplicates, and in-place repairs.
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
    /// Deliver committed entry to deterministic state machine (only when locally durable).
    ApplyCommitted {
        /// Committed entry metadata.
        entry: EntryMeta,
        /// True if `(client_id, seq_no)` was already applied (at-most-once dedup).
        is_duplicate: bool,
    },
    /// Truncate WAL segments strictly `<= upto_index` (after snapshot persistence).
    TruncateWal {
        /// Inclusive truncation ceiling (`idx <= upto_index`).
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

/// A protocol event with the replica state at the time of the event.
///
/// The optional `trace` feature records events in memory. Arguments can
/// include key hints or client sequence numbers. The host controls export.
#[cfg(feature = "trace")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TraceRecord {
    /// Protocol action that produced the event.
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
    /// Last durable log index.
    pub pers_log_len: LogIndex,
    /// Last volatile log index.
    pub vol_log_len: LogIndex,
    /// Post-state commit index.
    pub commit_index: LogIndex,
}

const EMPTY_EFFECT: Effect = Effect::TruncateWal { upto_index: 0 };

/// Fixed-capacity effect buffer returned by [`step`](crate::step).
#[derive(Copy, Debug, PartialEq, Eq)]
pub struct StepEffects {
    effects: [Effect; MAX_STEP_EFFECTS],
    len: usize,
    #[cfg(feature = "trace")]
    traces: [Option<TraceRecord>; 3],
    #[cfg(feature = "trace")]
    traces_len: usize,
}

impl StepEffects {
    /// Empty effect list.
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
    pub const fn has_room(&self) -> bool {
        self.len < MAX_STEP_EFFECTS
    }

    /// Appends an effect if within `MAX_STEP_EFFECTS`.
    pub fn push(&mut self, effect: Effect) -> bool {
        if self.len < MAX_STEP_EFFECTS {
            self.effects[self.len] = effect;
            self.len += 1;
            true
        } else {
            false
        }
    }

    /// Records a protocol event if the trace buffer has room.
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
    pub const fn len(&self) -> usize {
        self.len
    }

    /// True if no effects were emitted.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns the effect at `idx`, if any.
    #[inline]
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
