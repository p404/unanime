//! Ergonomic sans-IO `UnanimeReplica<L>` runtime driver combining:
//! - `unanime-kernel` deterministic consensus transitions,
//! - `RemovalLatch` sticky removal fence,
//! - Zero-unbounded-leader-RAM committed payload eviction,
//! - Dual-lane `DualLanePeerRouter` isolation,
//! - Safety-orthogonal `FailSlowCanary`,
//! - Zero-cost pluggable `LivenessProvider` (`NoopLiveness` by default).

use std::collections::{BTreeMap, VecDeque, btree_map::Entry};
use std::fmt;
#[cfg(not(loom))]
use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};

#[cfg(loom)]
use loom::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};

use unanime_kernel::{
    ClientId, ClockInterval, ClockMode, Digest, Effect, EntryKind, EntryMeta, Input, KernelConfig,
    KeyId, LogIndex, MAX_PEERS, NetMsg, NodeId, NodeSet, NodeState, PersistAckKind, PersistId,
    PersistedState, ProposeError, ReadAuth, Role, SafeHaltReason, SeqNo, SnapshotAnchor, Term,
    authorize_read, begin_wal_write,
    build_local_snapshot_anchor as kernel_build_local_snapshot_anchor,
    compaction_needed_for_members as kernel_compaction_needed_for_members, crash_recover,
    forget_wal_write, step,
};
use unanime_net::{
    DEFAULT_MAX_BODY_BYTES, DualLanePeerRouter, EnqueueOutcome, Lane, LaneLimits, WireEnvelope,
    WirePayload,
};
use unanime_storage::{CommitHint, payload_digest_128};

use crate::fail_slow::{CANARY_BUCKETS, CanaryDecision, FailSlowCanary, FailSlowConfig};
use crate::liveness::LivenessProvider;

/// Maximum outstanding fail-slow `ShadowProbe` nonces tracked per replica (oldest evicted).
pub const MAX_PENDING_SHADOW_PROBES: usize = 64;

/// Maximum client payload admitted by `UnanimeReplica::propose` (`DEFAULT_MAX_BODY_BYTES - 512`),
/// reserving headroom for `AppendReq` + `EntryMeta` + `body_len` framing (163..187 B) so every
/// admitted proposal decodes cleanly under `DEFAULT_MAX_BODY_BYTES`.
pub const MAX_PROPOSE_PAYLOAD_BYTES: usize = DEFAULT_MAX_BODY_BYTES - 512;

/// Entries above the last durable commit hint at which the host must store a new one.
const COMMIT_HINT_INTERVAL: u64 = 32;

/// Client entries are refused once this many entries sit above the last durable commit hint.
/// The rest of the log window stays free for the entries that new leaders must write.
const MAX_UNHINTED_ENTRIES: u64 = 40;

/// Fail-closed configuration validation error (rejects dangerous zero/degenerate defaults).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConfigError {
    /// `self_id` must be in `1..=MAX_PEERS`.
    InvalidSelfId(NodeId),
    /// `detect_ticks` must be `>= 1`.
    ZeroDetectTicks,
    /// `lease_delta` must be `>= 1`.
    ZeroLeaseDelta,
    /// In `LocalMonotonic` mode, `lease_delta` must strictly exceed `drift_epsilon`.
    LeaseDeltaNotAboveDrift {
        /// Configured lease duration.
        lease_delta: u64,
        /// Configured clock drift bound.
        drift_epsilon: u64,
    },
    /// Flow-control bounds (`max_inflight_msgs`, `max_inflight_bytes`, `max_uncommitted_bytes`) must be non-zero.
    ZeroFlowControlBound,
    /// Fail-slow canary bucket threshold exceeds `CANARY_BUCKETS` or `initial_cooldown_ms > max_cooldown_ms`.
    InvalidCanaryConfig,
}

impl fmt::Display for ConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidSelfId(id) => write!(f, "invalid self_id {id} (expected 1..={MAX_PEERS})"),
            Self::ZeroDetectTicks => write!(f, "detect_ticks must be >= 1"),
            Self::ZeroLeaseDelta => write!(f, "lease_delta must be >= 1"),
            Self::LeaseDeltaNotAboveDrift {
                lease_delta,
                drift_epsilon,
            } => write!(
                f,
                "LocalMonotonic lease_delta ({lease_delta}) must exceed drift_epsilon ({drift_epsilon})"
            ),
            Self::ZeroFlowControlBound => write!(f, "flow-control limits must be > 0"),
            Self::InvalidCanaryConfig => write!(
                f,
                "fail-slow canary bucket thresholds must be in 1..={CANARY_BUCKETS} and initial_cooldown_ms <= max_cooldown_ms"
            ),
        }
    }
}

impl std::error::Error for ConfigError {}

/**
 * Sticky monotonic latch indicating permanent removal from cluster membership.
 *
 * Once `close()` executes with `Release` ordering, every subsequent `is_removed()` call
 * with `Acquire` ordering MUST observe `true` permanently (monotonic sticky fence).
 */
#[derive(Clone, Debug, Default)]
pub struct RemovalLatch(Arc<AtomicBool>);

impl RemovalLatch {
    /// Creates an open (not removed) latch.
    pub fn new() -> Self {
        Self(Arc::new(AtomicBool::new(false)))
    }

    /// Returns `true` once this replica has been permanently removed from active membership.
    #[inline]
    pub fn is_removed(&self) -> bool {
        self.0.load(Ordering::Acquire)
    }

    /// Permanently closes the latch.
    #[inline]
    pub fn close(&self) {
        self.0.store(true, Ordering::Release);
    }
}

/// A WAL write that the host took and has not acknowledged, or a suffix cut (with the id 0).
#[derive(Clone, Copy, Debug)]
struct TakenWrite {
    persist_id: PersistId,
    index: LogIndex,
    entry_hash: Digest,
    /// Whether it removes what the WAL holds from `index` on.
    cuts: bool,
    /// Whether the log dropped the entry since. The host may then have dropped the write.
    can_be_dropped: bool,
    /// Whether the host found this slot damaged since. The copy may be the damaged one.
    is_damaged: bool,
}

/// The newest taken write of an entry that the kernel does not list as durable.
#[derive(Clone, Copy, Debug)]
struct UnlistedWrite {
    persist_id: PersistId,
    state: UnlistedState,
    entry_hash: Digest,
    /// Term in which the host took it.
    term: Term,
    /// Whether the log dropped the entry since. The host may then have dropped the write.
    can_be_dropped: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum UnlistedState {
    Taken,
    /// The host confirmed it, but the kernel does not count it while an older entry is damaged.
    Confirmed,
    /// The host found it damaged. No later entry counts until the host confirms a new write.
    Damaged,
}

/*
 * Durability invariant: ready-work-hardstate-before-wal
 * A host draining `ReadyWork` MUST fsync and acknowledge (`PersistAckKind::HardState`)
 * every `persist_hard_states` update BEFORE writing any `persist_wal` entry of that term
 * to disk (SPEC Rule P5 / `LogTermMonotonicity`). `UnanimeReplica` additionally enforces
 * this barrier by withholding `PersistWalEntry` items with `entry.term > persisted_term()`
 * from `ReadyWork::persist_wal` until the corresponding `HardState` ack completes.
 */
/// Sans-IO work batch drained by the host application.
///
/// # Mandatory Persistence Ordering
///
/// Hosts MUST persist and acknowledge `persist_hard_states` (`SuperblockStore::commit_update`
/// followed by `UnanimeReplica::step_persist_ack(pid, PersistAckKind::HardState { .. }, now)`)
/// strictly **before** writing any `persist_wal` entry of that term to `TwoRingWal`, and MUST
/// re-poll `take_ready()` after acknowledging `HardState` so any WAL entries gated behind that
/// term are released. Likewise, when `InstallSnapshot` emits both `persist_hard_states` and
/// `persist_snapshots` in the same batch, hosts MUST persist `HardState` before (or atomically
/// with) `persist_snapshots` in the same `SuperblockRecord` update so `snapshot_anchor.term <=
/// superblock.term` always holds on disk. Never execute `persist_hard_states` and `persist_wal`
/// concurrently out of order: an entry of term `T` MUST NEVER reach durable WAL ahead of
/// `superblock.term >= T`. Finally, apply `applies` strictly **before** installing
/// `persist_snapshots` from the same `ReadyWork` batch so pre-snapshot entries are reflected
/// before local checkpoints and are never re-applied on top of a newly installed follower snapshot.
/// Entries after the snapshot come in a later batch: apply them once the snapshot is installed.
///
/// Run `truncate_wal_suffix_above` before `persist_wal` and `persist_snapshots` of the same batch. It
/// removes entries that do not follow the snapshot. If the snapshot were stored first, a crash
/// between the two would leave entries that look damaged.
///
/// Hard states and snapshots are handed out only once. If one cannot be stored, try again or
/// restart the replica from its disk. The replica does not wait for a snapshot that the host gave
/// up on, and `take_ready` does not return the entries that it contains again.
///
/// # Overlapping WAL Writes
///
/// Hosts may give the replica other input while WAL writes are running. They MUST run and
/// acknowledge the WAL work of successive `ReadyWork` values in the order they took it.
/// Once `take_ready` returns a write that replaces older entries, the replica no longer counts on
/// those entries, because the disk can lose them at any time.
///
/// A write that fails with `StorageError::WalCapacityExceeded` has changed nothing on disk. The
/// host may acknowledge the writes before it, compact, and try again. Before it runs any later
/// write, it must drop every taken write whose entry `kernel_state().volatile.vol_log` no longer
/// holds, and then store the failed one, if that is still there. Skipping it would leave a gap
/// below an acknowledged entry. So would dropping only some of those writes: in this case or any
/// other, the host drops all of them or none.
#[derive(Clone, Debug, Default)]
pub struct ReadyWork {
    /// Superblock `HardState` updates to persist via `SuperblockStore` (`4/5` verify).
    /// MUST be fsynced and acknowledged BEFORE any `persist_wal` entry of the same or higher term.
    pub persist_hard_states: Vec<(PersistId, Term, NodeId)>,
    /// WAL entries + payloads + explicit `truncate_suffix` flag (`(pid, entry, body, truncate_suffix)`)
    /// to append via `TwoRingWal::append_and_sync_with_truncate` / `stage_append_with_truncate`
    /// (`wal_prepares` -> `wal_headers` -> `sync_both_rings`).
    /// Guaranteed by `UnanimeReplica` to contain ONLY entries whose `entry.term <= persisted_term()`,
    /// with `truncate_suffix == true` if the write must first remove what the WAL holds, or what an
    /// earlier write may still store, from its index on.
    pub persist_wal: Vec<(PersistId, EntryMeta, Vec<u8>, bool)>,
    /// Snapshot anchors to persist (`SuperblockStore::commit_update` with `snapshot_anchor`,
    /// including `anchor.dedup_ring`, plus application checkpoint fsync). Covers both inbound
    /// follower `InstallSnapshot` transfers and snapshots of this replica's own state: a leader asks
    /// for one after a membership change, and a replica with a damaged entry that it has applied.
    ///
    /// The data of an inbound snapshot comes from the replica that sent the `InstallSnapshot`. If no
    /// leader is active, another replica can send one, with the term 0. Pass the message to
    /// `step_wire` once its data is here or can be fetched from that replica. If no such message with
    /// this index arrived, the snapshot is one of this replica's own state: store the state that the
    /// application has after `applies`, and fetch nothing.
    pub persist_snapshots: Vec<(PersistId, SnapshotAnchor)>,
    /// Framed messages ready for peer transmission (Control prioritized ahead of Data!).
    pub sends: Vec<WireEnvelope>,
    /// Committed, locally durable entries ready to apply to the deterministic state machine.
    pub applies: Vec<(EntryMeta, Vec<u8>, bool)>,
    /// Inclusive WAL prefix truncation ceiling (`idx <= upto_index`, closing `etcd#22442`).
    pub truncate_wal_upto: Option<LogIndex>,
    /// Inclusive WAL suffix retention boundary (`idx > keep_upto` MUST be durably
    /// tombstoned via `TwoRingWal::truncate_suffix_above` before persisting newer WAL
    /// entries and before storing a snapshot, closing CTRL NACK quorum truncation and incompatible snapshot suffix discard).
    pub truncate_wal_suffix_above: Option<LogIndex>,
    /// Proposals rejected due to backpressure, leadership loss, or config guard.
    pub rejected_proposals: Vec<(ClientId, SeqNo, ProposeError)>,
    /// Evicted payload indices needed from `TwoRingWal::read_payload` before transmitting
    /// catch-up or CTRL repair messages (never sends a hollow 0-byte body!).
    pub missing_payload_fetches: Vec<(LogIndex, NodeId, Lane, NetMsg)>,
    /// Fail-closed safe halt signal on unrecoverable CTRL storage corruption.
    pub safe_halt: Option<SafeHaltReason>,
}

impl ReadyWork {
    /// True if no pending work exists.
    pub fn is_empty(&self) -> bool {
        self.persist_hard_states.is_empty()
            && self.persist_wal.is_empty()
            && self.persist_snapshots.is_empty()
            && self.sends.is_empty()
            && self.applies.is_empty()
            && self.truncate_wal_upto.is_none()
            && self.truncate_wal_suffix_above.is_none()
            && self.rejected_proposals.is_empty()
            && self.missing_payload_fetches.is_empty()
            && self.safe_halt.is_none()
    }
}

/// Complete sans-IO Unanime replica driver parameterized by `L: LivenessProvider`.
pub struct UnanimeReplica<L: LivenessProvider> {
    state: Box<NodeState>,
    liveness: L,
    latch: RemovalLatch,
    router: DualLanePeerRouter,
    canary: FailSlowCanary,
    /// Bounded hot payload cache keyed by `(LogIndex, Digest)` so delayed
    /// lower-term frames cannot overwrite a newer term's payload at the same index.
    hot_payloads: BTreeMap<(LogIndex, Digest), Vec<u8>>,
    /// Highest `leader_commit` observed in valid `AppendReq` frames (fail-slow lag guard).
    last_leader_commit: LogIndex,
    /// Last observed `(staged_term, current_leader)` for fail-slow bucket reset on leader change.
    last_observed_leader: (Term, NodeId),
    /// Last observed voter set for invalidating fail-slow peer evidence across reconfigurations.
    last_observed_voters: NodeSet,
    /// Count of inbound wire frames dropped for payload length, digest, or routing mismatch.
    rejected_corrupt_wire_frames: u64,
    /// Monotonic probe nonce allocator for fail-slow `ShadowProbe` correlation.
    next_probe_id: u64,
    /// Highest `probe_id` accepted in the current leader/voter epoch to reject reordered acks.
    last_acked_probe_id: u64,
    /// Bounded table of outstanding `(probe_id -> (peer, sent_ms))` shadow probes.
    pending_probes: BTreeMap<u64, (NodeId, u64)>,
    /// Count of oldest control frames evicted due to `LaneLimits::max_control_msgs` overflow.
    control_evicted_count: u64,
    /// WAL persistence items withheld until `state.persisted.term >= entry.term`.
    deferred_wal_persists: Vec<(PersistId, EntryMeta, Vec<u8>, bool)>,
    /// Hashes of the entries above the end of `persisted.log` that the disk may hold, because
    /// the host took their writes.
    unlisted_writes: BTreeMap<LogIndex, UnlistedWrite>,
    /// Every taken WAL write and suffix cut that is not acknowledged, in order.
    taken_writes: VecDeque<TakenWrite>,
    /// First and last slot that can still hold older entries. A taken write removes them, but the
    /// host can drop that write, so they count as present until it is acknowledged.
    unfinished_cut: Option<(LogIndex, LogIndex)>,
    /// Index of the last durable commit hint, or `None` if the host does not store hints.
    durable_hint: Option<LogIndex>,
    /// Index of the newest received snapshot that the host took. It contains every entry up to
    /// this index, so those entries must not be applied on top of it.
    taken_snapshot: LogIndex,
    /// Term and target of a takeover requested after `propose_end_lease`.
    pending_takeover: Option<(Term, NodeId)>,
    /// Accumulated sans-IO ready work waiting for `take_ready()`.
    ready: ReadyWork,
}

impl<L: LivenessProvider> UnanimeReplica<L> {
    /**
     * Opens a replica after validating all safety and flow-control bounds.
     *
     * `open` rejects zero/degenerate sharp-edge configs (`self_id` outside `1..=MAX_PEERS`,
     * `detect_ticks == 0`, `lease_delta == 0`, `LocalMonotonic` with `lease_delta <= drift_epsilon`,
     * or zero flow-control / lane / fail-slow bucket bounds) with `Err(ConfigError)` instead of failing open.
     */
    /**
     * @cc [owner:p404,label:safety] replica-fail-closed-config
     * `UnanimeReplica::open` fails closed with `Err(ConfigError)` on out-of-range `self_id`, zero
     * timeouts/bounds, `LocalMonotonic` with `lease_delta <= drift_epsilon`, or invalid fail-slow
     * canary bucket/cooldown bounds.
     */
    #[allow(rustdoc::broken_intra_doc_links)]
    pub fn open(
        mut cfg: KernelConfig,
        persisted: PersistedState,
        initial_payloads: BTreeMap<LogIndex, Vec<u8>>,
        liveness: L,
        lane_limits: LaneLimits,
        fail_slow_cfg: FailSlowConfig,
        boot_now: ClockInterval,
    ) -> Result<Self, ConfigError> {
        if !NodeSet::valid_id(cfg.self_id) {
            return Err(ConfigError::InvalidSelfId(cfg.self_id));
        }
        if cfg.detect_ticks == 0 {
            return Err(ConfigError::ZeroDetectTicks);
        }
        if cfg.lease_delta == 0 {
            return Err(ConfigError::ZeroLeaseDelta);
        }
        if cfg.clock_mode == ClockMode::LocalMonotonic && cfg.lease_delta <= cfg.drift_epsilon {
            return Err(ConfigError::LeaseDeltaNotAboveDrift {
                lease_delta: cfg.lease_delta,
                drift_epsilon: cfg.drift_epsilon,
            });
        }
        if cfg.max_inflight_msgs == 0
            || cfg.max_inflight_bytes == 0
            || cfg.max_uncommitted_bytes == 0
            || lane_limits.max_control_msgs == 0
            || lane_limits.max_data_msgs == 0
            || lane_limits.max_data_bytes == 0
            || fail_slow_cfg.min_slow_buckets == 0
            || fail_slow_cfg.min_severe_buckets == 0
        {
            return Err(ConfigError::ZeroFlowControlBound);
        }
        if fail_slow_cfg.min_slow_buckets > CANARY_BUCKETS
            || fail_slow_cfg.min_severe_buckets > CANARY_BUCKETS
            || fail_slow_cfg.initial_cooldown_ms == 0
            || fail_slow_cfg.initial_cooldown_ms > fail_slow_cfg.max_cooldown_ms
        {
            return Err(ConfigError::InvalidCanaryConfig);
        }
        cfg.liveness_fabric_enabled = L::ENABLED;
        let state = Box::new(crash_recover(cfg, persisted, boot_now));
        let latch = RemovalLatch::new();
        if state.volatile.removal_latch {
            latch.close();
        }
        // Key initial payloads by `(LogIndex, Digest)` and verify each against recovered log!
        let mut keyed_payloads = BTreeMap::new();
        for (idx, body) in initial_payloads {
            if let Some(entry) = state.persisted.log.get(idx)
                && body.len() == (entry.payload_bytes as usize)
                && (body.is_empty() || payload_digest_128(&body) == entry.payload_digest)
            {
                keyed_payloads.insert((idx, entry.payload_digest), body);
            }
        }
        let init_leader = (state.volatile.staged_term, state.volatile.current_leader);
        let init_voters = state.volatile.vol_log.latest_membership().all_voters();
        let init_commit = state.volatile.commit_index;
        Ok(Self {
            state,
            liveness,
            latch,
            router: DualLanePeerRouter::new(lane_limits),
            canary: FailSlowCanary::new(fail_slow_cfg),
            hot_payloads: keyed_payloads,
            last_leader_commit: init_commit,
            last_observed_leader: init_leader,
            last_observed_voters: init_voters,
            rejected_corrupt_wire_frames: 0,
            next_probe_id: 0,
            last_acked_probe_id: 0,
            pending_probes: BTreeMap::new(),
            control_evicted_count: 0,
            deferred_wal_persists: Vec::new(),
            unlisted_writes: BTreeMap::new(),
            taken_writes: VecDeque::new(),
            unfinished_cut: None,
            taken_snapshot: 0,
            durable_hint: None,
            pending_takeover: None,
            ready: ReadyWork::default(),
        })
    }

    /// Turns on commit hints, starting from the one stored beside the superblock record that
    /// this replica was opened with. Call it once, right after [`Self::open`].
    ///
    /// Without hints, a restarted replica knows only that its snapshot was committed, so each
    /// new leader must add an entry before anything can be compacted. Enough restarts then
    /// fill the log window for good. With hints, the replica applies and compacts up to the
    /// hint on its own. In return, the host must:
    /// - pass [`Self::commit_hint`] to every `SuperblockStore::commit_update_with_hint`;
    /// - store [`Self::commit_hint_due`] whenever it returns one, then call
    ///   [`Self::commit_hint_persisted`]. Client writes are refused while it is overdue.
    ///
    /// A hint that does not match the recovered log is ignored.
    pub fn enable_commit_hints(&mut self, stored: Option<CommitHint>) {
        let mut durable = 0;
        if let Some(hint) = stored.filter(|hint| self.log_confirms(hint)) {
            let volatile = &mut self.state.volatile;
            volatile.commit_index = volatile.commit_index.max(hint.index);
            volatile.known_leader_commit = volatile.known_leader_commit.max(hint.index);
            self.last_leader_commit = self.last_leader_commit.max(hint.index);
            durable = hint.index;
        }
        self.durable_hint = Some(durable);
    }

    fn log_confirms(&self, hint: &CommitHint) -> bool {
        let log = &self.state.persisted.log;
        hint.learned_in_term <= self.state.persisted.term
            && hint.index > log.anchor.index
            && !log.has_faulty_upto(log.last_index())
            && log.term_of(hint.index) == Some(hint.term)
            && log.hash_of(hint.index) == Some(hint.entry_hash)
            // A replica that was removed and added again must learn that from a leader.
            && log
                .membership_at(hint.index)
                .all_members()
                .contains(self.state.cfg.self_id)
    }

    /// Commit hint to store with a superblock record of term `record_term`, if there is a newer
    /// one than the last. It costs nothing extra on a write that happens anyway.
    pub fn commit_hint(&self, record_term: Term) -> Option<CommitHint> {
        let durable = self.durable_hint?;
        let volatile = &self.state.volatile;
        let log = &self.state.persisted.log;
        // The kernel applies only entries that are committed, durable and undamaged.
        let index = volatile.applied_index;
        if index <= durable.max(log.anchor.index)
            || volatile.staged_term > record_term
            || volatile.halted.is_some()
            || self.latch.is_removed()
        {
            return None;
        }
        Some(CommitHint {
            index,
            term: log.term_of(index)?,
            entry_hash: log.hash_of(index)?,
            learned_in_term: volatile.staged_term,
        })
    }

    /// Commit hint that the host must store now, in a superblock update of its own if no other
    /// is pending. Persist the `HardState` of the current term first.
    pub fn commit_hint_due(&self) -> Option<CommitHint> {
        let hint = self.commit_hint(self.state.persisted.term)?;
        (self.unhinted_entries() >= COMMIT_HINT_INTERVAL).then_some(hint)
    }

    /// Reports that `hint` is durable in the superblock.
    pub fn commit_hint_persisted(&mut self, hint: CommitHint) {
        if let Some(durable) = &mut self.durable_hint {
            *durable = hint.index.max(*durable);
        }
    }

    /// Entries that a restart could not prove committed without a leader.
    fn unhinted_entries(&self) -> u64 {
        let last = self.state.volatile.vol_log.last_index();
        last.saturating_sub(self.hint_floor())
    }

    fn hint_floor(&self) -> LogIndex {
        let anchor = self.state.persisted.log.anchor.index;
        self.durable_hint.unwrap_or(0).max(anchor)
    }

    /// True if this leader must store a commit hint before it adds another entry. The first
    /// entry of its term is exempt, because nothing can be committed without it.
    fn waits_for_commit_hint(&self) -> bool {
        self.durable_hint.is_some()
            && self.state.volatile.role == Role::Leader
            && self.unhinted_entries() >= MAX_UNHINTED_ENTRIES
            && self.state.volatile.vol_log.last_term() == self.state.volatile.staged_term
    }

    /// True if this follower must store a commit hint before it accepts entry `index`.
    ///
    /// It waits only if there is something to store, now or once the entries before `index`
    /// are durable. Otherwise the wait might never end: the leader may need `index` to commit.
    fn append_waits_for_commit_hint(&self, index: LogIndex) -> bool {
        let floor = self.hint_floor();
        let volatile = &self.state.volatile;
        let earlier_write_unfinished =
            self.state.persisted.log.last_index().saturating_add(1) < index;
        self.durable_hint.is_some()
            && index.saturating_sub(floor) > MAX_UNHINTED_ENTRIES
            && volatile.known_leader_commit > floor
            && (volatile.applied_index > floor || earlier_write_unfinished)
    }

    /// Count of inbound wire frames dropped for length/digest mismatch.
    pub const fn rejected_corrupt_wire_frames(&self) -> u64 {
        self.rejected_corrupt_wire_frames
    }

    /// Count of oldest control frames evicted due to `LaneLimits::max_control_msgs` overflow.
    pub const fn control_evicted_count(&self) -> u64 {
        self.control_evicted_count
    }

    /// Number of WAL persistence items currently gated behind `PersistAckKind::HardState`.
    pub fn deferred_wal_persist_count(&self) -> usize {
        self.state
            .volatile
            .pending_wal_writes_len()
            .saturating_add(self.deferred_wal_persists.len())
    }

    /// Returns the committed, locally applied log index the leader should compact up to so
    /// that snapshots sent to newly added members name them in `anchor.membership`.
    ///
    /// Delegates directly to `unanime_kernel::compaction_needed_for_members` so driver and
    /// kernel agree on a single precondition. Automatic leader refreshes are triggered once
    /// by the kernel via `ReadyWork::persist_snapshots` (zero duplicate snapshot triggers).
    pub fn compaction_needed_for_new_members(&self) -> Option<LogIndex> {
        if self.latch.is_removed() || self.state.volatile.halted.is_some() {
            return None;
        }
        kernel_compaction_needed_for_members(&self.state)
            .filter(|&index| index <= self.applied_index())
    }

    /// Builds a durable `SnapshotAnchor` for local log compaction up through `upto_index`
    /// (`anchor.index < upto_index <= applied_index`, zero unknown-header faulty slots `<= upto_index`),
    /// delegating to `unanime_kernel::build_local_snapshot_anchor` so `anchor.dedup_ring`,
    /// `anchor.membership`, and `max_compacted_ts_latest` are populated deterministically.
    ///
    /// Hosts should persist the returned anchor (including its `dedup_ring`) into
    /// `SuperblockRecord.snapshot_anchor` (plus application checkpoint state) and then call
    /// `complete_local_compaction`.
    pub fn build_local_snapshot_anchor(
        &self,
        upto_index: LogIndex,
        state_checksum: Digest,
    ) -> Option<SnapshotAnchor> {
        if self.latch.is_removed() || self.state.volatile.halted.is_some() {
            return None;
        }
        if upto_index > self.applied_index() {
            return None;
        }
        let mut anchor = kernel_build_local_snapshot_anchor(&self.state, upto_index)?;
        anchor.state_checksum = state_checksum;
        Some(anchor)
    }

    /// Completes a host-driven local compaction once the snapshot and `SuperblockRecord`
    /// covering `anchor_index` are durable on disk.
    ///
    /// Writes may go on between `build_local_snapshot_anchor` and this call, so another thread
    /// can do the disk work. Trim the WAL only after this call. The `background_compaction`
    /// example shows how.
    ///
    /// Refuses compaction strictly above `applied_index` or at/below the current anchor.
    pub fn complete_local_compaction(
        &mut self,
        anchor_index: LogIndex,
        state_checksum: Digest,
        now: ClockInterval,
    ) {
        if self.latch.is_removed()
            || self.state.volatile.halted.is_some()
            || anchor_index <= self.state.persisted.log.anchor.index
            || anchor_index > self.applied_index()
        {
            return;
        }
        self.step_persist_ack(0, PersistAckKind::Snapshot { anchor_index }, now);
        if self.state.persisted.log.anchor.index == anchor_index {
            self.state.persisted.log.anchor.state_checksum = state_checksum;
            self.state.volatile.vol_log.anchor.state_checksum = state_checksum;
        }
    }

    /// Number of payloads currently retained in the bounded hot payload cache.
    pub fn hot_payload_count(&self) -> usize {
        self.hot_payloads.len()
    }

    /// Allocates a monotonic `probe_id`, records `(peer, now_ms)` in the bounded pending table,
    /// and enqueues a priority `Lane::Control` `WirePayload::ShadowProbe` to `peer`.
    ///
    /// Returns `None` if this replica is removed/halted or `peer` is not a distinct non-leader voter.
    pub fn send_shadow_probe(
        &mut self,
        peer: NodeId,
        now_ms: u64,
        local_scratch_fsync_us: u64,
    ) -> Option<u64> {
        if self.latch.is_removed()
            || self.state.volatile.halted.is_some()
            || !self.is_valid_shadow_peer(peer)
        {
            return None;
        }
        let probe_id = self.next_probe_id.saturating_add(1);
        self.next_probe_id = probe_id;
        if self.pending_probes.len() == MAX_PENDING_SHADOW_PROBES {
            let _ = self.pending_probes.pop_first();
        }
        self.pending_probes.insert(probe_id, (peer, now_ms));
        self.enqueue_outbound(WireEnvelope {
            from: self.state.cfg.self_id,
            to: peer,
            lane: Lane::Control,
            payload: WirePayload::ShadowProbe {
                probe_id,
                sender_ts_us: now_ms.saturating_mul(1000),
                sender_scratch_fsync_us: local_scratch_fsync_us,
            },
        });
        Some(probe_id)
    }

    fn is_valid_shadow_peer(&self, peer: NodeId) -> bool {
        let voters = self.state.volatile.vol_log.latest_membership().all_voters();
        peer != self.state.cfg.self_id
            && peer != self.state.volatile.current_leader
            && voters.contains(peer)
    }

    /// Restores an evicted payload fetched from `TwoRingWal::read_payload` into the hot cache
    /// after verifying its length and 128-bit digest against the known `EntryMeta`!
    pub fn provide_wal_payload(&mut self, index: LogIndex, body: Vec<u8>) {
        let entry_opt = self
            .state
            .volatile
            .vol_log
            .get(index)
            .or_else(|| self.state.persisted.log.get(index));
        if let Some(entry) = entry_opt
            && body.len() == (entry.payload_bytes as usize)
            && (body.is_empty() || payload_digest_128(&body) == entry.payload_digest)
        {
            self.hot_payloads
                .insert((index, entry.payload_digest), body);
        }
    }

    /// Shared sticky removal latch for concurrent I/O senders.
    ///
    /// It closes when this replica applies its own removal. The leader repeats the removal until
    /// then, so a removed replica needs a connection to the leader to find out. If the removal is
    /// compacted and the leader changes first, nobody tells the replica: stop it yourself.
    ///
    /// To use the id again, add it to the group first, drop messages that still wait for the old
    /// replica, and then start one with empty storage. A new replica that hears of the old
    /// removal first closes its latch.
    pub fn removal_latch(&self) -> RemovalLatch {
        self.latch.clone()
    }

    /// Current consensus role.
    pub fn role(&self) -> Role {
        self.state.volatile.role
    }

    /// Current volatile staged term.
    pub fn term(&self) -> Term {
        self.state.volatile.staged_term
    }

    /// Current durable term.
    pub fn persisted_term(&self) -> Term {
        self.state.persisted.term
    }

    /// Current committed log index.
    pub fn commit_index(&self) -> LogIndex {
        self.state.volatile.commit_index
    }

    /// Current applied log index. Entries that `take_ready` has yet to return do not count.
    pub fn applied_index(&self) -> LogIndex {
        // A received snapshot contains the entries up to `taken_snapshot`: they are not returned.
        let mut waiting = self.ready.applies.iter().map(|apply| apply.0.index);
        let first = waiting.find(|&index| index > self.taken_snapshot);
        let applied = self.state.volatile.applied_index;
        first.map_or(applied, |index| applied.min(index.saturating_sub(1)))
    }

    /// Current known leader ID (`0` = unknown).
    pub fn current_leader(&self) -> NodeId {
        self.state.volatile.current_leader
    }

    /// Mutable reference to the fail-slow canary for feeding latency/probe observations.
    pub fn canary_mut(&mut self) -> &mut FailSlowCanary {
        &mut self.canary
    }

    /// Mutable reference to the pluggable `LivenessProvider`.
    pub fn liveness_mut(&mut self) -> &mut L {
        &mut self.liveness
    }

    /// Immutable reference to underlying `NodeState` for metrics/diagnostics.
    pub fn kernel_state(&self) -> &NodeState {
        &self.state
    }

    /// Proposes a client payload and returns the tentative `LogIndex` if admitted into
    /// `vol_log`, or `None` if rejected (the reason is recorded in
    /// `ReadyWork::rejected_proposals`).
    pub fn propose(
        &mut self,
        client_id: ClientId,
        seq_no: SeqNo,
        key_hint: KeyId,
        payload: Vec<u8>,
        now: ClockInterval,
    ) -> Option<LogIndex> {
        if self.state.volatile.halted.is_some() {
            return None;
        }
        if self.latch.is_removed() {
            self.ready
                .rejected_proposals
                .push((client_id, seq_no, ProposeError::Removed));
            return None;
        }
        // D-38: Reject payloads exceeding wire frame body cap minus consensus framing overhead!
        if payload.len() > MAX_PROPOSE_PAYLOAD_BYTES || self.waits_for_commit_hint() {
            self.ready
                .rejected_proposals
                .push((client_id, seq_no, ProposeError::Backpressure));
            return None;
        }
        let Ok(payload_bytes) = u32::try_from(payload.len()) else {
            self.ready
                .rejected_proposals
                .push((client_id, seq_no, ProposeError::Backpressure));
            return None;
        };
        let digest = payload_digest_128(&payload);
        let prev_last = self.state.volatile.vol_log.last_index();
        let Some(next_idx) = prev_last.checked_add(1) else {
            self.ready
                .rejected_proposals
                .push((client_id, seq_no, ProposeError::Backpressure));
            return None;
        };
        // Stage payload only if absent so a rejected proposal NEVER deletes an existing durable entry!
        let key = (next_idx, digest);
        let newly_staged = match self.hot_payloads.entry(key) {
            Entry::Vacant(slot) => {
                slot.insert(payload);
                true
            }
            Entry::Occupied(_) => false,
        };

        self.drive(Input::Propose {
            client_id,
            seq_no,
            key_hint,
            payload_digest: digest,
            payload_bytes,
            kind: EntryKind::Data,
            now,
        });

        if self.state.volatile.vol_log.last_index() == next_idx {
            Some(next_idx)
        } else {
            if newly_staged {
                self.hot_payloads.remove(&key);
            }
            None
        }
    }

    /// Proposes an empty current-term no-op entry and returns its tentative log
    /// index if admitted.
    ///
    /// A newly elected leader can propose a no-op entry to commit prior-term
    /// entries and establish a current-term lease without waiting for a client
    /// write. It should do so after every election: replicas that later lose WAL headers
    /// need an entry from their current term to repair them from each other.
    /// Rejections are reported in [`ReadyWork::rejected_proposals`].
    pub fn propose_noop(&mut self, now: ClockInterval) -> Option<LogIndex> {
        self.propose_control(EntryKind::NoOp, now)
    }

    /// Ends this leader's read lease ahead of a planned handover and returns the
    /// tentative log index of the `EndLease` entry if admitted.
    ///
    /// From this call on, this replica serves no local reads and accepts no proposals
    /// in its current term. Call [`Self::request_takeover`] next, without waiting for the
    /// entry to commit: the successor can then commit without waiting for the old lease to
    /// expire. If nobody takes over, this replica steps down after `detect_ticks`. While an
    /// older lease still keeps the entry from committing, that time starts only once the older
    /// lease has ended.
    ///
    /// Use this only when every replica runs a version that has this method. With bounded
    /// clocks, an older replica that leads after the handover can serve stale reads.
    pub fn propose_end_lease(&mut self, now: ClockInterval) -> Option<LogIndex> {
        self.propose_control(EntryKind::EndLease, now)
    }

    fn propose_control(&mut self, kind: EntryKind, now: ClockInterval) -> Option<LogIndex> {
        if self.state.volatile.halted.is_some() {
            return None;
        }
        if self.latch.is_removed() {
            self.ready
                .rejected_proposals
                .push((0, 0, ProposeError::Removed));
            return None;
        }
        if kind == EntryKind::NoOp && self.waits_for_commit_hint() {
            self.ready
                .rejected_proposals
                .push((0, 0, ProposeError::Backpressure));
            return None;
        }
        let prev_last = self.state.volatile.vol_log.last_index();
        let Some(next_idx) = prev_last.checked_add(1) else {
            self.ready
                .rejected_proposals
                .push((0, 0, ProposeError::Backpressure));
            return None;
        };
        self.drive(Input::Propose {
            client_id: 0,
            seq_no: 0,
            key_hint: 0,
            payload_digest: 0,
            payload_bytes: 0,
            kind,
            now,
        });

        if self.state.volatile.vol_log.last_index() == next_idx {
            Some(next_idx)
        } else {
            None
        }
    }

    /// Authorizes a 0-RTT linearizable read under LeaseGuard Mode A or Mode B.
    /**
     * @cc [owner:p404,label:safety] replica-removal-latch-read-fence
     * `UnanimeReplica::authorize_read` returns `ReadAuth::NoLease` immediately if the shared
     * atomic `RemovalLatch` is closed before delegating to the kernel `authorize_read` fence.
     */
    #[allow(rustdoc::broken_intra_doc_links)]
    pub fn authorize_read(&self, key: KeyId, now: ClockInterval) -> ReadAuth {
        if self.latch.is_removed() {
            return ReadAuth::NoLease;
        }
        authorize_read(&self.state, key, now)
    }

    /// Proposes a Joint Consensus membership transition (`C_old -> C_old,new -> C_new`).
    pub fn propose_reconfig(
        &mut self,
        target_voters: NodeSet,
        target_learners: NodeSet,
        now: ClockInterval,
    ) {
        if self.latch.is_removed() {
            self.ready
                .rejected_proposals
                .push((0, 0, ProposeError::Removed));
            return;
        }
        self.drive(Input::ProposeReconfig {
            target_voters,
            target_learners,
            now,
        });
    }

    /// Requests a 1-message cooperative `TakeoverHandoff` to `target`.
    ///
    /// On its own, the request is a single attempt. It does nothing, and nothing reports that,
    /// if this replica does not lead, if `target` is not a voter, if `target` has not confirmed
    /// every entry of the log of this replica (for example because this replica has entries that
    /// `target` has not stored yet, or because `target` has not answered in this term), or if
    /// `target` has not stored the membership change that adds it. Ask again once `target`
    /// holds every entry.
    ///
    /// After [`Self::propose_end_lease`] the request is kept instead: it goes out once the
    /// `EndLease` entry commits and `target` holds every entry, and again on every tick until
    /// this replica no longer leads.
    pub fn request_takeover(&mut self, target: NodeId) {
        if self.latch.is_removed() {
            return;
        }
        let v = &self.state.volatile;
        if v.role == Role::Leader
            && v.end_lease_proposed_term == v.staged_term
            && target != self.state.cfg.self_id
        {
            self.pending_takeover = Some((v.staged_term, target));
            self.send_pending_takeover();
        } else {
            self.drive(Input::RequestTakeoverHandoff { target });
        }
    }

    fn send_pending_takeover(&mut self) {
        let Some((term, target)) = self.pending_takeover else {
            return;
        };
        let v = &self.state.volatile;
        if v.role != Role::Leader || v.staged_term != term {
            self.pending_takeover = None;
        } else if v.end_lease_committed_term == term {
            self.drive(Input::RequestTakeoverHandoff { target });
        }
    }

    /// Advances logical time by one tick and evaluates safety-orthogonal fail-slow rotation.
    pub fn tick(&mut self, now: ClockInterval, retry_jitter: u64, now_ms: u64) -> CanaryDecision {
        if self.latch.is_removed() || self.state.volatile.halted.is_some() {
            return CanaryDecision::Healthy;
        }
        self.drive(Input::Tick { now, retry_jitter });
        self.send_pending_takeover();
        self.check_leader_change_reset(now_ms);

        if self.state.volatile.role == Role::Follower {
            // P1-11: Use leader_commit observed from AppendReq (never self_commit == self_commit!)
            let leader_commit = self
                .last_leader_commit
                .max(self.state.volatile.commit_index);
            let decision =
                self.canary
                    .evaluate(now_ms, self.state.volatile.commit_index, leader_commit);
            if matches!(decision, CanaryDecision::RotateLeader(_)) {
                self.initiate_fail_slow_rotation(now);
            }
            return decision;
        }
        CanaryDecision::Healthy
    }

    /// Initiates a safety-orthogonal stickiness-bypassing PreVote -> Vote rotation when the
    /// Avicenna/ADR fail-slow canary detects a slow leader, delegating directly to
    /// `Input::TriggerCanaryRotation` in `unanime-kernel`.
    fn initiate_fail_slow_rotation(&mut self, now: ClockInterval) {
        self.drive(Input::TriggerCanaryRotation { now });
    }

    fn check_leader_change_reset(&mut self, now_ms: u64) {
        let cur_voters = self.state.volatile.vol_log.latest_membership().all_voters();
        if cur_voters != self.last_observed_voters {
            self.last_observed_voters = cur_voters;
            self.pending_probes.clear();
            self.last_acked_probe_id = 0;
            self.canary.on_membership_change();
        }
        let cur = (
            self.state.volatile.staged_term,
            self.state.volatile.current_leader,
        );
        if cur.1 == 0 {
            return;
        }
        let prev = self.last_observed_leader;
        if cur != prev {
            self.last_observed_leader = cur;
            // P1-12: Whenever an existing leader is replaced (even across an intermediate
            // leaderless `(T2, 0)` election state), clear old leader's fail-slow samples,
            // invalidate stale probes, and apply cooldown so R2 never deposes healthy new R1!
            if prev.1 != 0 {
                self.pending_probes.clear();
                self.last_acked_probe_id = 0;
                self.last_leader_commit = self.state.volatile.commit_index;
                self.canary.on_leader_change(now_ms);
            }
        }
    }

    /// Whether `msg` answers a request that this replica is no longer waiting for.
    ///
    /// Such an answer can only tell it a newer term, and without an entry of that term the replica
    /// could not prove any more what a lost slot held. Versions before 0.1.7 send one for every offered
    /// snapshot.
    fn is_unexpected_answer(&self, msg: &NetMsg) -> bool {
        let role = self.state.volatile.role;
        match msg {
            NetMsg::AppendResp { .. } => role != Role::Leader,
            NetMsg::VoteResp { .. } => !matches!(role, Role::Candidate | Role::Leader),
            _ => false,
        }
    }

    /**
     * Processes an inbound wire envelope after verifying destination and payload integrity.
     *
     * Before staging any inbound `AppendReq` or `CtrlRepairResp::Present` payload into
     * `hot_payloads`, `step_wire` verifies `env.to == self_id`, `body.len() == entry.payload_bytes`,
     * and (for non-empty payloads) `payload_digest_128(&body) == entry.payload_digest`,
     * keying by `(index, payload_digest)` so stale-term frames never overwrite newer bodies.
     */
    /**
     * @cc [owner:p404,label:integrity] replica-wire-digest-and-probe-ordering
     * `step_wire` rejects misrouted frames, validates payload length and 128-bit digest before
     * staging, evicts rejected payloads without clobbering existing durable entries, updates
     * `last_leader_commit` only for kernel-accepted current-leader frames, and drops reordered
     * `ShadowProbeAck` frames whose `probe_id < last_acked_probe_id`.
     */
    #[allow(rustdoc::broken_intra_doc_links)]
    pub fn step_wire(
        &mut self,
        env: WireEnvelope,
        now: ClockInterval,
        now_ms: u64,
        local_scratch_fsync_us: u64,
    ) {
        if self.latch.is_removed() || self.state.volatile.halted.is_some() {
            return;
        }
        // Drop misrouted frames addressed to a different replica
        if env.to != self.state.cfg.self_id {
            self.rejected_corrupt_wire_frames = self.rejected_corrupt_wire_frames.saturating_add(1);
            return;
        }
        match env.payload {
            WirePayload::Consensus { mut msg, body } => {
                if self.is_unexpected_answer(&msg) {
                    return;
                }
                // Verify inbound AppendReq / CtrlRepairResp payload length + 128-bit digest!
                let mut newly_staged: Option<(LogIndex, Digest)> = None;
                let mut append_commit_hint: Option<(Term, LogIndex)> = None;
                match &mut msg {
                    NetMsg::AppendReq {
                        term,
                        entry,
                        leader_commit,
                        ..
                    } => {
                        if let Some(e) = *entry {
                            let len_ok = body.len() == (e.payload_bytes as usize);
                            let digest_ok =
                                body.is_empty() || payload_digest_128(&body) == e.payload_digest;
                            if !len_ok || !digest_ok {
                                self.rejected_corrupt_wire_frames =
                                    self.rejected_corrupt_wire_frames.saturating_add(1);
                                return;
                            }
                            // Like on the leader, only these two kinds wait.
                            let can_wait = matches!(e.kind, EntryKind::Data | EntryKind::NoOp);
                            if can_wait && self.append_waits_for_commit_hint(e.index) {
                                // Take the rest as a heartbeat, as if the entry had been lost
                                // on the way. The leader sends it again.
                                *entry = None;
                            } else if !body.is_empty() {
                                // S5-P0-8: Key by `(index, payload_digest)` so a delayed term-1
                                // frame NEVER overwrites a newer term-2 body at the same index!
                                let key = (e.index, e.payload_digest);
                                if let Entry::Vacant(slot) = self.hot_payloads.entry(key) {
                                    slot.insert(body);
                                    newly_staged = Some(key);
                                }
                            }
                        }
                        append_commit_hint = Some((*term, *leader_commit));
                    }
                    NetMsg::CtrlRepairResp {
                        status: unanime_kernel::CtrlSlotStatus::Present(e),
                        ..
                    } => {
                        let len_ok = body.len() == (e.payload_bytes as usize);
                        let digest_ok =
                            body.is_empty() || payload_digest_128(&body) == e.payload_digest;
                        if !len_ok || !digest_ok {
                            self.rejected_corrupt_wire_frames =
                                self.rejected_corrupt_wire_frames.saturating_add(1);
                            return;
                        }
                        if !body.is_empty() {
                            let key = (e.index, e.payload_digest);
                            if let Entry::Vacant(slot) = self.hot_payloads.entry(key) {
                                slot.insert(body);
                                newly_staged = Some(key);
                            }
                        }
                    }
                    _ => {}
                }
                self.drive(Input::NetRecv {
                    from: env.from,
                    msg,
                    now,
                });
                // D-42: Evict staged payload immediately if the kernel rejected the frame!
                if let Some((idx, digest)) = newly_staged {
                    let kept = self
                        .state
                        .volatile
                        .vol_log
                        .get(idx)
                        .is_some_and(|e| e.payload_digest == digest)
                        || self
                            .state
                            .persisted
                            .log
                            .get(idx)
                            .is_some_and(|e| e.payload_digest == digest);
                    if !kept {
                        self.hot_payloads.remove(&(idx, digest));
                    }
                }
                self.check_leader_change_reset(now_ms);
                if let Some((term, leader_commit)) = append_commit_hint
                    && self.state.volatile.current_leader == env.from
                    && term == self.state.volatile.staged_term
                    && leader_commit > self.last_leader_commit
                {
                    self.last_leader_commit = leader_commit;
                }
            }
            WirePayload::ShadowProbe {
                probe_id,
                sender_ts_us,
                ..
            } => {
                // D-42: Only answer ShadowProbes from distinct active cluster members.
                let members = self
                    .state
                    .volatile
                    .vol_log
                    .latest_membership()
                    .all_members();
                if env.from == self.state.cfg.self_id || !members.contains(env.from) {
                    return;
                }
                // Reply immediately on priority Control lane with local scratch fsync latency!
                let ack = WireEnvelope {
                    from: self.state.cfg.self_id,
                    to: env.from,
                    lane: Lane::Control,
                    payload: WirePayload::ShadowProbeAck {
                        probe_id,
                        sender_ts_us,
                        responder_scratch_fsync_us: local_scratch_fsync_us,
                        responder_commit_index: self.state.volatile.commit_index,
                    },
                };
                self.enqueue_outbound(ack);
            }
            WirePayload::ShadowProbeAck {
                probe_id,
                responder_scratch_fsync_us,
                responder_commit_index,
                ..
            } => {
                // P1-13: Accept shadow probe acks ONLY from a distinct non-leader voter
                // whose `(probe_id, env.from)` correlates with an outstanding `send_shadow_probe`!
                if !self.is_valid_shadow_peer(env.from) {
                    return;
                }
                let Some((expected_peer, sent_ms)) = self.pending_probes.get(&probe_id).copied()
                else {
                    return;
                };
                if expected_peer != env.from {
                    return;
                }
                let _ = self.pending_probes.remove(&probe_id);
                if probe_id < self.last_acked_probe_id {
                    return;
                }
                self.last_acked_probe_id = probe_id;
                let rtt_us = now_ms.saturating_sub(sent_ms).saturating_mul(1000);
                self.canary.record_shadow_probe_ack(
                    now_ms,
                    local_scratch_fsync_us,
                    responder_scratch_fsync_us,
                    rtt_us,
                    responder_commit_index,
                );
            }
        }
    }

    /// Feeds a completed storage persistence barrier (`PersistAck`) back into the kernel.
    pub fn step_persist_ack(
        &mut self,
        persist_id: PersistId,
        kind: PersistAckKind,
        now: ClockInterval,
    ) {
        let mut skipped = Vec::new();
        let mut repaired = Vec::new();
        let mut counts = true;
        if let PersistAckKind::Wal { durable_index, .. } = kind {
            if let Some(at) = self
                .taken_writes
                .iter()
                .position(|w| w.persist_id == persist_id)
            {
                // The host dropped or ran the writes before it, and will not acknowledge them.
                for write in self.taken_writes.drain(..=at) {
                    // A cut has the id 0. The kernel uses it for replies that wait for no write.
                    if write.persist_id == 0 {
                        continue;
                    }
                    let is_intact = !write.is_damaged;
                    if write.persist_id == persist_id {
                        counts = is_intact;
                    } else if is_intact
                        && !write.can_be_dropped
                        && self.state.persisted.log.is_faulty(write.index)
                    {
                        repaired.push((write.persist_id, write.index));
                    } else {
                        forget_wal_write(&mut self.state, write.persist_id);
                        skipped.push((write.index, write.entry_hash));
                    }
                    if let Some(unlisted) = self.unlisted_writes.get_mut(&write.index)
                        && unlisted.persist_id == write.persist_id
                    {
                        unlisted.state = UnlistedState::Confirmed;
                    }
                }
            }
            for (persist_id, index) in repaired {
                self.count_write(persist_id, index, now);
            }
            counts = counts
                && !self.will_be_undone(durable_index)
                && !self.has_damaged_write(durable_index)
                && self.has_confirmed_writes_below(durable_index);
        }
        if counts {
            self.drive(Input::PersistAck {
                persist_id,
                kind,
                now,
            });
        } else {
            forget_wal_write(&mut self.state, persist_id);
        }
        self.repeat_repairs(&skipped);
        self.count_confirmed_writes(now);
    }

    /// Whether an entry up to `index` that the kernel does not list yet is damaged on disk.
    fn has_damaged_write(&self, index: LogIndex) -> bool {
        let listed = self.state.persisted.log.last_index();
        let mut writes = self.unlisted_writes.iter();
        writes.any(|(&i, w)| i > listed && i <= index && w.state == UnlistedState::Damaged)
    }

    /// Whether the host confirmed a write for every entry below `index` that the kernel does not list
    /// yet. The kernel would list these entries together with the one at `index`.
    fn has_confirmed_writes_below(&self, index: LogIndex) -> bool {
        let listed = self.state.persisted.log.last_index();
        (listed + 1..index).all(|i| self.confirmed_write(i).is_some())
    }

    /// The confirmed write of the entry at `index`, unless the log has dropped the entry since.
    fn confirmed_write(&self, index: LogIndex) -> Option<PersistId> {
        let write = self.unlisted_writes.get(&index)?;
        let counts = write.state == UnlistedState::Confirmed && !write.can_be_dropped;
        counts.then_some(write.persist_id)
    }

    /// Tells the kernel that the entry of `vol_log` at `index` is on disk.
    fn count_write(&mut self, persist_id: PersistId, index: LogIndex, now: ClockInterval) {
        if let Some(durable_term) = self.state.volatile.vol_log.term_of(index) {
            let kind = PersistAckKind::Wal {
                durable_index: index,
                durable_term,
            };
            self.drive(Input::PersistAck {
                persist_id,
                kind,
                now,
            });
        }
    }

    /// Counts the writes that the host confirmed while an older entry was damaged.
    fn count_confirmed_writes(&mut self, now: ClockInterval) {
        let log = &self.state.persisted.log;
        if log.has_any_faulty() {
            return;
        }
        let confirmed = |index| Some((index, self.confirmed_write(index)?));
        let newest = (log.last_index() + 1..).map_while(confirmed).last();
        if let Some((index, persist_id)) = newest {
            self.count_write(persist_id, index, now);
        }
    }

    /// Takes the slots of WAL writes that the host will not confirm. If one still counts as damaged
    /// on disk and no newer write of it is on its way, marks it as damaged in `vol_log` too, so that
    /// the replica asks for the entry again. The write of another entry can still wait for its term.
    fn repeat_repairs(&mut self, skipped: &[(LogIndex, Digest)]) {
        for &(index, entry_hash) in skipped {
            let is_replaced = self.state.volatile.vol_log.hash_of(index) != Some(entry_hash);
            let is_on_its_way = self.taken_writes.iter().any(|w| w.index == index)
                || self.ready.persist_wal.iter().any(|w| w.1.index == index);
            if self.state.persisted.log.is_faulty(index) && !is_replaced && !is_on_its_way {
                let _ = self.state.volatile.vol_log.mark_faulty(index);
            }
        }
    }

    /// Whether WAL work that the host has yet to run removes or replaces an entry of `vol_log` at
    /// or below `index`.
    fn will_be_undone(&self, index: LogIndex) -> bool {
        let log = &self.state.volatile.vol_log;
        let undoes = |write: &TakenWrite| {
            let replaces = write.index > log.anchor.index
                && log.hash_of(write.index) != Some(write.entry_hash);
            write.index <= index && (write.cuts || replaces)
        };
        let cut = self.ready.truncate_wal_suffix_above;
        cut.is_some_and(|keep| keep < index) || self.taken_writes.iter().any(undoes)
    }

    /// Reports a CTRL disk corruption discovered by `unanime-storage`.
    ///
    /// If the entry is still in memory, `take_ready` returns its write again. Until the host confirms
    /// that write, or if the entry is not in memory, the replica asks its peers for it.
    pub fn report_local_corruption(&mut self, index: LogIndex, is_proven_torn_tail: bool) {
        for write in &mut self.taken_writes {
            write.is_damaged |= write.index == index;
        }
        if index > self.state.persisted.log.last_index() {
            self.write_again(index);
        }
        let log = &self.state.volatile.vol_log;
        let held = log.get(index).filter(|_| !log.is_faulty(index));
        self.drive(Input::LocalCorruptSlot {
            index,
            is_proven_torn_tail,
        });
        if let Some(entry) = held {
            self.repair_from_memory(entry);
        }
    }

    /// Asks the host for a new write of `entry`, which the log held before its slot got damaged.
    fn repair_from_memory(&mut self, entry: EntryMeta) {
        if self.state.persisted.log.can_repair_faulty_slot(entry)
            && self.verified_cached_body(&entry).is_some()
            && self.state.volatile.vol_log.repair_faulty_slot(entry)
        {
            let persist_id = self.next_persist_id();
            self.queue_wal_write(persist_id, entry, false);
        }
    }

    fn next_persist_id(&mut self) -> PersistId {
        let persist_id = self.state.volatile.next_persist_id;
        self.state.volatile.next_persist_id = persist_id.saturating_add(1);
        persist_id
    }

    /// Asks the host for a new write of an entry that the kernel does not list as durable yet.
    fn write_again(&mut self, index: LogIndex) {
        let Some(write) = self.unlisted_writes.get_mut(&index) else {
            return;
        };
        write.state = UnlistedState::Damaged;
        // The confirmation of the damaged write must not change the state.
        write.persist_id = 0;
        let entry = self.state.volatile.vol_log.get(index);
        // If the log has replaced the entry, the write of the new one is already on its way.
        if let Some(entry) = entry.filter(|e| e.entry_hash == write.entry_hash) {
            let persist_id = self.next_persist_id();
            if let Some(write) = self.unlisted_writes.get_mut(&index) {
                write.persist_id = persist_id;
            }
            self.queue_wal_write(persist_id, entry, false);
        }
    }

    /// Layer 3 zero-unbounded-leader-RAM eviction: drops hot payloads strictly older than
    /// `min(commit_index, applied_index).saturating_sub(grace_entries)`.
    /// Lagging followers beyond the hot cache are served directly from `TwoRingWal` on disk!
    pub fn evict_committed_payloads(&mut self, grace_entries: u64) -> usize {
        let floor = self
            .state
            .volatile
            .commit_index
            .min(self.state.volatile.applied_index)
            .saturating_sub(grace_entries);
        let before = self.hot_payloads.len();
        self.hot_payloads.retain(|&(idx, _), _| idx > floor);
        before.saturating_sub(self.hot_payloads.len())
    }

    /// Drains accumulated sans-IO `ReadyWork` (with ALL peers' Control frames strictly ordered
    /// ahead of ALL peers' Data frames, zero zombie sends after `RemovalLatch` closes, and
    /// `persist_wal` strictly gated behind `persisted_term() >= entry.term` per Rule P5!).
    pub fn take_ready(&mut self) -> ReadyWork {
        self.prune_superseded_ready_wal();
        let mut work = std::mem::take(&mut self.ready);
        let taken = self.taken_snapshot;
        work.applies.retain(|(entry, _, _)| entry.index > taken);
        if let Some(newest) = work.persist_snapshots.iter().map(|s| s.1.index).max() {
            // The host applies the entries of this batch before it installs the snapshot. That
            // would undo the ones after the snapshot, so they come with the next batch.
            let applies = std::mem::take(&mut work.applies).into_iter();
            (self.ready.applies, work.applies) = applies.partition(|a| a.0.index > newest);
            self.taken_snapshot = taken.max(newest);
        }
        self.begin_wal_writes(&mut work);
        if self.latch.is_removed() || self.state.volatile.halted.is_some() {
            // P1-10 & D-39: Suppress all outbound zombie I/O once permanently removed or halted!
            self.router.clear_all();
            self.deferred_wal_persists.clear();
            work.missing_payload_fetches.clear();
            return work;
        }
        // P1-7 & Uncertainty #5: Drain ALL queued peers' Control lanes first, then Data lanes!
        let peers = self.router.peer_ids();
        for &peer in &peers {
            if peer != self.state.cfg.self_id {
                while let Some(env) = self.router.pop_control(peer) {
                    work.sends.push(env);
                }
            }
        }
        for &peer in &peers {
            if peer != self.state.cfg.self_id {
                while let Some(env) = self.router.pop_data(peer) {
                    work.sends.push(env);
                }
            }
        }
        work
    }

    /// The host can run the taken WAL work at any time from now on. So the kernel must stop
    /// counting on the entries that it replaces, and a write that replaces an entry the kernel
    /// does not list (its write was taken, but never acknowledged) must truncate what follows.
    fn begin_wal_writes(&mut self, work: &mut ReadyWork) {
        if let Some(keep) = work.truncate_wal_suffix_above {
            self.unlisted_writes.retain(|&index, _| index <= keep);
            // Two cuts in a row are one.
            let last = self.taken_writes.pop_back_if(|write| write.persist_id == 0);
            self.taken_writes.push_back(TakenWrite {
                persist_id: 0,
                index: last.map_or(keep + 1, |cut| cut.index.min(keep + 1)),
                entry_hash: 0,
                cuts: true,
                can_be_dropped: false,
                is_damaged: false,
            });
            // Older entries can remain below the cut until the snapshot is stored.
            let left = self
                .unfinished_cut
                .map(|(from, upto)| (from, upto.min(keep)));
            self.unfinished_cut = left.filter(|(from, upto)| from <= upto);
        }
        // `persisted.log` ended below the cut, so the cut is acknowledged once it reaches it.
        let listed = self.state.persisted.log.last_index();
        self.unfinished_cut = self.unfinished_cut.filter(|&(from, _)| listed < from);
        for (persist_id, entry, _, truncate_suffix) in &mut work.persist_wal {
            let listed = self.state.persisted.log.last_index();
            begin_wal_write(&mut self.state, *entry);
            let unlisted = self.unlisted_writes.get(&entry.index).copied();
            let replaces = self.state.persisted.log.last_index() < listed
                || unlisted.is_some_and(|write| write.entry_hash != entry.entry_hash);
            // A repair of a listed slot never truncates.
            let unlisted_slot = entry.index > self.state.persisted.log.last_index();
            let again = self.unfinished_cut.is_some_and(|cut| entry.index <= cut.0);
            // If the host still has to run the same write, that one removes what must go. Doing it
            // again would also remove the entries written between the two.
            let repeated = unlisted
                .is_some_and(|write| write.entry_hash == entry.entry_hash && !write.can_be_dropped);
            let cuts = *truncate_suffix || (unlisted_slot && again);
            *truncate_suffix = replaces || (cuts && !repeated);
            if *truncate_suffix && unlisted_slot {
                let from = self.unfinished_cut.map_or(entry.index, |cut| cut.0);
                self.unfinished_cut = Some((from.min(entry.index), LogIndex::MAX));
            }
            if *truncate_suffix {
                self.unlisted_writes.split_off(&entry.index);
            }
            let is_damaged = unlisted.is_some_and(|write| write.state == UnlistedState::Damaged);
            let write = UnlistedWrite {
                persist_id: *persist_id,
                state: if is_damaged {
                    UnlistedState::Damaged
                } else {
                    UnlistedState::Taken
                },
                entry_hash: entry.entry_hash,
                term: self.state.volatile.staged_term,
                can_be_dropped: false,
            };
            self.unlisted_writes.insert(entry.index, write);
            self.taken_writes.push_back(TakenWrite {
                persist_id: *persist_id,
                index: entry.index,
                entry_hash: entry.entry_hash,
                cuts: *truncate_suffix,
                can_be_dropped: false,
                is_damaged: false,
            });
        }
        let listed = self.state.persisted.log.last_index();
        self.unlisted_writes.retain(|&index, _| index > listed);
    }

    fn sync_liveness_to_kernel(&mut self) {
        if L::ENABLED {
            let m = self.state.volatile.vol_log.latest_membership();
            let lsu = self.liveness.current_lsu(m);
            let _ = step(&mut self.state, Input::UpdateLiveness { lsu });
        }
    }

    fn enqueue_outbound(&mut self, env: WireEnvelope) {
        if self.latch.is_removed() || env.to == self.state.cfg.self_id {
            return;
        }
        match self.router.enqueue(env) {
            EnqueueOutcome::Queued => {}
            EnqueueOutcome::ControlEvictedOldest => {
                self.control_evicted_count = self.control_evicted_count.saturating_add(1);
            }
            EnqueueOutcome::DroppedSlowPeer { peer } => {
                // Non-blocking drop on saturated slow follower -> feed PeerUnreachable into kernel!
                let _ = step(&mut self.state, Input::PeerUnreachable { peer });
            }
        }
    }

    fn verified_cached_body(&self, entry: &EntryMeta) -> Option<Vec<u8>> {
        if entry.payload_bytes == 0 {
            return Some(Vec::new());
        }
        let body = self
            .hot_payloads
            .get(&(entry.index, entry.payload_digest))?;
        if body.len() == (entry.payload_bytes as usize)
            && payload_digest_128(body) == entry.payload_digest
        {
            Some(body.clone())
        } else {
            None
        }
    }

    /*
     * Synchronizes `LivenessProvider::current_lsu` into the kernel before EVERY
     * consensus transition (`NetRecv`, `PersistAck`, `Propose`, `ProposeReconfig`, `Tick`,
     * etc.) so `AutoLeave` and reconfiguration guards never act on stale LSU state (Bug 18).
     */
    fn drive(&mut self, input: Input) {
        self.sync_liveness_to_kernel();
        let is_wal_ack = matches!(
            input,
            Input::PersistAck {
                kind: PersistAckKind::Wal { .. },
                ..
            }
        );
        let snapshot_ack_index = match input {
            Input::PersistAck {
                kind: PersistAckKind::Snapshot { anchor_index },
                ..
            } => Some(anchor_index),
            _ => None,
        };
        let prev_persisted_last = self.state.persisted.log.last_index();
        let prev_anchor = self.state.persisted.log.anchor.index;
        let prev_ended_term = self.state.volatile.end_lease_committed_term;
        let effects = step(&mut self.state, input);
        // A new term can drop an entry and add it again in one step.
        let volatile = &self.state.volatile;
        for (&index, write) in &mut self.unlisted_writes {
            let entry = volatile.vol_log.get(index);
            write.can_be_dropped |= write.term != volatile.staged_term
                || entry.is_none_or(|e| e.entry_hash != write.entry_hash);
        }
        for write in &mut self.taken_writes {
            // A damaged slot of `vol_log` has lost the repair that the host took.
            let log = &volatile.vol_log;
            let is_held =
                log.hash_of(write.index) == Some(write.entry_hash) && !log.is_faulty(write.index);
            write.can_be_dropped |= !is_held;
        }
        if let Some(anchor_index) = snapshot_ack_index
            && self.state.persisted.log.anchor.index >= anchor_index
        {
            self.ready
                .applies
                .retain(|(e, _, _)| e.index > anchor_index);
        }
        if self.state.volatile.removal_latch {
            self.latch.close();
        }
        let self_id = self.state.cfg.self_id;

        for i in 0..effects.len() {
            let Some(eff) = effects.get(i) else {
                continue;
            };
            match eff {
                Effect::PersistHardState {
                    persist_id,
                    term,
                    voted_for,
                } => {
                    self.ready
                        .persist_hard_states
                        .push((persist_id, term, voted_for));
                }
                Effect::PersistWalEntry {
                    persist_id,
                    entry,
                    truncate_suffix,
                } => {
                    if !self.queue_wal_write(persist_id, entry, truncate_suffix) {
                        break;
                    }
                }
                Effect::PersistSnapshot { persist_id, anchor } => {
                    self.ready.persist_snapshots.push((persist_id, anchor));
                }
                Effect::NetSendControl { to, msg } => {
                    // P1-8: Route bodied CtrlRepairResp on Data lane so 2 MiB repairs never
                    // head-of-line block Control elections/heartbeats!
                    let lane = match msg {
                        NetMsg::CtrlRepairResp {
                            status: unanime_kernel::CtrlSlotStatus::Present(e),
                            ..
                        } if e.payload_bytes > 0 => Lane::Data,
                        _ => Lane::Control,
                    };
                    match self.attach_body_if_needed(&msg) {
                        Ok(body) => {
                            self.enqueue_outbound(WireEnvelope {
                                from: self_id,
                                to,
                                lane,
                                payload: WirePayload::Consensus { msg, body },
                            });
                        }
                        Err(missing_idx) => {
                            self.ready
                                .missing_payload_fetches
                                .push((missing_idx, to, lane, msg));
                        }
                    }
                }
                Effect::NetSendData { to, msg } => {
                    // An omitting snapshot can only carry a tracked, committed removal.
                    // Incoming members still wait for a snapshot that includes them.
                    if let NetMsg::InstallSnapshot { anchor, .. } = msg
                        && !anchor.membership.all_members().contains(to)
                    {
                        let removal = self.state.volatile.pending_departure(to);
                        if removal == 0 || removal > anchor.index {
                            continue;
                        }
                    }
                    match self.attach_body_if_needed(&msg) {
                        Ok(body) => {
                            self.enqueue_outbound(WireEnvelope {
                                from: self_id,
                                to,
                                lane: Lane::Data,
                                payload: WirePayload::Consensus { msg, body },
                            });
                        }
                        Err(missing_idx) => {
                            self.ready.missing_payload_fetches.push((
                                missing_idx,
                                to,
                                Lane::Data,
                                msg,
                            ));
                        }
                    }
                }
                Effect::ApplyCommitted {
                    entry,
                    is_duplicate,
                } => match self.verified_cached_body(&entry) {
                    Some(body) => {
                        self.ready.applies.push((entry, body, is_duplicate));
                    }
                    None => {
                        // P1-6, S5-P0-8 & D-39: Fail closed and break so subsequent entries are
                        // NEVER applied out-of-order past a missing body!
                        let reason = SafeHaltReason::HashChainIntegrityError { index: entry.index };
                        self.state.volatile.halted = Some(reason);
                        self.ready.safe_halt = Some(reason);
                        break;
                    }
                },
                Effect::TruncateWal { upto_index } => {
                    let cur = self.ready.truncate_wal_upto.unwrap_or(0);
                    if upto_index > cur {
                        self.ready.truncate_wal_upto = Some(upto_index);
                    }
                }
                Effect::ProposeRejected {
                    client_id,
                    seq_no,
                    reason,
                } => {
                    self.ready
                        .rejected_proposals
                        .push((client_id, seq_no, reason));
                }
                Effect::SafeHalt { reason } => {
                    self.state.volatile.halted = Some(reason);
                    self.ready.safe_halt = Some(reason);
                    break;
                }
            }
        }

        // Drop any queued `ready.persist_wal` writes superseded by a term change
        // (`become_follower` restoring `vol_log = persisted.log`), conflict overwrite,
        // CTRL NACK truncation, or snapshot installation before they can touch disk.
        self.prune_superseded_ready_wal();

        // Surface durable WAL suffix truncation whenever `persisted.log` shrank
        // via CTRL NACK quorum tail truncation or `InstallSnapshot` discarding an
        // incompatible suffix. Exclude `PersistAckKind::Wal` because conflicting
        // WAL writes already perform durable truncation via `truncate_suffix == true`
        // before acknowledgement; emitting a deferred shrink after `3'` in a
        // `[3', 4']` replacement batch would otherwise erase acknowledged `4'`.
        let new_persisted_last = self.state.persisted.log.last_index();
        // The disk can hold entries above a new snapshot that the log dropped. No later write is
        // certain to remove them, and after a crash they would look like damaged entries. So cut
        // them before the host stores the snapshot, but keep the taken writes that still count.
        let vol_log = &self.state.volatile.vol_log;
        let to_install = self.ready.persist_snapshots.iter().map(|s| s.1.index).max();
        let anchor_index = self.state.persisted.log.anchor.index;
        let base = anchor_index.max(to_install.unwrap_or(0));
        let mut keep = base.max(new_persisted_last);
        let unfinished = self.unfinished_cut.filter(|c| prev_persisted_last < c.0);
        for (&index, write) in self.unlisted_writes.range(keep.saturating_add(1)..) {
            let held = vol_log.hash_of(index) == Some(write.entry_hash);
            if index != keep + 1 || !held || write.can_be_dropped {
                break;
            }
            keep = index;
        }
        let mut dropped = self.unlisted_writes.range(keep.saturating_add(1)..);
        let cut_left = unfinished.is_some_and(|(from, upto)| from <= base && keep < upto)
            || (base > prev_anchor && dropped.next().is_some());
        if !is_wal_ack && (new_persisted_last < prev_persisted_last || cut_left) {
            self.ready.truncate_wal_suffix_above =
                Some(match self.ready.truncate_wal_suffix_above {
                    Some(cur) => cur.min(keep),
                    None => keep,
                });
        }

        // Release any Rule-P5-deferred WAL entries whose term is now durable on disk (Bug 19).
        self.flush_ready_deferred_wal_persists();

        // Bound hot payload RAM by dropping superseded, truncated, or compacted entries
        // referenced by neither `vol_log` nor `persisted.log`.
        self.prune_unreferenced_hot_payloads();

        if self.state.volatile.end_lease_committed_term != prev_ended_term {
            self.send_pending_takeover();
        }
    }

    fn prune_unreferenced_hot_payloads(&mut self) {
        if self.hot_payloads.is_empty() {
            return;
        }
        let vol_log = &self.state.volatile.vol_log;
        let pers_log = &self.state.persisted.log;
        self.hot_payloads.retain(|&(idx, digest), _| {
            vol_log.get(idx).is_some_and(|e| e.payload_digest == digest)
                || pers_log
                    .get(idx)
                    .is_some_and(|e| e.payload_digest == digest)
        });
    }

    fn prune_superseded_ready_wal(&mut self) {
        if self.ready.persist_wal.is_empty() {
            return;
        }
        let state = &mut self.state;
        self.ready.persist_wal.retain(|(persist_id, entry, _, _)| {
            let current = state.volatile.vol_log.get(entry.index) == Some(*entry);
            if !current {
                forget_wal_write(state, *persist_id);
            }
            current
        });
    }

    /// Returns false, and halts the replica, if the body of the entry is missing.
    fn queue_wal_write(
        &mut self,
        persist_id: PersistId,
        entry: EntryMeta,
        truncate_suffix: bool,
    ) -> bool {
        let Some(body) = self.verified_cached_body(&entry) else {
            // P1-6 & D-39: Fail closed immediately; never persist a hollow body!
            let reason = SafeHaltReason::HashChainIntegrityError { index: entry.index };
            self.state.volatile.halted = Some(reason);
            self.ready.safe_halt = Some(reason);
            return false;
        };
        // Rule P5 / Bug 19 defense-in-depth: Withhold WAL write until HardState of
        // `entry.term` (or higher) is durable.
        let writes = if entry.term > self.state.persisted.term {
            &mut self.deferred_wal_persists
        } else {
            &mut self.ready.persist_wal
        };
        writes.push((persist_id, entry, body, truncate_suffix));
        true
    }

    fn flush_ready_deferred_wal_persists(&mut self) {
        if self.deferred_wal_persists.is_empty() {
            return;
        }
        if self.latch.is_removed() || self.state.volatile.halted.is_some() {
            self.deferred_wal_persists.clear();
            return;
        }
        let persisted_term = self.state.persisted.term;
        let pending = std::mem::take(&mut self.deferred_wal_persists);
        for (pid, entry, body, truncate_suffix) in pending {
            // Drop stale deferred entries superseded by step-down, conflict truncation, or snapshot.
            if self.state.volatile.vol_log.get(entry.index) != Some(entry) {
                forget_wal_write(&mut self.state, pid);
                continue;
            }
            if entry.term <= persisted_term {
                self.ready
                    .persist_wal
                    .push((pid, entry, body, truncate_suffix));
            } else {
                self.deferred_wal_persists
                    .push((pid, entry, body, truncate_suffix));
            }
        }
    }

    /*
     * For any outbound `AppendReq` or `CtrlRepairResp::Present` with `payload_bytes > 0`,
     * `attach_body_if_needed` returns `Err(entry.index)` if the digest-verified body
     * was evicted from `hot_payloads`, NEVER substituting an empty `Vec::new()`.
     */
    fn attach_body_if_needed(&self, msg: &NetMsg) -> Result<Vec<u8>, LogIndex> {
        match *msg {
            NetMsg::AppendReq { entry: Some(e), .. }
            | NetMsg::CtrlRepairResp {
                status: unanime_kernel::CtrlSlotStatus::Present(e),
                ..
            } => self.verified_cached_body(&e).ok_or(e.index),
            _ => Ok(Vec::new()),
        }
    }
}
