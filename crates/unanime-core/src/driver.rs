//! Replica event handling and work for the host application.
//!
//! [`UnanimeReplica`] translates events into [`ReadyWork`]. The host owns
//! the clock, storage, transport, and application state machine.

use std::collections::{BTreeMap, btree_map::Entry};
use std::fmt;
use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};

use unanime_kernel::{
    ClientId, ClockInterval, ClockMode, Digest, Effect, EntryKind, EntryMeta, Input, KernelConfig,
    KeyId, LogIndex, MAX_PEERS, NetMsg, NodeId, NodeSet, NodeState, PersistAckKind, PersistId,
    PersistedState, ProposeError, ReadAuth, Role, SafeHaltReason, SeqNo, SnapshotAnchor, Term,
    authorize_read, build_local_snapshot_anchor as kernel_build_local_snapshot_anchor,
    compaction_needed_for_members as kernel_compaction_needed_for_members, crash_recover, step,
};
use unanime_net::{
    DEFAULT_MAX_BODY_BYTES, DualLanePeerRouter, EnqueueOutcome, Lane, LaneLimits, WireEnvelope,
    WirePayload,
};
use unanime_storage::payload_digest_128;

use crate::fail_slow::{CanaryDecision, FailSlowCanary, FailSlowConfig};
use crate::liveness::LivenessProvider;

/// Maximum outstanding probes per replica. New probes evict the oldest.
pub const MAX_PENDING_SHADOW_PROBES: usize = 64;

/// Largest payload accepted by [`UnanimeReplica::propose`]. The default
/// wire size limit reserves 512 bytes for the message and entry metadata.
pub const MAX_PROPOSE_PAYLOAD_BYTES: usize = DEFAULT_MAX_BODY_BYTES - 512;

/// Configuration errors reported by [`UnanimeReplica::open`].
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
        lease_delta: u64,
        drift_epsilon: u64,
    },
    /// Flow limits, queue capacities, and bucket count thresholds must be nonzero.
    ZeroFlowControlBound,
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
        }
    }
}

impl std::error::Error for ConfigError {}

/// Shared flag for stopping network senders when this replica leaves the cluster.
///
/// Clones share the same flag. [`Self::close`] publishes removal with release
/// ordering. Once [`Self::is_removed`] observes it with acquire ordering,
/// the flag remains set.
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

/// Work returned by [`UnanimeReplica::take_ready`].
///
/// # Persistence order
///
/// 1. Persist each term and vote in [`Self::persist_hard_states`] with
///    [`unanime_storage::SuperblockStore::commit_update`]. After it succeeds,
///    call [`UnanimeReplica::step_persist_ack`] with the matching persistence
///    ID and [`PersistAckKind::HardState`]. Before writing any log entry,
///    the host must persist and acknowledge a term at least as high as
///    the entry's term. Call [`UnanimeReplica::take_ready`] again to
///    collect WAL writes released by this acknowledgement.
/// 2. If a snapshot arrives with a term update, persist the term before or
///    atomically with the snapshot anchor. The anchor's term must never
///    exceed the durable term. Acknowledge the snapshot only after the
///    application checkpoint and its metadata are durable.
/// 3. Complete any [`Self::truncate_wal_suffix_above`] request before
///    writing new log entries. Pass the supplied `truncate_suffix` flag
///    through for each write in [`Self::persist_wal`]. Acknowledge each
///    entry with [`PersistAckKind::Wal`] only after syncing both rings.
///
/// The leader can send a new entry to its peers while syncing the same
/// entry locally. The driver queues messages that depend on a durable write
/// until it receives the corresponding acknowledgement. Never acknowledge
/// a failed write or sync.
#[derive(Clone, Debug, Default)]
pub struct ReadyWork {
    /// Pending `(persist_id, term, voted_for)` updates. The superblock store
    /// requires four verified copies out of five before success.
    pub persist_hard_states: Vec<(PersistId, Term, NodeId)>,
    /// Write-ahead log entries as `(persist_id, entry, body, truncate_suffix)`.
    /// Use [`unanime_storage::TwoRingWal::append_and_sync_with_truncate`]
    /// or stage the writes and sync both rings. The flag distinguishes a
    /// conflicting overwrite from a repair or ordinary append.
    pub persist_wal: Vec<(PersistId, EntryMeta, Vec<u8>, bool)>,
    /// Snapshot requests as `(persist_id, anchor)`. Store the full anchor,
    /// including its deduplication ring, with the corresponding checkpoint.
    /// The host transfers checkpoint data separately from the snapshot anchor.
    /// Acknowledge installation only after both are durable.
    pub persist_snapshots: Vec<(PersistId, SnapshotAnchor)>,
    /// Outbound messages in send order, with control traffic first.
    pub sends: Vec<WireEnvelope>,
    /// Committed, locally durable entries in application order.
    /// Each tuple contains `(entry, body, is_duplicate)`. Skip repeated
    /// application effects for entries marked as duplicates.
    pub applies: Vec<(EntryMeta, Vec<u8>, bool)>,
    /// Last index of the WAL prefix that can be discarded, inclusive.
    pub truncate_wal_upto: Option<LogIndex>,
    /// Last WAL index to retain. Use [`unanime_storage::TwoRingWal::truncate_suffix_above`]
    /// to durably remove all higher indices before writing newer entries.
    pub truncate_wal_suffix_above: Option<LogIndex>,
    /// Proposals rejected due to backpressure, leadership loss, or config guard.
    pub rejected_proposals: Vec<(ClientId, SeqNo, ProposeError)>,
    /// Messages waiting for evicted payloads, as `(index, peer, lane, message)`.
    /// Read and validate the body from the WAL before sending the message.
    pub missing_payload_fetches: Vec<(LogIndex, NodeId, Lane, NetMsg)>,
    /// Reason the replica stopped processing consensus events, if any.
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

/// A single replica driven by host events, with optional peer support tracking.
pub struct UnanimeReplica<L: LivenessProvider> {
    state: Box<NodeState>,
    liveness: L,
    latch: RemovalLatch,
    router: DualLanePeerRouter,
    canary: FailSlowCanary,
    /// The digest distinguishes payloads from different terms at the same index.
    hot_payloads: BTreeMap<(LogIndex, Digest), Vec<u8>>,
    /// Highest observed leader commit index, used to measure follower lag.
    last_leader_commit: LogIndex,
    /// Last known term and leader, used to discard old latency samples.
    last_observed_leader: (Term, NodeId),
    /// Count of inbound wire frames dropped for payload length, digest, or routing mismatch.
    rejected_corrupt_wire_frames: u64,
    /// Monotonic probe nonce allocator for fail-slow `ShadowProbe` correlation.
    next_probe_id: u64,
    /// Bounded table of outstanding `(probe_id -> (peer, sent_ms))` shadow probes.
    pending_probes: BTreeMap<u64, (NodeId, u64)>,
    /// Count of oldest control frames evicted due to `LaneLimits::max_control_msgs` overflow.
    control_evicted_count: u64,
    /// WAL writes waiting for the corresponding term to become durable.
    deferred_wal_persists: Vec<(PersistId, EntryMeta, Vec<u8>, bool)>,
    /// Host work accumulated since the previous call to `take_ready`.
    ready: ReadyWork,
}

impl<L: LivenessProvider> UnanimeReplica<L> {
    /// Opens a replica from recovered state and cached payloads.
    ///
    /// The host supplies the boot time and payloads indexed by log position.
    /// Only bodies matching the recovered entries are cached. The liveness
    /// provider sets `cfg.liveness_fabric_enabled` through `L::ENABLED`.
    ///
    /// # Errors
    ///
    /// Returns [`ConfigError`] for an invalid replica ID, zero detection or
    /// lease duration, zero flow or bucket limits, or a local monotonic lease
    /// that does not exceed the configured drift bound.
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
        cfg.liveness_fabric_enabled = L::ENABLED;
        let state = Box::new(crash_recover(cfg, persisted, boot_now));
        let latch = RemovalLatch::new();
        if state.volatile.removal_latch {
            latch.close();
        }
        // Check recovered payloads against the log before admitting them to the cache.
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
            rejected_corrupt_wire_frames: 0,
            next_probe_id: 0,
            pending_probes: BTreeMap::new(),
            control_evicted_count: 0,
            deferred_wal_persists: Vec::new(),
            ready: ReadyWork::default(),
        })
    }

    /// Number of frames rejected for an incorrect destination, length, or digest.
    pub const fn rejected_corrupt_wire_frames(&self) -> u64 {
        self.rejected_corrupt_wire_frames
    }

    /// Count of oldest control frames evicted due to `LaneLimits::max_control_msgs` overflow.
    pub const fn control_evicted_count(&self) -> u64 {
        self.control_evicted_count
    }

    /// Number of WAL writes waiting for a durable term update.
    pub fn deferred_wal_persist_count(&self) -> usize {
        self.state
            .volatile
            .pending_wal_writes_len()
            .saturating_add(self.deferred_wal_persists.len())
    }

    /// Returns the applied index needed to create a snapshot that includes
    /// new members. The kernel requests the refresh through [`ReadyWork::persist_snapshots`].
    pub fn compaction_needed_for_new_members(&self) -> Option<LogIndex> {
        if self.latch.is_removed() || self.state.volatile.halted.is_some() {
            return None;
        }
        kernel_compaction_needed_for_members(&self.state)
    }

    /// Builds a snapshot anchor for a checkpoint through `upto_index`.
    ///
    /// The index must advance the current anchor and stay within the applied
    /// log. The kernel requires known headers through that index. Persist
    /// the application checkpoint and the entire returned anchor, including
    /// membership and deduplication state, before calling
    /// [`Self::complete_local_compaction`].
    pub fn build_local_snapshot_anchor(
        &self,
        upto_index: LogIndex,
        state_checksum: Digest,
    ) -> Option<SnapshotAnchor> {
        if self.latch.is_removed() || self.state.volatile.halted.is_some() {
            return None;
        }
        let mut anchor = kernel_build_local_snapshot_anchor(&self.state, upto_index)?;
        anchor.state_checksum = state_checksum;
        Some(anchor)
    }

    /// Reports that the local checkpoint and superblock are durable.
    /// Ignores indices at or below the current anchor or above the applied index.
    pub fn complete_local_compaction(
        &mut self,
        anchor_index: LogIndex,
        state_checksum: Digest,
        now: ClockInterval,
    ) {
        if self.latch.is_removed()
            || self.state.volatile.halted.is_some()
            || anchor_index <= self.state.persisted.log.anchor.index
            || anchor_index > self.state.volatile.applied_index
        {
            return;
        }
        self.step_persist_ack(0, PersistAckKind::Snapshot { anchor_index }, now);
        if self.state.persisted.log.anchor.index == anchor_index {
            self.state.persisted.log.anchor.state_checksum = state_checksum;
            self.state.volatile.vol_log.anchor.state_checksum = state_checksum;
        }
    }

    /// Number of entries currently in the payload cache.
    pub fn hot_payload_count(&self) -> usize {
        self.hot_payloads.len()
    }

    /// Queues a control probe and returns its ID for correlation with a reply.
    ///
    /// Pass a monotonic timestamp in milliseconds and the measured local
    /// scratch write sync time in microseconds. Returns `None` if the replica
    /// has stopped or the peer is ineligible. The destination must be a
    /// different voter from both the sender and the leader.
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

    /// Restores an evicted WAL payload to the cache after checking its length
    /// and, for a nonempty body, its digest against the log entry.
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

    /// Clones the shared removal flag for concurrent network senders.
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

    /// The kernel advances this index as it emits committed work, before
    /// the host executes it. Track completed application work separately
    /// when serving reads or creating checkpoints.
    pub fn applied_index(&self) -> LogIndex {
        self.state.volatile.applied_index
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

    /// Proposes a client write and returns its tentative log index if admitted.
    ///
    /// An accepted proposal can still lose its place in the log. Wait for
    /// [`ReadyWork::applies`] before applying the write. Rejections are reported
    /// in [`ReadyWork::rejected_proposals`]. A halted replica returns `None`.
    ///
    /// Use a nonzero client ID and reuse the same sequence number on retries.
    /// The shared retry window holds 64 records. A retry can execute again
    /// after its record is evicted.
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
        // Reserve space for consensus metadata in the frame.
        if payload.len() > MAX_PROPOSE_PAYLOAD_BYTES {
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
        let next_idx = prev_last.saturating_add(1);
        // Stage the payload before driving the kernel so it is available for immediate replication.
        self.hot_payloads.insert((next_idx, digest), payload);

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
            self.hot_payloads.remove(&(next_idx, digest));
            None
        }
    }

    /// Checks whether the leader may serve a local read for `key`.
    /// For [`ReadAuth::LocalImmediate`], serve the read against application
    /// state at the returned index. Other outcomes require deferring the read
    /// or obtaining a separate quorum decision.
    pub fn authorize_read(&self, key: KeyId, now: ClockInterval) -> ReadAuth {
        authorize_read(&self.state, key, now)
    }

    /// Requests a membership change through a joint configuration.
    pub fn propose_reconfig(
        &mut self,
        target_voters: NodeSet,
        target_learners: NodeSet,
        now: ClockInterval,
    ) {
        if self.latch.is_removed() {
            return;
        }
        self.drive(Input::ProposeReconfig {
            target_voters,
            target_learners,
            now,
        });
    }

    /// Requests a cooperative leadership transfer to `target`.
    pub fn request_takeover(&mut self, target: NodeId) {
        if self.latch.is_removed() {
            return;
        }
        self.drive(Input::RequestTakeoverHandoff { target });
    }

    /// Advances the replica and evaluates leader latency on followers.
    /// A rotation recommendation also asks the kernel to begin an election.
    pub fn tick(&mut self, now: ClockInterval, retry_jitter: u64, now_ms: u64) -> CanaryDecision {
        if self.latch.is_removed() || self.state.volatile.halted.is_some() {
            return CanaryDecision::Healthy;
        }
        self.drive(Input::Tick { now, retry_jitter });
        self.check_leader_change_reset(now_ms);

        if self.state.volatile.role == Role::Follower {
            // Compare local progress against the leader's advertised commit index.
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

    /// Ask the kernel to start a pre-vote when the leader appears slow.
    fn initiate_fail_slow_rotation(&mut self, now: ClockInterval) {
        self.drive(Input::TriggerCanaryRotation { now });
    }

    fn check_leader_change_reset(&mut self, now_ms: u64) {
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
            // Discard the old leader's samples even if an election briefly left the
            // cluster without a known leader.
            if prev.1 != 0 {
                self.canary.on_leader_change(now_ms);
            }
        }
    }

    /// Processes one incoming frame for this replica.
    ///
    /// The driver checks the destination and payload length of append and
    /// repair entries and verifies each nonempty body's digest before caching
    /// it. The cache key includes both index and digest so delayed frames
    /// cannot replace a different payload at the same index.
    ///
    /// Use the same monotonic millisecond clock as [`Self::send_shadow_probe`]
    /// for `now_ms`. Supply the local scratch write sync time in microseconds.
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
        if env.to != self.state.cfg.self_id {
            self.rejected_corrupt_wire_frames = self.rejected_corrupt_wire_frames.saturating_add(1);
            return;
        }
        match env.payload {
            WirePayload::Consensus { msg, body } => {
                let mut newly_staged: Option<(LogIndex, Digest)> = None;
                match msg {
                    NetMsg::AppendReq {
                        term,
                        entry,
                        leader_commit,
                        ..
                    } => {
                        if let Some(e) = entry {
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
                        if term >= self.state.volatile.staged_term
                            && leader_commit > self.last_leader_commit
                        {
                            self.last_leader_commit = leader_commit;
                        }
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
                // Discard a newly cached payload if neither log retained the entry.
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
            }
            WirePayload::ShadowProbe {
                probe_id,
                sender_ts_us,
                ..
            } => {
                // Only answer probes from other members.
                let members = self
                    .state
                    .volatile
                    .vol_log
                    .latest_membership()
                    .all_members();
                if env.from == self.state.cfg.self_id || !members.contains(env.from) {
                    return;
                }
                // Return the local disk sync latency on the control lane.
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
                // Match both the outstanding probe ID and the expected voter.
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

    /// Reports a completed storage request using its original persistence ID.
    ///
    /// Follow the ordering in [`ReadyWork`]. Call [`Self::take_ready`] again
    /// after the acknowledgement to process any work it released.
    pub fn step_persist_ack(
        &mut self,
        persist_id: PersistId,
        kind: PersistAckKind,
        now: ClockInterval,
    ) {
        self.drive(Input::PersistAck {
            persist_id,
            kind,
            now,
        });
    }

    /// Reports a corrupt WAL slot. Set `is_proven_torn_tail` only when
    /// storage recovery has identified a torn final write.
    pub fn report_local_corruption(&mut self, index: LogIndex, is_proven_torn_tail: bool) {
        self.drive(Input::LocalCorruptSlot {
            index,
            is_proven_torn_tail,
        });
    }

    /// Evicts cached payloads through
    /// `min(commit_index, applied_index).saturating_sub(grace_entries)`,
    /// inclusive, and returns the number removed. Lagging peers may then
    /// require WAL reads through [`ReadyWork::missing_payload_fetches`].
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

    /// Drains pending work, placing all control messages before bulk data.
    /// Removed or halted replicas discard queued outbound messages. See
    /// [`ReadyWork`] for the required persistence order.
    pub fn take_ready(&mut self) -> ReadyWork {
        self.prune_superseded_ready_wal();
        let mut work = std::mem::take(&mut self.ready);
        if self.latch.is_removed() || self.state.volatile.halted.is_some() {
            // Discard pending sends and deferred writes when this replica stops.
            self.router.clear_all();
            self.deferred_wal_persists.clear();
            return work;
        }
        // Drain control queues across all peers before starting any data queue.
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

    fn sync_liveness_to_kernel(&mut self) {
        if L::ENABLED {
            let m = self.state.volatile.vol_log.latest_membership();
            let lsu = self.liveness.current_lsu(m);
            let _ = step(&mut self.state, Input::UpdateLiveness { lsu });
        }
    }

    fn enqueue_outbound(&mut self, env: WireEnvelope) {
        if self.latch.is_removed() {
            return;
        }
        match self.router.enqueue(env) {
            EnqueueOutcome::Queued => {}
            EnqueueOutcome::ControlEvictedOldest => {
                self.control_evicted_count = self.control_evicted_count.saturating_add(1);
            }
            EnqueueOutcome::DroppedSlowPeer { peer } => {
                // Let the kernel resume replication later for this peer.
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

    /// Refresh quorum support before every transition so membership changes,
    /// including automatic departure from joint consensus, use current deadlines.
    fn drive(&mut self, input: Input) {
        self.sync_liveness_to_kernel();
        let is_wal_ack = matches!(
            input,
            Input::PersistAck {
                kind: PersistAckKind::Wal { .. },
                ..
            }
        );
        let prev_persisted_last = self.state.persisted.log.last_index();
        let effects = step(&mut self.state, input);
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
                    match self.verified_cached_body(&entry) {
                        Some(body) => {
                            if entry.term > self.state.persisted.term {
                                // Hold the write until its term is durable.
                                self.deferred_wal_persists.push((
                                    persist_id,
                                    entry,
                                    body,
                                    truncate_suffix,
                                ));
                            } else {
                                self.ready.persist_wal.push((
                                    persist_id,
                                    entry,
                                    body,
                                    truncate_suffix,
                                ));
                            }
                        }
                        None => {
                            // Stop before writing an entry with a missing or mismatched body.
                            let reason =
                                SafeHaltReason::HashChainIntegrityError { index: entry.index };
                            self.state.volatile.halted = Some(reason);
                            self.ready.safe_halt = Some(reason);
                            break;
                        }
                    }
                }
                Effect::PersistSnapshot { persist_id, anchor } => {
                    self.ready.persist_snapshots.push((persist_id, anchor));
                }
                Effect::NetSendControl { to, msg } => {
                    // Queue repairs carrying data separately from votes and heartbeats.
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
                    // A snapshot may omit a recipient only when it records that peer's
                    // committed removal. New members wait for an updated snapshot.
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
                        // Stop here to preserve application order when a body is missing.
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

        // Discard writes superseded by a term change, repair, or snapshot.
        self.prune_superseded_ready_wal();

        // A repair or snapshot can shorten the durable log. Tell the host
        // to retire the old suffix before writing replacement entries.
        // A conflicting WAL write already truncates its suffix before
        // acknowledgement. Repeating that truncation could erase a later
        // entry from the same batch.
        let new_persisted_last = self.state.persisted.log.last_index();
        if !is_wal_ack && new_persisted_last < prev_persisted_last {
            self.ready.truncate_wal_suffix_above =
                Some(match self.ready.truncate_wal_suffix_above {
                    Some(cur) => cur.min(new_persisted_last),
                    None => new_persisted_last,
                });
        }

        // Release deferred writes whose terms are now durable.
        self.flush_ready_deferred_wal_persists();
    }

    fn prune_superseded_ready_wal(&mut self) {
        if self.ready.persist_wal.is_empty() {
            return;
        }
        self.ready.persist_wal.retain(|(_, entry, _, _)| {
            self.state.volatile.vol_log.get(entry.index) == Some(*entry)
        });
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

    /// Returns the verified body for an append or repair. If the body is
    /// missing, return its log index so the host can fetch it from the WAL.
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
