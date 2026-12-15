//! Single-threaded discrete-event cluster harness (`SimCluster`)
//! with inside-out protocol safety oracles, LeaseGuard linearizability verification,
//! ConsenStress S1-S5 network faults, 6-class disk faults, two-phase Safety -> Liveness,
//! and O(1) NDJSON trace export for `UnanimeTrace.tla`.

use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap};

use unanime_kernel::{
    ClientId, ClockInterval, ClockMode, Digest, Effect, EntryKind, EntryMeta, FaultMutants, Input,
    KernelConfig, KeyId, LogIndex, MAX_PEERS, NetMsg, NodeId, NodeSet, NodeState, PersistAckKind,
    PersistId, PersistedState, ReadAuth, Role, SafeHaltReason, SeqNo, Term, TraceRecord,
    authorize_read, crash_recover, step,
};

use crate::rng::{SimRng, SwarmConfig};

/// Safety violation detected immediately by inside-out protocol oracles.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SafetyViolation {
    /// Two replicas simultaneously held `Role::Leader` in the same term.
    ElectionSafety { term: Term, a: NodeId, b: NodeId },
    /// Two replicas committed/applied conflicting entries at the same index.
    StateMachineSafety {
        index: LogIndex,
        expected_hash: Digest,
        actual_hash: Digest,
        node: NodeId,
    },
    /// Hash-chain continuity broken (`entry[i].parent_hash != prev.entry_hash`).
    HashChainBroken {
        node: NodeId,
        index: LogIndex,
        expected_parent: Digest,
        actual_parent: Digest,
    },
    /// A committed entry lost all intact durable copies despite `<= f` corruptions.
    CommittedDataLost {
        index: LogIndex,
        expected_hash: Digest,
    },
    /// LeaseGuard authorized a stale 0-RTT read behind an already-committed write.
    LinearizableReadViolation {
        node: NodeId,
        key: KeyId,
        read_index: LogIndex,
        observed_idx: LogIndex,
        committed_idx: LogIndex,
    },
    /// Retry-invariant `(client_id, seq_no)` applied non-duplicate more than once.
    DuplicateExecution {
        node: NodeId,
        client_id: ClientId,
        seq_no: SeqNo,
        first_index: LogIndex,
        second_index: LogIndex,
    },
    /// Unexpected safe halt in a recoverable scenario.
    UnexpectedHalt {
        node: NodeId,
        reason: SafeHaltReason,
    },
    /// Direct voter removal admitted without Joint Consensus / Learner demotion.
    DirectVoterRemovalAdmitted { node: NodeId, index: LogIndex },
}

/// Non-vacuity (`sometimes`) coverage counters proving faults and mechanisms actually fired.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CoverageStats {
    pub elections_won: u64,
    pub commits: u64,
    pub forward_before_sync_commits: u64,
    pub lease_reads_immediate: u64,
    pub limbo_blocks: u64,
    pub ctrl_corruptions_injected: u64,
    pub ctrl_repairs_completed: u64,
    pub duplicates_deduped: u64,
    pub check_quorum_stepdowns: u64,
    pub reconfigs_committed: u64,
    pub snapshots_installed: u64,
    pub crashes_injected: u64,
    pub safe_halts: u64,
}

#[allow(clippy::large_enum_variant)]
#[derive(Clone, Debug, PartialEq, Eq)]
enum SimEventKind {
    NetDeliver {
        from: NodeId,
        to: NodeId,
        msg: NetMsg,
    },
    PersistDone {
        node: NodeId,
        incarnation: u64,
        persist_id: PersistId,
        kind: PersistAckKind,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct SimEvent {
    deliver_tick: u64,
    seq: u64,
    kind: SimEventKind,
}

impl Ord for SimEvent {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.deliver_tick
            .cmp(&other.deliver_tick)
            .then_with(|| self.seq.cmp(&other.seq))
    }
}

impl PartialOrd for SimEvent {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// Per-node simulated host wrapper (incarnation, disk latency, applied KV map, dedup oracle).
pub struct SimNode {
    pub state: NodeState,
    pub incarnation: u64,
    pub slow_disk_extra_delay: u64,
    pub clock_offset: i64,
    pub paused_until: u64,
    /// Deterministic KV state reconstructed from `Effect::ApplyCommitted`.
    pub applied_kv: BTreeMap<KeyId, (LogIndex, Digest)>,
    /// Ground-truth applied log history per node for oracle checks.
    pub applied_log: BTreeMap<LogIndex, EntryMeta>,
    /// Ground-truth non-duplicate client ops executed on this node.
    pub executed_client_ops: BTreeMap<(ClientId, SeqNo), LogIndex>,
}

/// Single-threaded deterministic cluster simulator.
pub struct SimCluster {
    pub rng: SimRng,
    pub swarm: SwarmConfig,
    pub now_tick: u64,
    pub next_seq: u64,
    pub nodes: Vec<SimNode>,
    /// Directed network partition matrix: `blocked[from - 1][to - 1]`.
    pub blocked: [[bool; MAX_PEERS]; MAX_PEERS],
    events: BinaryHeap<Reverse<SimEvent>>,
    /// Global committed ground truth: `index -> EntryMeta`.
    pub committed_truth: BTreeMap<LogIndex, EntryMeta>,
    /// Global committed latest write per key: `key -> (index, payload_digest)`.
    pub committed_by_key: BTreeMap<KeyId, (LogIndex, Digest)>,
    /// Global highest observed linearizable read per key.
    pub latest_read_by_key: BTreeMap<KeyId, LogIndex>,
    /// Non-vacuity counters.
    pub stats: CoverageStats,
    /// Recorded O(1) TLA+ trace records.
    pub trace_log: Vec<TraceRecord>,
    /// Minimum compacted snapshot index across cluster (bounds `CtrlNoCommittedLoss`).
    pub min_snapshot_floor: LogIndex,
    /// Whether `SafeHalt` is expected (e.g., double-corruption at same slot).
    pub allow_safe_halt: bool,
}

impl SimCluster {
    /// Creates an `n`-node deterministic cluster (`n` in `1..=MAX_PEERS`).
    pub fn new(
        n: usize,
        seed: u64,
        clock_mode: ClockMode,
        swarm: SwarmConfig,
        mutants: FaultMutants,
    ) -> Self {
        let mut voters = NodeSet::EMPTY;
        for id in 1..=(n as NodeId) {
            voters = voters.insert(id);
        }

        let mut nodes = Vec::with_capacity(n);
        for id in 1..=(n as NodeId) {
            let cfg = KernelConfig {
                self_id: id,
                clock_mode,
                lease_delta: 20,
                drift_epsilon: 2,
                detect_ticks: 30,
                rank_stagger_ticks: 6,
                max_uncommitted_bytes: 32 * 1024 * 1024,
                max_inflight_msgs: 64,
                max_inflight_bytes: 16 * 1024 * 1024,
                liveness_fabric_enabled: false,
            };
            let persisted = PersistedState::bootstrap(voters);
            let mut state = crash_recover(cfg, persisted, ClockInterval::exact(1));
            state.mutants = mutants;
            nodes.push(SimNode {
                state,
                incarnation: 1,
                slow_disk_extra_delay: 0,
                clock_offset: 0,
                paused_until: 0,
                applied_kv: BTreeMap::new(),
                applied_log: BTreeMap::new(),
                executed_client_ops: BTreeMap::new(),
            });
        }

        Self {
            rng: SimRng::new(seed),
            swarm,
            now_tick: 1,
            next_seq: 1,
            nodes,
            blocked: [[false; MAX_PEERS]; MAX_PEERS],
            events: BinaryHeap::new(),
            committed_truth: BTreeMap::new(),
            committed_by_key: BTreeMap::new(),
            latest_read_by_key: BTreeMap::new(),
            stats: CoverageStats::default(),
            trace_log: Vec::new(),
            min_snapshot_floor: 0,
            allow_safe_halt: false,
        }
    }

    fn node(&self, id: NodeId) -> Option<&SimNode> {
        id.checked_sub(1).and_then(|i| self.nodes.get(i as usize))
    }

    fn node_mut(&mut self, id: NodeId) -> Option<&mut SimNode> {
        id.checked_sub(1)
            .and_then(|i| self.nodes.get_mut(i as usize))
    }

    fn is_link_blocked(&self, from: NodeId, to: NodeId) -> bool {
        let Some(f) = from.checked_sub(1) else {
            return true;
        };
        let Some(t) = to.checked_sub(1) else {
            return true;
        };
        self.blocked
            .get(f as usize)
            .and_then(|row| row.get(t as usize))
            .copied()
            .unwrap_or(true)
    }

    /// Returns node `id`'s clock interval at `self.now_tick`.
    pub fn node_clock(&self, id: NodeId) -> ClockInterval {
        let Some(node) = self.node(id) else {
            return ClockInterval::exact(self.now_tick);
        };
        let base = if node.clock_offset >= 0 {
            self.now_tick.saturating_add(node.clock_offset as u64)
        } else {
            self.now_tick
                .saturating_sub(node.clock_offset.unsigned_abs())
        };
        match node.state.cfg.clock_mode {
            ClockMode::BoundedUncertainty => {
                let u = self.swarm.clock_uncertainty;
                ClockInterval::bounded(base.saturating_sub(u), base.saturating_add(u))
            }
            ClockMode::LocalMonotonic => ClockInterval::exact(base),
        }
    }

    /// Returns the first replica currently believing it is `Role::Leader` (with highest term).
    pub fn current_leader(&self) -> Option<NodeId> {
        let mut best: Option<(Term, NodeId)> = None;
        for n in &self.nodes {
            if n.state.volatile.role == Role::Leader {
                let cand = (n.state.volatile.staged_term, n.state.cfg.self_id);
                if best.is_none_or(|b| cand.0 >= b.0) {
                    best = Some(cand);
                }
            }
        }
        best.map(|(_, id)| id)
    }

    /// Sets a directed link drop `from -> to` (enables asymmetric partitions!).
    pub fn set_link_blocked(&mut self, from: NodeId, to: NodeId, blocked: bool) {
        if let (Some(f), Some(t)) = (from.checked_sub(1), to.checked_sub(1))
            && let Some(cell) = self
                .blocked
                .get_mut(f as usize)
                .and_then(|row| row.get_mut(t as usize))
        {
            *cell = blocked;
        }
    }

    /// Isolates `node` symmetrically from all peers.
    pub fn isolate_node(&mut self, node: NodeId, isolated: bool) {
        for peer in 1..=(self.nodes.len() as NodeId) {
            if peer != node {
                self.set_link_blocked(node, peer, isolated);
                self.set_link_blocked(peer, node, isolated);
            }
        }
    }

    /// Heals all network partitions and clears slow-disk faults.
    pub fn heal_all(&mut self) {
        self.blocked = [[false; MAX_PEERS]; MAX_PEERS];
        for n in &mut self.nodes {
            n.slow_disk_extra_delay = 0;
            n.paused_until = 0;
        }
    }

    /// Crashes and immediately restarts `node` from its durable `PersistedState`.
    /// Any in-flight un-acked `PersistDone` events from the prior incarnation are discarded!
    pub fn crash_and_restart(&mut self, id: NodeId) {
        let clock = self.node_clock(id);
        let Some(node) = self.node_mut(id) else {
            return;
        };
        let mutants = node.state.mutants;
        let mut persisted = node.state.persisted;
        let cfg = node.state.cfg;
        node.incarnation = node.incarnation.saturating_add(1);
        let anchor_idx = persisted.log.anchor.index;
        // Restore durable dedup state from the snapshot anchor (matching SuperblockStore
        // recovery): retaining post-anchor `persisted.dedup` records would pre-evict older
        // pre-anchor records before `(anchor_idx + 1)..` replays after restart.
        persisted.dedup = persisted.log.anchor.dedup_ring;
        node.applied_kv.retain(|_, (idx, _)| *idx <= anchor_idx);
        node.applied_log.retain(|&idx, _| idx <= anchor_idx);
        node.executed_client_ops.retain(|_, idx| *idx <= anchor_idx);
        let mut recovered = crash_recover(cfg, persisted, clock);
        recovered.mutants = mutants;
        node.state = recovered;
        self.stats.crashes_injected += 1;
    }

    /// Injects a CTRL corrupt disk slot on `id` at `index`.
    pub fn inject_disk_corruption(
        &mut self,
        id: NodeId,
        index: LogIndex,
        is_proven_torn_tail: bool,
    ) -> Result<(), SafetyViolation> {
        let input = Input::LocalCorruptSlot {
            index,
            is_proven_torn_tail,
        };
        self.stats.ctrl_corruptions_injected += 1;
        self.drive_node(id, input)
    }

    /// Proposes a client write to `leader_id`.
    pub fn propose(
        &mut self,
        leader_id: NodeId,
        client_id: ClientId,
        seq_no: SeqNo,
        key_hint: KeyId,
        payload_digest: Digest,
        payload_bytes: u32,
    ) -> Result<(), SafetyViolation> {
        let now = self.node_clock(leader_id);
        self.drive_node(
            leader_id,
            Input::Propose {
                client_id,
                seq_no,
                key_hint,
                payload_digest,
                payload_bytes,
                kind: EntryKind::Data,
                now,
            },
        )
    }

    /// Proposes a Joint Consensus membership transition on `leader_id`.
    pub fn propose_reconfig(
        &mut self,
        leader_id: NodeId,
        target_voters: NodeSet,
        target_learners: NodeSet,
    ) -> Result<(), SafetyViolation> {
        let now = self.node_clock(leader_id);
        self.drive_node(
            leader_id,
            Input::ProposeReconfig {
                target_voters,
                target_learners,
                now,
            },
        )
    }

    /// Executes a LeaseGuard 0-RTT read attempt on `node_id` for `key` and verifies
    /// strict linearizability against `committed_by_key`!
    pub fn check_lease_read(
        &mut self,
        id: NodeId,
        key: KeyId,
    ) -> Result<ReadAuth, SafetyViolation> {
        let now = self.node_clock(id);
        let Some(node) = self.node(id) else {
            return Ok(ReadAuth::NoLease);
        };
        let auth = authorize_read(&node.state, key, now);
        match auth {
            ReadAuth::LocalImmediate { read_index } => {
                self.stats.lease_reads_immediate += 1;
                let observed_idx = self.key_index_at_log(id, read_index, key);
                let committed_idx = self.committed_by_key.get(&key).map_or(0, |(idx, _)| *idx);
                let prev_read = self.latest_read_by_key.get(&key).copied().unwrap_or(0);
                if observed_idx < committed_idx || observed_idx < prev_read {
                    return Err(SafetyViolation::LinearizableReadViolation {
                        node: id,
                        key,
                        read_index,
                        observed_idx,
                        committed_idx: committed_idx.max(prev_read),
                    });
                }
                self.latest_read_by_key.insert(key, observed_idx);
            }
            ReadAuth::LimboBlocked { .. } => {
                self.stats.limbo_blocks += 1;
            }
            ReadAuth::NoLease => {}
        }
        Ok(auth)
    }

    fn key_index_at_log(&self, id: NodeId, upto: LogIndex, key: KeyId) -> LogIndex {
        let Some(node) = self.node(id) else {
            return 0;
        };
        let mut best: LogIndex = 0;
        let start = node.state.volatile.vol_log.anchor.index.saturating_add(1);
        for idx in start..=upto {
            if let Some(e) = node.state.volatile.vol_log.get(idx)
                && e.key_hint == key
                && e.kind == EntryKind::Data
            {
                best = idx;
            }
        }
        if best == 0
            && let Some((applied_idx, _)) = node.applied_kv.get(&key)
            && *applied_idx <= upto
        {
            best = *applied_idx;
        }
        best
    }

    /// Advances the harness by `ticks`, delivering due network/disk events and ticking all nodes.
    pub fn run_ticks(&mut self, ticks: u64) -> Result<(), SafetyViolation> {
        let end = self.now_tick.saturating_add(ticks);
        while self.now_tick < end {
            self.now_tick += 1;

            // Deliver all events scheduled at or before `now_tick`
            while let Some(Reverse(ev)) = self.events.peek() {
                if ev.deliver_tick > self.now_tick {
                    break;
                }
                let Some(Reverse(ev)) = self.events.pop() else {
                    break;
                };
                match ev.kind {
                    SimEventKind::NetDeliver { from, to, msg } => {
                        let unpaused = self
                            .node(to)
                            .is_some_and(|n| self.now_tick >= n.paused_until);
                        if !self.is_link_blocked(from, to) && unpaused {
                            let now = self.node_clock(to);
                            self.drive_node(to, Input::NetRecv { from, msg, now })?;
                        }
                    }
                    SimEventKind::PersistDone {
                        node,
                        incarnation,
                        persist_id,
                        kind,
                    } => {
                        if self
                            .node(node)
                            .is_some_and(|n| n.incarnation == incarnation)
                        {
                            let now = self.node_clock(node);
                            self.drive_node(
                                node,
                                Input::PersistAck {
                                    persist_id,
                                    kind,
                                    now,
                                },
                            )?;
                        }
                    }
                }
            }

            // Tick all unpaused nodes
            for id in 1..=(self.nodes.len() as NodeId) {
                if self
                    .node(id)
                    .is_some_and(|n| self.now_tick < n.paused_until)
                {
                    continue;
                }
                let jitter = self.rng.gen_range(25);
                let now = self.node_clock(id);
                self.drive_node(
                    id,
                    Input::Tick {
                        now,
                        retry_jitter: jitter,
                    },
                )?;
            }
        }
        Ok(())
    }

    /// Drives one `step()` on `id`, dispatches emitted `Effect`s, and checks ALL safety oracles.
    pub fn drive_node(&mut self, id: NodeId, input: Input) -> Result<(), SafetyViolation> {
        let Some(node) = self.node_mut(id) else {
            return Ok(());
        };
        let prev_role = node.state.volatile.role;
        let prev_commit = node.state.volatile.commit_index;
        let prev_faulty = node.state.persisted.log.has_any_faulty();
        let incarnation = node.incarnation;
        let extra_disk = node.slow_disk_extra_delay;

        let effects = step(&mut node.state, input);

        let new_role = node.state.volatile.role;
        let new_commit = node.state.volatile.commit_index;
        let new_faulty = node.state.persisted.log.has_any_faulty();
        let pers_last = node.state.persisted.log.last_index();

        let mut newly_committed = Vec::new();
        if new_commit > prev_commit {
            for ci in (prev_commit + 1)..=new_commit {
                if let Some(entry) = node.state.volatile.vol_log.get(ci) {
                    newly_committed.push(entry);
                }
            }
        }

        if prev_role != Role::Leader && new_role == Role::Leader {
            self.stats.elections_won += 1;
        }
        if prev_role == Role::Leader
            && new_role == Role::Follower
            && matches!(input, Input::Tick { .. })
        {
            self.stats.check_quorum_stepdowns += 1;
        }
        if prev_faulty && !new_faulty {
            self.stats.ctrl_repairs_completed += 1;
        }

        // Record newly committed entries into global ground-truth oracle
        if new_commit > prev_commit {
            if new_role == Role::Leader && new_commit > pers_last {
                self.stats.forward_before_sync_commits += 1;
            }
            for entry in newly_committed {
                self.record_committed_truth(id, entry)?;
            }
        }

        for ti in 0..effects.trace_count() {
            if let Some(rec) = effects.trace_get(ti) {
                self.trace_log.push(rec);
            }
        }

        // Dispatch effects deterministically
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
                    let delay = 1 + self.rng.gen_range(self.swarm.max_disk_delay) + extra_disk;
                    self.push_event(
                        self.now_tick + delay,
                        SimEventKind::PersistDone {
                            node: id,
                            incarnation,
                            persist_id,
                            kind: PersistAckKind::HardState { term, voted_for },
                        },
                    );
                }
                Effect::PersistWalEntry {
                    persist_id, entry, ..
                } => {
                    let delay = 1 + self.rng.gen_range(self.swarm.max_disk_delay) + extra_disk;
                    self.push_event(
                        self.now_tick + delay,
                        SimEventKind::PersistDone {
                            node: id,
                            incarnation,
                            persist_id,
                            kind: PersistAckKind::Wal {
                                durable_index: entry.index,
                                durable_term: entry.term,
                            },
                        },
                    );
                }
                Effect::PersistSnapshot { persist_id, anchor } => {
                    let delay = 1 + self.rng.gen_range(self.swarm.max_disk_delay) + extra_disk;
                    self.push_event(
                        self.now_tick + delay,
                        SimEventKind::PersistDone {
                            node: id,
                            incarnation,
                            persist_id,
                            kind: PersistAckKind::Snapshot {
                                anchor_index: anchor.index,
                            },
                        },
                    );
                    self.stats.snapshots_installed += 1;
                }
                Effect::NetSendControl { to, msg } => {
                    self.schedule_net_send(id, to, msg, true);
                }
                Effect::NetSendData { to, msg } => {
                    self.schedule_net_send(id, to, msg, false);
                }
                Effect::ApplyCommitted {
                    entry,
                    is_duplicate,
                } => {
                    self.record_applied(id, entry, is_duplicate)?;
                }
                Effect::TruncateWal { upto_index } => {
                    if upto_index > self.min_snapshot_floor {
                        self.min_snapshot_floor = upto_index;
                    }
                }
                Effect::ProposeRejected { .. } => {}
                Effect::SafeHalt { reason } => {
                    self.stats.safe_halts += 1;
                    if !self.allow_safe_halt {
                        return Err(SafetyViolation::UnexpectedHalt { node: id, reason });
                    }
                }
            }
        }

        self.check_all_invariants()
    }

    fn schedule_net_send(&mut self, from: NodeId, to: NodeId, msg: NetMsg, is_control: bool) {
        if (to as usize) == 0 || (to as usize) > self.nodes.len() {
            return;
        }
        if self.is_link_blocked(from, to) {
            return;
        }
        if self.rng.chance_pct(self.swarm.net_drop_pct) {
            return;
        }
        let max_d = if is_control {
            (self.swarm.max_net_delay / 2).max(1)
        } else {
            self.swarm.max_net_delay.max(1)
        };
        let delay = 1 + self.rng.gen_range(max_d);
        self.push_event(
            self.now_tick + delay,
            SimEventKind::NetDeliver { from, to, msg },
        );
        // Duplicate message delivery tests Raft Fig. 2 Rule 3!
        if self.rng.chance_pct(self.swarm.net_dup_pct) {
            let dup_delay = delay + 1 + self.rng.gen_range(max_d + 2);
            self.push_event(
                self.now_tick + dup_delay,
                SimEventKind::NetDeliver { from, to, msg },
            );
        }
    }

    fn push_event(&mut self, deliver_tick: u64, kind: SimEventKind) {
        let seq = self.next_seq;
        self.next_seq += 1;
        self.events.push(Reverse(SimEvent {
            deliver_tick,
            seq,
            kind,
        }));
    }

    fn record_committed_truth(
        &mut self,
        node: NodeId,
        entry: EntryMeta,
    ) -> Result<(), SafetyViolation> {
        if let Some(prev) = self.committed_truth.get(&entry.index) {
            if prev.term != entry.term || prev.entry_hash != entry.entry_hash {
                return Err(SafetyViolation::StateMachineSafety {
                    index: entry.index,
                    expected_hash: prev.entry_hash,
                    actual_hash: entry.entry_hash,
                    node,
                });
            }
        } else {
            self.committed_truth.insert(entry.index, entry);
            self.stats.commits += 1;
            if entry.kind == EntryKind::Data && entry.key_hint != 0 {
                self.committed_by_key
                    .insert(entry.key_hint, (entry.index, entry.payload_digest));
            }
            if matches!(entry.kind, EntryKind::LeaveJoint(_)) {
                self.stats.reconfigs_committed += 1;
            }
            if let EntryKind::EnterJoint(m) = entry.kind {
                // Verify no direct Voter -> None removal was admitted
                let dropped = m.voters_old.raw() & !m.voters_new.raw();
                if (dropped & !m.learners.raw()) != 0 {
                    return Err(SafetyViolation::DirectVoterRemovalAdmitted {
                        node,
                        index: entry.index,
                    });
                }
            }
        }
        Ok(())
    }

    fn record_applied(
        &mut self,
        id: NodeId,
        entry: EntryMeta,
        is_duplicate: bool,
    ) -> Result<(), SafetyViolation> {
        self.record_committed_truth(id, entry)?;
        let Some(node) = self.node_mut(id) else {
            return Ok(());
        };
        node.applied_log.insert(entry.index, entry);
        if is_duplicate {
            self.stats.duplicates_deduped += 1;
        } else {
            if entry.client_id != 0 {
                if let Some(&first_index) = node
                    .executed_client_ops
                    .get(&(entry.client_id, entry.seq_no))
                {
                    return Err(SafetyViolation::DuplicateExecution {
                        node: id,
                        client_id: entry.client_id,
                        seq_no: entry.seq_no,
                        first_index,
                        second_index: entry.index,
                    });
                }
                node.executed_client_ops
                    .insert((entry.client_id, entry.seq_no), entry.index);
            }
            if entry.kind == EntryKind::Data && entry.key_hint != 0 {
                node.applied_kv
                    .insert(entry.key_hint, (entry.index, entry.payload_digest));
            }
        }
        Ok(())
    }

    /// Runs all inside-out protocol safety assertions across the entire cluster.
    pub fn check_all_invariants(&self) -> Result<(), SafetyViolation> {
        // 1. Election Safety: at most one Leader per term
        for (i, a_node) in self.nodes.iter().enumerate() {
            let a = &a_node.state;
            if a.volatile.role != Role::Leader {
                continue;
            }
            for b_node in self.nodes.iter().skip(i + 1) {
                let b = &b_node.state;
                if b.volatile.role == Role::Leader
                    && a.volatile.staged_term == b.volatile.staged_term
                {
                    return Err(SafetyViolation::ElectionSafety {
                        term: a.volatile.staged_term,
                        a: a.cfg.self_id,
                        b: b.cfg.self_id,
                    });
                }
            }
        }

        // 2. Hash-chain continuity on every replica's durable log
        for n in &self.nodes {
            let lg = &n.state.persisted.log;
            let mut prev_hash = lg.anchor.entry_hash;
            let start = lg.anchor.index.saturating_add(1);
            let end = lg.last_index();
            for idx in start..=end {
                if lg.is_faulty(idx) {
                    if let Some(e) = lg.get(idx) {
                        prev_hash = e.entry_hash;
                    }
                    continue;
                }
                if let Some(e) = lg.get(idx) {
                    if (idx == start || !lg.is_faulty(idx - 1)) && e.parent_hash != prev_hash {
                        return Err(SafetyViolation::HashChainBroken {
                            node: n.state.cfg.self_id,
                            index: idx,
                            expected_parent: prev_hash,
                            actual_parent: e.parent_hash,
                        });
                    }
                    prev_hash = e.entry_hash;
                }
            }
        }

        // 3. CtrlNoCommittedLoss: every committed entry above min_snapshot_floor exists
        //    intact on >= 1 non-faulty replica (when total corruptions <= f).
        let f = (self.nodes.len().saturating_sub(1)) / 2;
        if self.stats.ctrl_corruptions_injected <= f as u64 {
            for (&idx, truth) in &self.committed_truth {
                if idx <= self.min_snapshot_floor {
                    continue;
                }
                let mut intact_found = false;
                for n in &self.nodes {
                    let lg = &n.state.persisted.log;
                    if idx <= lg.anchor.index {
                        intact_found = true;
                        break;
                    }
                    if !lg.is_faulty(idx)
                        && let Some(e) = lg.get(idx)
                        && e.term == truth.term
                        && e.entry_hash == truth.entry_hash
                    {
                        intact_found = true;
                        break;
                    }
                }
                if !intact_found {
                    return Err(SafetyViolation::CommittedDataLost {
                        index: idx,
                        expected_hash: truth.entry_hash,
                    });
                }
            }
        }

        Ok(())
    }

    /// Exports emitted `TraceRecord`s as totally-ordered NDJSON for `UnanimeTrace.tla`.
    pub fn export_trace_ndjson(&self) -> String {
        let mut out = String::new();
        for rec in &self.trace_log {
            out.push_str(&format!("{{\"action\":\"{}\",\"node\":{},\"arg1\":{},\"arg2\":{},\"pers_term\":{},\"vol_term\":{},\"role\":\"{}\",\"pers_log_len\":{},\"vol_log_len\":{},\"commit_index\":{}}}\n", rec.action, rec.node, rec.arg1, rec.arg2, rec.pers_term, rec.vol_term, rec.role.as_tla_str(), rec.pers_log_len, rec.vol_log_len, rec.commit_index,));
        }
        out
    }
}
