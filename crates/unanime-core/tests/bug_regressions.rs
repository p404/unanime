#![forbid(unsafe_code)]

use std::collections::{BTreeMap, VecDeque};

use unanime_core::{FailSlowConfig, NoopLiveness, UnanimeReplica};
use unanime_kernel::{
    ClockInterval, ClockMode, DedupRing, Effect, EntryKind, EntryMeta, Input, KernelConfig,
    LOG_WINDOW_CONTROL_HEADROOM, LogIndex, MAX_LOG_WINDOW, Membership, NetMsg, NodeId, NodeSet,
    PersistAckKind, PersistedState, ProposeError, Role, SnapshotAnchor,
    build_local_snapshot_anchor, crash_recover, step,
};
use unanime_net::{LaneLimits, WireEnvelope};
use unanime_storage::{
    BlockDevice, HEADER_SLOT_SIZE, SUPERBLOCK_TOTAL_BYTES, StorageError, SuperblockRecord,
    SuperblockStore, TwoRingWal,
};

#[derive(Clone)]
struct SharedMemDevice(std::sync::Arc<std::sync::Mutex<Vec<u8>>>);

impl SharedMemDevice {
    fn new(len: usize) -> Self {
        Self(std::sync::Arc::new(std::sync::Mutex::new(vec![0; len])))
    }
}

impl BlockDevice for SharedMemDevice {
    fn len(&self) -> u64 {
        match self.0.lock() {
            Ok(guard) => guard.len() as u64,
            Err(_) => 0,
        }
    }

    fn read_at(&self, offset: u64, buf: &mut [u8]) -> Result<(), StorageError> {
        let guard = self
            .0
            .lock()
            .map_err(|_| StorageError::Io(std::io::Error::other("lock")))?;
        let cap = guard.len() as u64;
        let start = usize::try_from(offset).map_err(|_| StorageError::OutOfBounds {
            offset,
            len: buf.len(),
            cap,
        })?;
        let end = start
            .checked_add(buf.len())
            .ok_or(StorageError::OutOfBounds {
                offset,
                len: buf.len(),
                cap,
            })?;
        let slice = guard.get(start..end).ok_or(StorageError::OutOfBounds {
            offset,
            len: buf.len(),
            cap,
        })?;
        buf.copy_from_slice(slice);
        Ok(())
    }

    fn write_at(&mut self, offset: u64, buf: &[u8]) -> Result<(), StorageError> {
        let mut guard = self
            .0
            .lock()
            .map_err(|_| StorageError::Io(std::io::Error::other("lock")))?;
        let cap = guard.len() as u64;
        let start = usize::try_from(offset).map_err(|_| StorageError::OutOfBounds {
            offset,
            len: buf.len(),
            cap,
        })?;
        let end = start
            .checked_add(buf.len())
            .ok_or(StorageError::OutOfBounds {
                offset,
                len: buf.len(),
                cap,
            })?;
        let slice = guard.get_mut(start..end).ok_or(StorageError::OutOfBounds {
            offset,
            len: buf.len(),
            cap,
        })?;
        slice.copy_from_slice(buf);
        Ok(())
    }

    fn sync_data(&mut self) -> Result<(), StorageError> {
        Ok(())
    }

    fn sync_parent_dir(&mut self) -> Result<(), StorageError> {
        Ok(())
    }
}

fn test_cfg(id: NodeId, max_uncommitted_bytes: u64) -> KernelConfig {
    KernelConfig {
        self_id: id,
        clock_mode: ClockMode::LocalMonotonic,
        lease_delta: 20,
        drift_epsilon: 2,
        detect_ticks: 40,
        rank_stagger_ticks: 10,
        max_uncommitted_bytes,
        max_inflight_msgs: 16,
        max_inflight_bytes: 1024 * 1024,
        liveness_fabric_enabled: false,
    }
}

struct SimNode {
    cfg: KernelConfig,
    sb_dev: SharedMemDevice,
    prep_dev: SharedMemDevice,
    hdr_dev: SharedMemDevice,
    sb: SuperblockStore<SharedMemDevice>,
    wal: TwoRingWal<SharedMemDevice, SharedMemDevice>,
    replica: UnanimeReplica<NoopLiveness>,
    counter: u64,
    app_applied: LogIndex,
    checkpoints: BTreeMap<LogIndex, u64>,
    applied_dups: BTreeMap<LogIndex, bool>,
    rejected: Vec<(u64, u64, ProposeError)>,
}

impl SimNode {
    fn new(id: NodeId, voters: NodeSet, max_uncommitted_bytes: u64, now_tick: u64) -> Self {
        let cfg = test_cfg(id, max_uncommitted_bytes);
        let sb_dev = SharedMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
        let prep_dev = SharedMemDevice::new(512 * 1024);
        // Exactly MAX_LOG_WINDOW header slots to ensure header ring never wraps live entries.
        let hdr_dev = SharedMemDevice::new(MAX_LOG_WINDOW * HEADER_SLOT_SIZE);

        let sb = match SuperblockStore::format(sb_dev.clone(), SuperblockRecord::bootstrap(voters))
        {
            Ok(s) => s,
            Err(e) => unreachable!("format superblock: {e:?}"),
        };
        let wal = TwoRingWal::new(prep_dev.clone(), hdr_dev.clone(), 1);
        let replica = match UnanimeReplica::open(
            cfg,
            PersistedState::bootstrap(voters),
            BTreeMap::new(),
            NoopLiveness,
            LaneLimits::default(),
            FailSlowConfig::default(),
            ClockInterval::exact(now_tick),
        ) {
            Ok(r) => r,
            Err(e) => unreachable!("open replica: {e:?}"),
        };

        Self {
            cfg,
            sb_dev,
            prep_dev,
            hdr_dev,
            sb,
            wal,
            replica,
            counter: 0,
            app_applied: 0,
            checkpoints: BTreeMap::new(),
            applied_dups: BTreeMap::new(),
            rejected: Vec::new(),
        }
    }

    fn restart(&mut self, boot_tick: u64) {
        let (sb, _plan) = match SuperblockStore::open(self.sb_dev.clone()) {
            Ok(v) => v,
            Err(e) => unreachable!("reopen superblock: {e:?}"),
        };
        let rec = sb.current();
        let mut wal = TwoRingWal::new(self.prep_dev.clone(), self.hdr_dev.clone(), rec.segment_gen);
        let report = match wal.recover(rec.snapshot_anchor, 16, boot_tick) {
            Ok(r) => r,
            Err(e) => unreachable!("recover WAL: {e:?}"),
        };
        assert!(
            report.faulty_indices.is_empty(),
            "unexpected faulty indices on clean restart: {:?}",
            report.faulty_indices
        );
        let persisted = PersistedState {
            term: rec.term,
            voted_for: rec.voted_for,
            log: report.log,
            fortified_lead: rec.fortified_lead,
            fortified_lead_epoch: rec.fortified_lead_epoch,
            dedup: rec.snapshot_anchor.dedup_ring,
        };
        let replica = match UnanimeReplica::open(
            self.cfg,
            persisted,
            report.payloads,
            NoopLiveness,
            LaneLimits::default(),
            FailSlowConfig::default(),
            ClockInterval::exact(boot_tick),
        ) {
            Ok(r) => r,
            Err(e) => unreachable!("reopen replica: {e:?}"),
        };
        self.sb = sb;
        self.wal = wal;
        self.replica = replica;
        let snap_idx = rec.snapshot_anchor.index;
        self.app_applied = snap_idx;
        self.counter = if snap_idx == 0 {
            0
        } else {
            self.checkpoints.get(&snap_idx).copied().unwrap_or(0)
        };
    }

    fn drain_ready(&mut self, now_tick: u64, net: &mut VecDeque<WireEnvelope>) {
        let now = ClockInterval::exact(now_tick);
        loop {
            let work = self.replica.take_ready();
            if work.is_empty() {
                break;
            }
            assert!(
                work.safe_halt.is_none(),
                "unexpected SafeHalt on node {}: {:?}",
                self.cfg.self_id,
                work.safe_halt
            );

            for (pid, term, voted_for) in work.persist_hard_states {
                let mut next = self.sb.current().next_update();
                next.term = term;
                next.voted_for = voted_for;
                if let Err(e) = self.sb.commit_update(next) {
                    unreachable!("commit hard state failed: {e:?}");
                }
                self.replica.step_persist_ack(
                    pid,
                    PersistAckKind::HardState { term, voted_for },
                    now,
                );
            }

            if let Some(keep_upto) = work.truncate_wal_suffix_above
                && let Err(e) = self.wal.truncate_suffix_above(keep_upto)
            {
                unreachable!("truncate suffix failed: {e:?}");
            }

            for (pid, entry, body, truncate_suffix) in work.persist_wal {
                if let Err(e) =
                    self.wal
                        .append_and_sync_with_truncate(entry, &body, truncate_suffix)
                {
                    unreachable!("wal append failed: {e:?}");
                }
                self.replica.step_persist_ack(
                    pid,
                    PersistAckKind::Wal {
                        durable_index: entry.index,
                        durable_term: entry.term,
                    },
                    now,
                );
            }

            for (pid, anchor) in work.persist_snapshots {
                let mut next = self.sb.current().next_update();
                next.snapshot_anchor = anchor;
                if let Err(e) = self.sb.commit_update(next) {
                    unreachable!("commit snapshot failed: {e:?}");
                }
                self.replica.step_persist_ack(
                    pid,
                    PersistAckKind::Snapshot {
                        anchor_index: anchor.index,
                    },
                    now,
                );
            }

            if let Some(upto) = work.truncate_wal_upto
                && let Ok(new_gen) = self.wal.recycle_upto(upto)
            {
                let mut next = self.sb.current().next_update();
                next.segment_gen = new_gen;
                let _ = self.sb.commit_update(next);
            }

            for (entry, _body, is_duplicate) in work.applies {
                self.applied_dups.insert(entry.index, is_duplicate);
                if entry.kind == EntryKind::Data && !is_duplicate {
                    self.counter += 1;
                }
                self.app_applied = entry.index;
                self.checkpoints.insert(entry.index, self.counter);
            }

            for rej in work.rejected_proposals {
                self.rejected.push(rej);
            }

            for env in work.sends {
                net.push_back(env);
            }
        }
    }

    fn checkpoint_at(&mut self, upto_index: LogIndex, now_tick: u64) -> SnapshotAnchor {
        let counter_val = self.checkpoints.get(&upto_index).copied().unwrap_or(0);
        let anchor = match self
            .replica
            .build_local_snapshot_anchor(upto_index, u128::from(counter_val))
        {
            Some(a) => a,
            None => unreachable!("build_local_snapshot_anchor({upto_index}) returned None"),
        };
        let mut next = self.sb.current().next_update();
        next.snapshot_anchor = anchor;
        if let Err(e) = self.sb.commit_update(next) {
            unreachable!("commit checkpoint superblock failed: {e:?}");
        }
        self.replica.complete_local_compaction(
            upto_index,
            u128::from(counter_val),
            ClockInterval::exact(now_tick),
        );
        anchor
    }
}

struct SimCluster {
    nodes: BTreeMap<NodeId, SimNode>,
    net: VecDeque<WireEnvelope>,
    now_tick: u64,
}

impl SimCluster {
    fn new(max_uncommitted_bytes: u64) -> Self {
        let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
        let mut nodes = BTreeMap::new();
        for id in [1, 2, 3] {
            nodes.insert(id, SimNode::new(id, voters, max_uncommitted_bytes, 0));
        }
        Self {
            nodes,
            net: VecDeque::new(),
            now_tick: 0,
        }
    }

    fn step_ticks(&mut self, count: u64, step_size: u64) {
        for _ in 0..count {
            self.now_tick += step_size;
            let now = ClockInterval::exact(self.now_tick);
            for node in self.nodes.values_mut() {
                let _ = node.replica.tick(now, 0, self.now_tick);
                node.drain_ready(self.now_tick, &mut self.net);
            }
            self.deliver_all();
        }
    }

    fn deliver_all(&mut self) {
        let mut guard = 0usize;
        while let Some(env) = self.net.pop_front() {
            guard += 1;
            assert!(guard < 20_000, "network delivery loop did not converge");
            if let Some(node) = self.nodes.get_mut(&env.to) {
                node.replica.step_wire(
                    env,
                    ClockInterval::exact(self.now_tick),
                    self.now_tick,
                    100,
                );
                node.drain_ready(self.now_tick, &mut self.net);
            }
        }
    }

    fn leader_id(&self) -> Option<NodeId> {
        self.nodes
            .iter()
            .find(|(_, n)| n.replica.role() == Role::Leader)
            .map(|(&id, _)| id)
    }

    fn elect_leader(&mut self) -> NodeId {
        for _ in 0..200 {
            if let Some(id) = self.leader_id() {
                return id;
            }
            self.step_ticks(1, 5);
        }
        unreachable!("cluster failed to elect a leader")
    }

    fn propose_and_commit(&mut self, client_id: u64, seq_no: u64, payload: Vec<u8>) -> LogIndex {
        let leader = self.elect_leader();
        let now = ClockInterval::exact(self.now_tick);
        let idx = {
            let Some(node) = self.nodes.get_mut(&leader) else {
                unreachable!("missing leader");
            };
            let Some(idx) = node.replica.propose(client_id, seq_no, 1, payload, now) else {
                unreachable!("proposal ({client_id}, {seq_no}) unexpectedly rejected");
            };
            node.drain_ready(self.now_tick, &mut self.net);
            idx
        };
        self.deliver_all();
        for _ in 0..40 {
            if self.nodes.values().all(|n| n.app_applied >= idx) {
                return idx;
            }
            self.step_ticks(1, 5);
        }
        unreachable!("entry {idx} did not apply on all replicas")
    }

    fn restart_all(&mut self) {
        self.net.clear();
        self.now_tick += 50;
        let boot = self.now_tick;
        for node in self.nodes.values_mut() {
            node.restart(boot);
        }
    }
}

/// Regression test for Bug 1:
/// When saving a checkpoint at entry 64 after newer writes (65..=80) have already
/// evicted earlier retry records from `state.volatile.dedup`, the checkpoint anchor
/// must still contain the exact dedup ring as of entry 64 so crash-restart replay
/// does not double-apply an already-applied retried operation.
#[test]
fn checkpoint_dedup_ring_survives_newer_evictions() {
    let mut cluster = SimCluster::new(8 * 1024 * 1024);
    let _leader = cluster.elect_leader();

    for seq in 1..=32u64 {
        let idx = cluster.propose_and_commit(1, seq, b"inc".to_vec());
        assert_eq!(idx, seq);
    }
    let tick = cluster.now_tick;
    for node in cluster.nodes.values_mut() {
        let _ = node.checkpoint_at(32, tick);
        node.drain_ready(tick, &mut cluster.net);
    }
    cluster.deliver_all();

    for seq in 33..=64u64 {
        let idx = cluster.propose_and_commit(1, seq, b"inc".to_vec());
        assert_eq!(idx, seq);
    }
    let retry_idx = cluster.propose_and_commit(1, 10, b"inc".to_vec());
    assert_eq!(retry_idx, 65);

    for seq in 66..=80u64 {
        let idx = cluster.propose_and_commit(1, seq, b"inc".to_vec());
        assert_eq!(idx, seq);
    }

    for node in cluster.nodes.values() {
        assert_eq!(node.app_applied, 80);
        assert_eq!(node.applied_dups.get(&65), Some(&true));
        assert_eq!(node.counter, 79);
        assert_eq!(
            node.replica.kernel_state().volatile.dedup.lookup(1, 10),
            None
        );
    }

    let tick = cluster.now_tick;
    let anchor_64 = {
        let Some(node2) = cluster.nodes.get_mut(&2) else {
            unreachable!("missing node 2");
        };
        let a = node2.checkpoint_at(64, tick);
        node2.drain_ready(tick, &mut cluster.net);
        a
    };
    assert_eq!(anchor_64.dedup_ring.lookup(1, 10), Some(10));
    {
        let Some(node2) = cluster.nodes.get(&2) else {
            unreachable!("missing node 2");
        };
        assert_eq!(
            node2
                .replica
                .kernel_state()
                .persisted
                .log
                .anchor
                .dedup_ring
                .lookup(1, 10),
            Some(10)
        );
    }

    cluster.now_tick += 50;
    let boot = cluster.now_tick;
    if let Some(node2) = cluster.nodes.get_mut(&2) {
        node2.applied_dups.clear();
        node2.restart(boot);
        assert_eq!(node2.counter, 64);
        assert_eq!(node2.app_applied, 64);
    }
    cluster.step_ticks(30, 5);

    let Some(node1) = cluster.nodes.get(&1) else {
        unreachable!("missing node 1");
    };
    let Some(node2) = cluster.nodes.get(&2) else {
        unreachable!("missing node 2");
    };
    assert_eq!(node2.app_applied, 80);
    assert_eq!(node2.applied_dups.get(&65), Some(&true));
    assert_eq!(node2.counter, node1.counter);
}

/// Regression test for the async compaction ack race:
/// `build_local_snapshot_anchor(64)` runs at `applied_index == 64`, newer entries 65..=80
/// apply while snapshot I/O is in flight, and `complete_local_compaction(64)` runs later.
#[test]
fn compaction_ack_after_newer_applies_keeps_exact_dedup_ring() {
    let mut cluster = SimCluster::new(8 * 1024 * 1024);
    let _leader = cluster.elect_leader();

    for seq in 1..=32u64 {
        cluster.propose_and_commit(1, seq, b"inc".to_vec());
    }
    let tick = cluster.now_tick;
    for node in cluster.nodes.values_mut() {
        let _ = node.checkpoint_at(32, tick);
        node.drain_ready(tick, &mut cluster.net);
    }
    cluster.deliver_all();

    for seq in 33..=64u64 {
        cluster.propose_and_commit(1, seq, b"inc".to_vec());
    }

    let pre_eviction_anchor = {
        let Some(node2) = cluster.nodes.get_mut(&2) else {
            unreachable!("missing node 2");
        };
        let Some(a) = node2.replica.build_local_snapshot_anchor(64, 64) else {
            unreachable!("anchor at 64 must build");
        };
        let mut next = node2.sb.current().next_update();
        next.snapshot_anchor = a;
        if let Err(e) = node2.sb.commit_update(next) {
            unreachable!("commit sb failed: {e:?}");
        }
        a
    };

    cluster.propose_and_commit(1, 10, b"inc".to_vec());
    for seq in 66..=80u64 {
        cluster.propose_and_commit(1, seq, b"inc".to_vec());
    }

    let now = ClockInterval::exact(cluster.now_tick);
    if let Some(node2) = cluster.nodes.get_mut(&2) {
        let expected_live_dedup = node2.replica.kernel_state().volatile.dedup;
        node2.replica.complete_local_compaction(64, 64, now);
        node2.drain_ready(cluster.now_tick, &mut cluster.net);
        let st = node2.replica.kernel_state();
        assert_eq!(
            st.persisted.log.anchor.dedup_ring,
            pre_eviction_anchor.dedup_ring
        );
        assert_eq!(st.persisted.dedup, pre_eviction_anchor.dedup_ring);
        assert_eq!(st.volatile.dedup, expected_live_dedup);
    }
}

/// Regression test for Bug 2 (single restart at full client window).
#[test]
fn restart_at_full_client_window_unblocks_via_propose() {
    let mut cluster = SimCluster::new(8 * 1024 * 1024);
    let leader = cluster.elect_leader();
    let expected_client_cap = (MAX_LOG_WINDOW - LOG_WINDOW_CONTROL_HEADROOM) as u64;

    for seq in 1..=expected_client_cap {
        let idx = cluster.propose_and_commit(1, seq, b"w".to_vec());
        assert_eq!(idx, seq);
    }

    {
        let now = ClockInterval::exact(cluster.now_tick);
        let Some(node) = cluster.nodes.get_mut(&leader) else {
            unreachable!("missing leader");
        };
        node.rejected.clear();
        assert!(
            node.replica
                .propose(1, 999, 1, b"overflow".to_vec(), now)
                .is_none()
        );
        node.drain_ready(cluster.now_tick, &mut cluster.net);
        assert!(
            node.rejected
                .iter()
                .any(|&(c, s, r)| c == 1 && s == 999 && r == ProposeError::Backpressure)
        );
    }

    cluster.restart_all();
    let new_leader = cluster.elect_leader();
    cluster.step_ticks(10, 5);
    let barrier_idx = cluster.propose_and_commit(1, 1000, b"barrier".to_vec());
    assert_eq!(barrier_idx, expected_client_cap + 1);

    {
        let now = ClockInterval::exact(cluster.now_tick);
        let Some(node) = cluster.nodes.get_mut(&new_leader) else {
            unreachable!("missing new leader");
        };
        node.rejected.clear();
        assert!(
            node.replica
                .propose(1, 1001, 1, b"second".to_vec(), now)
                .is_none()
        );
        node.drain_ready(cluster.now_tick, &mut cluster.net);
        assert!(
            node.rejected
                .iter()
                .any(|&(c, s, r)| c == 1 && s == 1001 && r == ProposeError::Backpressure)
        );
    }

    let tick = cluster.now_tick;
    for node in cluster.nodes.values_mut() {
        let _ = node.checkpoint_at(barrier_idx, tick);
        node.drain_ready(tick, &mut cluster.net);
        assert_eq!(node.replica.kernel_state().persisted.log.window_len(), 0);
    }
    let next_idx = cluster.propose_and_commit(1, 1002, b"after-compact".to_vec());
    assert_eq!(next_idx, barrier_idx + 1);
}

/// Regression test for Bug 2 (repeated crash-restarts without compaction).
#[test]
fn repeated_restarts_at_full_window_without_compaction_recover() {
    let mut cluster = SimCluster::new(8 * 1024 * 1024);
    let _leader = cluster.elect_leader();
    let client_cap = (MAX_LOG_WINDOW - LOG_WINDOW_CONTROL_HEADROOM) as u64;

    for seq in 1..=client_cap {
        cluster.propose_and_commit(1, seq, b"w".to_vec());
    }

    let mut expected_last = client_cap;
    for round in 0..6u64 {
        cluster.restart_all();
        let leader = cluster.elect_leader();
        let now = ClockInterval::exact(cluster.now_tick);
        let idx = {
            let Some(node) = cluster.nodes.get_mut(&leader) else {
                unreachable!("missing leader");
            };
            let idx_opt = if round % 2 == 0 {
                node.replica.propose_noop(now)
            } else {
                node.replica.propose(2, round + 1, 1, b"r".to_vec(), now)
            };
            let Some(idx) = idx_opt else {
                unreachable!("round {round} term barrier should be admitted");
            };
            node.drain_ready(cluster.now_tick, &mut cluster.net);
            idx
        };
        expected_last += 1;
        assert_eq!(idx, expected_last);
        cluster.step_ticks(10, 5);
    }

    cluster.restart_all();
    let final_leader = cluster.elect_leader();
    cluster.step_ticks(10, 5);
    let final_idx = {
        let now = ClockInterval::exact(cluster.now_tick);
        let Some(node) = cluster.nodes.get_mut(&final_leader) else {
            unreachable!("missing final leader");
        };
        let Some(idx) = node.replica.propose_noop(now) else {
            unreachable!("final NoOp barrier should be admitted");
        };
        node.drain_ready(cluster.now_tick, &mut cluster.net);
        idx
    };
    expected_last += 1;
    assert_eq!(final_idx, expected_last);
    cluster.deliver_all();
    for _ in 0..40 {
        if cluster.nodes.values().all(|n| n.app_applied >= final_idx) {
            break;
        }
        cluster.step_ticks(1, 5);
    }
    for node in cluster.nodes.values() {
        assert_eq!(node.app_applied, final_idx);
    }

    let tick = cluster.now_tick;
    for node in cluster.nodes.values_mut() {
        let _ = node.checkpoint_at(final_idx, tick);
        node.drain_ready(tick, &mut cluster.net);
        assert_eq!(node.replica.kernel_state().persisted.log.window_len(), 0);
    }
    let post_idx = cluster.propose_and_commit(1, 5000, b"ok".to_vec());
    assert_eq!(post_idx, final_idx + 1);
}

/// Regression test for restart deadlock caused by `max_uncommitted_bytes`.
#[test]
fn restart_unblocks_when_prior_term_payloads_exceed_max_uncommitted_bytes() {
    let mut cluster = SimCluster::new(64);
    let _leader = cluster.elect_leader();

    for seq in 1..=8u64 {
        let idx = cluster.propose_and_commit(1, seq, vec![b'x'; 32]);
        assert_eq!(idx, seq);
    }

    cluster.restart_all();
    let new_leader = cluster.elect_leader();
    cluster.step_ticks(10, 5);

    {
        let now = ClockInterval::exact(cluster.now_tick);
        let Some(node) = cluster.nodes.get_mut(&new_leader) else {
            unreachable!("missing new leader");
        };
        node.rejected.clear();
        assert!(
            node.replica
                .propose(1, 999, 1, vec![b'z'; 128], now)
                .is_none()
        );
        node.drain_ready(cluster.now_tick, &mut cluster.net);
        assert!(
            node.rejected
                .iter()
                .any(|&(c, s, r)| c == 1 && s == 999 && r == ProposeError::Backpressure)
        );
    }

    let idx = cluster.propose_and_commit(1, 9, vec![b'y'; 32]);
    assert_eq!(idx, 9);
    for node in cluster.nodes.values() {
        assert_eq!(node.app_applied, 9);
    }
}

/// Regression test: `EnterJoint` at the client cap still leaves room for `AutoLeave`.
#[test]
fn enter_joint_auto_leave_succeeds_at_client_window_cap() {
    let mut cluster = SimCluster::new(8 * 1024 * 1024);
    let leader = cluster.elect_leader();
    let client_cap = (MAX_LOG_WINDOW - LOG_WINDOW_CONTROL_HEADROOM) as u64;

    for seq in 1..client_cap {
        cluster.propose_and_commit(1, seq, b"w".to_vec());
    }

    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let learners = NodeSet::EMPTY.insert(4);
    {
        let now = ClockInterval::exact(cluster.now_tick);
        let Some(node) = cluster.nodes.get_mut(&leader) else {
            unreachable!("missing leader");
        };
        node.replica.propose_reconfig(voters, learners, now);
        node.drain_ready(cluster.now_tick, &mut cluster.net);
    }
    cluster.deliver_all();
    cluster.step_ticks(30, 5);

    let expected_leave_idx = client_cap + 1;
    for node in cluster.nodes.values() {
        assert!(node.app_applied >= expected_leave_idx);
        let m = node
            .replica
            .kernel_state()
            .persisted
            .log
            .latest_membership();
        assert!(!m.is_joint());
        assert!(m.learners.contains(4));
    }
}

/// Regression test: follower with full 64-slot window advances `commit_index` from verified `prev_idx`.
#[test]
fn window_full_follower_advances_commit_from_verified_prefix() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let mut persisted = PersistedState::bootstrap(voters);
    let mut prev_hash = 0u128;
    for idx in 1..=(MAX_LOG_WINDOW as u64) {
        let entry_hash = EntryMeta::compute_full_hash(
            idx,
            1,
            prev_hash,
            0,
            0,
            ClockInterval::exact(idx),
            0,
            1,
            idx,
            EntryKind::Data,
        );
        let meta = EntryMeta {
            index: idx,
            term: 1,
            parent_hash: prev_hash,
            entry_hash,
            payload_digest: 0,
            payload_bytes: 0,
            ts: ClockInterval::exact(idx),
            key_hint: 0,
            client_id: 1,
            seq_no: idx,
            kind: EntryKind::Data,
        };
        assert!(persisted.log.push_new(meta, idx).is_ok());
        prev_hash = entry_hash;
    }
    persisted.term = 2;

    let mut follower = crash_recover(
        test_cfg(2, 8 * 1024 * 1024),
        persisted,
        ClockInterval::exact(100),
    );
    assert_eq!(follower.volatile.commit_index, 0);

    let e65_hash = EntryMeta::compute_full_hash(
        65,
        2,
        prev_hash,
        0,
        0,
        ClockInterval::exact(101),
        0,
        1,
        65,
        EntryKind::Data,
    );
    let e65 = EntryMeta {
        index: 65,
        term: 2,
        parent_hash: prev_hash,
        entry_hash: e65_hash,
        payload_digest: 0,
        payload_bytes: 0,
        ts: ClockInterval::exact(101),
        key_hint: 0,
        client_id: 1,
        seq_no: 65,
        kind: EntryKind::Data,
    };

    let _ = step(
        &mut follower,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 2,
                prev_idx: 64,
                prev_term: 1,
                prev_hash,
                entry: Some(e65),
                leader_commit: 65,
            },
            now: ClockInterval::exact(101),
        },
    );

    assert_eq!(follower.volatile.commit_index, 64);
    for t in 102..110 {
        let _ = step(
            &mut follower,
            Input::Tick {
                now: ClockInterval::exact(t),
                retry_jitter: 0,
            },
        );
    }
    assert_eq!(follower.volatile.applied_index, 64);
    let anchor = build_local_snapshot_anchor(&follower, 64);
    assert!(anchor.is_some());
    if let Some(a) = anchor {
        assert_eq!(a.dedup_ring.len(), 64);
        assert_eq!(a.dedup_ring.lookup(1, 1), Some(1));
        assert_eq!(a.dedup_ring.lookup(1, 64), Some(64));
    }
}

/// Direct kernel test for `build_local_snapshot_anchor` exact dedup replay.
#[test]
fn build_local_snapshot_anchor_replays_exact_dedup_ring_direct_kernel() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let mut persisted = PersistedState::bootstrap(voters);
    let mut base_dedup = DedupRing::new();
    for seq in 1..=20u64 {
        base_dedup.record(1, seq, seq);
    }
    persisted.log.anchor = SnapshotAnchor {
        index: 20,
        term: 1,
        entry_hash: 20,
        parent_hash: 19,
        state_checksum: 0,
        last_included_ts: ClockInterval::exact(20),
        max_compacted_ts_latest: 20,
        membership: Membership::simple(voters),
        dedup_ring: base_dedup,
    };
    let mut prev_hash = 20u128;
    for idx in 21..=80u64 {
        let seq = if idx == 65 { 10 } else { idx };
        let entry_hash = EntryMeta::compute_full_hash(
            idx,
            1,
            prev_hash,
            0,
            0,
            ClockInterval::exact(idx),
            0,
            1,
            seq,
            EntryKind::Data,
        );
        let meta = EntryMeta {
            index: idx,
            term: 1,
            parent_hash: prev_hash,
            entry_hash,
            payload_digest: 0,
            payload_bytes: 0,
            ts: ClockInterval::exact(idx),
            key_hint: 0,
            client_id: 1,
            seq_no: seq,
            kind: EntryKind::Data,
        };
        assert!(persisted.log.push_new(meta, idx).is_ok());
        prev_hash = entry_hash;
    }

    let mut state = crash_recover(
        test_cfg(1, 8 * 1024 * 1024),
        persisted,
        ClockInterval::exact(100),
    );
    state.volatile.commit_index = 80;
    for t in 101..106 {
        let _ = step(
            &mut state,
            Input::Tick {
                now: ClockInterval::exact(t),
                retry_jitter: 0,
            },
        );
    }
    assert_eq!(state.volatile.applied_index, 80);
    assert_eq!(state.volatile.dedup.lookup(1, 10), None);
    let Some(anchor_64) = build_local_snapshot_anchor(&state, 64) else {
        unreachable!("anchor at 64 must succeed");
    };
    assert_eq!(anchor_64.dedup_ring.len(), 64);
    assert_eq!(anchor_64.dedup_ring.lookup(1, 1), Some(1));
    assert_eq!(anchor_64.dedup_ring.lookup(1, 10), Some(10));
    assert_eq!(anchor_64.dedup_ring.lookup(1, 64), Some(64));
    assert_eq!(anchor_64.dedup_ring.lookup(1, 66), None);
}

/// Regression test for asymmetric compaction + compacted leader restart streaming 57..=63
/// followed by leader loss and follower restart:
/// 1. Commit 1..=56, compact ONLY leader A to 32.
/// 2. A appends 57..=63 locally (rejected by uncompacted B/C).
/// 3. Restart & re-elect A (with `leader_commit >= 32 > B/C.anchor = 0`), A appends NoOp@64
///    and attempts to stream historical 57..=63 + 64 to B/C.
/// 4. Because `leader_commit > anchor.index`, uncompacted B/C MUST NOT fill slots 57..=64
///    before compacting.
/// 5. Lose A and restart B/C: both still have 8 reserved headroom slots free, elect a new
///    leader, append a barrier, commit 1..=57, and compact cleanly.
#[test]
fn asymmetric_compaction_and_restarted_leader_streaming_does_not_deadlock() {
    let mut cluster = SimCluster::new(8 * 1024 * 1024);
    let leader_a = cluster.elect_leader();
    let followers: Vec<NodeId> = [1, 2, 3].into_iter().filter(|&id| id != leader_a).collect();

    for seq in 1..=32u64 {
        cluster.propose_and_commit(1, seq, b"w".to_vec());
    }

    // Compact ONLY leader A at 32; followers B and C remain at anchor 0.
    let tick = cluster.now_tick;
    if let Some(a) = cluster.nodes.get_mut(&leader_a) {
        let _ = a.checkpoint_at(32, tick);
        a.drain_ready(tick, &mut cluster.net);
        assert_eq!(a.replica.kernel_state().persisted.log.anchor.index, 32);
    }
    cluster.deliver_all();

    let client_cap = (MAX_LOG_WINDOW - LOG_WINDOW_CONTROL_HEADROOM) as u64;
    for seq in 33..=client_cap {
        let idx = cluster.propose_and_commit(1, seq, b"w".to_vec());
        assert_eq!(idx, seq);
    }

    // Leader A appends 57..=63 in term 1; uncompacted followers reject them.
    for seq in (client_cap + 1)..=(MAX_LOG_WINDOW as u64 - 1) {
        let now = ClockInterval::exact(cluster.now_tick);
        if let Some(a) = cluster.nodes.get_mut(&leader_a) {
            let _ = a.replica.propose(1, seq, 1, b"extra".to_vec(), now);
            a.drain_ready(cluster.now_tick, &mut cluster.net);
        }
        cluster.step_ticks(2, 5);
    }

    // Restart ALL nodes — A has the longest log (63) and wins re-election in term 2
    // with `commit_index = 32 > B/C.anchor = 0`. A appends NoOp@64 and streams to B/C.
    cluster.restart_all();
    let reelected = cluster.elect_leader();
    assert_eq!(reelected, leader_a);
    {
        let now = ClockInterval::exact(cluster.now_tick);
        if let Some(a) = cluster.nodes.get_mut(&leader_a) {
            let _ = a.replica.propose_noop(now);
            a.drain_ready(cluster.now_tick, &mut cluster.net);
        }
    }
    cluster.step_ticks(20, 5);

    // Uncompacted followers MUST NOT have filled slots 57..=64 while leader_commit >= 32 > 0!
    for &fid in &followers {
        let Some(f) = cluster.nodes.get(&fid) else {
            unreachable!("missing follower");
        };
        assert_eq!(f.replica.kernel_state().persisted.log.anchor.index, 0);
        assert_eq!(
            f.replica.kernel_state().persisted.log.window_len(),
            MAX_LOG_WINDOW - LOG_WINDOW_CONTROL_HEADROOM,
            "uncompacted follower {fid} must refuse historical streaming when compaction progress exists"
        );
    }

    // Lose leader A completely and restart only the two uncompacted followers B & C.
    cluster.nodes.remove(&leader_a);
    cluster.restart_all();

    let new_leader = cluster.elect_leader();
    cluster.step_ticks(10, 5);
    let barrier_idx = {
        let now = ClockInterval::exact(cluster.now_tick);
        let Some(node) = cluster.nodes.get_mut(&new_leader) else {
            unreachable!("missing new leader");
        };
        let Some(idx) = node.replica.propose_noop(now) else {
            unreachable!("term barrier on restarted follower must succeed");
        };
        node.drain_ready(cluster.now_tick, &mut cluster.net);
        idx
    };
    assert_eq!(barrier_idx, client_cap + 1);
    cluster.deliver_all();
    for _ in 0..40 {
        if cluster.nodes.values().all(|n| n.app_applied >= barrier_idx) {
            break;
        }
        cluster.step_ticks(1, 5);
    }
    for node in cluster.nodes.values() {
        assert_eq!(node.app_applied, barrier_idx);
    }

    let tick = cluster.now_tick;
    for node in cluster.nodes.values_mut() {
        let _ = node.checkpoint_at(barrier_idx, tick);
        node.drain_ready(tick, &mut cluster.net);
        assert_eq!(node.replica.kernel_state().persisted.log.window_len(), 0);
    }
    let next_idx = cluster.propose_and_commit(1, 7000, b"resumed".to_vec());
    assert_eq!(next_idx, barrier_idx + 1);
}

/// Regression test for historical catch-up with NO committed prefix above anchor:
/// Node B holds `1..=57@T1`, Node C holds `1..=56@T1`, `commit_index = 0` on both.
/// After restarting B + C, B wins election, appends barrier `58`, and replicates
/// historical `57@T1` + barrier `58` to C so both commit `1..=58`.
#[test]
fn historical_catchup_after_conflict_replacement_does_not_deadlock() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let client_cap = (MAX_LOG_WINDOW - LOG_WINDOW_CONTROL_HEADROOM) as u64;

    let mut base_entries = Vec::new();
    let mut prev_hash = 0u128;
    for idx in 1..=(client_cap + 1) {
        let entry_hash = EntryMeta::compute_full_hash(
            idx,
            1,
            prev_hash,
            0,
            0,
            ClockInterval::exact(idx),
            0,
            1,
            idx,
            EntryKind::Data,
        );
        let meta = EntryMeta {
            index: idx,
            term: 1,
            parent_hash: prev_hash,
            entry_hash,
            payload_digest: 0,
            payload_bytes: 0,
            ts: ClockInterval::exact(idx),
            key_hint: 0,
            client_id: 1,
            seq_no: idx,
            kind: EntryKind::Data,
        };
        base_entries.push(meta);
        prev_hash = entry_hash;
    }

    let mut persisted_b = PersistedState::bootstrap(voters);
    persisted_b.term = 3;
    for &meta in &base_entries {
        assert!(persisted_b.log.push_new(meta, meta.index).is_ok());
    }
    let mut persisted_c = PersistedState::bootstrap(voters);
    persisted_c.term = 3;
    for &meta in base_entries.iter().take(client_cap as usize) {
        assert!(persisted_c.log.push_new(meta, meta.index).is_ok());
    }

    let mut cluster = SimCluster {
        nodes: BTreeMap::new(),
        net: VecDeque::new(),
        now_tick: 200,
    };

    for (id, persisted) in [(2u16, persisted_b), (3u16, persisted_c)] {
        let cfg = test_cfg(id, 8 * 1024 * 1024);
        let sb_dev = SharedMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
        let prep_dev = SharedMemDevice::new(512 * 1024);
        let hdr_dev = SharedMemDevice::new(MAX_LOG_WINDOW * HEADER_SLOT_SIZE);
        let mut init_rec = SuperblockRecord::bootstrap(voters);
        init_rec.term = persisted.term;
        let sb = match SuperblockStore::format(sb_dev.clone(), init_rec) {
            Ok(s) => s,
            Err(e) => unreachable!("format sb: {e:?}"),
        };
        let mut wal = TwoRingWal::new(prep_dev.clone(), hdr_dev.clone(), 1);
        for idx in 1..=persisted.log.last_index() {
            if let Some(entry) = persisted.log.get(idx)
                && let Err(e) = wal.append_and_sync_with_truncate(entry, &[], false)
            {
                unreachable!("seed wal: {e:?}");
            }
        }
        let replica = match UnanimeReplica::open(
            cfg,
            persisted,
            BTreeMap::new(),
            NoopLiveness,
            LaneLimits::default(),
            FailSlowConfig::default(),
            ClockInterval::exact(200),
        ) {
            Ok(r) => r,
            Err(e) => unreachable!("open replica: {e:?}"),
        };
        cluster.nodes.insert(
            id,
            SimNode {
                cfg,
                sb_dev,
                prep_dev,
                hdr_dev,
                sb,
                wal,
                replica,
                counter: 0,
                app_applied: 0,
                checkpoints: BTreeMap::new(),
                applied_dups: BTreeMap::new(),
                rejected: Vec::new(),
            },
        );
    }

    let leader = cluster.elect_leader();
    assert_eq!(leader, 2);
    cluster.step_ticks(15, 5);

    let barrier_idx = {
        let now = ClockInterval::exact(cluster.now_tick);
        let Some(node2) = cluster.nodes.get_mut(&2) else {
            unreachable!("missing node 2");
        };
        let Some(idx) = node2.replica.propose_noop(now) else {
            unreachable!("NoOp barrier at 58 must be admitted");
        };
        node2.drain_ready(cluster.now_tick, &mut cluster.net);
        idx
    };
    assert_eq!(barrier_idx, client_cap + 2);

    cluster.deliver_all();
    for _ in 0..50 {
        if cluster.nodes.values().all(|n| n.app_applied >= barrier_idx) {
            break;
        }
        cluster.step_ticks(1, 5);
    }
    for node in cluster.nodes.values() {
        assert_eq!(node.app_applied, barrier_idx);
    }
}

/// Regression test: stale inbound `InstallSnapshot` ack after local compaction preserves dedup.
#[test]
fn stale_inbound_snapshot_ack_after_local_compaction_preserves_dedup() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let mut persisted = PersistedState::bootstrap(voters);
    let mut prev_hash = 0u128;
    for idx in 1..=20u64 {
        let entry_hash = EntryMeta::compute_full_hash(
            idx,
            1,
            prev_hash,
            0,
            0,
            ClockInterval::exact(idx),
            0,
            1,
            idx,
            EntryKind::Data,
        );
        let meta = EntryMeta {
            index: idx,
            term: 1,
            parent_hash: prev_hash,
            entry_hash,
            payload_digest: 0,
            payload_bytes: 0,
            ts: ClockInterval::exact(idx),
            key_hint: 0,
            client_id: 1,
            seq_no: idx,
            kind: EntryKind::Data,
        };
        assert!(persisted.log.push_new(meta, idx).is_ok());
        prev_hash = entry_hash;
    }
    persisted.term = 1;

    let mut follower = crash_recover(
        test_cfg(2, 8 * 1024 * 1024),
        persisted,
        ClockInterval::exact(50),
    );
    follower.volatile.commit_index = 20;
    let _ = step(
        &mut follower,
        Input::Tick {
            now: ClockInterval::exact(51),
            retry_jitter: 0,
        },
    );
    assert_eq!(follower.volatile.applied_index, 20);

    let Some(mut stale_anchor) = build_local_snapshot_anchor(&follower, 10) else {
        unreachable!("anchor 10 must build");
    };
    stale_anchor.dedup_ring = DedupRing::new();
    let _ = follower.persisted.log.mark_faulty(5);
    let _ = follower.volatile.vol_log.mark_faulty(5);

    let stage_effs = step(
        &mut follower,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::InstallSnapshot {
                term: 1,
                anchor: stale_anchor,
            },
            now: ClockInterval::exact(52),
        },
    );
    let mut staged_pid = None;
    for i in 0..stage_effs.len() {
        if let Some(Effect::PersistSnapshot { persist_id, .. }) = stage_effs.get(i) {
            staged_pid = Some(persist_id);
        }
    }
    let Some(staged_pid) = staged_pid else {
        unreachable!("expected PersistSnapshot effect");
    };

    let _ = step(
        &mut follower,
        Input::PersistAck {
            persist_id: 0,
            kind: PersistAckKind::Snapshot { anchor_index: 20 },
            now: ClockInterval::exact(53),
        },
    );
    assert_eq!(follower.persisted.log.anchor.index, 20);
    let expected_dedup = follower.volatile.dedup;
    assert_eq!(expected_dedup.len(), 20);

    let _ = step(
        &mut follower,
        Input::PersistAck {
            persist_id: staged_pid,
            kind: PersistAckKind::Snapshot { anchor_index: 10 },
            now: ClockInterval::exact(54),
        },
    );
    assert_eq!(follower.persisted.log.anchor.index, 20);
    assert_eq!(follower.volatile.dedup, expected_dedup);
    assert_eq!(follower.persisted.dedup, expected_dedup);
}

/// Regression test: an oversized Data barrier (`payload_bytes > max_uncommitted_bytes`)
/// into the reserved headroom is rejected even when all prior entries have 0 payload bytes.
#[test]
fn oversized_data_barrier_in_headroom_rejected_even_with_zero_byte_backlog() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let client_cap = (MAX_LOG_WINDOW - LOG_WINDOW_CONTROL_HEADROOM) as u64;
    let mut persisted = PersistedState::bootstrap(voters);
    persisted.term = 2;
    let mut prev_hash = 0u128;
    for idx in 1..=client_cap {
        let entry_hash = EntryMeta::compute_full_hash(
            idx,
            1,
            prev_hash,
            0,
            0,
            ClockInterval::exact(idx),
            0,
            0,
            0,
            EntryKind::NoOp,
        );
        let meta = EntryMeta {
            index: idx,
            term: 1,
            parent_hash: prev_hash,
            entry_hash,
            payload_digest: 0,
            payload_bytes: 0,
            ts: ClockInterval::exact(idx),
            key_hint: 0,
            client_id: 0,
            seq_no: 0,
            kind: EntryKind::NoOp,
        };
        assert!(persisted.log.push_new(meta, idx).is_ok());
        prev_hash = entry_hash;
    }

    let mut leader = crash_recover(test_cfg(1, 64), persisted, ClockInterval::exact(100));
    leader.volatile.role = Role::Leader;
    leader.volatile.current_leader = 1;

    // 128 bytes > max_uncommitted_bytes (64) must be rejected into headroom even though uncommitted == 0.
    let effs = step(
        &mut leader,
        Input::Propose {
            client_id: 1,
            seq_no: 1,
            key_hint: 1,
            payload_digest: 0x1111,
            payload_bytes: 128,
            kind: EntryKind::Data,
            now: ClockInterval::exact(101),
        },
    );
    let mut rejected = false;
    for i in 0..effs.len() {
        if let Some(Effect::ProposeRejected {
            reason: ProposeError::Backpressure,
            ..
        }) = effs.get(i)
        {
            rejected = true;
        }
    }
    assert!(rejected);
    assert_eq!(leader.volatile.vol_log.last_index(), client_cap);

    // An empty NoOp barrier into headroom succeeds.
    let _ = step(
        &mut leader,
        Input::Propose {
            client_id: 0,
            seq_no: 0,
            key_hint: 0,
            payload_digest: 0,
            payload_bytes: 0,
            kind: EntryKind::NoOp,
            now: ClockInterval::exact(102),
        },
    );
    assert_eq!(leader.volatile.vol_log.last_index(), client_cap + 1);
}
