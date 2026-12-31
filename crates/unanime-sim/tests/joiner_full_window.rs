//! The log of a voter that joins fills up before the change that adds it is committed, and an older
//! change in that log left the voter out. The group must go on, whatever the timing.

#![allow(clippy::unwrap_used, clippy::indexing_slicing)]

use std::collections::BTreeMap;

use unanime_kernel::{
    ClockInterval, ClockMode, DedupRing, EntryKind, EntryMeta, FaultMutants, Input, KernelConfig,
    LOG_WINDOW_CONTROL_HEADROOM, LogWindow, MAX_LOG_WINDOW, Membership, NodeId, NodeSet,
    PersistAckKind, PersistedState, SnapshotAnchor, crash_recover,
};
use unanime_sim::{SimCluster, SimNode, SwarmConfig};

/// Timings in which the leader first has to find out what the joining voter holds. They are rare.
const RARE_SEEDS: [u64; 7] = [570, 702, 708, 786, 813, 918, 984];
/// The leader compacted up to here. The next entry adds voter 4.
const COMPACTED: u64 = 55;
const LAST: u64 = 65;

fn config(self_id: NodeId) -> KernelConfig {
    KernelConfig {
        self_id,
        clock_mode: ClockMode::BoundedUncertainty,
        lease_delta: 20,
        drift_epsilon: 2,
        detect_ticks: 30,
        rank_stagger_ticks: 6,
        max_uncommitted_bytes: 32 * 1024 * 1024,
        max_inflight_msgs: 64,
        max_inflight_bytes: 16 * 1024 * 1024,
        liveness_fabric_enabled: false,
    }
}

fn entry(index: u64, parent_hash: u128, kind: EntryKind) -> EntryMeta {
    let ts = ClockInterval::exact(index);
    let is_data = matches!(kind, EntryKind::Data);
    let (digest, bytes, id, seq_no) = if is_data {
        (u128::from(index), 64, 1, index)
    } else {
        (0, 0, 0, 0)
    };
    let entry_hash = EntryMeta::compute_full_hash(
        index,
        1,
        parent_hash,
        digest,
        bytes,
        ts,
        id,
        id,
        seq_no,
        kind,
    );
    EntryMeta {
        index,
        term: 1,
        parent_hash,
        entry_hash,
        payload_digest: digest,
        payload_bytes: bytes,
        ts,
        key_hint: id,
        client_id: id,
        seq_no,
        kind,
    }
}

fn set(ids: &[NodeId]) -> NodeSet {
    ids.iter().fold(NodeSet::EMPTY, |set, &id| set.insert(id))
}

fn with_learner_5() -> Membership {
    Membership {
        learners: set(&[5]),
        ..Membership::simple(set(&[1, 2, 3]))
    }
}

/// Entries 2 and 3 add learner 5 and leave replica 4 out. Entry 56 adds 4 as a voter.
fn history() -> Vec<EntryMeta> {
    let mut log: Vec<EntryMeta> = Vec::new();
    for index in 1..=LAST {
        let kind = match index {
            1 => EntryKind::NoOp,
            2 => EntryKind::EnterJoint(Membership {
                voters_new: set(&[1, 2, 3]),
                ..with_learner_5()
            }),
            3 => EntryKind::LeaveJoint(with_learner_5()),
            56 => EntryKind::EnterJoint(Membership {
                voters_new: set(&[1, 4]),
                learners: set(&[2, 3, 5]),
                ..Membership::simple(set(&[1, 2, 3]))
            }),
            _ => EntryKind::Data,
        };
        log.push(entry(index, log.last().map_or(0, |e| e.entry_hash), kind));
    }
    log
}

/// A voter that compacted and has all entries.
fn voter(log: &[EntryMeta]) -> PersistedState {
    let last = log[COMPACTED as usize - 1];
    let anchor = SnapshotAnchor {
        index: COMPACTED,
        term: 1,
        entry_hash: last.entry_hash,
        parent_hash: last.parent_hash,
        state_checksum: 0,
        last_included_ts: last.ts,
        max_compacted_ts_latest: last.ts.latest,
        membership: with_learner_5(),
        dedup_ring: DedupRing::new(),
    };
    let mut persisted = PersistedState::bootstrap(set(&[1, 2, 3]));
    persisted.log = LogWindow::new(anchor);
    for e in &log[COMPACTED as usize..] {
        persisted.log.push_new(*e, e.index).unwrap();
    }
    persisted.term = 1;
    persisted.voted_for = 1;
    persisted
}

/// Replica 4 has the entries up to the change that adds it, and has not heard of any commit.
fn joiner(log: &[EntryMeta]) -> PersistedState {
    let mut persisted = PersistedState::bootstrap_with_learners(set(&[1, 2, 3]), set(&[4]));
    for e in &log[..=COMPACTED as usize] {
        persisted.log.push_new(*e, e.index).unwrap();
    }
    persisted.term = 1;
    persisted
}

fn compact_full_logs(cluster: &mut SimCluster) {
    for id in 1..=cluster.nodes.len() as NodeId {
        let state = &cluster.nodes[usize::from(id) - 1].state;
        let anchor_index = state.volatile.applied_index;
        let is_full =
            state.volatile.vol_log.window_len() >= MAX_LOG_WINDOW - LOG_WINDOW_CONTROL_HEADROOM;
        if is_full && anchor_index > state.persisted.log.anchor.index {
            let now = cluster.node_clock(id);
            let ack = Input::PersistAck {
                persist_id: 0,
                kind: PersistAckKind::Snapshot { anchor_index },
                now,
            };
            cluster.drive_node(id, ack).unwrap();
        }
    }
}

#[test]
fn a_voter_that_joins_with_a_full_log_does_not_stop_the_group() {
    let log = history();
    for seed in (1..=120).chain(RARE_SEEDS) {
        let network = SwarmConfig {
            net_drop_pct: if seed % 3 == 0 { 10 } else { 0 },
            net_dup_pct: 0,
            max_net_delay: 1 + seed % 7,
            max_disk_delay: 1 + (seed / 7) % 5,
            crash_pct: 0,
            corrupt_disk_pct: 0,
            max_corruptions: 0,
            clock_uncertainty: 0,
            enable_partitions: false,
            enable_slow_disk: false,
        };
        let clock = ClockMode::BoundedUncertainty;
        let mut cluster = SimCluster::new(3, seed, clock, network, FaultMutants::default());
        let start = ClockInterval::exact(1);
        for id in 1..=3 {
            cluster.nodes[usize::from(id) - 1].state =
                crash_recover(config(id), voter(&log), start);
        }
        cluster.nodes.push(SimNode {
            state: crash_recover(config(4), joiner(&log), start),
            incarnation: 1,
            slow_disk_extra_delay: 0,
            clock_offset: 0,
            paused_until: 0,
            applied_kv: BTreeMap::new(),
            applied_log: BTreeMap::new(),
            executed_client_ops: BTreeMap::new(),
        });
        cluster.heal_all();

        let goes_on = (1..=100).any(|seq| {
            if let Some(leader) = cluster.current_leader() {
                let digest = u128::from(seq) << 8;
                cluster.propose(leader, 42, seq, 1, digest, 64).unwrap();
            }
            cluster.run_ticks(20).unwrap();
            compact_full_logs(&mut cluster);
            let mut nodes = cluster.nodes.iter();
            nodes.all(|node| node.state.volatile.commit_index > LAST)
        });
        assert!(goes_on, "the group stopped, seed {seed}");
    }
}
