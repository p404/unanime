#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing
)]

use std::hash::{Hash, Hasher};

use stateright::{Checker, Model, Property};
use unanime_kernel::{
    ClockInterval, ClockMode, Effect, EntryKind, FaultMutants, Input, KernelConfig, NetMsg, NodeId,
    NodeSet, NodeState, PersistAckKind, PersistId, PersistedState, Role, StepEffects,
    begin_wal_write, crash_recover, step,
};

const NODE_COUNT: usize = 3;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct HashNode(NodeState);

impl Hash for HashNode {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let s = &self.0;
        s.cfg.self_id.hash(state);
        s.persisted.term.hash(state);
        s.persisted.voted_for.hash(state);
        s.persisted.log.last_index().hash(state);
        s.persisted.log.last_term().hash(state);
        s.persisted.log.last_hash().hash(state);
        core::mem::discriminant(&s.volatile.role).hash(state);
        s.volatile.staged_term.hash(state);
        s.volatile.staged_voted_for.hash(state);
        s.volatile.commit_index.hash(state);
        s.volatile.applied_index.hash(state);
        s.volatile.votes_granted.hash(state);
        s.volatile.pre_votes_granted.hash(state);
        s.volatile.pre_vote_term.hash(state);
        s.volatile.vol_log.last_index().hash(state);
        s.volatile.vol_log.last_term().hash(state);
        s.volatile.vol_log.last_hash().hash(state);
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct ClusterState {
    nodes: Box<[HashNode; NODE_COUNT]>,
    /// Pending unacknowledged local disk persists per node (`(persist_id, kind)`).
    pending_persists: [Vec<(PersistId, PersistAckKind)>; NODE_COUNT],
    /// Deduplicated in-flight messages `(from, to, msg)`.
    network: Vec<(NodeId, NodeId, NetMsg)>,
    /// Number of client proposals issued so far.
    proposals_issued: u8,
    /// Number of crash-restarts injected so far.
    crashes_used: u8,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum ClusterAction {
    ElectionTimeout(usize),
    CompletePersist(usize, usize),
    DeliverMsg(usize),
    Propose(usize),
    CrashRestart(usize),
}

struct UnanimeKernelModel {
    mutants: FaultMutants,
    max_term: u64,
    max_proposals: u8,
    max_crashes: u8,
}

fn make_cfg(id: NodeId) -> KernelConfig {
    KernelConfig {
        self_id: id,
        clock_mode: ClockMode::BoundedUncertainty,
        lease_delta: 4,
        drift_epsilon: 1,
        detect_ticks: 2,
        rank_stagger_ticks: 1,
        max_uncommitted_bytes: 1024,
        max_inflight_msgs: 8,
        max_inflight_bytes: 1024,
        liveness_fabric_enabled: false,
    }
}

fn msg_sort_key(msg: &NetMsg) -> (u8, u64, u64, u64, bool) {
    match *msg {
        NetMsg::PreVoteReq {
            term,
            last_log_idx,
            bypass_leader_stickiness,
            ..
        } => (0, term, last_log_idx, 0, bypass_leader_stickiness),
        NetMsg::PreVoteResp { term, granted, .. } => (1, term, 0, 0, granted),
        NetMsg::VoteReq {
            term,
            last_log_idx,
            force_transfer,
            ..
        } => (2, term, last_log_idx, 0, force_transfer),
        NetMsg::VoteResp {
            term,
            granted,
            voter_clock,
        } => (3, term, voter_clock, 0, granted),
        NetMsg::AppendReq {
            term,
            prev_idx,
            leader_commit,
            entry,
            ..
        } => (
            4,
            term,
            prev_idx,
            entry.map_or(0, |e| e.index) ^ leader_commit.rotate_left(16),
            entry.is_some(),
        ),
        NetMsg::AppendResp {
            term,
            success,
            match_idx,
            conflict_idx,
            ..
        } => (5, term, match_idx, conflict_idx, success),
        NetMsg::TakeoverHandoff {
            term,
            target,
            last_log_idx,
        } => (6, term, last_log_idx, u64::from(target), false),
        NetMsg::InstallSnapshot { term, anchor } => (7, term, anchor.index, anchor.term, false),
        NetMsg::CtrlRepairReq { term, index } => (8, term, index, 0, false),
        NetMsg::CtrlRepairResp { term, index, .. } => (9, term, index, 0, false),
    }
}

fn apply_effects(state: &mut ClusterState, idx: usize, effects: &StepEffects) {
    let from = (idx + 1) as NodeId;
    for k in 0..effects.len() {
        let Some(eff) = effects.get(k) else {
            continue;
        };
        match eff {
            Effect::PersistHardState {
                persist_id,
                term,
                voted_for,
            } => {
                state.pending_persists[idx]
                    .push((persist_id, PersistAckKind::HardState { term, voted_for }));
            }
            Effect::PersistWalEntry {
                persist_id, entry, ..
            } => {
                begin_wal_write(&mut state.nodes[idx].0, entry);
                state.pending_persists[idx].push((
                    persist_id,
                    PersistAckKind::Wal {
                        durable_index: entry.index,
                        durable_term: entry.term,
                    },
                ));
            }
            Effect::NetSendControl { to, msg } | Effect::NetSendData { to, msg } => {
                let item = (from, to, msg);
                if state.network.len() < 20 && !state.network.contains(&item) {
                    state.network.push(item);
                }
            }
            _ => {}
        }
    }
    state
        .network
        .sort_by_key(|(f, t, m)| (*f, *t, msg_sort_key(m)));
}

impl Model for UnanimeKernelModel {
    type State = ClusterState;
    type Action = ClusterAction;

    fn init_states(&self) -> Vec<Self::State> {
        let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
        let boot_now = ClockInterval::exact(1);
        let nodes = Box::new(core::array::from_fn(|i| {
            let id = (i + 1) as NodeId;
            let mut ns = crash_recover(make_cfg(id), PersistedState::bootstrap(voters), boot_now);
            ns.mutants = self.mutants;
            HashNode(ns)
        }));
        vec![ClusterState {
            nodes,
            pending_persists: [Vec::new(), Vec::new(), Vec::new()],
            network: Vec::new(),
            proposals_issued: 0,
            crashes_used: 0,
        }]
    }

    fn actions(&self, state: &Self::State, actions: &mut Vec<Self::Action>) {
        // 1. Trigger election timeout on followers (bounded by max_term).
        // Let nodes 0 and 1 contend as competing candidates in a 3-voter cluster so
        // BFS explores split/racing elections, crashes, and commits past depth 12.
        for i in 0..2 {
            let hn = &state.nodes[i];
            if hn.0.volatile.role == Role::Follower
                && hn.0.volatile.staged_term < self.max_term
                && state.pending_persists[i].is_empty()
            {
                actions.push(ClusterAction::ElectionTimeout(i));
            }
        }
        // 2. Complete pending disk persist barriers.
        for (i, pq) in state.pending_persists.iter().enumerate() {
            if !pq.is_empty() {
                actions.push(ClusterAction::CompletePersist(i, 0));
            }
        }
        // 3. Deliver in-flight network messages.
        for m_idx in 0..state.network.len() {
            actions.push(ClusterAction::DeliverMsg(m_idx));
        }
        // 4. Propose a client write on any active leader (bounded by max_proposals).
        if state.proposals_issued < self.max_proposals {
            for (i, hn) in state.nodes.iter().enumerate() {
                if hn.0.volatile.role == Role::Leader {
                    actions.push(ClusterAction::Propose(i));
                }
            }
        }
        // 5. Crash-restart a node that has pending volatile state (bounded by max_crashes).
        if state.crashes_used < self.max_crashes {
            for (i, hn) in state.nodes.iter().enumerate() {
                if hn.0.volatile.staged_term > hn.0.persisted.term
                    || hn.0.volatile.role == Role::Leader
                {
                    actions.push(ClusterAction::CrashRestart(i));
                }
            }
        }
    }

    fn next_state(&self, last_state: &Self::State, action: Self::Action) -> Option<Self::State> {
        let mut next = last_state.clone();
        match action {
            ClusterAction::ElectionTimeout(i) => {
                let target_tick = next.nodes[i].0.volatile.election_deadline_tick.max(10);
                let now = ClockInterval::exact(target_tick);
                let effs = step(
                    &mut next.nodes[i].0,
                    Input::Tick {
                        now,
                        retry_jitter: 0,
                    },
                );
                apply_effects(&mut next, i, &effs);
            }
            ClusterAction::CompletePersist(i, pos) => {
                if pos >= next.pending_persists[i].len() {
                    return None;
                }
                let (persist_id, kind) = next.pending_persists[i].remove(pos);
                let now = ClockInterval::exact(next.nodes[i].0.volatile.observed_max_clock.max(10));
                let effs = step(
                    &mut next.nodes[i].0,
                    Input::PersistAck {
                        persist_id,
                        kind,
                        now,
                    },
                );
                apply_effects(&mut next, i, &effs);
            }
            ClusterAction::DeliverMsg(m_idx) => {
                if m_idx >= next.network.len() {
                    return None;
                }
                let (from, to, msg) = next.network.remove(m_idx);
                let to_idx = usize::from(to.checked_sub(1)?);
                if to_idx >= NODE_COUNT {
                    return None;
                }
                let now =
                    ClockInterval::exact(next.nodes[to_idx].0.volatile.observed_max_clock.max(10));
                let effs = step(&mut next.nodes[to_idx].0, Input::NetRecv { from, msg, now });
                apply_effects(&mut next, to_idx, &effs);
            }
            ClusterAction::Propose(i) => {
                next.proposals_issued = next.proposals_issued.saturating_add(1);
                let now = ClockInterval::exact(next.nodes[i].0.volatile.observed_max_clock.max(10));
                let effs = step(
                    &mut next.nodes[i].0,
                    Input::Propose {
                        client_id: 1,
                        seq_no: u64::from(next.proposals_issued),
                        key_hint: 1,
                        payload_digest: 0x1234,
                        payload_bytes: 8,
                        kind: EntryKind::Data,
                        now,
                    },
                );
                apply_effects(&mut next, i, &effs);
            }
            ClusterAction::CrashRestart(i) => {
                next.crashes_used = next.crashes_used.saturating_add(1);
                let cfg = next.nodes[i].0.cfg;
                let persisted = next.nodes[i].0.persisted;
                let boot_now =
                    ClockInterval::exact(next.nodes[i].0.volatile.observed_max_clock.max(10));
                let mut recovered = crash_recover(cfg, persisted, boot_now);
                recovered.mutants = self.mutants;
                next.nodes[i] = HashNode(recovered);
                next.pending_persists[i].clear();
            }
        }
        Some(next)
    }

    fn properties(&self) -> Vec<Property<Self>> {
        vec![
            // P1: Election safety — at most one Leader per term across all 3 real kernel replicas!
            Property::always("election_safety", |_, s: &ClusterState| {
                for i in 0..NODE_COUNT {
                    for j in (i + 1)..NODE_COUNT {
                        let a = &s.nodes[i].0;
                        let b = &s.nodes[j].0;
                        if a.volatile.role == Role::Leader
                            && b.volatile.role == Role::Leader
                            && a.volatile.staged_term == b.volatile.staged_term
                        {
                            return false;
                        }
                    }
                }
                true
            }),
            // P2 (etcd#551): No VoteReq or VoteResp may be on the wire unless sender durably
            // persisted that term (`persisted.term >= msg.term`)!
            Property::always("persist_ack_barrier", |_, s: &ClusterState| {
                for &(from, _to, msg) in &s.network {
                    let idx = usize::from(from.saturating_sub(1));
                    if idx >= NODE_COUNT {
                        continue;
                    }
                    let pers_term = s.nodes[idx].0.persisted.term;
                    match msg {
                        NetMsg::VoteReq { term, .. }
                        | NetMsg::VoteResp { term, .. }
                        | NetMsg::AppendResp { term, .. }
                            if pers_term < term =>
                        {
                            return false;
                        }
                        _ => {}
                    }
                }
                true
            }),
            // P3: Commit agreement — any two nodes committed through `k` agree on `(term, entry_hash)`!
            Property::always("commit_agreement", |_, s: &ClusterState| {
                for i in 0..NODE_COUNT {
                    for j in (i + 1)..NODE_COUNT {
                        let a = &s.nodes[i].0;
                        let b = &s.nodes[j].0;
                        let min_c = a.volatile.commit_index.min(b.volatile.commit_index);
                        for idx in 1..=min_c {
                            if let (Some(ea), Some(eb)) =
                                (a.persisted.log.get(idx), b.persisted.log.get(idx))
                                && (ea.term != eb.term || ea.entry_hash != eb.entry_hash)
                            {
                                return false;
                            }
                        }
                    }
                }
                true
            }),
            // P4 (Bug 19 / Rule P5): LogTermMonotonicity — durable log term NEVER exceeds persisted.term!
            Property::always("log_term_monotonicity", |m, s: &ClusterState| {
                if m.mutants.unsynced_vote {
                    return true;
                }
                s.nodes
                    .iter()
                    .all(|hn| hn.0.persisted.log.last_term() <= hn.0.persisted.term)
            }),
            // Non-vacuity witness: BFS genuinely reaches an elected Leader AND a committed entry!
            Property::sometimes("reaches_leader", |_, s: &ClusterState| {
                s.nodes.iter().any(|hn| hn.0.volatile.role == Role::Leader)
            }),
            Property::sometimes("reaches_leader_commit", |_, s: &ClusterState| {
                s.nodes
                    .iter()
                    .any(|hn| hn.0.volatile.role == Role::Leader && hn.0.volatile.commit_index >= 1)
            }),
        ]
    }
}

/// Positive bounded Stateright BFS directly driving real `unanime_kernel::step` + `crash_recover`.
#[test]
fn stateright_real_kernel_bfs_safety_and_nonvacuity() {
    let model = UnanimeKernelModel {
        mutants: FaultMutants::default(),
        max_term: 2,
        max_proposals: 1,
        max_crashes: 1,
    };
    let checker = model
        .checker()
        .target_max_depth(20)
        .target_state_count(300_000)
        .threads(4)
        .spawn_dfs()
        .join();
    eprintln!(
        "stateright positive: {} unique states explored (max_depth={}, leader={:?}, commit={:?})",
        checker.unique_state_count(),
        checker.max_depth(),
        checker.discovery("reaches_leader").is_some(),
        checker.discovery("reaches_leader_commit").is_some(),
    );
    checker.assert_properties();
}

/// Negative control: enabling `NC1` (`FaultMutants::unsynced_vote`) on real `unanime_kernel::step`
/// causes Stateright BFS to synthesize a minimal counterexample path violating `persist_ack_barrier`!
#[test]
fn stateright_neg_control_nc1_emits_counterexample() {
    let model = UnanimeKernelModel {
        mutants: FaultMutants {
            unsynced_vote: true,
            ..FaultMutants::default()
        },
        max_term: 2,
        max_proposals: 0,
        max_crashes: 0,
    };
    let checker = model
        .checker()
        .target_max_depth(8)
        .target_state_count(20_000)
        .threads(4)
        .spawn_bfs()
        .join();
    let ce = checker
        .discovery("persist_ack_barrier")
        .expect("Stateright MUST discover NC1 persist_ack_barrier violation");
    eprintln!(
        "stateright NC1 counterexample ({} actions): {:?}",
        ce.clone().into_actions().len(),
        ce.into_actions()
    );
}
