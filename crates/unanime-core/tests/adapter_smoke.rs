//! Integration contract smoke tests over `UnanimeReplica<NoopLiveness>`:
//! - 1-message cooperative `TakeoverHandoff` (graceful leader rotation),
//! - 3-AZ Joint Consensus voter replacement (`{1,2,3} + learner 4 -> {1,2,4} + learner 3`),
//! - Sticky `RemovalLatch` closing on removed leader/replica,
//! - 2 MiB streaming WAL frame commit & apply.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::indexing_slicing)]

use std::collections::{BTreeMap, VecDeque};

use unanime_core::{ClockSource, FailSlowConfig, ManualClock, NoopLiveness, UnanimeReplica};
use unanime_kernel::{
    ClockMode, KernelConfig, NodeId, NodeSet, PersistAckKind, PersistedState, Role,
};
use unanime_net::{DEFAULT_MAX_BODY_BYTES, LaneLimits, decode_envelope, encode_envelope};
use unanime_storage::{
    FaultyMemDevice, HEADER_SLOT_SIZE, SUPERBLOCK_TOTAL_BYTES, SuperblockRecord, SuperblockStore,
    TwoRingWal,
};

struct AdapterNode {
    replica: UnanimeReplica<NoopLiveness>,
    sb: SuperblockStore<FaultyMemDevice>,
    wal: TwoRingWal<FaultyMemDevice, FaultyMemDevice>,
    applied: BTreeMap<u64, Vec<u8>>,
}

fn new_adapter_node(
    id: NodeId,
    voters: NodeSet,
    learners: NodeSet,
    clock: &ManualClock,
) -> AdapterNode {
    let mut persisted = PersistedState::bootstrap(voters);
    persisted.log.anchor.membership.learners = learners;

    let mut sb_rec = SuperblockRecord::bootstrap(voters);
    sb_rec.snapshot_anchor.membership.learners = learners;
    let sb = SuperblockStore::format(FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES), sb_rec).unwrap();
    let wal = TwoRingWal::new(
        FaultyMemDevice::new(16 * 1024 * 1024),
        FaultyMemDevice::new(64 * HEADER_SLOT_SIZE),
        1,
    );

    let cfg = KernelConfig {
        self_id: id,
        clock_mode: ClockMode::BoundedUncertainty,
        lease_delta: 40,
        drift_epsilon: 2,
        detect_ticks: 20,
        rank_stagger_ticks: 5,
        max_uncommitted_bytes: 32 * 1024 * 1024,
        max_inflight_msgs: 64,
        max_inflight_bytes: 16 * 1024 * 1024,
        liveness_fabric_enabled: false,
    };
    let replica = UnanimeReplica::open(
        cfg,
        persisted,
        BTreeMap::new(),
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        clock.now(),
    )
    .unwrap();
    AdapterNode {
        replica,
        sb,
        wal,
        applied: BTreeMap::new(),
    }
}

fn step_cluster(nodes: &mut [AdapterNode], clock: &ManualClock, ticks: u64) {
    step_cluster_with_partition(nodes, clock, ticks, None);
}

fn step_cluster_with_partition(
    nodes: &mut [AdapterNode],
    clock: &ManualClock,
    ticks: u64,
    disconnected: Option<NodeId>,
) {
    let mut wire = VecDeque::new();
    for _ in 0..ticks {
        let now_ms = clock.advance(1);
        let now = clock.now();
        for n in nodes.iter_mut() {
            let _ = n.replica.tick(now, 0, now_ms);
        }
        for _ in 0..8 {
            let mut moved = false;
            for n in nodes.iter_mut() {
                let work = n.replica.take_ready();
                if work.is_empty() {
                    continue;
                }
                moved = true;
                for (pid, term, voted_for) in work.persist_hard_states {
                    let mut next = n.sb.current().next_update();
                    next.term = term;
                    next.voted_for = voted_for;
                    n.sb.commit_update(next).unwrap();
                    n.replica.step_persist_ack(
                        pid,
                        PersistAckKind::HardState { term, voted_for },
                        now,
                    );
                }
                for (pid, entry, body, truncate_suffix) in work.persist_wal {
                    n.wal
                        .append_and_sync_with_truncate(entry, &body, truncate_suffix)
                        .unwrap();
                    n.replica.step_persist_ack(
                        pid,
                        PersistAckKind::Wal {
                            durable_index: entry.index,
                            durable_term: entry.term,
                        },
                        now,
                    );
                }
                for (pid, anchor) in work.persist_snapshots {
                    let mut next = n.sb.current().next_update();
                    next.snapshot_anchor = anchor;
                    n.sb.commit_update(next).unwrap();
                    n.replica.step_persist_ack(
                        pid,
                        PersistAckKind::Snapshot {
                            anchor_index: anchor.index,
                        },
                        now,
                    );
                }
                if let Some(upto) = work.truncate_wal_upto {
                    n.wal.recycle_upto(upto).unwrap();
                }
                for (entry, body, is_dup) in work.applies {
                    if !is_dup {
                        n.applied.insert(entry.index, body);
                    }
                }
                for env in work.sends {
                    if disconnected != Some(env.from) && disconnected != Some(env.to) {
                        wire.push_back(encode_envelope(&env));
                    }
                }
            }
            while let Some(raw) = wire.pop_front() {
                moved = true;
                let env = decode_envelope(&raw, DEFAULT_MAX_BODY_BYTES).unwrap();
                let dst = (env.to - 1) as usize;
                nodes[dst].replica.step_wire(env, now, now_ms, 300);
            }
            if !moved {
                break;
            }
        }
    }
}

#[test]
fn takeover_handoff_2mib_frame_and_joint_replacement_removal_latch() {
    let init_voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let init_learners = NodeSet::EMPTY.insert(4);
    let clock = ManualClock::new(ClockMode::BoundedUncertainty, 10, 1);
    let mut nodes = vec![
        new_adapter_node(1, init_voters, init_learners, &clock),
        new_adapter_node(2, init_voters, init_learners, &clock),
        new_adapter_node(3, init_voters, init_learners, &clock),
        new_adapter_node(4, init_voters, init_learners, &clock),
    ];

    // 1. Elect initial leader
    step_cluster(&mut nodes, &clock, 35);
    let l1_idx = nodes
        .iter()
        .position(|n| n.replica.role() == Role::Leader)
        .expect("initial leader");
    let l1_id = (l1_idx + 1) as NodeId;

    // 2. Commit a full 2 MiB streaming WAL frame
    let frame_2mib = vec![0x7Du8; 2 * 1024 * 1024];
    nodes[l1_idx]
        .replica
        .propose(1, 1, 1, frame_2mib.clone(), clock.now())
        .expect("2 MiB frame admitted");
    step_cluster(&mut nodes, &clock, 12);
    for n in &nodes {
        assert_eq!(n.replica.commit_index(), 1);
        assert_eq!(n.applied.get(&1), Some(&frame_2mib));
    }

    // 3. Cooperative 1-message TakeoverHandoff from l1 to caught-up voter target
    let target_id: NodeId = if l1_id == 1 { 2 } else { 1 };
    let target_idx = (target_id - 1) as usize;
    nodes[l1_idx].replica.request_takeover(target_id);
    step_cluster(&mut nodes, &clock, 15);
    assert_eq!(
        nodes[target_idx].replica.role(),
        Role::Leader,
        "TakeoverHandoff must transfer leadership cleanly to caught-up target"
    );

    // 4. Phase 1 (`Voter -> Learner`): New leader commits current-term entry (after LeaseGuard
    //    deferral) then replaces ITSELF via Joint Consensus (`target_voters = init_voters \ {target_id} U {4}`,
    //    demoting `target_id` to Learner).
    step_cluster(&mut nodes, &clock, 45);
    nodes[target_idx]
        .replica
        .propose(1, 2, 1, b"current-term-barrier".to_vec(), clock.now())
        .expect("current-term entry");
    step_cluster(&mut nodes, &clock, 15);
    assert!(nodes[target_idx].replica.commit_index() >= 2);

    let latch = nodes[target_idx].replica.removal_latch();
    assert!(!latch.is_removed());

    let new_voters = init_voters.remove(target_id).insert(4);
    let new_learners = NodeSet::EMPTY.insert(target_id);
    nodes[target_idx]
        .replica
        .propose_reconfig(new_voters, new_learners, clock.now());
    step_cluster(&mut nodes, &clock, 40);

    // Once Phase 1 C_new commits, outgoing leader MUST step down because it is no longer a voter,
    // yet because `target_id` is still in `new_learners` (`all_members()`), its `RemovalLatch`
    // MUST stay OPEN (Bug 7)!
    assert_ne!(nodes[target_idx].replica.role(), Role::Leader);
    assert!(
        !latch.is_removed(),
        "Bug 7: demoted learner is still in all_members() and MUST keep RemovalLatch open"
    );

    // 5. Phase 2 (`Learner -> None`): A new leader in `new_voters` commits a current-term barrier
    //    and fully removes `target_id` from `all_members()`.
    step_cluster(&mut nodes, &clock, 50);
    let l2_idx = nodes
        .iter()
        .enumerate()
        .position(|(i, n)| {
            new_voters.contains((i + 1) as NodeId) && n.replica.role() == Role::Leader
        })
        .expect("new leader elected among new_voters");
    let m2 = nodes[l2_idx]
        .replica
        .kernel_state()
        .persisted
        .log
        .latest_membership();
    assert_eq!(m2.voters_old, new_voters);
    assert!(m2.learners.contains(target_id));

    step_cluster(&mut nodes, &clock, 45);
    nodes[l2_idx]
        .replica
        .propose(1, 3, 1, b"phase2-term-barrier".to_vec(), clock.now())
        .expect("phase 2 current-term barrier");
    step_cluster(&mut nodes, &clock, 15);
    nodes[l2_idx]
        .replica
        .propose_reconfig(new_voters, NodeSet::EMPTY, clock.now());
    step_cluster(&mut nodes, &clock, 30);

    let m_final = nodes[l2_idx]
        .replica
        .kernel_state()
        .persisted
        .log
        .latest_membership();
    assert_eq!(m_final.voters_old, new_voters);
    assert!(!m_final.all_members().contains(target_id));

    assert!(
        latch.is_removed(),
        "sticky RemovalLatch MUST be closed once replica is fully removed from all_members()"
    );
}

#[test]
fn bug7_demoted_follower_stays_open_until_full_learner_removal() {
    let init_voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let init_learners = NodeSet::EMPTY.insert(4);
    let clock = ManualClock::new(ClockMode::BoundedUncertainty, 10, 1);
    let mut nodes = vec![
        new_adapter_node(1, init_voters, init_learners, &clock),
        new_adapter_node(2, init_voters, init_learners, &clock),
        new_adapter_node(3, init_voters, init_learners, &clock),
        new_adapter_node(4, init_voters, init_learners, &clock),
    ];

    // 1. Elect initial leader and commit a current-term barrier.
    step_cluster(&mut nodes, &clock, 35);
    let leader_idx = nodes
        .iter()
        .position(|n| n.replica.role() == Role::Leader)
        .expect("leader elected");
    let leader_id = (leader_idx + 1) as NodeId;
    nodes[leader_idx]
        .replica
        .propose(1, 1, 1, b"init-barrier".to_vec(), clock.now())
        .expect("init barrier");
    step_cluster(&mut nodes, &clock, 12);

    // 2. Phase 1 (`Voter -> Learner`): Demote a non-leader voter `victim_id` to Learner while
    //    promoting learner 4 to Voter.
    let victim_id: NodeId = if leader_id == 3 { 2 } else { 3 };
    let victim_idx = (victim_id - 1) as usize;
    let victim_latch = nodes[victim_idx].replica.removal_latch();
    assert!(!victim_latch.is_removed());

    let new_voters = init_voters.remove(victim_id).insert(4);
    let new_learners = NodeSet::EMPTY.insert(victim_id);
    nodes[leader_idx]
        .replica
        .propose_reconfig(new_voters, new_learners, clock.now());
    step_cluster(&mut nodes, &clock, 30);

    // Bug 7 invariant: a demoted Learner is STILL in `all_members()`, so its RemovalLatch MUST
    // remain OPEN and it MUST keep receiving and applying committed entries as a Learner!
    assert!(
        !victim_latch.is_removed(),
        "Bug 7: demoted Learner MUST keep RemovalLatch open while in all_members()"
    );
    let learner_payload = b"applied-while-demoted-learner".to_vec();
    let learner_entry_idx = nodes[leader_idx]
        .replica
        .propose(1, 2, 1, learner_payload.clone(), clock.now())
        .expect("proposal after voter->learner demotion");
    step_cluster(&mut nodes, &clock, 15);
    assert_eq!(
        nodes[victim_idx].applied.get(&learner_entry_idx),
        Some(&learner_payload),
        "demoted Learner MUST continue applying replicated entries"
    );
    assert!(!victim_latch.is_removed());

    // 3. Phase 2 (`Learner -> None`): Remove `victim_id` completely from `all_members()`.
    nodes[leader_idx]
        .replica
        .propose_reconfig(new_voters, NodeSet::EMPTY, clock.now());
    step_cluster(&mut nodes, &clock, 30);

    assert!(
        victim_latch.is_removed(),
        "fully removed replica (absent from all_members()) MUST close sticky RemovalLatch"
    );
    assert!(
        nodes[victim_idx]
            .replica
            .propose(1, 99, 1, b"rejected".to_vec(), clock.now())
            .is_none()
    );
}

#[test]
fn connected_outgoing_learner_applies_removal_and_closes_latch() {
    use unanime_kernel::EntryKind;

    let voters = NodeSet::EMPTY.insert(1).insert(2);
    let learners = NodeSet::EMPTY.insert(3);
    let clock = ManualClock::new(ClockMode::BoundedUncertainty, 10, 1);
    let mut nodes = [
        new_adapter_node(1, voters, learners, &clock),
        new_adapter_node(2, voters, learners, &clock),
        new_adapter_node(3, voters, learners, &clock),
    ];
    step_cluster(&mut nodes, &clock, 40);
    let leader = nodes
        .iter()
        .position(|n| n.replica.role() == Role::Leader)
        .unwrap();
    let barrier = nodes[leader]
        .replica
        .propose(1, 1, 1, b"barrier".to_vec(), clock.now())
        .unwrap();
    step_cluster(&mut nodes, &clock, 12);
    assert_eq!(nodes[2].replica.commit_index(), barrier);
    let latch = nodes[2].replica.removal_latch();
    assert!(!latch.is_removed());

    nodes[leader]
        .replica
        .propose_reconfig(voters, NodeSet::EMPTY, clock.now());
    step_cluster(&mut nodes, &clock, 20);
    let log = &nodes[2].replica.kernel_state().persisted.log;
    let joint = log.get(barrier + 1).unwrap();
    let EntryKind::EnterJoint(joint_membership) = joint.kind else {
        unreachable!("learner must receive EnterJoint");
    };
    assert!(joint_membership.learners.contains(3));
    assert!(joint_membership.outgoing_learners.contains(3));
    assert!(!joint_membership.is_quorum(NodeSet::EMPTY.insert(1).insert(3)));

    let leave = log.get(barrier + 2).unwrap();
    assert!(
        matches!(leave.kind, EntryKind::LeaveJoint(m) if m == unanime_kernel::Membership::simple(voters))
    );
    assert_eq!(nodes[2].replica.commit_index(), leave.index);
    assert!(latch.is_removed());

    let node = &mut nodes[leader];
    let recovered = node
        .wal
        .recover(node.sb.current().snapshot_anchor, 4, clock.now().earliest)
        .unwrap();
    assert_eq!(recovered.log.get(joint.index), Some(joint));
    assert_eq!(recovered.log.get(leave.index), Some(leave));
}

/// Leaders repeat the old removal for as long as they lead. It must not stop a new replica that
/// reuses the id, if the group added the id back before the replica started.
#[test]
fn replica_that_is_added_back_before_it_starts_keeps_its_latch_open() {
    for change_leader in [false, true] {
        let voters = NodeSet::EMPTY.insert(1).insert(2);
        let learners = NodeSet::EMPTY.insert(3);
        let clock = ManualClock::new(ClockMode::BoundedUncertainty, 10, 1);
        let mut nodes = [
            new_adapter_node(1, voters, learners, &clock),
            new_adapter_node(2, voters, learners, &clock),
            new_adapter_node(3, voters, learners, &clock),
        ];
        let current_leader = |nodes: &[AdapterNode]| {
            nodes
                .iter()
                .position(|n| n.replica.role() == Role::Leader)
                .unwrap()
        };
        step_cluster(&mut nodes, &clock, 60);
        let mut leader = current_leader(&nodes);
        nodes[leader]
            .replica
            .propose(1, 1, 1, b"before".to_vec(), clock.now())
            .unwrap();
        step_cluster(&mut nodes, &clock, 12);
        nodes[leader]
            .replica
            .propose_reconfig(voters, NodeSet::EMPTY, clock.now());
        step_cluster(&mut nodes, &clock, 40);
        assert!(nodes[2].replica.removal_latch().is_removed());

        if change_leader {
            let target = if leader == 0 { 2 } else { 1 };
            nodes[leader].replica.request_takeover(target);
            step_cluster(&mut nodes, &clock, 80);
            leader = current_leader(&nodes);
            assert_eq!(leader + 1, usize::from(target));
            nodes[leader]
                .replica
                .propose(1, 2, 1, b"barrier".to_vec(), clock.now())
                .unwrap();
            step_cluster(&mut nodes, &clock, 80);
        }
        let state = nodes[leader].replica.kernel_state();
        assert_ne!(state.volatile.pending_departure(3), 0);

        nodes[leader]
            .replica
            .propose_reconfig(voters, learners, clock.now());
        nodes[2] = new_adapter_node(3, voters, learners, &clock);
        step_cluster(&mut nodes, &clock, 60);
        assert!(!nodes[2].replica.removal_latch().is_removed());
        assert_eq!(
            nodes[2].replica.commit_index(),
            nodes[leader].replica.commit_index()
        );
        let state = nodes[leader].replica.kernel_state();
        assert_eq!(state.volatile.pending_departure(3), 0);
    }
}

#[test]
fn disconnected_learner_receives_removal_after_leader_compaction() {
    use unanime_kernel::{EntryKind, Input, NetMsg, step};

    let voters = NodeSet::EMPTY.insert(1).insert(2);
    let learners = NodeSet::EMPTY.insert(3);
    let clock = ManualClock::new(ClockMode::BoundedUncertainty, 10, 1);
    let mut nodes = [
        new_adapter_node(1, voters, learners, &clock),
        new_adapter_node(2, voters, learners, &clock),
        new_adapter_node(3, voters, learners, &clock),
    ];
    step_cluster(&mut nodes, &clock, 40);
    let leader = nodes
        .iter()
        .position(|n| n.replica.role() == Role::Leader)
        .unwrap();
    let before = nodes[leader]
        .replica
        .propose(1, 1, 1, b"before".to_vec(), clock.now())
        .unwrap();
    step_cluster(&mut nodes, &clock, 12);
    assert_eq!(nodes[2].replica.commit_index(), before);
    let latch = nodes[2].replica.removal_latch();

    nodes[leader]
        .replica
        .propose_reconfig(voters, NodeSet::EMPTY, clock.now());
    step_cluster_with_partition(&mut nodes, &clock, 20, Some(3));
    let removal = nodes[leader].replica.commit_index();
    assert_eq!(removal, before + 2);
    assert!(
        matches!(nodes[leader].replica.kernel_state().persisted.log.get(removal).unwrap().kind,
        EntryKind::LeaveJoint(membership) if !membership.all_members().contains(3))
    );
    assert_eq!(nodes[2].replica.commit_index(), before);
    assert!(!latch.is_removed());

    let after = nodes[leader]
        .replica
        .propose(1, 2, 1, b"after".to_vec(), clock.now())
        .unwrap();
    step_cluster_with_partition(&mut nodes, &clock, 12, Some(3));
    let node = &mut nodes[leader];
    let anchor = node.replica.build_local_snapshot_anchor(after, 0).unwrap();
    let mut next = node.sb.current().next_update();
    next.snapshot_anchor = anchor;
    node.sb.commit_update(next).unwrap();
    node.replica
        .complete_local_compaction(after, 0, clock.now());
    let log = &node.replica.kernel_state().persisted.log;
    assert!(after > removal);
    assert_eq!(log.anchor, anchor);
    assert!(log.get(removal).is_none());
    assert_eq!(
        node.replica.kernel_state().volatile.pending_departure(3),
        removal
    );
    assert!(!latch.is_removed());

    step_cluster(&mut nodes, &clock, 12);
    assert_eq!(nodes[leader].replica.role(), Role::Leader);
    assert_eq!(nodes[2].replica.commit_index(), after);
    assert_eq!(nodes[2].sb.current().snapshot_anchor, anchor);
    assert!(latch.is_removed());

    // An acknowledgement proves that the entries are stored, not that the replica applied its
    // removal, so the leader must keep repeating the notice.
    let mut state = *nodes[leader].replica.kernel_state();
    let term = state.volatile.staged_term;
    for match_idx in [removal, after] {
        step(
            &mut state,
            Input::NetRecv {
                from: 3,
                msg: NetMsg::AppendResp {
                    term,
                    success: true,
                    match_idx,
                    conflict_idx: 0,
                    conflict_term: 0,
                },
                now: clock.now(),
            },
        );
        assert_eq!(state.volatile.pending_departure(3), removal);
    }

    nodes[leader]
        .replica
        .propose_reconfig(voters, learners, clock.now());
    step_cluster_with_partition(&mut nodes, &clock, 12, Some(3));
    let state = nodes[leader].replica.kernel_state();
    assert!(
        state
            .persisted
            .log
            .membership_at(state.volatile.commit_index)
            .learners
            .contains(3)
    );
    assert_eq!(state.volatile.pending_departure(3), 0);
}
