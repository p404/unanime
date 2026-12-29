//! Commit hints: what a restarted replica may believe, and when writes must wait for one.

#![allow(clippy::unwrap_used, clippy::indexing_slicing)]

mod support;

use std::collections::BTreeMap;
use support::{Group, LEASE_TICKS, Node, at, group_with_entries, voters};
use unanime_core::{NoopLiveness, UnanimeReplica};
use unanime_kernel::{
    ClockInterval, ClockMode, EntryKind, EntryMeta, KernelConfig, Membership, NetMsg, NodeSet,
    PersistedState, Role,
};
use unanime_net::{Lane, LaneLimits, WireEnvelope, WirePayload};
use unanime_storage::CommitHint;

/// Client entries a host can add without storing a hint.
const UNHINTED_LIMIT: u64 = 40;

fn last_durable(node: &Node) -> u64 {
    node.replica.kernel_state().persisted.log.last_index()
}

/// Power fails right after a burst of writes, and then every run is too short to commit.
fn burst_then_short_runs(live_replicas: usize) {
    for ticks_before_power_loss in 0..4 {
        let mut group = Group::open(vec![support::Disk::fresh(); 3], 10);
        group.run(60);
        while group.write() {}
        group.run(ticks_before_power_loss);
        for _ in 0..9 {
            let (disks, now) = group.stop();
            group = Group::open(disks, now);
            group.nodes.truncate(live_replicas);
            group.run(LEASE_TICKS / 2);
            let now = group.now;
            if let Some(leader) = group.leader() {
                leader.replica.propose_noop(at(now));
            }
            group.run(LEASE_TICKS / 4);
        }
        group.run(3 * LEASE_TICKS);
        let now = group.now;
        if let Some(leader) = group.leader() {
            leader.replica.propose_noop(at(now));
        }
        group.run(2 * LEASE_TICKS);
        let now = group.now;
        for node in group.nodes.iter_mut().flatten() {
            if node.replica.applied_index() > 0 {
                node.compact(now);
            }
        }
        group.run(300);
        group.assert_commits_a_new_write();
    }
}

#[test]
fn burst_and_short_runs_do_not_fill_the_window() {
    burst_then_short_runs(3);
}

#[test]
fn burst_and_short_runs_do_not_fill_the_window_with_one_replica_down() {
    burst_then_short_runs(2);
}

#[test]
fn replica_adopts_only_a_hint_that_its_own_log_confirms() {
    let (disks, now) = group_with_entries(5).stop();
    let open = || Node::open(disks[0].clone(), 1, now, ClockMode::BoundedUncertainty);
    assert_eq!(open().superblock.commit_hint(), None);
    let state = open().replica.kernel_state().persisted;
    let entry = state.log.get(3).unwrap();
    let good = CommitHint {
        index: 3,
        term: entry.term,
        entry_hash: entry.entry_hash,
        learned_in_term: state.term,
    };

    let mut node = open();
    node.replica.enable_commit_hints(Some(good));
    assert_eq!(node.replica.commit_index(), 3);
    // Entries are still applied from the snapshot on, in order.
    assert_eq!(node.replica.applied_index(), 0);
    let _ = node.replica.tick(at(now + 1), 0, now + 1);
    let applied = node.replica.take_ready().applies;
    assert_eq!(
        applied.iter().map(|a| a.0.index).collect::<Vec<_>>(),
        [1, 2, 3]
    );

    let bad = [
        // Without this term on disk, an older leader could still replace the entry.
        CommitHint {
            learned_in_term: state.term + 1,
            ..good
        },
        CommitHint {
            entry_hash: good.entry_hash ^ 1,
            ..good
        },
        CommitHint {
            term: good.term + 1,
            ..good
        },
        CommitHint { index: 9, ..good },
        CommitHint { index: 0, ..good },
    ];
    for hint in bad {
        let mut node = open();
        node.replica.enable_commit_hints(Some(hint));
        assert_eq!(node.replica.commit_index(), 0, "{hint:?}");
    }
}

#[test]
fn hint_is_offered_only_for_a_record_that_carries_its_term() {
    let mut group = group_with_entries(5);
    let replica = &group.leader().unwrap().replica;
    let term = replica.term();
    let hint = replica.commit_hint(term).unwrap();
    assert_eq!((hint.index, hint.learned_in_term), (5, term));
    assert_eq!(replica.commit_hint(term - 1), None);
    assert_eq!(
        replica.commit_hint_due(),
        None,
        "five entries need no write of their own"
    );
}

#[test]
fn damaged_log_does_not_adopt_a_hint() {
    let (mut disks, now) = group_with_entries(40).stop();
    disks[0].corrupt_header(35);
    let node = Node::open(disks[0].clone(), 1, now, ClockMode::BoundedUncertainty);
    assert_eq!(node.faulty_at_boot, [35]);
    let hint = node.superblock.commit_hint().unwrap();
    assert!((1..35).contains(&hint.index), "{hint:?}");
    assert_eq!(node.replica.commit_index(), 0);
}

fn config_entry(index: u64, parent_hash: u128, kind: EntryKind) -> EntryMeta {
    let ts = ClockInterval::exact(10);
    let entry_hash = EntryMeta::compute_full_hash(index, 1, parent_hash, 0, 0, ts, 0, 0, 0, kind);
    EntryMeta {
        index,
        term: 1,
        parent_hash,
        entry_hash,
        ts,
        kind,
        ..EntryMeta::ZERO
    }
}

/// A replica can be removed and later added again. Its old log then says it is removed, and
/// only a leader can say that it is back.
#[test]
fn replica_does_not_adopt_a_hint_that_covers_its_own_removal() {
    let remaining = NodeSet::EMPTY.insert(2).insert(3);
    let mut persisted = PersistedState::bootstrap(voters());
    persisted.term = 1;
    let joint = Membership {
        voters_new: remaining,
        ..Membership::simple(voters())
    };
    let enter = config_entry(1, persisted.log.last_hash(), EntryKind::EnterJoint(joint));
    persisted.log.push_new(enter, 10).unwrap();
    let leave = config_entry(
        2,
        enter.entry_hash,
        EntryKind::LeaveJoint(Membership::simple(remaining)),
    );
    persisted.log.push_new(leave, 10).unwrap();
    // A later change that still leaves replica 1 out.
    let joint = Membership {
        voters_new: remaining.insert(4),
        ..Membership::simple(remaining)
    };
    let later = config_entry(3, leave.entry_hash, EntryKind::EnterJoint(joint));
    persisted.log.push_new(later, 10).unwrap();
    for (id, entry, adopted) in [(1, leave, 0), (1, later, 0), (2, leave, 2), (2, later, 3)] {
        let config = KernelConfig {
            self_id: id,
            clock_mode: ClockMode::BoundedUncertainty,
            lease_delta: LEASE_TICKS,
            drift_epsilon: 2,
            detect_ticks: 15,
            rank_stagger_ticks: 4,
            max_uncommitted_bytes: 32 << 20,
            max_inflight_msgs: 64,
            max_inflight_bytes: 16 << 20,
            liveness_fabric_enabled: false,
        };
        let mut replica = UnanimeReplica::open(
            config,
            persisted,
            BTreeMap::new(),
            NoopLiveness,
            LaneLimits::default(),
            Default::default(),
            at(100),
        )
        .unwrap();
        replica.enable_commit_hints(Some(CommitHint {
            index: entry.index,
            term: 1,
            entry_hash: entry.entry_hash,
            learned_in_term: 1,
        }));
        assert_eq!(replica.commit_index(), adopted, "replica {id}");
    }
}

#[test]
fn leader_refuses_writes_until_the_host_stores_a_hint() {
    let mut group = Group::open(vec![support::Disk::fresh(); 3], 10);
    group.run(60);
    for node in group.nodes.iter_mut().flatten() {
        node.stores_hints = false;
    }
    for _ in 0..UNHINTED_LIMIT {
        assert!(group.write());
        group.run(5);
    }
    assert!(!group.write());
    let now = group.now;
    let leader = group.leader().unwrap();
    assert_eq!(leader.replica.propose_noop(at(now)), None);
    assert_eq!(leader.replica.take_ready().rejected_proposals.len(), 2);
    // A planned handover still works.
    leader.stores_hints = true;
    group.run(1);
    assert!(group.write());
}

#[test]
fn new_leader_may_add_its_first_entry_without_a_hint() {
    let mut group = Group::open(vec![support::Disk::fresh(); 3], 10);
    group.run(60);
    for node in group.nodes.iter_mut().flatten() {
        node.stores_hints = false;
    }
    while group.write() {
        group.run(5);
    }
    let (disks, now) = group.stop();
    let mut group = Group::open(disks, now);
    for node in group.nodes.iter_mut().flatten() {
        node.stores_hints = false;
    }
    group.run(600);
    assert_eq!(group.commits(), [0; 3]);
    assert!(
        group.write(),
        "a client write must be able to commit the old entries"
    );
    assert!(!group.write());
    group.run(300);
    assert_eq!(group.commits(), [UNHINTED_LIMIT + 1; 3]);
}

#[test]
fn follower_without_a_hint_stops_writing_and_catches_up_later() {
    let mut group = Group::open(vec![support::Disk::fresh(); 3], 10);
    group.run(60);
    let slow = (0..3)
        .find(|&i| {
            let node = group.nodes[i].as_ref().unwrap();
            node.replica.role() != unanime_kernel::Role::Leader
        })
        .unwrap();
    group.nodes[slow].as_mut().unwrap().stores_hints = false;
    for _ in 0..50 {
        assert!(group.write());
        group.run(5);
    }
    // The leader sends the missing entries again and again meanwhile.
    group.run(300);
    let node = group.nodes[slow].as_mut().unwrap();
    assert_eq!(last_durable(node), UNHINTED_LIMIT);
    node.stores_hints = true;
    group.run(100);
    assert_eq!(group.commits(), [50; 3]);
    let node = group.nodes[slow].as_ref().unwrap();
    assert_eq!(last_durable(node), 50);
    assert_eq!(node.wal_writes, (1..=50).collect::<Vec<_>>());
}

/// Entry `prev + 1` of the leader's log, or a heartbeat at `prev`.
fn append(leader: &Node, prev: u64, with_entry: bool, leader_commit: u64) -> WireEnvelope {
    let log = leader.replica.kernel_state().persisted.log;
    let entry = log.get(prev + 1).filter(|_| with_entry);
    let msg = NetMsg::AppendReq {
        term: leader.replica.term(),
        prev_idx: prev,
        prev_term: log.term_of(prev).unwrap(),
        prev_hash: log.hash_of(prev).unwrap(),
        entry,
        leader_commit,
    };
    let body = entry.map_or(Vec::new(), |e| {
        leader.wal.read_payload(e.index).unwrap().unwrap()
    });
    WireEnvelope {
        from: leader.replica.kernel_state().cfg.self_id,
        to: 0,
        lane: Lane::Data,
        payload: WirePayload::Consensus { msg, body },
    }
}

/// A group with `count` entries that one follower has not seen, that follower, and the
/// position of the leader.
fn group_with_lagging_follower(count: u64, stores_hints: bool) -> (Group, Node, usize) {
    let mut group = Group::open(vec![support::Disk::fresh(); 3], 10);
    group.run(60);
    let is_leader = |n: &Option<Node>| n.as_ref().unwrap().replica.role() == Role::Leader;
    let leader = group.nodes.iter().position(is_leader).unwrap();
    let lagging = group.nodes[(leader + 1) % 3].take().unwrap();
    for node in group.nodes.iter_mut().flatten() {
        node.stores_hints = stores_hints;
    }
    for _ in 0..count {
        assert!(group.write());
        group.run(5);
    }
    (group, lagging, leader)
}

/// Entries arrive faster than the follower can write them, so it has applied none of them yet.
#[test]
fn follower_waits_for_a_hint_when_all_entries_arrive_at_once() {
    let (group, mut follower, leader) = group_with_lagging_follower(50, true);
    follower.stores_hints = false;
    for prev in 0..50 {
        let mut envelope = append(group.nodes[leader].as_ref().unwrap(), prev, true, 50);
        envelope.to = follower.replica.kernel_state().cfg.self_id;
        follower
            .replica
            .step_wire(envelope, at(group.now), group.now, 400);
    }
    let _ = follower.drain(group.now);
    assert_eq!(last_durable(&follower), UNHINTED_LIMIT);
}

/// The follower has heard of a commit, but has applied nothing that it could store a hint for.
/// If it waited, the new leader could never commit the entry that ends the wait.
#[test]
fn follower_that_has_applied_nothing_does_not_wait_for_a_hint() {
    let (mut group, mut follower, leader) = group_with_lagging_follower(UNHINTED_LIMIT, false);
    let follower_id = follower.replica.kernel_state().cfg.self_id;
    let now = group.now;
    // The leader dies after one last heartbeat, and the other up-to-date replica restarts.
    let old_leader = group.nodes[leader].take().unwrap();
    let mut heartbeat = append(&old_leader, UNHINTED_LIMIT, false, 10);
    heartbeat.to = follower_id;
    follower.replica.step_wire(heartbeat, at(now), now, 400);
    let _ = follower.drain(now);
    let successor = group.nodes.iter().position(Option::is_some).unwrap();
    let disk = group.nodes[successor].take().unwrap().into_disk();
    let id = successor as u16 + 1;
    let successor_node = Node::open(disk, id, now, ClockMode::BoundedUncertainty);
    group.nodes[successor] = Some(successor_node);
    group.nodes[usize::from(follower_id) - 1] = Some(follower);
    group.run(600);
    assert!(group.write());
    group.run(600);
    assert_eq!(group.commits(), [UNHINTED_LIMIT + 1; 2]);
}
