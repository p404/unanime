//! Membership changes over real WAL and superblock bytes, with a compaction or a takeover at the
//! wrong moment.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing
)]

mod support;

use support::{Disk, Group, Node, at};
use unanime_kernel::{ClockMode, EntryKind, NetMsg, NodeId, NodeSet, Role};
use unanime_net::{DEFAULT_MAX_BODY_BYTES, WireEnvelope, WirePayload, decode_envelope};
use unanime_storage::{HEADER_SLOT_SIZE, SuperblockRecord};

fn set(ids: &[NodeId]) -> NodeSet {
    ids.iter().copied().fold(NodeSet::EMPTY, NodeSet::insert)
}

fn disk(voters: NodeSet, learners: NodeSet) -> Disk {
    let mut record = SuperblockRecord::bootstrap(voters);
    record.snapshot_anchor.membership.learners = learners;
    Disk::with_wal(&[0; 256 * 1024], &[0; 64 * HEADER_SLOT_SIZE], record)
}

fn node(group: &mut Group, id: NodeId) -> &mut Node {
    group.nodes[usize::from(id) - 1].as_mut().unwrap()
}

fn leader(group: &Group) -> Option<NodeId> {
    let is_leader = |n: &Option<Node>| n.as_ref().is_some_and(|n| n.replica.role() == Role::Leader);
    let position = group.nodes.iter().position(is_leader);
    position.map(|i| i as NodeId + 1)
}

/// Runs the group, but delivers only the messages for which `passes` returns true.
fn run(group: &mut Group, ticks: u64, passes: &mut dyn FnMut(&WireEnvelope) -> bool) {
    for _ in 0..ticks {
        group.now += 1;
        let now = group.now;
        for node in group.nodes.iter_mut().flatten() {
            let _ = node.replica.tick(at(now), 0, now);
        }
        for _ in 0..8 {
            let nodes = group.nodes.iter_mut().flatten();
            let frames: Vec<_> = nodes.flat_map(|n| n.drain(now)).collect();
            for (to, frame) in frames {
                let envelope = decode_envelope(&frame, DEFAULT_MAX_BODY_BYTES).unwrap();
                if passes(&envelope) {
                    let replica = &mut node(group, to).replica;
                    replica.step_wire(envelope, at(now), now, 400);
                }
            }
        }
    }
}

/// Runs until the group has a leader, which then starts its term with an empty entry.
fn lead(group: &mut Group, passes: &mut dyn FnMut(&WireEnvelope) -> bool) -> NodeId {
    for _ in 0..100 {
        run(group, 5, passes);
        let now = group.now;
        if let Some(id) = leader(group) {
            let _ = node(group, id).replica.propose_noop(at(now));
            return id;
        }
    }
    panic!("no leader: {:?}", group.states());
}

fn message(envelope: &WireEnvelope) -> Option<&NetMsg> {
    match &envelope.payload {
        WirePayload::Consensus { msg, .. } => Some(msg),
        _ => None,
    }
}

/// Changes the voters from `old` to `new` before the first compaction. The replicas that join
/// start late, and the others compact before that.
fn change_voters_and_compact(old: &[NodeId], new: &[NodeId]) {
    let (old_set, new_set) = (set(old), set(new));
    let joining = NodeSet::from_raw(new_set.raw() & !old_set.raw());
    let leaving = NodeSet::from_raw(old_set.raw() & !new_set.raw());
    let disks = (1..=*new.iter().max().unwrap()).map(|id| {
        let is_old = old.contains(&id);
        disk(old_set, if is_old { NodeSet::EMPTY } else { set(&[id]) })
    });
    let mut group = Group::open_with(disks.collect(), 10, ClockMode::BoundedUncertainty);
    let mut without_new = |e: &WireEnvelope| !joining.contains(e.from) && !joining.contains(e.to);
    run(&mut group, 200, &mut without_new);
    for _ in 0..5 {
        assert!(group.write());
        run(&mut group, 5, &mut without_new);
    }
    run(&mut group, 20, &mut without_new);

    let now = group.now;
    let first = leader(&group).unwrap();
    let replica = &mut node(&mut group, first).replica;
    replica.propose_reconfig(new_set, leaving, at(now));
    for (to, frame) in node(&mut group, first).drain(now) {
        let envelope = decode_envelope(&frame, DEFAULT_MAX_BODY_BYTES).unwrap();
        if without_new(&envelope) {
            let replica = &mut node(&mut group, to).replica;
            replica.step_wire(envelope, at(now), now, 400);
        }
    }
    run(&mut group, 3, &mut without_new);
    for &id in old {
        let node = node(&mut group, id);
        if node.replica.applied_index() > node.superblock.current().snapshot_anchor.index {
            node.compact(now);
        }
        assert!(node.replica.kernel_state().persisted.log.anchor.index > 0);
    }

    run(&mut group, 1_500, &mut |_| true);
    let id = leader(&group).expect("the group has a leader again");
    let before = node(&mut group, id).replica.commit_index();
    assert!(group.write());
    run(&mut group, 400, &mut |_| true);
    let replica = &node(&mut group, id).replica;
    assert!(replica.commit_index() > before);
    let log = &replica.kernel_state().volatile.vol_log;
    assert_eq!(log.latest_membership().voters_old, new_set);
}

#[test]
fn one_replica_grows_to_three_while_it_compacts() {
    change_voters_and_compact(&[1], &[1, 2, 3]);
}

#[test]
fn two_of_three_replicas_are_replaced_while_the_group_compacts() {
    change_voters_and_compact(&[1, 2, 3], &[1, 4, 5]);
}

#[test]
fn three_replicas_grow_to_five_while_they_compact() {
    change_voters_and_compact(&[1, 2, 3], &[1, 2, 3, 4, 5]);
}

/// The entry that ends a change reaches only two voters that leave, and one of them leads. The
/// voters that stay lack it, so the other one must lead until it commits.
#[test]
fn a_leaving_voter_leads_until_its_removal_commits() {
    let old = set(&[1, 2, 3]);
    let (leaving, new) = (set(&[1, 2]), set(&[3, 4, 5]));
    let mut disks = vec![disk(old, NodeSet::EMPTY); 3];
    disks.extend([disk(old, set(&[4])), disk(old, set(&[5]))]);
    let mut group = Group::open_with(disks, 10, ClockMode::BoundedUncertainty);
    // Only replicas 1 and 2 campaign, and the others do not get the entry that ends the change.
    let mut passes = |e: &WireEnvelope| match message(e) {
        Some(NetMsg::PreVoteReq { .. }) => leaving.contains(e.from),
        Some(NetMsg::AppendReq { entry: Some(x), .. }) => {
            !matches!(x.kind, EntryKind::LeaveJoint(_)) || leaving.contains(e.to)
        }
        _ => true,
    };
    let id = lead(&mut group, &mut passes);
    run(&mut group, 20, &mut passes);
    let now = group.now;
    let replica = &mut node(&mut group, id).replica;
    replica.propose_reconfig(new, leaving, at(now));
    run(&mut group, 40, &mut passes);
    lead(&mut group, &mut passes);
    let is_joint = |group: &mut Group, id| {
        let log = &node(group, id).replica.kernel_state().persisted.log;
        log.latest_membership().is_joint()
    };
    for _ in 0..100 {
        if !is_joint(&mut group, 1) && !is_joint(&mut group, 2) {
            break;
        }
        run(&mut group, 5, &mut passes);
    }
    let id = leader(&group).unwrap();
    for id in 1..=5 {
        assert_eq!(is_joint(&mut group, id), new.contains(id), "{id}");
    }

    run(&mut group, 200, &mut |e| e.from != id && e.to != id);
    assert_ne!(node(&mut group, id).replica.role(), Role::Leader);
    for _ in 0..10 {
        lead(&mut group, &mut |_| true);
        run(&mut group, 60, &mut |_| true);
    }
    let id = lead(&mut group, &mut |_| true);
    assert!(new.contains(id), "{:?}", group.states());
    let log = &node(&mut group, id).replica.kernel_state().volatile.vol_log;
    assert_eq!(log.latest_membership().voters_old, new);
}

/// A joining voter has the change that adds it, and its log is full. Only an entry of a newer
/// leader can commit the change, so the voter must compact first.
#[test]
fn a_joining_voter_with_a_full_log_learns_the_commit_index() {
    let (old, new) = (set(&[1, 2]), set(&[2, 3]));
    let none = NodeSet::EMPTY;
    let disks = vec![disk(old, none), disk(old, none), disk(old, set(&[3]))];
    let mut group = Group::open_with(disks, 10, ClockMode::BoundedUncertainty);
    let mut without_3 = |e: &WireEnvelope| e.from != 3 && e.to != 3;
    lead(&mut group, &mut without_3);
    for _ in 0..40 {
        run(&mut group, 5, &mut without_3);
        assert!(group.write());
    }
    run(&mut group, 20, &mut without_3);
    let committed = group.commits()[0];
    let id = leader(&group).unwrap();
    let now = group.now;
    let replica = &mut node(&mut group, id).replica;
    replica.propose_reconfig(new, set(&[1]), at(now));

    // The leaders replace each other and do not hear that replica 3 stored the change. It misses
    // the first message of each leader, which has the commit index.
    let mut unheard = |e: &WireEnvelope| match message(e) {
        Some(NetMsg::PreVoteReq { .. }) => e.from != 3,
        Some(NetMsg::AppendReq { leader_commit, .. }) => e.to != 3 || *leader_commit == 0,
        Some(NetMsg::AppendResp {
            success: true,
            match_idx,
            ..
        }) => e.from != 3 || *match_idx <= committed,
        _ => true,
    };
    let last = |group: &mut Group, id| {
        let log = &node(group, id).replica.kernel_state().persisted.log;
        log.last_index()
    };
    for _ in 0..40 {
        let id = lead(&mut group, &mut unheard);
        run(&mut group, 20, &mut unheard);
        node(&mut group, id).replica.request_takeover(3 - id);
        if last(&mut group, 3) == 64 {
            break;
        }
    }
    assert_eq!([1, 2, 3].map(|id| last(&mut group, id)), [64; 3]);
    assert_eq!(group.commits(), [committed, committed, 0]);
    let now = group.now;
    node(&mut group, 1).compact(now);
    node(&mut group, 2).compact(now);
    // The next leader needs the vote of replica 3, and has a newer entry when it hears from it.
    let mut votes = |e: &WireEnvelope| {
        let entries = matches!(
            message(e),
            Some(NetMsg::AppendReq { .. } | NetMsg::InstallSnapshot { .. })
        );
        unheard(e) && !(e.to == 3 && entries)
    };
    let old_leader = leader(&group);
    for _ in 0..500 {
        run(&mut group, 1, &mut votes);
        if leader(&group).is_some_and(|id| Some(id) != old_leader) {
            break;
        }
    }
    for _ in 0..40 {
        lead(&mut group, &mut |_| true);
        run(&mut group, 40, &mut |_| true);
        let now = group.now;
        let joining = node(&mut group, 3);
        if joining.replica.applied_index() > joining.superblock.current().snapshot_anchor.index {
            joining.compact(now);
        }
    }
    let id = lead(&mut group, &mut |_| true);
    let states = group.states();
    let log = &node(&mut group, id).replica.kernel_state().volatile.vol_log;
    assert_eq!(log.latest_membership().voters_old, new, "{states:?}");
}

/// Replica 4 was removed and comes back with empty storage. It has the log up to its old removal
/// when it is asked to take over, but not yet the entry that adds it again.
#[test]
fn takeover_does_not_tell_a_replica_of_its_old_removal() {
    let (three, four) = (set(&[1, 2, 3]), set(&[4]));
    let mut group = Group::open_with(
        vec![disk(three, four); 4],
        10,
        ClockMode::BoundedUncertainty,
    );
    run(&mut group, 60, &mut |_| true);
    assert!(group.write());
    run(&mut group, 20, &mut |_| true);
    let now = group.now;
    let id = leader(&group).unwrap();
    let replica = &mut node(&mut group, id).replica;
    replica.propose_reconfig(three, NodeSet::EMPTY, at(now));
    run(&mut group, 300, &mut |_| true);

    let now = group.now;
    let id = leader(&group).unwrap();
    let removal = node(&mut group, id).replica.commit_index();
    let empty = Node::open(disk(three, four), 4, now, ClockMode::BoundedUncertainty);
    group.nodes[3] = Some(empty);
    let replica = &mut node(&mut group, id).replica;
    let all = set(&[1, 2, 3, 4]);
    replica.propose_reconfig(all, NodeSet::EMPTY, at(now));
    let mut asked = 0;
    let mut rejected = false;
    for _ in 0..12 {
        run(&mut group, 1, &mut |envelope| {
            let WirePayload::Consensus { msg, .. } = &envelope.payload else {
                return true;
            };
            let adds_4 =
                matches!(msg, NetMsg::AppendReq { entry: Some(e), .. } if e.index > removal);
            // Replica 4 rejects the first one, so that the leader starts at an older entry.
            let first = envelope.to == 4 && !std::mem::replace(&mut rejected, true);
            !adds_4 || first
        });
        let log = &node(&mut group, 4).replica.kernel_state().persisted.log;
        if log.last_index() == removal {
            node(&mut group, id).replica.request_takeover(4);
            asked += 1;
        }
    }
    assert!(asked > 0);
    run(&mut group, 600, &mut |_| true);
    assert!(!node(&mut group, 4).replica.removal_latch().is_removed());
    let commits = group.commits();
    assert!(commits.iter().all(|&c| c > removal), "{commits:?}");
}
