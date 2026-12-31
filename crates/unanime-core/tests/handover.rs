//! Planned leader handover with `EndLease`.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing
)]

mod support;

use support::{Disk, Group, LEASE_TICKS, Node, at};
use unanime_kernel::{ClockMode, NetMsg, NodeId, ReadAuth, Role};
use unanime_net::{DEFAULT_MAX_BODY_BYTES, WirePayload, decode_envelope};

const KEY: u64 = 1;

/// Starts a group and moves leadership to `id`, with one committed write in its term.
fn group_led_by(id: NodeId, mode: ClockMode) -> Group {
    let mut group = Group::open_with(vec![Disk::fresh(); 3], 10, mode);
    group.run(60);
    if group.node(id).role() != Role::Leader {
        group.leader().unwrap().replica.request_takeover(id);
        group.run(20);
    }
    assert_eq!(group.node(id).role(), Role::Leader);
    assert!(group.write());
    group.run(2 * LEASE_TICKS);
    assert!(group.write());
    group.run(20);
    group
}

fn can_read(group: &mut Group, id: NodeId) -> bool {
    let now = at(group.now);
    matches!(
        group.node(id).authorize_read(KEY, now),
        ReadAuth::LocalImmediate { .. }
    )
}

/// Hands leadership over and returns the ticks until the successor commits a new write.
fn hand_over(group: &mut Group, from: NodeId, to: NodeId) -> u64 {
    let now = at(group.now);
    let end = group
        .node(from)
        .propose_end_lease(now)
        .expect("EndLease admitted");
    assert!(
        !can_read(group, from),
        "reads stop as soon as EndLease is proposed"
    );
    group.run(10);
    assert!(group.commits().iter().all(|&c| c >= end));

    let start = group.now;
    group.node(from).request_takeover(to);
    let mut written = None;
    while group.now < start + 3 * LEASE_TICKS {
        group.run(1);
        if group.node(to).role() != Role::Leader {
            continue;
        }
        if written.is_none() && group.write() {
            written = Some(group.node(to).kernel_state().volatile.vol_log.last_index());
        }
        if written.is_some_and(|index| group.node(to).commit_index() >= index) {
            for other in (1..=3).filter(|&id| id != to) {
                assert!(!can_read(group, other), "stale read possible on {other}");
            }
            return group.now - start;
        }
    }
    panic!("{from} -> {to}: no commit; {:?}", group.states());
}

fn assert_every_pair_is_fast(mode: ClockMode) {
    let mut slow = Vec::new();
    for from in 1..=3 {
        for to in (1..=3).filter(|&to| to != from) {
            let mut group = group_led_by(from, mode);
            let ticks = hand_over(&mut group, from, to);
            if ticks > LEASE_TICKS / 10 {
                slow.push((from, to, ticks));
            }
        }
    }
    assert!(
        slow.is_empty(),
        "(from, to, ticks) waited for the old lease: {slow:?}"
    );
}

#[test]
fn every_handover_skips_the_lease_wait_with_bounded_clocks() {
    assert_every_pair_is_fast(ClockMode::BoundedUncertainty);
}

#[test]
fn every_handover_skips_the_lease_wait_with_local_clocks() {
    assert_every_pair_is_fast(ClockMode::LocalMonotonic);
}

/// The successor may write without waiting for the old lease, so a leader between the two must
/// not serve reads from it, even if it has compacted the `EndLease` entry away.
#[test]
fn leader_that_compacted_end_lease_does_not_inherit_the_lease() {
    for end_lease in [false, true] {
        let mut group = group_led_by(1, ClockMode::BoundedUncertainty);
        let now = group.now;
        if end_lease {
            group.node(1).propose_end_lease(at(now)).unwrap();
        }
        group.run(10);
        let mut node = group.nodes[1].take().unwrap();
        if end_lease {
            node.compact(group.now);
        }
        let disk = node.into_disk();
        group.nodes[1] = Some(Node::open(
            disk,
            2,
            group.now,
            ClockMode::BoundedUncertainty,
        ));
        group.run(10);
        // After an `EndLease` the old leader may have stepped down already.
        group.node(1).request_takeover(2);
        group.run(20);
        assert_eq!(group.node(2).role(), Role::Leader);
        // Control: a plain takeover does inherit the lease.
        assert_eq!(can_read(&mut group, 2), !end_lease);
    }
}

/// Ticks from the `EndLease` proposal until `to` commits a write. `wait_for_commit` asks for the
/// takeover on the tick on which `from` commits the entry, and otherwise right away.
fn hand_over_without_a_pause(
    group: &mut Group,
    from: NodeId,
    to: NodeId,
    wait_for_commit: bool,
) -> Option<u64> {
    let start = group.now;
    let end = group.node(from).propose_end_lease(at(start)).unwrap();
    while wait_for_commit && group.node(from).commit_index() < end {
        group.run(1);
    }
    group.node(from).request_takeover(to);
    let mut written = None;
    while group.now < start + 3 * LEASE_TICKS {
        group.run(1);
        if group.node(to).role() != Role::Leader {
            continue;
        }
        if written.is_none() && group.write() {
            written = Some(group.node(to).kernel_state().volatile.vol_log.last_index());
        }
        if written.is_some_and(|index| group.node(to).commit_index() >= index) {
            return Some(group.now - start);
        }
    }
    None
}

#[test]
fn takeover_without_a_pause_after_end_lease_is_fast() {
    let mut slow = Vec::new();
    for mode in [ClockMode::BoundedUncertainty, ClockMode::LocalMonotonic] {
        for wait_for_commit in [true, false] {
            for from in 1..=3 {
                for to in (1..=3).filter(|&to| to != from) {
                    let mut group = group_led_by(from, mode);
                    let ticks = hand_over_without_a_pause(&mut group, from, to, wait_for_commit);
                    if ticks.is_none_or(|ticks| ticks > LEASE_TICKS / 10) {
                        slow.push((mode, wait_for_commit, from, to, ticks));
                    }
                }
            }
        }
    }
    assert!(slow.is_empty(), "waited or never finished: {slow:?}");
}

/// The takeover is not lost if the target misses the `EndLease` entry at first.
#[test]
fn takeover_waits_for_a_target_that_is_behind() {
    let mut group = group_led_by(1, ClockMode::LocalMonotonic);
    let absent = group.nodes[1].take();
    let now = at(group.now);
    let end = group.node(1).propose_end_lease(now).unwrap();
    group.node(1).request_takeover(2);
    group.run(5);
    assert!(group.node(1).commit_index() >= end, "committed with 3");
    assert_eq!(group.node(1).role(), Role::Leader);
    group.nodes[1] = absent;
    let back = group.now;
    while group.node(2).role() != Role::Leader {
        assert!(
            group.now < back + 60,
            "never took over: {:?}",
            group.states()
        );
        group.run(1);
    }
    let first = group.node(2).commit_index();
    assert!(group.write());
    group.run(10);
    assert!(group.node(2).commit_index() > first, "waited for the lease");
}

#[test]
fn takeover_without_end_lease_still_waits() {
    let mut group = group_led_by(1, ClockMode::BoundedUncertainty);
    let start = group.now;
    group.node(1).request_takeover(2);
    group.run(20);
    assert_eq!(group.node(2).role(), Role::Leader);
    let before = group.node(2).commit_index();
    assert!(group.write());
    while group.node(2).commit_index() == before {
        assert!(group.now < start + 3 * LEASE_TICKS, "never committed");
        group.run(1);
    }
    // The last write is about 20 ticks old when the takeover starts.
    assert!(
        group.now - start > LEASE_TICKS / 2,
        "committed after {}",
        group.now - start
    );
}

#[test]
fn ending_a_lease_without_a_takeover_does_not_strand_the_group() {
    let mut group = group_led_by(1, ClockMode::BoundedUncertainty);
    let now = at(group.now);
    group.node(1).propose_end_lease(now).unwrap();
    group.run(5_000);
    group.assert_commits_a_new_write();
}

/// The successor stores its own vote more slowly than its election timeout. It must wait for that
/// write, and not give up and leave the group without a leader.
#[test]
fn takeover_survives_a_slow_write_of_the_vote() {
    let mut group = group_led_by(1, ClockMode::BoundedUncertainty);
    let mut successor = group.nodes[1].take().unwrap();
    group.node(1).request_takeover(2);
    let now = group.now;
    for (to, frame) in group.nodes[0].as_mut().unwrap().drain(now) {
        if to == 2 {
            let envelope = decode_envelope(&frame, DEFAULT_MAX_BODY_BYTES).unwrap();
            successor.replica.step_wire(envelope, at(now), now, 400);
        }
    }
    assert_eq!(successor.replica.role(), Role::Candidate);
    for _ in 0..60 {
        group.run(1);
        let _ = successor.replica.tick(at(group.now), 0, group.now);
    }
    assert_eq!(group.node(1).role(), Role::Leader);
    group.nodes[1] = Some(successor);
    group.run(3);
    assert_eq!(group.node(2).role(), Role::Leader, "{:?}", group.states());
}

/// The successor stored its vote, but nobody answers. It must campaign again.
#[test]
fn a_takeover_without_answers_is_tried_again() {
    let mut group = group_led_by(1, ClockMode::BoundedUncertainty);
    let mut successor = group.nodes[1].take().unwrap();
    group.node(1).request_takeover(2);
    let now = group.now;
    for (to, frame) in group.nodes[0].as_mut().unwrap().drain(now) {
        if to == 2 {
            let envelope = decode_envelope(&frame, DEFAULT_MAX_BODY_BYTES).unwrap();
            successor.replica.step_wire(envelope, at(now), now, 400);
        }
    }
    assert_eq!(successor.replica.role(), Role::Candidate);
    for _ in 0..60 {
        group.run(1);
        let now = group.now;
        let _ = successor.replica.tick(at(now), 0, now);
        drop(successor.drain(now));
    }
    assert_eq!(successor.replica.role(), Role::PreCandidate);
}

/// The request alone must not reach a replica that lacks committed entries.
#[test]
fn takeover_is_not_sent_to_a_replica_that_lacks_committed_entries() {
    let mut group = group_led_by(1, ClockMode::BoundedUncertainty);
    let successor = group.nodes[1].take();
    assert!(group.write());
    group.run(5);
    group.node(1).request_takeover(2);
    let now = group.now;
    for (to, frame) in group.nodes[0].as_mut().unwrap().drain(now) {
        let envelope = decode_envelope(&frame, DEFAULT_MAX_BODY_BYTES).unwrap();
        let is_takeover = matches!(
            envelope.payload,
            WirePayload::Consensus {
                msg: NetMsg::TakeoverHandoff { .. },
                ..
            }
        );
        assert!(!is_takeover, "sent to {to}");
    }
    group.nodes[1] = successor;
}

/// A new leader knows nothing about a replica that has not answered in this term, so it does not
/// ask that replica to take over before the first answer.
#[test]
fn takeover_is_not_sent_before_the_target_has_answered_in_this_term() {
    let mut group = group_led_by(1, ClockMode::BoundedUncertainty);
    let absent = group.nodes[1].take();
    group.node(1).request_takeover(3);
    group.run(20);
    assert_eq!(group.node(3).role(), Role::Leader, "{:?}", group.states());
    group.nodes[1] = absent;
    group.node(3).request_takeover(2);
    let now = group.now;
    for (to, frame) in group.nodes[2].as_mut().unwrap().drain(now) {
        let envelope = decode_envelope(&frame, DEFAULT_MAX_BODY_BYTES).unwrap();
        let is_takeover = matches!(
            envelope.payload,
            WirePayload::Consensus {
                msg: NetMsg::TakeoverHandoff { .. },
                ..
            }
        );
        assert!(!is_takeover, "sent to {to}");
    }
    // One answer from node 2 is enough.
    group.run(2);
    group.node(3).request_takeover(2);
    group.run(20);
    assert_eq!(group.node(2).role(), Role::Leader, "{:?}", group.states());
}

/// A target with a longer log from an older term must not be asked to take over. It would depose
/// the healthy leader with a forced vote and then lose the election, because the other voters
/// hold newer entries.
#[test]
fn takeover_is_not_sent_to_a_target_with_an_older_log() {
    let mut group = group_led_by(1, ClockMode::BoundedUncertainty);
    let committed = group.node(1).commit_index();
    // Node 2 leads for a moment and stores entries that nobody else stores.
    group.node(1).request_takeover(2);
    group.run(20);
    assert_eq!(group.node(2).role(), Role::Leader);
    let one = group.nodes[0].take();
    let three = group.nodes[2].take();
    for _ in 0..3 {
        assert!(group.write());
    }
    group.run(3);
    let two = group.nodes[1].take();
    // Nodes 1 and 3 elect node 3. It still waits for the lease of node 1.
    group.nodes[0] = one;
    group.nodes[2] = three;
    group.run(60);
    if group.node(3).role() != Role::Leader {
        group.leader().unwrap().replica.request_takeover(3);
        group.run(5);
    }
    assert_eq!(group.node(3).role(), Role::Leader, "{:?}", group.states());
    // Node 2 is back. It holds the committed prefix and, above it, its own older entries.
    group.nodes[1] = two;
    group.run(2);
    let older = group.node(2).kernel_state().persisted.log.last_index();
    assert!(older > committed, "node 2 no longer has extra entries");
    assert!(
        group.node(2).kernel_state().persisted.log.last_term() < group.node(3).term(),
        "the extra entries of node 2 are not from an older term"
    );
    // The leader has one entry that node 2 has not stored. It cannot commit it yet.
    assert!(group.write());
    assert_eq!(
        group.node(3).commit_index(),
        committed,
        "the leader no longer waits for the lease of node 1"
    );
    group.node(3).request_takeover(2);
    let mut deposed = false;
    for _ in 0..20 {
        group.run(1);
        if group.node(3).role() != Role::Leader {
            deposed = true;
        }
    }
    assert!(
        !deposed,
        "the healthy leader was deposed: {:?}",
        group.states()
    );
    // Once node 2 holds every entry, the same request does the handover.
    group.node(3).request_takeover(2);
    group.run(20);
    assert_eq!(group.node(2).role(), Role::Leader, "{:?}", group.states());
}

/// On its own, `request_takeover` is a single attempt. While the leader has entries that the
/// target has not stored, nothing happens, and the leader does not ask again later.
#[test]
fn a_takeover_request_on_its_own_is_a_single_attempt() {
    let mut group = group_led_by(1, ClockMode::BoundedUncertainty);
    let behind = group.nodes[1].take();
    assert!(group.write());
    group.run(5);
    // Node 2 lacks the newest entry, so the request changes nothing.
    group.nodes[1] = behind;
    group.node(1).request_takeover(2);
    group.run(20);
    assert_eq!(group.node(1).role(), Role::Leader, "{:?}", group.states());
    assert_ne!(group.node(2).role(), Role::Leader, "{:?}", group.states());
    // Node 2 holds every entry now, but the leader does not ask again by itself.
    assert_eq!(
        group.node(2).kernel_state().volatile.vol_log.last_index(),
        group.node(1).kernel_state().volatile.vol_log.last_index(),
        "node 2 did not catch up"
    );
    group.run(20);
    assert_eq!(group.node(1).role(), Role::Leader, "{:?}", group.states());
    // A second request does the handover.
    group.node(1).request_takeover(2);
    group.run(20);
    assert_eq!(group.node(2).role(), Role::Leader, "{:?}", group.states());
}

/// A leader that still waits for the lease of an earlier leader cannot commit its `EndLease`
/// entry at once. It must wait for that lease instead of stepping down first, and must not serve
/// a read while it waits.
fn assert_handover_waits_for_an_older_lease(mode: ClockMode) {
    let mut group = group_led_by(1, mode);
    group.node(1).request_takeover(2);
    group.run(20);
    assert_eq!(group.node(2).role(), Role::Leader, "{:?}", group.states());
    // Node 2 still waits for the lease of node 1, so it cannot commit an entry of its own term.
    let committed = group.node(2).commit_index();
    assert!(group.write());
    group.run(5);
    assert_eq!(
        group.node(2).commit_index(),
        committed,
        "node 2 does not wait for the lease of node 1"
    );
    let start = group.now;
    let end = group
        .node(2)
        .propose_end_lease(at(start))
        .expect("EndLease admitted");
    group.node(2).request_takeover(3);
    while group.node(2).commit_index() < end {
        assert!(
            group.now < start + 3 * LEASE_TICKS,
            "the EndLease entry never committed: {:?}",
            group.states()
        );
        assert_eq!(
            group.node(2).role(),
            Role::Leader,
            "the leader stepped down before the EndLease entry could commit: {:?}",
            group.states()
        );
        assert!(
            !can_read(&mut group, 2),
            "node 2 served a read after proposing EndLease"
        );
        group.run(1);
    }
    while group.node(3).role() != Role::Leader {
        assert!(
            group.now < start + 3 * LEASE_TICKS,
            "nobody took over: {:?}",
            group.states()
        );
        group.run(1);
    }
    let first = group.node(3).commit_index();
    assert!(group.write());
    group.run(20);
    assert!(
        group.node(3).commit_index() > first,
        "the successor waited for a lease: {:?}",
        group.states()
    );
}

#[test]
fn handover_waits_for_an_older_lease_with_bounded_clocks() {
    assert_handover_waits_for_an_older_lease(ClockMode::BoundedUncertainty);
}

#[test]
fn handover_waits_for_an_older_lease_with_local_clocks() {
    assert_handover_waits_for_an_older_lease(ClockMode::LocalMonotonic);
}

/// Hosts that are slow to store commit hints hold back new writes, but not a handover.
#[test]
fn end_lease_commits_while_the_hosts_store_no_commit_hints() {
    let mut group = group_led_by(1, ClockMode::BoundedUncertainty);
    for node in group.nodes.iter_mut().flatten() {
        node.stores_hints = false;
    }
    while group.write() {
        group.run(5);
    }
    let now = at(group.now);
    let end = group.node(1).propose_end_lease(now).unwrap();
    group.run(20);
    assert!(
        group.commits().iter().all(|&c| c >= end),
        "{:?}",
        group.states()
    );
}
