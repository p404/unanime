//! Planned leader handover with `EndLease`.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing
)]

mod support;

use support::{Disk, Group, LEASE_TICKS, Node, at};
use unanime_kernel::{ClockMode, NodeId, ReadAuth, Role};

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
