//! Writes that go on while a compaction is unfinished, and a crash at each of its steps.

#![allow(clippy::unwrap_used, clippy::indexing_slicing)]

mod support;

use support::{Group, Node, at, group_with_entries};
use unanime_kernel::SnapshotAnchor;

const COMPACTED: u64 = 30;
const WRITTEN_MEANWHILE: u64 = 20;

/// How far a compaction got before the power failed.
#[derive(Clone, Copy, Debug, PartialEq, PartialOrd)]
enum Step {
    AnchorBuilt,
    AnchorDurable,
    Reported,
    Recycled,
}

fn store_anchor(node: &mut Node, anchor: SnapshotAnchor) {
    let mut next = node.superblock.current().next_update();
    next.snapshot_anchor = anchor;
    node.superblock.commit_update(next).unwrap();
}

/// Every replica builds an anchor, and the group then commits more writes before any replica
/// has stored it.
fn group_with_unfinished_compaction() -> (Group, Vec<SnapshotAnchor>) {
    let mut group = group_with_entries(COMPACTED);
    let live = group.nodes.iter().flatten();
    let anchors = live
        .map(|n| n.replica.build_local_snapshot_anchor(COMPACTED, 0).unwrap())
        .collect();
    write_and_commit(&mut group, WRITTEN_MEANWHILE);
    (group, anchors)
}

fn write_and_commit(group: &mut Group, count: u64) {
    for _ in 0..count {
        assert!(group.write(), "write refused: {:?}", group.states());
        group.run(5);
    }
    group.run(20);
    let expected = group.next_seq;
    assert_eq!(group.commits(), vec![expected; 3]);
}

fn advance(group: &mut Group, anchors: &[SnapshotAnchor], last: Step) {
    let now = group.now;
    for (node, anchor) in group.nodes.iter_mut().flatten().zip(anchors) {
        if last >= Step::AnchorDurable {
            store_anchor(node, *anchor);
        }
        if last >= Step::Reported {
            node.replica
                .complete_local_compaction(anchor.index, 0, at(now));
        }
        if last >= Step::Recycled {
            node.wal.recycle_upto(anchor.index).unwrap();
        }
    }
}

#[test]
fn writes_commit_while_a_compaction_is_unfinished() {
    let (mut group, anchors) = group_with_unfinished_compaction();
    advance(&mut group, &anchors, Step::Recycled);
    for node in group.nodes.iter().flatten() {
        let log = &node.replica.kernel_state().persisted.log;
        assert_eq!(log.anchor.index, COMPACTED);
        assert_eq!(log.last_index(), COMPACTED + WRITTEN_MEANWHILE);
    }
    // More entries than the window holds without the compaction.
    write_and_commit(&mut group, WRITTEN_MEANWHILE);
}

#[test]
fn crash_at_any_step_of_a_compaction_keeps_every_write() {
    for step in [
        Step::AnchorBuilt,
        Step::AnchorDurable,
        Step::Reported,
        Step::Recycled,
    ] {
        let (mut group, anchors) = group_with_unfinished_compaction();
        advance(&mut group, &anchors, step);
        if step >= Step::Reported {
            write_and_commit(&mut group, WRITTEN_MEANWHILE);
        }
        let written = group.next_seq;
        let (disks, now) = group.stop();

        let mut group = Group::open(disks, now);
        for node in group.nodes.iter().flatten() {
            assert!(node.faulty_at_boot.is_empty(), "{step:?}");
            let last = node.replica.kernel_state().persisted.log.last_index();
            assert_eq!(last, written, "{step:?}");
        }
        group.next_seq = written;
        group.run(600);
        group.assert_commits_a_new_write();
    }
}
