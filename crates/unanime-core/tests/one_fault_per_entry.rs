//! Groups with at most one disk fault per entry, and with another replica gone or slow. A replica that
//! can be reached has a good copy or a snapshot of every entry, so the group must go on. Section 4 of
//! `docs/correctness-spec.md` lists the cases in which it still cannot.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::indexing_slicing)]

mod support;

use support::{Disk, Group, Node, at, group_with_entries};
use unanime_core::ReadyWork;
use unanime_kernel::{ClockMode, NetMsg, Role, SnapshotAnchor};
use unanime_net::{DEFAULT_MAX_BODY_BYTES, WirePayload, decode_envelope, encode_envelope};
use unanime_storage::BlockDevice;

fn node(group: &mut Group, id: usize) -> &mut Node {
    group.nodes[id - 1].as_mut().unwrap()
}

fn receive(node: &mut Node, frame: &[u8], now: u64) {
    let envelope = decode_envelope(frame, DEFAULT_MAX_BODY_BYTES).unwrap();
    node.replica.step_wire(envelope, at(now), now, 400);
}

/// Delivers what `passes` lets through: sender, receiver and message. The rest gets lost.
fn deliver_if(group: &mut Group, passes: impl Fn(usize, usize, &NetMsg) -> bool) -> bool {
    let now = group.now;
    let mut frames = Vec::new();
    for (from, node) in group.nodes.iter_mut().enumerate() {
        if let Some(node) = node {
            let sent = node.drain(now).into_iter();
            frames.extend(sent.map(|(to, frame)| (from + 1, usize::from(to), frame)));
        }
    }
    let any = !frames.is_empty();
    for (from, to, frame) in frames {
        let envelope = decode_envelope(&frame, DEFAULT_MAX_BODY_BYTES).unwrap();
        let lost = match &envelope.payload {
            WirePayload::Consensus { msg, .. } => !passes(from, to, msg),
            _ => false,
        };
        if !lost && let Some(Some(node)) = group.nodes.get_mut(to - 1) {
            node.replica.step_wire(envelope, at(now), now, 400);
        }
    }
    any
}

/// Runs the group while nobody hears the replicas in `alone`, and they hear nobody.
fn run_without(group: &mut Group, ticks: u64, alone: &[usize]) {
    let is_heard = |from, to, _: &NetMsg| !alone.contains(&from) && !alone.contains(&to);
    for _ in 0..ticks {
        group.tick();
        for _ in 0..8 {
            if !deliver_if(group, is_heard) {
                break;
            }
        }
    }
}

const NOBODY: &[usize] = &[1, 2, 3];

fn fresh_group() -> Group {
    let mut group = Group::open(vec![Disk::fresh(), Disk::fresh(), Disk::fresh()], 10);
    group.run(60);
    group
}

fn leader(group: &Group, except: usize) -> Option<usize> {
    let leads = |id: &usize| {
        let node = group.nodes[id - 1].as_ref();
        node.is_some_and(|n| n.replica.role() == Role::Leader)
    };
    (1..=3).filter(|&id| id != except).find(leads)
}

/// Runs the group without `alone` until another replica leads.
fn next_leader(group: &mut Group, alone: usize) -> usize {
    loop {
        if let Some(id) = leader(group, alone) {
            return id;
        }
        assert!(group.now < 20_000, "no leader");
        run_without(group, 1, &[alone]);
    }
}

fn write_on(group: &mut Group, id: usize, size: usize) {
    group.next_seq += 1;
    let (seq, now) = (group.next_seq, group.now);
    let replica = &mut node(group, id).replica;
    let index = replica.propose(9, seq, 1, vec![seq as u8; size], at(now));
    assert!(index.is_some(), "replica {id} does not lead");
}

fn last_index(group: &mut Group, id: usize) -> u64 {
    let state = node(group, id).replica.kernel_state();
    state.persisted.log.last_index()
}

fn store_snapshot(node: &mut Node, anchor: SnapshotAnchor) {
    let mut next = node.superblock.current().next_update();
    next.snapshot_anchor = anchor;
    node.superblock.commit_update(next).unwrap();
}

/// Compacts up to `upto`, as a host does that took its snapshot before the newest entries.
fn compact_to(group: &mut Group, id: usize, upto: u64) {
    let now = group.now;
    let node = node(group, id);
    let anchor = node.replica.build_local_snapshot_anchor(upto, 0).unwrap();
    store_snapshot(node, anchor);
    node.replica.complete_local_compaction(upto, 0, at(now));
    node.wal.recycle_upto(upto).unwrap();
}

/// Starts the replica again on its disk, or on `disk`.
fn start_again(group: &mut Group, id: usize, disk: Option<Disk>) {
    let old = group.nodes[id - 1].take();
    let disk = disk.unwrap_or_else(|| old.unwrap().into_disk());
    let now = group.now + 5;
    let node = Node::open(disk, id as u16, now, ClockMode::BoundedUncertainty);
    group.nodes[id - 1] = Some(node);
    group.now = now;
}

/// Whether the group elects a leader and all replicas that run commit a new write.
fn goes_on(group: &mut Group) -> bool {
    for _ in 0..40 {
        group.run(100);
        let before = group.commits().into_iter().max().unwrap();
        if group.leader().is_some() && group.write() {
            group.run(300);
            if group.commits().into_iter().all(|c| c > before) {
                return true;
            }
        }
    }
    false
}

/// Replica C leads and commits two entries. Alone, it adds `by_c` more. F leads next, and alone it
/// adds `by_f` entries of a later term from the same index on. Returns the group, C and F.
fn two_lonely_leaders(by_c: usize, by_f: usize) -> (Group, usize, usize) {
    let mut group = fresh_group();
    let c = leader(&group, 0).unwrap();
    for _ in 0..2 {
        write_on(&mut group, c, 256);
        group.run(5);
    }
    group.run(40);
    assert_eq!(group.commits(), vec![2; 3]);
    for _ in 0..by_c {
        write_on(&mut group, c, 256);
        run_without(&mut group, 1, NOBODY);
    }
    let f = next_leader(&mut group, c);
    for _ in 0..by_f {
        write_on(&mut group, f, 256);
        run_without(&mut group, 1, NOBODY);
    }
    run_without(&mut group, 60, NOBODY);
    (group, c, f)
}

/// Runs C and F until F wants to store the snapshot of C, and returns the work of its host.
fn until_the_snapshot(group: &mut Group, c: usize, f: usize) -> ReadyWork {
    loop {
        group.tick();
        let now = group.now;
        assert!(now < 5_000, "no offer");
        for _ in 0..8 {
            for (to, frame) in node(group, c).drain(now) {
                if usize::from(to) == f {
                    receive(node(group, f), &frame, now);
                }
            }
            let host = node(group, f);
            let work = host.replica.take_ready();
            let terms = work.persist_hard_states.iter().copied();
            host.waiting_terms.extend(terms);
            host.store_terms(now);
            if !work.persist_snapshots.is_empty() {
                return work;
            }
            assert!(work.persist_wal.is_empty() && work.truncate_wal_suffix_above.is_none());
            for envelope in work.sends.iter().filter(|e| usize::from(e.to) == c) {
                receive(node(group, c), &encode_envelope(envelope), now);
            }
        }
    }
}

/// C commits its old entry 3 through entry 4 of a later term, and its snapshot ends with entry 3. F
/// has other entries 3 and 4, and entry 1 is damaged. F takes the snapshot, and its host stops before
/// or after it is stored. Entry 4 of F must not look damaged then: nobody has it.
#[test]
fn crash_does_not_undo_an_offered_snapshot() {
    for (is_stored, damaged) in [(false, vec![1]), (true, vec![])] {
        let (mut group, c, f) = two_lonely_leaders(1, 2);
        while next_leader(&mut group, f) != c {
            run_without(&mut group, 1, &[f]);
        }
        write_on(&mut group, c, 256);
        run_without(&mut group, 400, &[f]);
        assert_eq!(node(&mut group, c).replica.commit_index(), 4);
        compact_to(&mut group, c, 3);

        let (mut disks, now) = group.stop();
        disks[f - 1].damage_payload(1);
        let mut group = Group::open(disks, now);
        group.nodes[6 - c - f - 1] = None;
        assert_eq!(node(&mut group, f).faulty_at_boot, [1]);
        let work = until_the_snapshot(&mut group, c, f);
        let host = node(&mut group, f);
        assert_eq!(work.truncate_wal_suffix_above, Some(3));
        host.wal.truncate_suffix_above(3).unwrap();
        if is_stored {
            store_snapshot(host, work.persist_snapshots[0].1);
        }
        start_again(&mut group, f, None);
        assert_eq!(node(&mut group, f).faulty_at_boot, damaged);
        assert!(goes_on(&mut group), "stored: {is_stored}");
    }
}

/// F has other entries than the group, the first one is damaged and the header of the last one is
/// lost. The entry of F where the snapshot ends is intact and no slot below it is lost. So it is the
/// last one that F stored there, and what the lost slot held cannot be committed.
#[test]
fn snapshot_replaces_a_lost_slot_that_cannot_be_committed() {
    for is_lost in [false, true] {
        let (mut group, _, f) = two_lonely_leaders(0, 3);
        let keeper = next_leader(&mut group, f);
        write_on(&mut group, keeper, 256);
        write_on(&mut group, keeper, 256);
        run_without(&mut group, 400, &[f]);
        compact_to(&mut group, keeper, 4);

        // F hears of the new term, and its host stops before F repairs its log.
        let term = node(&mut group, keeper).replica.term();
        while node(&mut group, f).replica.kernel_state().persisted.term != term {
            group.tick();
            let now = group.now;
            for (to, frame) in node(&mut group, keeper).drain(now) {
                if usize::from(to) == f {
                    receive(node(&mut group, f), &frame, now);
                }
            }
            let host = node(&mut group, f);
            let work = host.replica.take_ready();
            host.waiting_terms.extend(work.persist_hard_states);
            host.store_terms(now);
        }
        let (mut disks, now) = group.stop();
        disks[f - 1].damage_payload(1);
        if is_lost {
            disks[f - 1].corrupt_header(5);
        }
        let mut group = Group::open(disks, now);
        group.nodes[6 - f - keeper - 1] = None;
        assert!(goes_on(&mut group), "lost: {is_lost}");
    }
}

/// The header of entry 2 of F is corrupt. Its host stores a snapshot of all entries, from a peer or
/// its own, and stops before it recycles the WAL. The corrupt header must not count as one of an
/// entry that is a whole ring further on.
#[test]
fn crash_before_a_corrupt_header_is_recycled_is_harmless() {
    let (c, f, x) = (1, 2, 3);
    let mut group = group_with_entries(3);
    let now = group.now;
    node(&mut group, c).compact(now);
    let (mut disks, now) = group.stop();
    disks[f - 1].corrupt_header(2);
    let mut group = Group::open(disks, now);
    group.nodes[x - 1] = None;
    assert_eq!(node(&mut group, f).faulty_at_boot, [2]);
    let work = until_the_snapshot(&mut group, c, f);
    store_snapshot(node(&mut group, f), work.persist_snapshots[0].1);
    start_again(&mut group, f, None);
    assert_eq!(node(&mut group, f).faulty_at_boot, []);
    assert!(goes_on(&mut group));

    let mut group = group_with_entries(3);
    let host = node(&mut group, f);
    let anchor = host.replica.build_local_snapshot_anchor(3, 0).unwrap();
    store_snapshot(host, anchor);
    let (mut disks, now) = group.stop();
    disks[f - 1].corrupt_header(2);
    let mut group = Group::open(disks, now);
    group.nodes[x - 1] = None;
    assert_eq!(node(&mut group, f).faulty_at_boot, []);
    assert!(goes_on(&mut group));
}

/// All entries are intact on all replicas, and one bit flips in a header slot that holds no entry.
#[test]
fn corrupt_header_of_an_unused_slot_is_harmless() {
    for (slot, is_compacted) in [(10, false), (2, true)] {
        let mut group = group_with_entries(3);
        let now = group.now;
        if is_compacted {
            group
                .nodes
                .iter_mut()
                .flatten()
                .for_each(|n| n.compact(now));
        }
        let (mut disks, now) = group.stop();
        disks[1].corrupt_header(slot);
        let mut group = Group::open(disks, now);
        group.nodes[2] = None;
        assert_eq!(node(&mut group, 2).faulty_at_boot, [], "slot {slot}");
        assert!(goes_on(&mut group), "slot {slot}");
    }
}

/// The host of F finds the committed entry 3 damaged and writes it again from memory. Before that is
/// done, the leader goes away and F starts the next term itself. The repair must still count.
#[test]
fn repair_counts_when_this_replica_starts_the_next_term() {
    let is_no_repair = |_, _, msg: &NetMsg| {
        !matches!(
            msg,
            NetMsg::CtrlRepairReq { .. } | NetMsg::CtrlRepairResp { .. }
        )
    };
    for role in [Role::PreCandidate, Role::Candidate, Role::Leader] {
        let mut group = group_with_entries(4);
        group.run(100);
        let old = leader(&group, 0).unwrap();
        let f = old % 3 + 1;
        node(&mut group, f).has_slow_disk = true;
        node(&mut group, f).damage(3);
        deliver_if(&mut group, is_no_repair);
        assert_eq!(node(&mut group, f).waiting_writes[0].1.index, 3);
        group.nodes[old - 1] = None;
        while node(&mut group, f).replica.role() != role {
            assert!(group.now < 5_000, "it never gets to {role:?}");
            group.tick();
            while node(&mut group, f).replica.role() != role && deliver_if(&mut group, is_no_repair)
            {
            }
        }
        let now = group.now;
        let replica = node(&mut group, f);
        replica.store_writes(1, now);
        replica.assert_counts_only_intact_entries();
        let log = &replica.replica.kernel_state().persisted.log;
        assert!(!log.is_faulty(3), "{role:?}");
    }
}

/// A and X have compacted entries 1 to 3 and 1 to 5, and both lost the headers of the same entries
/// after that. Only B has those, and it is a term ahead. Two older entries of B are damaged, and a
/// snapshot repairs it. If B then told its term to A and X, they could no longer prove what their
/// lost slots held, and without them nobody can lead.
#[test]
fn repaired_replica_does_not_spread_its_term() {
    for delay in 0..=3 {
        for last_lost in [6, 7, 9] {
            assert!(
                goes_on_with_a_slow_link(6..=last_lost, delay),
                "6 to {last_lost} are lost, X is {delay} rounds late"
            );
        }
    }
}

fn goes_on_with_a_slow_link(lost: std::ops::RangeInclusive<u64>, delay: u64) -> bool {
    let mut group = fresh_group();
    let x = leader(&group, 0).unwrap();
    let a = if x == 1 { 2 } else { 1 };
    let b = 6 - x - a;
    for index in 1..=12 {
        write_on(&mut group, x, 256);
        group.run(25);
        match index {
            3 => compact_to(&mut group, a, 3),
            5 => compact_to(&mut group, x, 5),
            _ => {}
        }
    }
    assert_eq!(group.commits(), vec![12; 3]);

    // Everything starts again. B asks for votes, but its requests get lost.
    let (disks, now) = group.stop();
    let mut group = Group::open(disks, now);
    let old = node(&mut group, b).replica.kernel_state().persisted.term;
    while node(&mut group, b).replica.kernel_state().persisted.term == old {
        assert!(group.now < now + 5_000, "no newer term");
        group.now += 1;
        let t = group.now;
        let _ = node(&mut group, b).replica.tick(at(t), 0, t);
        for _ in 0..4 {
            deliver_if(&mut group, |_, _, msg| {
                matches!(msg, NetMsg::PreVoteReq { .. } | NetMsg::PreVoteResp { .. })
            });
        }
    }
    let (mut disks, now) = group.stop();
    for index in lost {
        disks[a - 1].corrupt_header(index);
        disks[x - 1].corrupt_header(index);
    }
    disks[b - 1].damage_payload(2);
    disks[b - 1].damage_payload(4);
    let mut group = Group::open(disks, now);

    // The messages of X arrive `delay` rounds later than the others.
    let mut waiting: Vec<(u64, usize, Vec<u8>)> = Vec::new();
    for round in 0..40_000 {
        if round % 8 == 0 {
            group.tick();
        }
        let now = group.now;
        for id in 1..=3 {
            let due = round + if id == x { delay } else { 0 };
            let sent = node(&mut group, id).drain(now).into_iter();
            waiting.extend(sent.map(|(to, frame)| (due, usize::from(to), frame)));
        }
        let (due, later) = waiting.into_iter().partition(|w| w.0 <= round);
        waiting = later;
        for (_, to, frame) in due {
            receive(node(&mut group, to), &frame, now);
        }
        if round % 800 == 0 && group.leader().is_some() {
            group.write();
        }
        if group.commits().iter().all(|&c| c > 12) {
            return true;
        }
    }
    false
}

/// F led and alone wrote entry 3. Then another replica led.
fn lonely_third_entry() -> (Group, usize) {
    let (mut group, f, next) = two_lonely_leaders(1, 0);
    assert_eq!(last_index(&mut group, f), 3);
    assert_ne!(f, next);
    (group, f)
}

/// F has no entry 3 any more. The power fails in the middle of its next write, and another replica
/// does not come back. What is left of the write must not look like a lost entry.
fn assert_torn_append_is_harmless(mut group: Group, f: usize) {
    let now = group.now;
    let l = loop {
        if let Some(id) = leader(&group, 0) {
            break id;
        }
        assert!(group.now < now + 400, "no leader");
        group.run(1);
    };
    group.run(30);
    let gone = if l == f { f % 3 + 1 } else { l };
    assert_eq!(last_index(&mut group, f), 2);
    node(&mut group, f).has_slow_disk = true;
    write_on(&mut group, l, 900);
    while node(&mut group, f).waiting_writes.is_empty() {
        run_without(&mut group, 1, &[6 - f - gone]);
    }
    let mut host = group.nodes[f - 1].take().unwrap();
    let (_, entry, body, truncate) = host.waiting_writes.pop_front().unwrap();
    assert_eq!((entry.index, body.len()), (3, 900));
    let wal = &mut host.wal;
    let offset = wal
        .stage_append_with_truncate(entry, &body, truncate)
        .unwrap();
    let mut disk = host.into_disk();
    let mut frame = vec![0; 156 + body.len()];
    disk.prepares.read_at(offset, &mut frame).unwrap();
    disk.prepares.simulate_power_loss();
    // All that reaches the disk is the start of the frame, up to a boundary behind its prefix.
    let first = 512 - offset as usize % 512;
    let written = if first < 152 { first + 512 } else { first };
    let ring = &mut disk.prepares;
    ring.inject_linear_torn_write(offset as usize, &frame, written);

    group.nodes[gone - 1] = None;
    start_again(&mut group, f, Some(disk));
    assert_eq!(node(&mut group, f).faulty_at_boot, []);
    assert!(goes_on(&mut group));
}

/// The header of entry 3 is corrupt, and the others say that they never had that entry.
#[test]
fn torn_append_after_a_dropped_tail_is_harmless() {
    let (group, f) = lonely_third_entry();
    let (mut disks, now) = group.stop();
    disks[f - 1].corrupt_header(3);
    let mut group = Group::open(disks, now);
    assert_eq!(node(&mut group, f).faulty_at_boot, [3]);
    assert_torn_append_is_harmless(group, f);
}
