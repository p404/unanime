//! A replica finds damaged WAL entries while it runs.
//!
//! One of three replicas is down in most tests, so every commit needs the copies of both others.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::indexing_slicing)]

mod support;

use support::{Group, Node, at, group_with_entries};
use unanime_kernel::{CtrlSlotStatus, NetMsg, NodeId, Role};
use unanime_net::{Lane, WireEnvelope, WirePayload};

/// Returns a group with four entries and one replica down, and the positions of the leader and the
/// follower.
fn group_of_two() -> (Group, usize, usize) {
    let mut group = group_with_entries(4);
    let is_leader = |n: &Option<Node>| n.as_ref().unwrap().replica.role() == Role::Leader;
    let leader = group.nodes.iter().position(is_leader).unwrap();
    group.nodes[(leader + 1) % 3] = None;
    (group, leader, (leader + 2) % 3)
}

fn node(group: &mut Group, position: usize) -> &mut Node {
    group.nodes[position].as_mut().unwrap()
}

fn listed(group: &mut Group, position: usize) -> u64 {
    let state = node(group, position).replica.kernel_state();
    state.persisted.log.last_index()
}

fn waiting(group: &mut Group, position: usize) -> Vec<u64> {
    let writes = node(group, position).waiting_writes.iter();
    writes.map(|w| w.1.index).collect()
}

#[test]
fn write_that_is_stored_while_an_older_entry_is_damaged_counts() {
    for on_leader in [false, true] {
        for damaged in 1..=4 {
            let (mut group, leader, follower) = group_of_two();
            let position = if on_leader { leader } else { follower };
            node(&mut group, position).damage_after_writes = [damaged].into();
            assert!(group.write());
            group.run(300);
            let case = format!("entry {damaged}, leader {on_leader}");
            assert_eq!(group.commits(), [5, 5], "{case}");
            group.assert_commits_a_new_write();
        }
    }
}

/// The host stores a new entry and the repair of an older one, and confirms both with the repair.
#[test]
fn write_that_is_confirmed_together_with_a_repair_counts() {
    let (mut group, leader, _) = group_of_two();
    let replica = node(&mut group, leader);
    replica.has_slow_disk = true;
    replica.confirms_batches = true;
    replica.damage(1);
    assert!(group.write());
    group.run(20);
    let now = group.now;
    assert_eq!(waiting(&mut group, leader), [5, 1]);
    node(&mut group, leader).store_writes(2, now);
    group.run(100);
    assert_eq!(group.commits(), [5, 5]);
}

/// The leader compacts the damaged entry, so no repair will arrive.
#[test]
fn write_that_is_stored_before_the_damaged_entry_is_compacted_counts() {
    let (mut group, leader, _) = group_of_two();
    let replica = node(&mut group, leader);
    replica.has_slow_disk = true;
    replica.damage(1);
    assert!(group.write());
    group.run(1);
    let now = group.now;
    let replica = node(&mut group, leader);
    replica.store_writes(1, now);
    replica.compact(now);
    group.run(100);
    assert_eq!(group.commits(), [5, 5]);
}

/// The host stores entry 5, finds it damaged, stores entry 6 and confirms it. With `older`, entry 1
/// was damaged before, so entry 5 does not count yet although the host confirmed it.
fn entry_is_written_again(on_leader: bool, older: bool) {
    let case = format!("leader {on_leader}, older {older}");
    let (mut group, leader, follower) = group_of_two();
    let position = if on_leader { leader } else { follower };
    let replica = node(&mut group, position);
    replica.has_slow_disk = true;
    replica.confirms_batches = !older;
    assert!(group.write() && group.write() && group.write());
    group.run(1);
    let now = group.now;
    assert_eq!(waiting(&mut group, position), [5, 6, 7], "{case}");
    let replica = node(&mut group, position);
    if older {
        replica.damage(1);
        replica.store_writes(1, now);
        replica.damage(5);
        replica.store_writes(1, now);
    } else {
        replica.damage_after_writes = [5].into();
        replica.store_writes(2, now);
    }
    assert_eq!(listed(&mut group, position), 4, "{case}");

    // The host takes the new write of entry 5, but entry 7 comes first.
    node(&mut group, position).drain(now);
    assert_eq!(waiting(&mut group, position), [7, 5], "{case}");
    node(&mut group, position).store_writes(1, now);
    assert_eq!(listed(&mut group, position), 4, "{case}");

    node(&mut group, position).has_slow_disk = false;
    group.run(300);
    assert_eq!(group.commits(), [7, 7], "{case}");
    group.assert_commits_a_new_write();
}

#[test]
fn entry_that_is_damaged_before_it_counts_is_written_again() {
    for on_leader in [false, true] {
        entry_is_written_again(on_leader, false);
        entry_is_written_again(on_leader, true);
    }
}

/// Sends a message from the replica at position `from` to one that is not in the group now.
fn send(to: &mut Node, from: usize, msg: NetMsg, body: Vec<u8>, now: u64) {
    let envelope = WireEnvelope {
        from: from as NodeId + 1,
        to: to.replica.kernel_state().cfg.self_id,
        lane: Lane::Data,
        payload: WirePayload::Consensus { msg, body },
    };
    to.replica.step_wire(envelope, at(now), now, 400);
}

/// The leader sends the entry after `prev`, or a heartbeat. Returns where the log of `alone` ends.
fn append(group: &mut Group, alone: &mut Node, prev: u64, is_heartbeat: bool) -> u64 {
    let is_leader = |n: &Option<Node>| {
        let role = n.as_ref().map(|n| n.replica.role());
        role == Some(Role::Leader)
    };
    let leader = group.nodes.iter().position(is_leader).unwrap();
    let now = group.now;
    let sender = node(group, leader);
    let log = sender.replica.kernel_state().persisted.log;
    let before = log.get(prev).unwrap();
    let entry = log.get(prev + 1).filter(|_| !is_heartbeat);
    let body = entry.map(|e| sender.wal.read_payload(e.index).unwrap().unwrap());
    let msg = NetMsg::AppendReq {
        term: sender.replica.term(),
        prev_idx: prev,
        prev_term: before.term,
        prev_hash: before.entry_hash,
        entry,
        leader_commit: 4,
    };
    send(alone, leader, msg, body.unwrap_or_default(), now);
    let state = alone.replica.kernel_state();
    state.volatile.vol_log.last_index()
}

/// The leader sends its copy of an entry that `alone` has damaged. `alone` takes the write.
fn repair(group: &mut Group, alone: &mut Node, index: u64) {
    let is_leader = |n: &Option<Node>| n.as_ref().is_some_and(|n| n.replica.role() == Role::Leader);
    let leader = group.nodes.iter().position(is_leader).unwrap();
    let now = group.now;
    let sender = node(group, leader);
    let entry = sender.replica.kernel_state().persisted.log.get(index);
    let body = sender.wal.read_payload(index).unwrap().unwrap();
    let msg = NetMsg::CtrlRepairResp {
        term: sender.replica.term(),
        index,
        status: CtrlSlotStatus::Present(entry.unwrap()),
    };
    send(alone, leader, msg, body, now);
    let _ = alone.drain(now);
}

/// Returns a group of three, the position of a follower, and that follower outside the group. It has
/// taken the writes of `count` entries after entry 4. It then heard nothing for a while and started
/// an election, so the next message of the leader makes it drop these entries.
fn follower_before_a_reset(count: u64) -> (Group, usize, Node) {
    let mut group = group_with_entries(4);
    let is_leader = |n: &Option<Node>| n.as_ref().unwrap().replica.role() == Role::Leader;
    let leader = group.nodes.iter().position(is_leader).unwrap();
    let follower = (leader + 1) % 3;
    node(&mut group, follower).has_slow_disk = true;
    for _ in 0..count {
        assert!(group.write());
    }
    group.run(1);
    let mut alone = group.nodes[follower].take().unwrap();
    assert_eq!(alone.waiting_writes.len() as u64, count);
    for _ in 0..40 {
        group.run(1);
        let _ = alone.replica.tick(at(group.now), 0, group.now);
    }
    assert_eq!(alone.replica.role(), Role::PreCandidate);
    (group, follower, alone)
}

/// The host finds entry 5 damaged after the log dropped it, and the leader sends it again. A late
/// confirmation of the first write must not count.
#[test]
fn entry_that_is_damaged_after_the_log_dropped_it_is_written_again() {
    let (mut group, follower, mut alone) = follower_before_a_reset(1);
    let now = group.now;
    assert_eq!(append(&mut group, &mut alone, 4, true), 4);
    alone.damage(5);
    assert_eq!(append(&mut group, &mut alone, 4, false), 5);
    alone.store_writes(1, now);
    let state = alone.replica.kernel_state();
    assert_eq!(state.persisted.log.last_index(), 4);

    alone.has_slow_disk = false;
    group.nodes[follower] = Some(alone);
    group.run(300);
    assert_eq!(group.commits(), [5; 3]);
    group.assert_commits_a_new_write();
}

/// The log drops entries 5 and 6 and gets them again. The host has dropped the first write of entry
/// 5, but runs the first write of entry 6.
#[test]
fn entry_below_a_confirmed_write_counts_only_if_it_is_written() {
    let (mut group, follower, mut alone) = follower_before_a_reset(2);
    let now = group.now;
    assert_eq!(append(&mut group, &mut alone, 4, true), 4);
    alone.waiting_writes.pop_front();
    assert_eq!(append(&mut group, &mut alone, 4, false), 5);
    assert_eq!(append(&mut group, &mut alone, 5, false), 6);
    alone.store_writes(1, now);
    assert_eq!(alone.wal_writes.last(), Some(&6));
    alone.assert_counts_only_intact_entries();

    alone.has_slow_disk = false;
    group.nodes[follower] = Some(alone);
    group.run(300);
    assert_eq!(group.commits(), [6; 3]);
    group.assert_commits_a_new_write();
}

/// The host stores the repair of the higher entry first. The log starts above a snapshot.
#[test]
fn repairs_above_a_snapshot_count_in_any_order() {
    let (mut group, _, follower) = group_of_two();
    let now = group.now;
    node(&mut group, follower).compact(now);
    for _ in 0..3 {
        assert!(group.write());
        group.run(5);
    }
    let replica = node(&mut group, follower);
    replica.has_slow_disk = true;
    replica.damage(7);
    replica.damage(6);
    group.run(1);
    assert_eq!(waiting(&mut group, follower), [7, 6]);
    let now = group.now;
    node(&mut group, follower).store_writes(2, now);
    assert!(!has_damage(&mut group, follower));
}

/// Entries 2 and 3 are damaged. When the leader is back, the log gives up the repair of entry 3, and
/// asks for both. The host has dropped the first write of entry 3. It confirms the write of entry 2
/// before it runs the new one of entry 3.
#[test]
fn repair_that_the_log_gave_up_does_not_count() {
    let (mut group, follower, mut alone) = follower_before_a_reset(0);
    let now = group.now;
    alone.damage(3);
    alone.damage(2);
    repair(&mut group, &mut alone, 3);
    append(&mut group, &mut alone, 4, true);
    repair(&mut group, &mut alone, 2);
    repair(&mut group, &mut alone, 3);
    let taken: Vec<u64> = alone.waiting_writes.iter().map(|w| w.1.index).collect();
    assert_eq!(taken, [3, 2, 3]);
    alone.waiting_writes.pop_front();
    alone.store_writes(1, now);
    alone.assert_counts_only_intact_entries();

    alone.has_slow_disk = false;
    group.nodes[follower] = Some(alone);
    group.run(300);
    assert!(!has_damage(&mut group, follower));
    group.assert_commits_a_new_write();
}

/// Returns a group of two in which the follower found entry 4 and then entry 3 damaged, or only entry
/// 4, and has taken the repairs. Its disk is slow.
fn group_with_taken_repairs(damaged: &[u64]) -> (Group, usize, usize) {
    let (mut group, leader, follower) = group_of_two();
    let replica = node(&mut group, follower);
    replica.has_slow_disk = true;
    for &index in damaged {
        replica.damage(index);
    }
    group.run(1);
    let mut repairs = waiting(&mut group, follower);
    repairs.sort_unstable_by(|a, b| b.cmp(a));
    assert_eq!(repairs, damaged);
    (group, leader, follower)
}

fn has_damage(group: &mut Group, position: usize) -> bool {
    let state = node(group, position).replica.kernel_state();
    state.persisted.log.has_any_faulty()
}

/// The host finds the repaired copy damaged too, before it confirms the repair. Its confirmation comes
/// when the next repair is already on its way.
#[test]
fn confirmation_of_a_damaged_repair_does_not_count() {
    let (mut group, _, follower) = group_with_taken_repairs(&[4]);
    let (pid, entry) = node(&mut group, follower).run_write();
    node(&mut group, follower).damage(4);
    group.run(1);
    assert_eq!(waiting(&mut group, follower), [4]);
    let now = group.now;
    node(&mut group, follower).confirm(pid, entry, now);
    node(&mut group, follower).assert_counts_only_intact_entries();
    assert!(has_damage(&mut group, follower));
    node(&mut group, follower).store_writes(1, now);
    assert!(!has_damage(&mut group, follower));
}

/// Both copies are intact, so the replica must not need its peers for either.
#[test]
fn repairs_that_are_confirmed_together_all_count() {
    let (mut group, _, follower) = group_with_taken_repairs(&[4, 3]);
    group.run(2);
    let now = group.now;
    let replica = node(&mut group, follower);
    replica.confirms_batches = true;
    replica.store_writes(2, now);
    assert!(!has_damage(&mut group, follower));
}

/// The other replicas have lost the entry, but this one has it again and only has to write it.
#[test]
fn replica_with_a_repair_on_its_way_does_not_halt() {
    let answers = [
        (CtrlSlotStatus::Faulty, 0),
        (CtrlSlotStatus::Nack, 0),
        (CtrlSlotStatus::Nack, 1),
    ];
    for (last_status, newer) in answers {
        let (mut group, leader, follower) = group_with_taken_repairs(&[4]);
        let now = group.now;
        let third = 3 - leader - follower;
        let replica = node(&mut group, follower);
        let term = replica.replica.term();
        for (peer, status, term) in [
            (leader, CtrlSlotStatus::Faulty, term),
            (third, last_status, term + newer),
        ] {
            let msg = NetMsg::CtrlRepairReq { term, index: 4 };
            send(replica, peer, msg, Vec::new(), now);
            // The peer would take the answer that this copy is damaged for final.
            assert!(replica.drain(now).is_empty());
            let msg = NetMsg::CtrlRepairResp {
                term,
                index: 4,
                status,
            };
            send(replica, peer, msg, Vec::new(), now);
        }
        assert_eq!(replica.replica.kernel_state().volatile.halted, None);
        replica.store_writes(1, now);
        assert!(!has_damage(&mut group, follower));
    }
}

/// A replica restarts without the header of entry 2. The repair is on its way when a new leader sends
/// its first entry. The intact entry 3 must stay.
#[test]
fn entry_behind_a_repair_on_its_way_stays() {
    let (mut disks, now) = group_with_entries(3).stop();
    disks[2].lose_header(2, true);
    let mut group = Group::open(disks, now);
    let replica = node(&mut group, 2);
    replica.has_slow_disk = true;
    replica.stores_terms_late = true;
    let has_repair = |group: &mut Group| {
        let state = node(group, 2).replica.kernel_state();
        !state.volatile.vol_log.has_any_faulty()
            && state.persisted.term < state.volatile.staged_term
    };
    for _ in 0..400 {
        group.run(1);
        if group.leader().is_some() && has_repair(&mut group) {
            break;
        }
    }
    assert!(has_repair(&mut group) && has_damage(&mut group, 2));
    assert!(group.write());
    group.run(1);
    assert_eq!(listed(&mut group, 2), 3);
    let now = group.now;
    node(&mut group, 2).store_writes(1, now);
    assert!(!has_damage(&mut group, 2));
    assert_eq!(listed(&mut group, 2), 3);
}
