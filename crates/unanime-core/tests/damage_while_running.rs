//! A replica finds damaged WAL entries while it runs.
//!
//! One of three replicas is down in most tests, so every commit needs the copies of both others.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::indexing_slicing)]

mod support;

use support::{Group, Node, at, group_with_entries};
use unanime_kernel::{ClockMode, CtrlSlotStatus, EntryKind, EntryMeta, NetMsg, NodeId, Role};
use unanime_net::{Lane, WireEnvelope, WirePayload};
use unanime_storage::payload_digest_128;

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

/// The host stores a new entry and the repair of an older one, and confirms both with the last. The
/// repair comes first if the entry is still in memory, and last if a peer has to send it.
#[test]
fn write_that_is_confirmed_together_with_a_repair_counts() {
    for (is_in_memory, order) in [(true, [1, 5]), (false, [5, 1])] {
        let (mut group, leader, _) = group_of_two();
        let replica = node(&mut group, leader);
        replica.has_slow_disk = true;
        replica.confirms_batches = true;
        if !is_in_memory {
            replica.forget_bodies();
        }
        replica.damage(1);
        assert!(group.write());
        group.run(20);
        let now = group.now;
        assert_eq!(waiting(&mut group, leader), order);
        node(&mut group, leader).store_writes(2, now);
        group.run(100);
        assert_eq!(group.commits(), [5, 5]);
    }
}

/// No other replica is up, so only the memory of this one has the entry.
#[test]
fn entry_in_memory_is_repaired_without_a_peer() {
    for index in 1..=4 {
        let (mut group, leader, follower) = group_of_two();
        group.nodes[leader] = None;
        let now = group.now;
        let replica = node(&mut group, follower);
        replica.damage(index);
        assert!(has_damage(&mut group, follower));
        node(&mut group, follower).drain(now);
        assert!(!has_damage(&mut group, follower));
        node(&mut group, follower).assert_counts_only_intact_entries();
    }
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
        replica.forget_bodies();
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

/// The leader is back, so the replica drops what it has not stored. But it keeps the repairs that the
/// host still has to write, and does not ask for them again.
#[test]
fn repair_on_its_way_stays_when_the_leader_is_back() {
    let (mut group, follower, mut alone) = follower_before_a_reset(0);
    let now = group.now;
    alone.forget_bodies();
    alone.damage(3);
    alone.damage(2);
    repair(&mut group, &mut alone, 3);
    append(&mut group, &mut alone, 4, true);
    assert_eq!(alone.replica.role(), Role::Follower);
    repair(&mut group, &mut alone, 2);
    repair(&mut group, &mut alone, 3);
    let taken: Vec<u64> = alone.waiting_writes.iter().map(|w| w.1.index).collect();
    assert_eq!(taken, [3, 2]);
    alone.store_writes(2, now);
    alone.assert_counts_only_intact_entries();
    alone.has_slow_disk = false;
    group.nodes[follower] = Some(alone);
    assert!(!has_damage(&mut group, follower));
    group.assert_commits_a_new_write();
}

/// A new leader has another entry 3, but its write has to wait for the new term. In the meantime the
/// host confirms the old repairs.
#[test]
fn repair_of_a_replaced_entry_does_not_count() {
    let (mut group, follower, mut alone) = follower_before_a_reset(0);
    let now = group.now;
    alone.forget_bodies();
    alone.damage(3);
    alone.damage(4);
    repair(&mut group, &mut alone, 3);
    repair(&mut group, &mut alone, 4);
    let log = alone.replica.kernel_state().persisted.log;
    let term = alone.replica.term() + 1;
    let payload = b"another entry".to_vec();
    let (old, digest, size) = (
        log.get(3).unwrap(),
        payload_digest_128(&payload),
        payload.len() as u32,
    );
    let (parent, kind) = (log.hash_of(2).unwrap(), EntryKind::Data);
    let entry = EntryMeta {
        term,
        parent_hash: parent,
        entry_hash: EntryMeta::compute_full_hash(
            3, term, parent, digest, size, old.ts, 1, 1, 9, kind,
        ),
        payload_digest: digest,
        payload_bytes: size,
        key_hint: 1,
        client_id: 1,
        seq_no: 9,
        kind,
        ..old
    };
    let msg = NetMsg::AppendReq {
        term,
        prev_idx: 2,
        prev_term: 1,
        prev_hash: parent,
        entry: Some(entry),
        leader_commit: 2,
    };
    alone.stores_terms_late = true;
    send(&mut alone, (follower + 1) % 3, msg, payload, now);
    let _ = alone.drain(now);
    let taken: Vec<u64> = alone.waiting_writes.iter().map(|w| w.1.index).collect();
    assert_eq!(taken, [3, 4]);
    alone.confirms_batches = true;
    alone.store_writes(2, now);
    alone.assert_counts_only_intact_entries();
    assert!(!alone.replica.kernel_state().volatile.vol_log.is_faulty(3));

    alone.store_terms(now);
    let _ = alone.drain(now);
    alone.store_writes(1, now);
    alone.assert_counts_only_intact_entries();
    let log = alone.replica.kernel_state().persisted.log;
    assert_eq!((log.last_index(), log.get(3)), (3, Some(entry)));
    assert!(!log.has_any_faulty());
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
    assert!(!waiting(&mut group, follower).is_empty());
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

/// The leader is gone, and the only other replica has compacted the damaged entry. The group needs
/// both replicas, so that one has to send its snapshot although it does not lead.
#[test]
fn compacted_peer_repairs_a_replica_without_a_leader() {
    for restarts in [false, true] {
        for damaged in 1..=4 {
            let (mut group, leader, follower) = group_with_a_third_replica();
            let third = 3 - leader - follower;
            let now = group.now;
            node(&mut group, third).compact(now);
            group.nodes[leader] = None;
            let mut replica = group.nodes[follower].take().unwrap();
            if restarts {
                let mut disk = replica.into_disk();
                disk.damage_payload(damaged);
                let id = follower as NodeId + 1;
                replica = Node::open(disk, id, now, ClockMode::BoundedUncertainty);
                assert_eq!(replica.faulty_at_boot, [damaged]);
            } else {
                replica.forget_bodies();
                replica.damage(damaged);
            }
            group.nodes[follower] = Some(replica);
            group.run(1_000);
            assert!(!has_damage(&mut group, follower));
            group.assert_commits_a_new_write();
        }
    }
}

/// All three replicas run. The others have compacted the damaged entry, but this one has applied more
/// than the snapshot of the leader contains. It stores a snapshot of its own state instead.
#[test]
fn snapshot_of_the_leader_does_not_undo_applied_entries() {
    for other_is_compacted in [false, true] {
        for damaged in 1..=3 {
            let mut group = group_with_entries(3);
            let is_leader = |n: &Option<Node>| n.as_ref().unwrap().replica.role() == Role::Leader;
            let leader = group.nodes.iter().position(is_leader).unwrap();
            let (follower, third) = ((leader + 1) % 3, (leader + 2) % 3);
            let now = group.now;
            node(&mut group, leader).compact(now);
            if other_is_compacted {
                node(&mut group, third).compact(now);
            }
            assert!(group.write());
            group.run(20);
            assert_eq!(group.commits(), [4; 3]);
            let replica = node(&mut group, follower);
            replica.forget_bodies();
            replica.damage(damaged);
            group.run(100);
            assert!(!has_damage(&mut group, follower));
            group.assert_commits_a_new_write();
        }
    }
}

/// A replica of an older version refuses an offered snapshot with its own term, and a vote can arrive
/// late. Only a replica that waits for an answer takes over a newer term from it.
#[test]
fn unexpected_answer_does_not_change_the_term() {
    for is_vote in [false, true] {
        for on_leader in [false, true] {
            let (mut group, leader, follower) = group_with_a_third_replica();
            let third = 3 - leader - follower;
            let position = if on_leader { leader } else { follower };
            let old = node(&mut group, position).replica.term();
            let term = old + 5;
            let answer = if is_vote {
                NetMsg::VoteResp {
                    term,
                    granted: false,
                    voter_clock: 0,
                }
            } else {
                NetMsg::AppendResp {
                    term,
                    success: false,
                    match_idx: 0,
                    conflict_idx: 0,
                    conflict_term: 0,
                }
            };
            let now = group.now;
            let replica = node(&mut group, position);
            send(replica, third, answer, Vec::new(), now);
            let _ = replica.drain(now);
            let case = format!("vote {is_vote}, leader {on_leader}");
            assert_eq!(replica.replica.role(), Role::Follower, "{case}");
            let expected = if on_leader { term } else { old };
            assert_eq!(replica.replica.term(), expected, "{case}");
        }
    }
}

fn group_with_a_third_replica() -> (Group, usize, usize) {
    let mut group = group_with_entries(4);
    let is_leader = |n: &Option<Node>| n.as_ref().unwrap().replica.role() == Role::Leader;
    let leader = group.nodes.iter().position(is_leader).unwrap();
    group.run(100);
    (group, leader, (leader + 1) % 3)
}

/// A new leader starts its term while the host still writes one repair, or two that it confirms
/// together.
#[test]
fn repair_on_its_way_counts_in_a_new_term() {
    for repaired in [&[3][..], &[4, 3]] {
        let (mut group, _, follower) = group_with_taken_repairs(repaired);
        let now = group.now;
        let mut alone = group.nodes[follower].take().unwrap();
        alone.confirms_batches = true;
        let log = alone.replica.kernel_state().persisted.log;
        let heartbeat = NetMsg::AppendReq {
            term: alone.replica.term() + 1,
            prev_idx: 2,
            prev_term: log.get(2).unwrap().term,
            prev_hash: log.get(2).unwrap().entry_hash,
            entry: None,
            leader_commit: 2,
        };
        send(&mut alone, (follower + 1) % 3, heartbeat, Vec::new(), now);
        let _ = alone.drain(now);
        alone.store_writes(repaired.len(), now);
        alone.assert_counts_only_intact_entries();
        group.nodes[follower] = Some(alone);
        assert!(!has_damage(&mut group, follower), "{repaired:?}");
    }
}

/// The leader sends entry 5 twice. The host finds the first copy damaged and then stores the second,
/// which could be the damaged one for all the replica knows. No peer is needed for a third.
#[test]
fn entry_that_is_damaged_between_two_writes_is_written_again() {
    let (mut group, _, follower) = group_of_two();
    let mut alone = group.nodes[follower].take().unwrap();
    alone.has_slow_disk = true;
    assert!(group.write());
    group.run(1);
    let now = group.now;
    for _ in 0..2 {
        assert_eq!(append(&mut group, &mut alone, 4, false), 5);
        let _ = alone.drain(now);
    }
    assert_eq!(alone.waiting_writes.len(), 2);
    alone.store_writes(1, now);
    alone.damage(5);
    alone.store_writes(1, now);
    let _ = alone.drain(now);
    alone.store_writes(1, now);
    alone.assert_counts_only_intact_entries();
    group.nodes[follower] = Some(alone);
    assert_eq!(listed(&mut group, follower), 5);
    assert!(!has_damage(&mut group, follower));
}
