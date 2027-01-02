//! Full restarts of a three-replica group over real WAL and superblock bytes.
//!
//! Each test stops every replica, changes only what is on disk, and requires the group to
//! elect a leader and commit again.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::indexing_slicing)]

mod support;

use support::{Disk, Group, Node, at, group_with_entries, voters};
use unanime_kernel::{ClockMode, CtrlSlotStatus, EntryKind, EntryMeta, NetMsg, NodeSet};
use unanime_net::{Lane, WireEnvelope, WirePayload};
use unanime_storage::{BlockDevice, HEADER_SLOT_SIZE, SuperblockRecord, payload_digest_128};

const LEGACY_PREPARES: &[u8] =
    include_bytes!("../../unanime-storage/tests/fixtures/wal-0.1.1/prepares.bin");
const LEGACY_HEADERS: &[u8] =
    include_bytes!("../../unanime-storage/tests/fixtures/wal-0.1.1/headers.bin");

#[test]
fn group_restarts_at_once_on_journals_from_0_1_1() {
    let mut record = SuperblockRecord::bootstrap(voters());
    record.term = 2;
    let disk = Disk::with_wal(LEGACY_PREPARES, LEGACY_HEADERS, record);
    let mut group = Group::open(vec![disk.clone(), disk.clone(), disk], 1_000);
    for node in group.nodes.iter().flatten() {
        assert_eq!(node.faulty_at_boot, Vec::<u64>::new());
    }
    group.run(1_000);
    group.assert_commits_a_new_write();
    assert_eq!(group.commits(), vec![7; 3]);
}

/// Stops a group that holds five entries. With `failover`, a later leader was elected and
/// wrote entry 6, so the first five have an older term than the replicas.
fn stopped_group(failover: bool) -> (Vec<Disk>, u64) {
    let (disks, now) = group_with_entries(5).stop();
    if !failover {
        return (disks, now);
    }
    let mut group = Group::open(disks, now);
    group.run(600);
    let now = group.now;
    let leader = group.leader().unwrap();
    assert_eq!(leader.replica.propose_noop(at(now)), Some(6));
    group.run(600);
    assert_eq!(group.commits(), [6; 3]);
    group.stop()
}

/// Replica 1 loses one header and replica 2 another, so every entry survives on two of three.
fn restart_with_lost_headers(first: u64, second: u64, lose_prepares: bool) {
    for failover in [false, true] {
        let (mut disks, now) = stopped_group(failover);
        disks[0].lose_header(first, lose_prepares);
        disks[1].lose_header(second, lose_prepares);
        let mut group = Group::open(disks, now);
        group.run(5_000);
        group.assert_commits_a_new_write();
    }
}

#[test]
fn group_recovers_when_two_replicas_lose_different_headers() {
    restart_with_lost_headers(2, 4, false);
}

#[test]
fn group_recovers_when_two_replicas_lose_different_entries() {
    restart_with_lost_headers(2, 4, true);
}

#[test]
fn group_recovers_when_the_entry_after_a_lost_one_is_damaged() {
    for failover in [false, true] {
        let (mut disks, now) = stopped_group(failover);
        disks[0].lose_header(2, true);
        disks[0].damage_payload(3);
        disks[1].lose_header(4, true);
        let mut group = Group::open(disks, now);
        let replica_1 = group.nodes[0].as_ref().unwrap();
        assert_eq!(replica_1.faulty_at_boot, [2, 3]);
        group.run(5_000);
        group.assert_commits_a_new_write();
    }
}

#[test]
fn group_recovers_when_the_last_header_is_corrupt() {
    // Zeroing the last entry would look like it was never written, so damage it instead.
    for (failover, last) in [(false, 5), (true, 6)] {
        let (mut disks, now) = stopped_group(failover);
        disks[0].lose_header(2, true);
        disks[1].corrupt_header(last);
        let mut group = Group::open(disks, now);
        let faulty = |g: &Group, i: usize| g.nodes[i].as_ref().unwrap().faulty_at_boot.clone();
        assert_eq!(
            (faulty(&group, 0), faulty(&group, 1)),
            (vec![2], vec![last])
        );
        group.run(5_000);
        group.assert_commits_a_new_write();
    }
}

#[test]
fn group_recovers_when_every_replica_loses_a_different_header() {
    for failover in [false, true] {
        let (mut disks, now) = stopped_group(failover);
        for (disk, index) in disks.iter_mut().zip([2, 3, 4]) {
            disk.lose_header(index, true);
        }
        let mut group = Group::open(disks, now);
        group.run(5_000);
        group.assert_commits_a_new_write();
    }
}

/// Replicas 1 and 2 lose the same two headers. What the lower slot held can only be proven through
/// the higher one, so that one must be repaired first.
#[test]
fn group_recovers_when_two_replicas_lose_the_same_two_headers() {
    for failover in [false, true] {
        for (low, high) in [(1, 2), (1, 4), (2, 3), (2, 4), (3, 4)] {
            for lose_prepares in [false, true] {
                let (mut disks, now) = stopped_group(failover);
                for disk in &mut disks[..2] {
                    disk.lose_header(low, lose_prepares);
                    disk.lose_header(high, lose_prepares);
                }
                let mut group = Group::open(disks, now);
                group.run(5_000);
                group.assert_commits_a_new_write();
            }
        }
    }
}

/// Every replica loses two headers, and each entry survives on one replica. After a failover, what
/// the lower slot held can only be proven through the higher one, and the replica that still has the
/// lower one has lost the higher one too. So each replica must also ask the third one.
#[test]
fn group_recovers_when_the_losses_form_a_circle() {
    for failover in [false, true] {
        for (low, middle, high) in [(1, 2, 3), (1, 3, 5), (1, 4, 5), (2, 3, 4), (3, 4, 5)] {
            for lose_prepares in [false, true] {
                for turn in 0..3 {
                    let (mut disks, now) = stopped_group(failover);
                    let losses = [(middle, high), (low, middle), (low, high)];
                    for (i, (first, second)) in losses.into_iter().enumerate() {
                        let disk = &mut disks[(i + turn) % 3];
                        disk.lose_header(first, lose_prepares);
                        disk.lose_header(second, lose_prepares);
                    }
                    let mut group = Group::open(disks, now);
                    group.run(5_000);
                    group.assert_commits_a_new_write();
                }
            }
        }
    }
}

/// While replica 3 is down, replica 1 cannot repair slot 2 yet, but it can get entry 8 from
/// replica 2. It must not wait with that: soon replica 2 is down, and only it has entry 8.
#[test]
fn replica_repairs_what_it_can_while_a_peer_is_up() {
    let (disks, now) = stopped_group(true);
    let mut group = Group::open(disks, now);
    group.run(600);
    for _ in 7..=9 {
        assert!(group.write());
        group.run(5);
    }
    group.run(20);
    assert_eq!(group.commits(), [9; 3]);
    let (mut disks, now) = group.stop();
    for (disk, lost) in disks.iter_mut().zip([&[2, 3, 8][..], &[3], &[8]]) {
        for &index in lost {
            disk.lose_header(index, true);
        }
    }
    let mut group = Group::open(disks, now);
    let replica_3 = group.nodes[2].take();
    group.run(2);
    group.nodes[1] = None;
    group.nodes[2] = replica_3;
    group.run(5_000);
    group.assert_commits_a_new_write();
}

/// Only one good copy is left, and the replica that needs it lost every header but the last one.
#[test]
fn replica_repairs_many_lost_headers_from_one_peer() {
    for failover in [false, true] {
        let (mut disks, now) = stopped_group(failover);
        for index in 1..=4 {
            disks[0].lose_header(index, true);
        }
        let mut group = Group::open(disks, now);
        group.nodes[2] = None;
        assert_eq!(
            group.nodes[0].as_ref().unwrap().faulty_at_boot,
            [1, 2, 3, 4]
        );
        group.run(5_000);
        group.assert_commits_a_new_write();
    }
}

/// Restarts a group in which replica 1 lost the headers in `lost`. Replica 2 answers replica 1 with
/// the entries in `answers` and stops: the first entry of `lost` comes from it as the leader, and
/// the others are repairs. The writes of replica 1 still wait, and its host took the first `taken`.
fn group_with_waiting_repairs(lost: &[u64], answers: &[u64], taken: usize) -> Group {
    let (mut disks, now) = stopped_group(true);
    for &index in lost {
        disks[0].lose_header(index, true);
    }
    let mut group = Group::open(disks, now);
    let leader = group.nodes[1].take().unwrap();
    let log = leader.replica.kernel_state().persisted.log;
    let damaged = group.nodes[0].as_mut().unwrap();
    damaged.confirms_batches = true;
    damaged.has_slow_disk = true;
    assert_eq!(damaged.faulty_at_boot, lost);
    let _ = damaged.drain(now);

    let term = damaged.replica.term();
    for (position, &index) in answers.iter().enumerate() {
        if position == taken {
            let _ = damaged.drain(now);
        }
        let before = log.get(index - 1).unwrap();
        let msg = if index == lost[0] {
            NetMsg::AppendReq {
                term,
                prev_idx: before.index,
                prev_term: before.term,
                prev_hash: before.entry_hash,
                entry: log.get(index),
                leader_commit: 0,
            }
        } else {
            NetMsg::CtrlRepairResp {
                term,
                index,
                status: CtrlSlotStatus::Present(log.get(index).unwrap()),
            }
        };
        let body = leader.wal.read_payload(index).unwrap().unwrap();
        let envelope = WireEnvelope {
            from: 2,
            to: 1,
            lane: Lane::Data,
            payload: WirePayload::Consensus { msg, body },
        };
        damaged.replica.step_wire(envelope, at(now), now, 400);
    }
    if taken == answers.len() {
        let _ = damaged.drain(now);
    }
    let waiting = damaged.waiting_writes.iter().map(|w| w.1.index);
    assert_eq!(waiting.collect::<Vec<_>>(), answers[..taken]);
    group
}

/// Replica 1 repairs the first and the last lost slot. Its host confirms both writes with the last
/// one, so the replica does not hear that the lower one is stored. It must ask for that slot again,
/// or it cannot vote and the two replicas that are left elect nobody.
fn leader_stops_after_two_repairs_with_one_confirmation(lost: &[u64]) {
    let mut group = group_with_waiting_repairs(lost, &[lost[0], *lost.last().unwrap()], 2);
    let now = group.now;
    let damaged = group.nodes[0].as_mut().unwrap();
    damaged.store_writes(2, now);
    damaged.has_slow_disk = false;
    group.run(3_000);
    group.assert_commits_a_new_write();
}

/// The leader sent slot 2 twice. The host confirms the first write of it together with the repair of
/// slot 3, and stores the second one later.
#[test]
fn second_write_of_a_repaired_slot_counts() {
    for taken in [2, 3] {
        let mut group = group_with_waiting_repairs(&[2, 3], &[2, 3, 2], taken);
        let now = group.now;
        let damaged = group.nodes[0].as_mut().unwrap();
        damaged.store_writes(2, now);
        damaged.has_slow_disk = false;
        damaged.store_writes(1, now);
        let _ = damaged.drain(now);
        let log = &damaged.replica.kernel_state().persisted.log;
        assert!(!log.has_any_faulty(), "taken {taken}");
    }
}

#[test]
fn leader_stops_after_the_repair_of_two_slots_side_by_side() {
    leader_stops_after_two_repairs_with_one_confirmation(&[2, 3]);
    leader_stops_after_two_repairs_with_one_confirmation(&[2, 3, 4]);
}

/// Slot 3 shows an entry, but the leader's entry for slot 2 makes it doubtful.
#[test]
fn leader_stops_after_the_repair_of_two_slots_around_another() {
    leader_stops_after_two_repairs_with_one_confirmation(&[2, 4]);
}

const OLD_TERM: u64 = 3;
const NEW_TERM: u64 = 9;

fn write_entry(node: &mut Node, log: &mut Vec<EntryMeta>, index: u64, term: u64) {
    log.truncate(index as usize - 1);
    let anchor = node.superblock.current().snapshot_anchor;
    let parent = log.last().map_or(anchor.entry_hash, |e| e.entry_hash);
    let payload = format!("entry {index} of term {term}").into_bytes();
    let digest = payload_digest_128(&payload);
    let size = payload.len() as u32;
    let ts = at(100 + index);
    let kind = EntryKind::Data;
    let entry = EntryMeta {
        index,
        term,
        parent_hash: parent,
        entry_hash: EntryMeta::compute_full_hash(
            index, term, parent, digest, size, ts, 1, 1, index, kind,
        ),
        payload_digest: digest,
        payload_bytes: size,
        ts,
        key_hint: 1,
        client_id: 1,
        seq_no: index,
        kind,
    };
    node.wal.append_and_sync(entry, &payload).unwrap();
    log.push(entry);
}

/// Five replicas. The leader of the old term stored entries 4 and 5 only on itself (3) and
/// replica 1. The leader of the new term (2) then committed its own entry 4 on 1, 2 and 4.
/// Replica 1 lost those header writes and damaged the new entry, so its old header 5 looks
/// valid and names the old entry 4 as its parent.
#[test]
fn lost_committed_entry_is_not_replaced_by_the_one_it_overwrote() {
    let voters = (1..=5).fold(NodeSet::EMPTY, NodeSet::insert);
    let mut record = SuperblockRecord::bootstrap(voters);
    record.term = NEW_TERM;
    let slot_4 = 3 * HEADER_SLOT_SIZE as u64;
    let mut committed = None;
    let mut disks = Vec::new();
    for id in 1..=5 {
        let disk = Disk::with_wal(&[0; 64 * 1024], &[0; 64 * HEADER_SLOT_SIZE], record);
        let mut node = Node::open(disk, id, 1_000, ClockMode::BoundedUncertainty);
        let mut log = Vec::new();
        for index in 1..=if [1, 3].contains(&id) { 5 } else { 3 } {
            write_entry(&mut node, &mut log, index, OLD_TERM);
        }
        let mut old_headers = vec![0; 2 * HEADER_SLOT_SIZE];
        let device = node.wal.headers_device();
        device.read_at(slot_4, &mut old_headers).unwrap();
        if [1, 2, 4].contains(&id) {
            write_entry(&mut node, &mut log, 4, NEW_TERM);
            committed = log.last().copied();
        }
        let mut disk = node.into_disk();
        if id == 1 {
            disk.damage_payload(4);
            disk.headers.write_at(slot_4, &old_headers).unwrap();
            disk.headers.sync_data().unwrap();
        }
        disks.push(disk);
    }
    let mut group = Group::open(disks, 1_000);
    assert_eq!(group.nodes[0].as_ref().unwrap().faulty_at_boot, [4]);

    // Only 2 and 4 still have the committed entry. Without them, nothing may commit.
    let holders = [group.nodes[1].take(), group.nodes[3].take()];
    group.run(3_000);
    assert_eq!(group.commits(), [0; 3]);
    let [replica_2, replica_4] = holders;
    group.nodes[1] = replica_2;
    group.nodes[3] = replica_4;
    group.run(3_000);
    group.assert_commits_a_new_write();
    for node in group.nodes.iter().flatten() {
        assert_eq!(node.replica.kernel_state().persisted.log.get(4), committed);
    }
}

/// Every restart appends one leader entry. The host never finishes a compaction.
fn restart_repeatedly_with_a_full_window(live_replicas: usize) {
    let mut group = group_with_entries(56);
    for restart in 1..=12 {
        let (disks, now) = group.stop();
        group = Group::open(disks, now);
        // A replica that is down stays down: `stop` returns only the live disks.
        group.nodes.truncate(live_replicas);
        group.run(600);
        let now = group.now;
        if let Some(leader) = group.leader() {
            leader.replica.propose_noop(at(now));
        }
        group.run(300);
        let commit = group.commits().into_iter().max().unwrap();
        assert!(commit >= 56, "restart {restart}: commit is {commit}");
    }
    let now = group.now;
    for node in group.nodes.iter_mut().flatten() {
        node.compact(now);
    }
    group.run(300);
    group.assert_commits_a_new_write();
}

#[test]
fn full_window_survives_repeated_restarts() {
    restart_repeatedly_with_a_full_window(3);
}

#[test]
fn full_window_survives_repeated_restarts_with_one_replica_down() {
    restart_repeatedly_with_a_full_window(2);
}
