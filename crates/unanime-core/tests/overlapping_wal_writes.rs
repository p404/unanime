//! A host can take WAL writes and give the replica other input before it acknowledges them.
//! `persisted.log` must then list only entries that the disk still holds. The same goes for
//! snapshots: their entries must not be applied again.

#![allow(clippy::unwrap_used, clippy::indexing_slicing)]

use std::collections::{BTreeMap, VecDeque};

use unanime_core::{FailSlowConfig, NoopLiveness, ReadyWork, UnanimeReplica};
use unanime_kernel::{
    ClockInterval, ClockMode, EntryKind, EntryMeta, KernelConfig, NetMsg, NodeSet, PersistAckKind,
    PersistId, PersistedState, SnapshotAnchor,
};
use unanime_net::{Lane, LaneLimits, WireEnvelope, WirePayload};
use unanime_storage::payload_digest_128;

type Replica = UnanimeReplica<NoopLiveness>;

fn entry(index: u64, term: u64, parent_hash: u128, tag: u8) -> (EntryMeta, Vec<u8>) {
    let body = vec![tag; 8];
    let digest = payload_digest_128(&body);
    let ts = ClockInterval::exact(index);
    let kind = EntryKind::Data;
    let seq_no = u64::from(tag);
    let entry_hash =
        EntryMeta::compute_full_hash(index, term, parent_hash, digest, 8, ts, 1, 1, seq_no, kind);
    let meta = EntryMeta {
        index,
        term,
        parent_hash,
        entry_hash,
        payload_digest: digest,
        payload_bytes: 8,
        ts,
        key_hint: 1,
        client_id: 1,
        seq_no,
        kind,
    };
    (meta, body)
}

/// Follower 1 in `term` with `log` on disk.
fn follower(term: u64, log: &[EntryMeta]) -> Replica {
    follower_with(term, None, log, BTreeMap::new())
}

/// `follower`, but it can have a snapshot that ends with an entry, and payloads.
fn follower_with(
    term: u64,
    snapshot: Option<EntryMeta>,
    log: &[EntryMeta],
    payloads: BTreeMap<u64, Vec<u8>>,
) -> Replica {
    let mut persisted = PersistedState::bootstrap(NodeSet::EMPTY.insert(1).insert(2).insert(3));
    persisted.term = term;
    if let Some(last) = snapshot {
        persisted.log.anchor = anchor_at(last, persisted.log.anchor);
    }
    for &e in log {
        persisted.log.push_new(e, 1).unwrap();
    }
    follower_from(persisted, payloads)
}

fn follower_from(persisted: PersistedState, payloads: BTreeMap<u64, Vec<u8>>) -> Replica {
    let config = KernelConfig {
        self_id: 1,
        clock_mode: ClockMode::BoundedUncertainty,
        lease_delta: 20,
        drift_epsilon: 2,
        detect_ticks: 40,
        rank_stagger_ticks: 10,
        max_uncommitted_bytes: 1024 * 1024,
        max_inflight_msgs: 16,
        max_inflight_bytes: 1024 * 1024,
        liveness_fabric_enabled: false,
    };
    UnanimeReplica::open(
        config,
        persisted,
        payloads,
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        ClockInterval::exact(100),
    )
    .unwrap()
}

fn anchor_at(last: EntryMeta, base: SnapshotAnchor) -> SnapshotAnchor {
    SnapshotAnchor {
        index: last.index,
        term: last.term,
        entry_hash: last.entry_hash,
        parent_hash: last.parent_hash,
        ..base
    }
}

/// Leader 3 of `term` sends `entry`, which follows `prev`.
fn append(replica: &mut Replica, term: u64, prev: EntryMeta, entry: &(EntryMeta, Vec<u8>)) {
    let msg = NetMsg::AppendReq {
        term,
        prev_idx: prev.index,
        prev_term: prev.term,
        prev_hash: prev.entry_hash,
        entry: Some(entry.0),
        leader_commit: 0,
    };
    send(replica, msg, entry.1.clone());
}

fn send(replica: &mut Replica, msg: NetMsg, body: Vec<u8>) {
    let payload = WirePayload::Consensus { msg, body };
    let envelope = WireEnvelope {
        from: 3,
        to: 1,
        lane: Lane::Data,
        payload,
    };
    replica.step_wire(envelope, ClockInterval::exact(101), 101, 100);
}

/// A piece of disk work that the host has taken.
#[derive(Clone, Copy, Debug)]
#[allow(clippy::large_enum_variant)]
enum Op {
    Write(PersistId, EntryMeta, bool),
    CutAbove(u64),
    Install(PersistId, SnapshotAnchor),
}

/// Takes the ready work, and acknowledges only the hard states.
fn take(replica: &mut Replica) -> Vec<Op> {
    take_with_replies(replica).0
}

/// Also returns the entries that the replica tells the leader it has stored.
fn take_with_replies(replica: &mut Replica) -> (Vec<Op>, Vec<u64>) {
    let mut ops = Vec::new();
    let mut replies = Vec::new();
    loop {
        let work: ReadyWork = replica.take_ready();
        replies.extend(work.sends.iter().filter_map(|e| match e.payload {
            WirePayload::Consensus {
                msg:
                    NetMsg::AppendResp {
                        success: true,
                        match_idx,
                        ..
                    },
                ..
            } => Some(match_idx),
            _ => None,
        }));
        ops.extend(work.truncate_wal_suffix_above.map(Op::CutAbove));
        let writes = work.persist_wal.iter();
        ops.extend(writes.map(|w| Op::Write(w.0, w.1, w.3)));
        let snapshots = work.persist_snapshots.iter();
        ops.extend(snapshots.map(|&(persist_id, anchor)| Op::Install(persist_id, anchor)));
        if work.persist_hard_states.is_empty() {
            return (ops, replies);
        }
        for (persist_id, term, voted_for) in work.persist_hard_states {
            let kind = PersistAckKind::HardState { term, voted_for };
            replica.step_persist_ack(persist_id, kind, ClockInterval::exact(102));
        }
    }
}

fn take_writes(replica: &mut Replica) -> Vec<(EntryMeta, bool)> {
    let writes = take(replica).into_iter().filter_map(|op| match op {
        Op::Write(_, entry, truncate) => Some((entry, truncate)),
        _ => None,
    });
    writes.collect()
}

fn confirm(replica: &mut Replica, op: Op) {
    let (persist_id, kind) = match op {
        Op::Write(persist_id, entry, _) => {
            let (durable_index, durable_term) = (entry.index, entry.term);
            let kind = PersistAckKind::Wal {
                durable_index,
                durable_term,
            };
            (persist_id, kind)
        }
        Op::Install(persist_id, anchor) => {
            let anchor_index = anchor.index;
            (persist_id, PersistAckKind::Snapshot { anchor_index })
        }
        Op::CutAbove(_) => return,
    };
    replica.step_persist_ack(persist_id, kind, ClockInterval::exact(103));
}

/// What the disk holds once it has run the work given to it.
#[derive(Default)]
struct Disk {
    entries: BTreeMap<u64, EntryMeta>,
    snapshot: u64,
    snapshot_hash: u128,
}

impl Disk {
    fn run(&mut self, op: Op) {
        match op {
            Op::Write(_, entry, truncate) => {
                if truncate {
                    self.entries.split_off(&entry.index);
                }
                self.entries.insert(entry.index, entry);
            }
            Op::CutAbove(keep) => {
                self.entries.split_off(&(keep + 1));
            }
            Op::Install(_, anchor) if anchor.index > self.snapshot => {
                self.snapshot = anchor.index;
                self.snapshot_hash = anchor.entry_hash;
            }
            Op::Install(..) => {}
        }
    }
}

fn listed(replica: &Replica) -> Vec<EntryMeta> {
    let log = &replica.kernel_state().persisted.log;
    (log.anchor.index + 1..=log.last_index())
        .map(|i| log.get(i).unwrap())
        .collect()
}

#[test]
fn entries_that_a_taken_write_replaces_are_not_listed() {
    let a1 = entry(1, 1, 0, 1);
    let a2 = entry(2, 1, a1.0.entry_hash, 2);
    let a3 = entry(3, 1, a2.0.entry_hash, 3);
    let b2 = entry(2, 2, a1.0.entry_hash, 4);
    let mut replica = follower(2, &[a1.0, a2.0, a3.0]);
    append(&mut replica, 2, a1.0, &b2);
    assert_eq!(listed(&replica), [a1.0, a2.0, a3.0], "not taken yet");
    assert_eq!(take_writes(&mut replica), [(b2.0, true)]);
    assert_eq!(listed(&replica), [a1.0]);

    // A new leader replaces b2, which was taken but never acknowledged. The disk can hold it.
    let c2 = entry(2, 3, a1.0.entry_hash, 5);
    append(&mut replica, 3, a1.0, &c2);
    assert_eq!(take_writes(&mut replica), [(c2.0, true)]);
    assert_eq!(listed(&replica), [a1.0]);
}

#[test]
fn a_repeated_write_does_not_truncate_the_entries_after_it() {
    let a1 = entry(1, 1, 0, 1);
    let a2 = entry(2, 1, a1.0.entry_hash, 2);
    let a3 = entry(3, 1, a2.0.entry_hash, 3);
    let mut replica = follower(1, &[a1.0]);
    append(&mut replica, 1, a1.0, &a2);
    append(&mut replica, 1, a2.0, &a3);
    assert_eq!(take_writes(&mut replica), [(a2.0, false), (a3.0, false)]);

    // The new term sends the same entries again while their writes are still running.
    append(&mut replica, 2, a1.0, &a2);
    append(&mut replica, 2, a2.0, &a3);
    assert_eq!(take_writes(&mut replica), [(a2.0, false), (a3.0, false)]);
    assert_eq!(listed(&replica), [a1.0]);
}

/// The leader has no answer yet, so it sends an entry again whose write replaces older ones.
#[test]
fn a_resent_entry_does_not_remove_the_entries_written_after_it() {
    let a1 = entry(1, 1, 0, 1);
    let a2 = entry(2, 1, a1.0.entry_hash, 2);
    let b2 = entry(2, 2, a1.0.entry_hash, 3);
    let b3 = entry(3, 2, b2.0.entry_hash, 4);
    let mut replica = follower(1, &[a1.0, a2.0]);
    let mut disk = Disk::default();
    append(&mut replica, 2, a1.0, &b2);
    append(&mut replica, 2, b2.0, &b3);
    let mut ops = take(&mut replica);
    append(&mut replica, 2, a1.0, &b2);
    ops.extend(take(&mut replica));
    assert_eq!(ops.len(), 3);
    for op in ops {
        disk.run(op);
        confirm(&mut replica, op);
    }
    assert_eq!(listed(&replica), [a1.0, b2.0, b3.0]);
    assert_eq!(disk.entries, BTreeMap::from([(2, b2.0), (3, b3.0)]));
}

/// Term 3 replaces b2, and term 4 brings it back. Until the last write is done, the disk can lose
/// b2 again.
#[test]
fn a_confirmation_does_not_count_if_a_later_write_removes_the_entry() {
    let a1 = entry(1, 1, 0, 1);
    let b2 = entry(2, 2, a1.0.entry_hash, 2);
    let c2 = entry(2, 3, a1.0.entry_hash, 3);
    let mut replica = follower(2, &[a1.0]);
    let mut ops = Vec::new();
    for (term, e) in [(2, &b2), (3, &c2), (4, &b2)] {
        append(&mut replica, term, a1.0, e);
        ops.extend(take(&mut replica));
    }
    assert_eq!(ops.len(), 3);
    confirm(&mut replica, ops[0]);
    assert_eq!(listed(&replica), [a1.0]);
    confirm(&mut replica, ops[1]);
    assert_eq!(listed(&replica), [a1.0]);
    confirm(&mut replica, ops[2]);
    assert_eq!(listed(&replica), [a1.0, b2.0]);
}

#[test]
fn replaced_entries_are_not_listed_after_a_compaction() {
    let a1 = entry(1, 1, 0, 1);
    let a2 = entry(2, 1, a1.0.entry_hash, 2);
    let a3 = entry(3, 1, a2.0.entry_hash, 3);
    let b2 = entry(2, 2, a1.0.entry_hash, 4);
    let mut replica = follower_with(2, Some(a1.0), &[a2.0, a3.0], BTreeMap::new());
    append(&mut replica, 2, a1.0, &b2);
    assert_eq!(take_writes(&mut replica), [(b2.0, true)]);
    assert_eq!(listed(&replica), []);
}

/// The host takes a snapshot at 2 together with the entries that the next heartbeat commits. It
/// applies before it installs, which would undo entry 3.
#[test]
fn entries_after_a_snapshot_come_with_the_next_batch() {
    let a1 = entry(1, 1, 0, 1);
    let a2 = entry(2, 1, a1.0.entry_hash, 2);
    let a3 = entry(3, 1, a2.0.entry_hash, 3);
    let log = [&a1, &a2, &a3];
    let payloads = log.iter().map(|e| (e.0.index, e.1.clone())).collect();
    let mut replica = follower_with(1, None, &log.map(|e| e.0), payloads);
    let anchor = anchor_at(a2.0, replica.kernel_state().persisted.log.anchor);
    send(
        &mut replica,
        NetMsg::InstallSnapshot { term: 1, anchor },
        Vec::new(),
    );
    let heartbeat = NetMsg::AppendReq {
        term: 1,
        prev_idx: 3,
        prev_term: 1,
        prev_hash: a3.0.entry_hash,
        entry: None,
        leader_commit: 3,
    };
    send(&mut replica, heartbeat, Vec::new());
    let mut batches = Vec::new();
    for _ in 0..2 {
        let work = replica.take_ready();
        let applied: Vec<_> = work.applies.iter().map(|a| a.0.index).collect();
        let installed: Vec<_> = work.persist_snapshots.iter().map(|s| s.1.index).collect();
        batches.push((applied, installed));
    }
    assert_eq!(batches, [(vec![1, 2], vec![2]), (vec![3], vec![])]);
}

/// Entry 3 waits for the batch after the snapshot. The host must not compact it before that: its
/// application does not have it yet, and would never get it.
#[test]
fn entries_that_wait_for_the_next_batch_cannot_be_compacted() {
    let a1 = entry(1, 1, 0, 1);
    let a2 = entry(2, 1, a1.0.entry_hash, 2);
    let a3 = entry(3, 1, a2.0.entry_hash, 3);
    let log = [&a1, &a2, &a3];
    let payloads = log.iter().map(|e| (e.0.index, e.1.clone())).collect();
    let mut replica = follower_with(1, None, &log.map(|e| e.0), payloads);
    let anchor = anchor_at(a2.0, replica.kernel_state().persisted.log.anchor);
    send(
        &mut replica,
        NetMsg::InstallSnapshot { term: 1, anchor },
        Vec::new(),
    );
    let heartbeat = NetMsg::AppendReq {
        term: 1,
        prev_idx: 3,
        prev_term: 1,
        prev_hash: a3.0.entry_hash,
        entry: None,
        leader_commit: 3,
    };
    send(&mut replica, heartbeat, Vec::new());
    assert_eq!(replica.applied_index(), 0, "nothing is taken yet");
    let (persist_id, anchor) = replica.take_ready().persist_snapshots[0];
    confirm(&mut replica, Op::Install(persist_id, anchor));

    let now = ClockInterval::exact(104);
    assert_eq!(replica.applied_index(), 2);
    assert_eq!(replica.build_local_snapshot_anchor(3, 0), None);
    replica.complete_local_compaction(3, 0, now);
    let applies = replica.take_ready().applies;
    assert_eq!(applies.iter().map(|a| a.0.index).collect::<Vec<_>>(), [3]);

    assert_eq!(replica.applied_index(), 3);
    assert!(replica.build_local_snapshot_anchor(3, 0).is_some());
    replica.complete_local_compaction(3, 0, now);
    assert_eq!(replica.kernel_state().persisted.log.anchor.index, 3);
}

/// The leader's next heartbeat arrives while the host still installs a snapshot.
#[test]
fn entries_of_a_snapshot_that_is_being_installed_are_not_applied() {
    for confirm_first in [true, false] {
        let a1 = entry(1, 1, 0, 1);
        let a2 = entry(2, 1, a1.0.entry_hash, 2);
        let a3 = entry(3, 1, a2.0.entry_hash, 3);
        let log = [&a1, &a2, &a3];
        let payloads = log.iter().map(|e| (e.0.index, e.1.clone())).collect();
        let mut replica = follower_with(1, None, &log.map(|e| e.0), payloads);
        let anchor = anchor_at(a2.0, replica.kernel_state().persisted.log.anchor);
        send(
            &mut replica,
            NetMsg::InstallSnapshot { term: 1, anchor },
            Vec::new(),
        );
        let ops = take(&mut replica);
        assert!(matches!(ops[..], [Op::Install(..)]), "{ops:?}");
        if confirm_first {
            confirm(&mut replica, ops[0]);
        }
        let heartbeat = NetMsg::AppendReq {
            term: 1,
            prev_idx: 3,
            prev_term: 1,
            prev_hash: a3.0.entry_hash,
            entry: None,
            leader_commit: 3,
        };
        send(&mut replica, heartbeat, Vec::new());
        let mut applied = Vec::new();
        for _ in 0..4 {
            applied.extend(replica.take_ready().applies.iter().map(|a| a.0.index));
        }
        if !confirm_first {
            confirm(&mut replica, ops[0]);
        }
        applied.extend(replica.take_ready().applies.iter().map(|a| a.0.index));
        assert_eq!(applied, [3], "confirmed first: {confirm_first}");
    }
}

/// Entry 2 was damaged on disk. Two leaders send different entries for it, and a third one sends
/// the first of them again. The host has yet to write the second one over the first.
#[test]
fn a_confirmation_does_not_count_if_a_later_repair_replaces_the_entry() {
    let a1 = entry(1, 1, 0, 1).0;
    let b2 = entry(2, 3, a1.entry_hash, 2);
    let c2 = entry(2, 4, a1.entry_hash, 3);
    let damaged = EntryMeta {
        term: 0,
        entry_hash: 0,
        ..entry(2, 1, a1.entry_hash, 4).0
    };
    let config = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let mut persisted = PersistedState::bootstrap(config);
    persisted.term = 2;
    persisted.log.push_new(a1, 1).unwrap();
    let _ = persisted.log.push_new(damaged, 1);
    assert!(persisted.log.mark_faulty(2));
    let mut replica = follower_from(persisted, BTreeMap::new());

    let mut ops = Vec::new();
    for (term, e) in [(3, &b2), (4, &c2), (5, &b2)] {
        append(&mut replica, term, a1, e);
        ops.extend(take(&mut replica));
    }
    let mut disk = Disk::default();
    let is_stored = |replica: &Replica| {
        let log = &replica.kernel_state().persisted.log;
        log.get(2) == Some(b2.0) && !log.is_faulty(2)
    };
    assert_eq!(ops.len(), 3);
    for op in ops {
        disk.run(op);
        confirm(&mut replica, op);
        let holds_b2 = disk.entries.get(&2) == Some(&b2.0);
        assert!(holds_b2 || !is_stored(&replica), "listed, but not on disk");
    }
    assert!(is_stored(&replica));
}

/// The replica keeps at most 16 replies that wait for a write. A confirmation that does not count
/// must free its place.
#[test]
fn a_write_that_is_undone_does_not_keep_its_reply() {
    let a1 = entry(1, 1, 0, 1).0;
    let a2 = entry(2, 1, a1.entry_hash, 2).0;
    let b2 = entry(2, 2, a1.entry_hash, 3);
    let mut replica = follower(2, &[a1, a2]);
    append(&mut replica, 2, a1, &b2);
    let mut running = take(&mut replica);
    for _ in 0..20 {
        // It hears nothing until its election timeout, and drops the entry when it hears again.
        let _ = replica.tick(ClockInterval::exact(1_000), 0, 1_000);
        let heartbeat = NetMsg::AppendReq {
            term: 2,
            prev_idx: 1,
            prev_term: 1,
            prev_hash: a1.entry_hash,
            entry: None,
            leader_commit: 0,
        };
        send(&mut replica, heartbeat, Vec::new());
        append(&mut replica, 2, a1, &b2);
        // The next write of the entry first removes what the running one stored.
        let next = take(&mut replica);
        assert!(matches!(next[..], [Op::Write(_, e, true)] if e == b2.0));
        confirm(&mut replica, running[0]);
        assert_eq!(take_with_replies(&mut replica).1, []);
        running = next;
    }
    confirm(&mut replica, running[0]);
    assert_eq!(take_with_replies(&mut replica).1, [2]);
}

/// The same for writes that the host drops, because a snapshot replaced them.
#[test]
fn a_write_that_the_host_drops_does_not_keep_its_reply() {
    let a1 = entry(1, 1, 0, 1).0;
    let mut replica = follower(2, &[a1]);
    let mut log = vec![(a1, Vec::new())];
    for index in 2..=19 {
        let parent = log.last().unwrap().0.entry_hash;
        log.push(entry(index, 2, parent, index as u8));
    }
    for i in 1..=16 {
        append(&mut replica, 2, log[i - 1].0, &log[i]);
    }
    assert_eq!(take(&mut replica).len(), 16);
    let anchor = anchor_at(log[16].0, replica.kernel_state().persisted.log.anchor);
    let msg = NetMsg::InstallSnapshot { term: 2, anchor };
    send(&mut replica, msg, Vec::new());
    let snapshot = take(&mut replica);
    assert!(matches!(snapshot[..], [Op::Install(..)]), "{snapshot:?}");
    confirm(&mut replica, snapshot[0]);
    let mut replies = Vec::new();
    for i in [17, 18] {
        append(&mut replica, 2, log[i - 1].0, &log[i]);
        let writes = take(&mut replica);
        confirm(&mut replica, writes[0]);
        replies.extend(take_with_replies(&mut replica).1);
    }
    assert!(replies.contains(&19), "{replies:?}");
}

/// The same for writes that the host never gets, because a snapshot replaced them.
#[test]
fn a_write_that_a_snapshot_replaces_does_not_keep_its_reply() {
    let a1 = entry(1, 1, 0, 1).0;
    let mut replica = follower(2, &[a1]);
    let mut log = vec![(a1, Vec::new())];
    for index in 2..=18 {
        let parent = log.last().unwrap().0.entry_hash;
        log.push(entry(index, 2, parent, index as u8));
    }
    let base = replica.kernel_state().persisted.log.anchor;
    let anchor = anchor_at(log[16].0, base);
    let msg = NetMsg::InstallSnapshot { term: 2, anchor };
    send(&mut replica, msg, Vec::new());
    let snapshot = take(&mut replica);
    assert!(matches!(snapshot[..], [Op::Install(..)]));
    for i in 1..=16 {
        append(&mut replica, 2, log[i - 1].0, &log[i]);
    }
    confirm(&mut replica, snapshot[0]);
    append(&mut replica, 2, log[16].0, &log[17]);
    let writes = take(&mut replica);
    assert!(matches!(writes[..], [Op::Write(_, e, _)] if e == log[17].0));
    confirm(&mut replica, writes[0]);
    assert_eq!(take_with_replies(&mut replica).1, [18]);
}

/// Entries 2 and 3 may be on disk when a snapshot replaces entry 2. After a crash, entry 3 would
/// look like a damaged entry.
#[test]
fn a_snapshot_removes_the_entries_that_do_not_follow_it() {
    let a1 = entry(1, 1, 0, 1).0;
    let b2 = entry(2, 3, a1.entry_hash, 2);
    let b3 = entry(3, 3, b2.0.entry_hash, 3);
    let c2 = entry(2, 2, a1.entry_hash, 4).0;
    let mut replica = follower(3, &[a1]);
    append(&mut replica, 3, a1, &b2);
    append(&mut replica, 3, b2.0, &b3);
    assert_eq!(take(&mut replica).len(), 2);
    let anchor = anchor_at(c2, replica.kernel_state().persisted.log.anchor);
    let msg = NetMsg::InstallSnapshot { term: 4, anchor };
    send(&mut replica, msg, Vec::new());
    let ops = take(&mut replica);
    assert!(
        matches!(ops[..], [Op::CutAbove(2), Op::Install(..)]),
        "{ops:?}"
    );
    confirm(&mut replica, ops[1]);
    assert_eq!(replica.kernel_state().persisted.log.anchor.index, 2);
    assert!(take(&mut replica).is_empty());
}

/// A cut has no confirmation of its own. The next write confirms it, and that must not touch the
/// reply to the snapshot, which waits only for the hard state.
#[test]
fn a_write_after_a_cut_does_not_drop_the_reply_to_the_snapshot() {
    let a1 = entry(1, 1, 0, 1).0;
    let a2 = entry(2, 3, a1.entry_hash, 2).0;
    let a3 = entry(3, 3, a2.entry_hash, 3).0;
    let c2 = entry(2, 2, a1.entry_hash, 4).0;
    let c3 = entry(3, 2, c2.entry_hash, 5);
    let mut replica = follower(3, &[a1, a2, a3]);
    let anchor = anchor_at(c2, replica.kernel_state().persisted.log.anchor);
    let msg = NetMsg::InstallSnapshot { term: 4, anchor };
    send(&mut replica, msg, Vec::new());
    let work = replica.take_ready();
    assert_eq!(work.truncate_wal_suffix_above, Some(2));
    let (snapshot_id, anchor) = work.persist_snapshots[0];
    confirm(&mut replica, Op::Install(snapshot_id, anchor));
    append(&mut replica, 4, c2, &c3);
    let (write_id, written, ..) = replica.take_ready().persist_wal[0];
    confirm(&mut replica, Op::Write(write_id, written, false));

    // The hard state is the last to reach the disk.
    let (persist_id, term, voted_for) = work.persist_hard_states[0];
    let kind = PersistAckKind::HardState { term, voted_for };
    replica.step_persist_ack(persist_id, kind, ClockInterval::exact(104));
    assert_eq!(take_with_replies(&mut replica).1, [2, 3]);
}

/// The same for entries that the replica has confirmed.
#[test]
fn a_snapshot_removes_the_confirmed_entries_that_do_not_follow_it() {
    let a1 = entry(1, 1, 0, 1).0;
    let a2 = entry(2, 3, a1.entry_hash, 2).0;
    let a3 = entry(3, 3, a2.entry_hash, 3).0;
    let c2 = entry(2, 2, a1.entry_hash, 4).0;
    let mut replica = follower(3, &[a1, a2, a3]);
    let anchor = anchor_at(c2, replica.kernel_state().persisted.log.anchor);
    let msg = NetMsg::InstallSnapshot { term: 4, anchor };
    send(&mut replica, msg, Vec::new());
    let ops = take(&mut replica);
    assert!(
        matches!(ops[..], [Op::CutAbove(2), Op::Install(..)]),
        "{ops:?}"
    );
    assert_eq!(listed(&replica), [a1, a2]);
    confirm(&mut replica, ops[1]);
    assert_eq!(replica.kernel_state().persisted.log.anchor.index, 2);
    assert!(take(&mut replica).is_empty());
}

/// The write that removes the old entries 3 to 5 never ran, and a snapshot replaces its entry. The
/// taken write of entry 4 follows the snapshot, so it must stay when entry 5 goes.
#[test]
fn a_snapshot_after_a_dropped_write_keeps_the_writes_that_follow_it() {
    let (mut replica, _, b3) = dropped_replacing_write();
    let b4 = entry(4, 2, b3.0.entry_hash, 7);
    append(&mut replica, 4, b3.0, &b4);
    let written = take(&mut replica);
    assert!(matches!(written[..], [Op::Write(_, e, false)] if e == b4.0));
    let anchor = anchor_at(b3.0, replica.kernel_state().persisted.log.anchor);
    let msg = NetMsg::InstallSnapshot { term: 4, anchor };
    send(&mut replica, msg, Vec::new());
    let ops = take(&mut replica);
    assert!(
        matches!(ops[..], [Op::CutAbove(4), Op::Install(..)]),
        "{ops:?}"
    );
    confirm(&mut replica, ops[1]);
    confirm(&mut replica, written[0]);
    assert_eq!(listed(&replica), [b4.0]);
}

/// The same, but the host confirms the write before it takes the snapshot and the cut above it.
#[test]
fn a_cut_that_waits_does_not_reject_the_confirmation_of_the_entry_below_it() {
    let (mut replica, _, b3) = dropped_replacing_write();
    let b4 = entry(4, 2, b3.0.entry_hash, 7);
    append(&mut replica, 4, b3.0, &b4);
    let written = take(&mut replica);
    let anchor = anchor_at(b3.0, replica.kernel_state().persisted.log.anchor);
    let msg = NetMsg::InstallSnapshot { term: 4, anchor };
    send(&mut replica, msg, Vec::new());
    confirm(&mut replica, written[0]);
    let (ops, replies) = take_with_replies(&mut replica);
    assert!(
        matches!(ops[..], [Op::CutAbove(4), Op::Install(..)]),
        "{ops:?}"
    );
    assert_eq!(replies, [4]);
}

/// The same, but the log dropped both entries before a new leader sent them again. The host can
/// have dropped the first write of entry 4, so entry 4 on disk can be the old one.
#[test]
fn a_snapshot_after_a_dropped_write_does_not_count_on_writes_that_can_be_dropped() {
    let (mut replica, a2, b3) = dropped_replacing_write();
    let b4 = entry(4, 2, b3.0.entry_hash, 7);
    append(&mut replica, 4, b3.0, &b4);
    assert_eq!(take_writes(&mut replica), [(b4.0, false)]);
    append(&mut replica, 5, a2, &b3);
    append(&mut replica, 5, b3.0, &b4);
    let anchor = anchor_at(b3.0, replica.kernel_state().persisted.log.anchor);
    let msg = NetMsg::InstallSnapshot { term: 5, anchor };
    send(&mut replica, msg, Vec::new());
    let ops = take(&mut replica);
    let is_cut = |op: &Op| matches!(op, Op::CutAbove(3));
    let is_write = |op: &Op| matches!(op, Op::Write(_, e, _) if *e == b4.0);
    let cut = ops.iter().position(is_cut);
    let write = ops.iter().position(is_write);
    assert!(cut.is_some() && cut < write, "{ops:?}");
}

/// A replica whose host took a write that replaces entries 3 to 5, but had to drop it because
/// the WAL was full. Returns the kept entry 2 and the entry of the dropped write.
fn dropped_replacing_write() -> (Replica, EntryMeta, (EntryMeta, Vec<u8>)) {
    let a1 = entry(1, 1, 0, 1).0;
    let a2 = entry(2, 1, a1.entry_hash, 2).0;
    let a3 = entry(3, 3, a2.entry_hash, 3).0;
    let a4 = entry(4, 3, a3.entry_hash, 4).0;
    let a5 = entry(5, 3, a4.entry_hash, 5).0;
    let b3 = entry(3, 2, a2.entry_hash, 6);
    let mut replica = follower(3, &[a1, a2, a3, a4, a5]);
    append(&mut replica, 4, a2, &b3);
    assert_eq!(take_writes(&mut replica), [(b3.0, true)]);
    (replica, a2, b3)
}

#[test]
fn a_write_after_a_dropped_one_removes_what_that_one_should_have_removed() {
    let (mut replica, a2, b3) = dropped_replacing_write();
    append(&mut replica, 5, a2, &b3);
    assert_eq!(take_writes(&mut replica), [(b3.0, true)]);
}

#[test]
fn a_snapshot_after_a_dropped_write_removes_what_that_one_should_have_removed() {
    let (mut replica, _, b3) = dropped_replacing_write();
    let b4 = entry(4, 2, b3.0.entry_hash, 7).0;
    let anchor = SnapshotAnchor {
        index: 4,
        term: 2,
        entry_hash: b4.entry_hash,
        parent_hash: b4.parent_hash,
        ..replica.kernel_state().persisted.log.anchor
    };
    let payload = WirePayload::Consensus {
        msg: NetMsg::InstallSnapshot { term: 5, anchor },
        body: Vec::new(),
    };
    let envelope = WireEnvelope {
        from: 2,
        to: 1,
        lane: Lane::Data,
        payload,
    };
    replica.step_wire(envelope, ClockInterval::exact(103), 103, 100);
    let mut cut = None;
    for _ in 0..3 {
        let work = replica.take_ready();
        cut = cut.or(work.truncate_wal_suffix_above);
        let hard_states = work
            .persist_hard_states
            .into_iter()
            .map(|(id, term, voted_for)| (id, PersistAckKind::HardState { term, voted_for }));
        let snapshots = work.persist_snapshots.into_iter().map(|(id, a)| {
            (
                id,
                PersistAckKind::Snapshot {
                    anchor_index: a.index,
                },
            )
        });
        for (id, kind) in hard_states.chain(snapshots) {
            replica.step_persist_ack(id, kind, ClockInterval::exact(104));
        }
    }
    assert_eq!(replica.kernel_state().persisted.log.anchor.index, 4);
    assert_eq!(cut, Some(4), "entry 5 is still on disk");
}

/// The snapshot does not contain the old entries 3 to 5, but until it is stored they are still in
/// the log on disk. The write that sends entry 3 again must remove them too.
#[test]
fn a_write_below_a_snapshot_removes_what_a_dropped_one_should_have_removed() {
    let (mut replica, a2, b3) = dropped_replacing_write();
    let b4 = entry(4, 5, b3.0.entry_hash, 7).0;
    let anchor = anchor_at(b4, replica.kernel_state().persisted.log.anchor);
    let msg = NetMsg::InstallSnapshot { term: 5, anchor };
    send(&mut replica, msg, Vec::new());
    append(&mut replica, 5, a2, &b3);
    let ops = take(&mut replica);
    let writes = |op: &Op| matches!(op, Op::Write(_, e, true) if *e == b3.0);
    assert!(ops.iter().any(writes), "{ops:?}");
}

/// A new term lets the host drop the write of entry 4 before it takes the snapshot. Then the old
/// entry 4 is still on disk, and must go before the snapshot is stored.
#[test]
fn a_cut_that_waits_does_not_count_on_writes_that_a_new_term_drops() {
    let (mut replica, a2, b3) = dropped_replacing_write();
    let b4 = entry(4, 2, b3.0.entry_hash, 7);
    append(&mut replica, 4, b3.0, &b4);
    assert_eq!(take_writes(&mut replica), [(b4.0, false)]);
    let anchor = anchor_at(b3.0, replica.kernel_state().persisted.log.anchor);
    let msg = NetMsg::InstallSnapshot { term: 4, anchor };
    send(&mut replica, msg, Vec::new());
    let heartbeat = NetMsg::AppendReq {
        term: 5,
        prev_idx: a2.index,
        prev_term: a2.term,
        prev_hash: a2.entry_hash,
        entry: None,
        leader_commit: 0,
    };
    send(&mut replica, heartbeat, Vec::new());
    let ops = take(&mut replica);
    assert!(matches!(ops[0], Op::CutAbove(3)), "{ops:?}");
}

struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        let mut rng = Self(seed.wrapping_mul(0x2545_F491_4F6C_DD1D) | 1);
        for _ in 0..8 {
            rng.below(1);
        }
        rng
    }

    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 11) % n
    }
}

type Log = Vec<(EntryMeta, Vec<u8>)>;

/// One follower and the logs of all leaders so far. The host runs its work in order. A write can
/// fail because the WAL is full. The host tries it again, unless the log dropped the entry.
struct Race {
    replica: Replica,
    disk: Disk,
    ops: VecDeque<Op>,
    logs: Vec<Log>,
    term: u64,
    committed: usize,
    tag: u8,
}

impl Race {
    fn new(rng: &mut Rng) -> Self {
        let mut first: Log = Vec::new();
        for index in 1..=1 + rng.below(4) {
            let parent = first.last().map_or(0, |e| e.0.entry_hash);
            first.push(entry(index, 1, parent, index as u8));
        }
        let stored = 1 + rng.below(first.len() as u64) as usize;
        let stored: Vec<_> = first[..stored].iter().map(|e| e.0).collect();
        let entries = stored.iter().map(|e| (e.index, *e)).collect();
        Self {
            replica: follower(1, &stored),
            disk: Disk {
                entries,
                ..Disk::default()
            },
            ops: VecDeque::new(),
            tag: first.len() as u8,
            logs: vec![first],
            term: 1,
            committed: 0,
        }
    }

    /// Its log starts like that of an older leader, and has every committed entry.
    fn new_leader(&mut self, rng: &mut Rng) {
        let current = self.logs.last().unwrap();
        let last = self.committed.checked_sub(1).map(|i| current[i].0);
        let fits = |log: &&Log| last.is_none_or(|e| log.iter().any(|x| x.0 == e));
        let fitting: Vec<_> = self.logs.iter().filter(fits).collect();
        let mut log = fitting[rng.below(fitting.len() as u64) as usize].clone();
        let more = rng.below((log.len() - self.committed) as u64 + 1) as usize;
        log.truncate(self.committed + more);
        self.term += 1;
        self.logs.push(log);
    }

    fn propose(&mut self) {
        let log = self.logs.last_mut().unwrap();
        if log.len() < 12 && self.tag < 250 {
            self.tag += 1;
            let parent = log.last().map_or(0, |e| e.0.entry_hash);
            let index = log.len() as u64 + 1;
            log.push(entry(index, self.term, parent, self.tag));
        }
    }

    /// Sends the first entry that the replica lacks, or an older one again.
    fn replicate(&mut self, rng: &mut Rng) {
        let log = self.logs.last().unwrap();
        let known = &self.replica.kernel_state().volatile.vol_log;
        let first = known.anchor.index as usize;
        let same = |&i: &usize| known.get(i as u64 + 1) == Some(log[i].0);
        let next = first + (first..log.len()).take_while(same).count();
        let back = if rng.below(4) == 0 {
            rng.below((next - first) as u64 + 1) as usize
        } else {
            0
        };
        let at = next - back;
        if let Some(e) = log.get(at).cloned() {
            let start = EntryMeta {
                index: 0,
                term: 0,
                entry_hash: 0,
                ..e.0
            };
            let prev = at.checked_sub(1).map_or(start, |i| log[i].0);
            append(&mut self.replica, self.term, prev, &e);
        }
    }

    fn commit(&mut self, rng: &mut Rng) {
        let log = self.logs.last().unwrap();
        if log.last().is_some_and(|e| e.0.term == self.term) {
            let upto = 1 + rng.below(log.len() as u64) as usize;
            self.committed = self.committed.max(upto);
        }
    }

    fn send_snapshot(&mut self) {
        if let Some(i) = self.committed.checked_sub(1) {
            let base = self.replica.kernel_state().persisted.log.anchor;
            let anchor = anchor_at(self.logs.last().unwrap()[i].0, base);
            let term = self.term;
            let msg = NetMsg::InstallSnapshot { term, anchor };
            send(&mut self.replica, msg, Vec::new());
        }
    }

    fn run_disk(&mut self, rng: &mut Rng, count: u64, can_fail: bool) {
        for _ in 0..count {
            let Some(&op) = self.ops.front() else {
                return;
            };
            if matches!(op, Op::Write(..)) && can_fail && rng.below(6) == 0 {
                let log = &self.replica.kernel_state().volatile.vol_log;
                let obsolete =
                    |op: &Op| matches!(op, Op::Write(_, e, _) if log.get(e.index) != Some(*e));
                self.ops.retain(|op| !obsolete(op));
                return;
            }
            self.ops.pop_front();
            self.disk.run(op);
            confirm(&mut self.replica, op);
            self.check();
        }
    }

    fn check(&self) {
        let entries = &self.disk.entries;
        for e in listed(&self.replica) {
            assert_eq!(entries.get(&e.index), Some(&e), "listed, but not on disk");
        }
        // Recovery takes an entry that does not follow the snapshot for a damaged one.
        if let Some(e) = entries.get(&(self.disk.snapshot + 1)) {
            let parent = self.disk.snapshot_hash;
            assert_eq!(e.parent_hash, parent, "old entry after the snapshot");
        }
        for (index, e) in entries.range(self.disk.snapshot + 1..) {
            if let Some(next) = entries.get(&(index + 1)) {
                assert_eq!(next.parent_hash, e.entry_hash, "old entry after {index}");
            }
        }
    }
}

/// Leaders replace each other's entries and send entries again while the disk is slow.
#[test]
fn the_disk_holds_every_listed_entry_after_random_overlapping_writes() {
    for seed in 1..=20_000 {
        let mut rng = Rng::new(seed);
        let mut race = Race::new(&mut rng);
        let snapshots = rng.below(2) == 0;
        for _ in 0..10 + rng.below(40) {
            match rng.below(20) {
                0..=2 => race.new_leader(&mut rng),
                3..=5 => race.propose(),
                6..=11 => race.replicate(&mut rng),
                12 if snapshots => race.commit(&mut rng),
                13 if snapshots => race.send_snapshot(),
                14..=16 => race.ops.extend(take(&mut race.replica)),
                _ => {
                    let count = 1 + rng.below(4);
                    race.run_disk(&mut rng, count, true);
                }
            }
        }
        for _ in 0..3 {
            race.ops.extend(take(&mut race.replica));
            race.run_disk(&mut rng, u64::MAX, false);
        }
        assert!(race.ops.is_empty(), "seed {seed}");
    }
}
