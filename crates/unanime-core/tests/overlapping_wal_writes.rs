//! A host can take WAL writes and give the replica other input before it acknowledges them.
//! `persisted.log` must then list only entries that the disk still holds.

#![allow(clippy::unwrap_used, clippy::indexing_slicing)]

use std::collections::BTreeMap;

use unanime_core::{FailSlowConfig, NoopLiveness, ReadyWork, UnanimeReplica};
use unanime_kernel::{
    ClockInterval, ClockMode, EntryKind, EntryMeta, KernelConfig, NetMsg, NodeSet, PersistAckKind,
    PersistedState, SnapshotAnchor,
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
    let mut persisted = PersistedState::bootstrap(NodeSet::EMPTY.insert(1).insert(2).insert(3));
    persisted.term = term;
    for &e in log {
        persisted.log.push_new(e, 1).unwrap();
    }
    UnanimeReplica::open(
        config,
        persisted,
        BTreeMap::new(),
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        ClockInterval::exact(100),
    )
    .unwrap()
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
    let payload = WirePayload::Consensus {
        msg,
        body: entry.1.clone(),
    };
    let envelope = WireEnvelope {
        from: 3,
        to: 1,
        lane: Lane::Data,
        payload,
    };
    replica.step_wire(envelope, ClockInterval::exact(101), 101, 100);
}

/// Takes the ready work, and acknowledges the hard states but not the WAL writes.
fn take_writes(replica: &mut Replica) -> Vec<(EntryMeta, bool)> {
    let mut writes = Vec::new();
    loop {
        let work: ReadyWork = replica.take_ready();
        let writes_now = work.persist_wal.iter().map(|w| (w.1, w.3));
        writes.extend(writes_now);
        if work.persist_hard_states.is_empty() {
            return writes;
        }
        for (persist_id, term, voted_for) in work.persist_hard_states {
            let kind = PersistAckKind::HardState { term, voted_for };
            replica.step_persist_ack(persist_id, kind, ClockInterval::exact(102));
        }
    }
}

fn listed(replica: &Replica) -> Vec<EntryMeta> {
    let log = &replica.kernel_state().persisted.log;
    (1..=log.last_index())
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
