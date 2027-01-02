//! A replica with a damaged slot asks its peers for the entry. A peer that has compacted it offers its
//! snapshot, also when it is not the leader.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::indexing_slicing)]

use unanime_kernel::{
    ClockInterval, ClockMode, CtrlSlotStatus, DedupRing, Effect, EntryKind, EntryMeta, Input,
    KernelConfig, LogIndex, Membership, NetMsg, NodeId, NodeSet, NodeState, PersistAckKind,
    PersistId, PersistedState, Role, SnapshotAnchor, Term, crash_recover, step,
};

const DETECT_TICKS: u64 = 30;
const START: u64 = 100;

fn voters() -> NodeSet {
    NodeSet::EMPTY.insert(1).insert(2).insert(3)
}

fn run(state: &mut NodeState, input: Input) -> Vec<Effect> {
    let fx = step(state, input);
    (0..fx.len()).filter_map(|i| fx.get(i)).collect()
}

fn receive(state: &mut NodeState, from: NodeId, msg: NetMsg, now: u64) -> Vec<Effect> {
    let now = ClockInterval::exact(now);
    run(state, Input::NetRecv { from, msg, now })
}

fn confirm(state: &mut NodeState, persist_id: PersistId, kind: PersistAckKind) -> Vec<Effect> {
    let now = ClockInterval::exact(START + 1);
    run(
        state,
        Input::PersistAck {
            persist_id,
            kind,
            now,
        },
    )
}

fn entry(index: LogIndex, term: Term, parent: &EntryMeta) -> EntryMeta {
    let ts = ClockInterval::exact(index);
    let (digest, kind) = (u128::from(index), EntryKind::Data);
    let parent_hash = parent.entry_hash;
    EntryMeta {
        index,
        term,
        parent_hash,
        entry_hash: EntryMeta::compute_full_hash(
            index,
            term,
            parent_hash,
            digest,
            64,
            ts,
            1,
            1,
            index,
            kind,
        ),
        payload_digest: digest,
        payload_bytes: 64,
        ts,
        key_hint: 1,
        client_id: 1,
        seq_no: index,
        kind,
    }
}

/// Entries with these terms, each on top of the one before.
fn chain(terms: &[Term]) -> Vec<EntryMeta> {
    let mut log: Vec<EntryMeta> = Vec::new();
    for (&term, index) in terms.iter().zip(1..) {
        let parent = log.last().copied().unwrap_or(EntryMeta::ZERO);
        log.push(entry(index, term, &parent));
    }
    log
}

fn lost(index: LogIndex) -> EntryMeta {
    EntryMeta {
        index,
        ..EntryMeta::ZERO
    }
}

fn snapshot_at(last: &EntryMeta) -> SnapshotAnchor {
    SnapshotAnchor {
        index: last.index,
        term: last.term,
        entry_hash: last.entry_hash,
        parent_hash: last.parent_hash,
        state_checksum: 7,
        last_included_ts: last.ts,
        max_compacted_ts_latest: last.ts.latest,
        membership: Membership::simple(voters()),
        dedup_ring: DedupRing::new(),
    }
}

fn restart(id: NodeId, persisted: PersistedState) -> NodeState {
    let cfg = KernelConfig {
        self_id: id,
        clock_mode: ClockMode::BoundedUncertainty,
        lease_delta: 20,
        drift_epsilon: 2,
        detect_ticks: DETECT_TICKS,
        rank_stagger_ticks: 6,
        max_uncommitted_bytes: 1024 * 1024,
        max_inflight_msgs: 64,
        max_inflight_bytes: 1024 * 1024,
        liveness_fabric_enabled: false,
    };
    crash_recover(cfg, persisted, ClockInterval::exact(START))
}

/// Replica 1 after a restart in `term`. The host found the slots in `damaged` damaged, and those
/// without a header.
fn damaged_replica(term: Term, log: &[EntryMeta], damaged: &[LogIndex]) -> NodeState {
    let mut persisted = PersistedState::bootstrap(voters());
    persisted.term = term;
    for &(mut entry) in log {
        if entry.term == 0 {
            entry.parent_hash = persisted.log.last_hash();
        }
        persisted.log.push_new(entry, 10).unwrap();
        if entry.term == 0 || damaged.contains(&entry.index) {
            assert!(persisted.log.mark_faulty(entry.index));
        }
    }
    restart(1, persisted)
}

/// Replica 2 with a snapshot that ends with `last`.
fn compacted_replica(last: &EntryMeta) -> NodeState {
    let mut persisted = PersistedState::bootstrap(voters());
    persisted.term = last.term;
    persisted.log.install_snapshot(snapshot_at(last), START);
    restart(2, persisted)
}

fn offer(anchor: SnapshotAnchor) -> NetMsg {
    NetMsg::InstallSnapshot { term: 0, anchor }
}

fn offers_in(effects: &[Effect]) -> usize {
    let is_offer = |e: &&Effect| {
        matches!(
            e,
            Effect::NetSendData {
                to: 1,
                msg: NetMsg::InstallSnapshot { term: 0, .. }
            }
        )
    };
    effects.iter().filter(is_offer).count()
}

fn stored_snapshot(effects: &[Effect]) -> Option<(PersistId, SnapshotAnchor)> {
    effects.iter().find_map(|e| match e {
        Effect::PersistSnapshot { persist_id, anchor } => Some((*persist_id, *anchor)),
        _ => None,
    })
}

/// Offers `anchor` and lets the host store what the replica asks for. Returns whether it took it.
fn takes(state: &mut NodeState, anchor: SnapshotAnchor) -> bool {
    let before = *state;
    let effects = receive(state, 2, offer(anchor), START);
    let Some((persist_id, stored)) = stored_snapshot(&effects) else {
        assert_eq!(effects, []);
        assert_eq!(*state, before);
        return false;
    };
    assert_eq!(stored, anchor);
    let is_new_term = anchor.term > before.persisted.term;
    assert_eq!(effects.len(), if is_new_term { 2 } else { 1 });
    for effect in &effects {
        if let &Effect::PersistHardState {
            persist_id,
            term,
            voted_for,
        } = effect
        {
            confirm(
                state,
                persist_id,
                PersistAckKind::HardState { term, voted_for },
            );
        }
    }
    confirm_snapshot(state, persist_id, anchor.index);
    true
}

fn confirm_snapshot(state: &mut NodeState, persist_id: PersistId, anchor_index: LogIndex) {
    confirm(state, persist_id, PersistAckKind::Snapshot { anchor_index });
}

fn entries_of(state: &NodeState) -> Vec<LogIndex> {
    let log = &state.persisted.log;
    (log.anchor.index + 1..=log.last_index()).collect()
}

#[test]
fn compacted_peer_offers_its_snapshot_once_in_a_while() {
    let log = chain(&[1, 1, 1]);
    let mut peer = compacted_replica(&log[2]);
    let mut ask = |index, now| {
        let msg = NetMsg::CtrlRepairReq { term: 1, index };
        let effects = receive(&mut peer, 1, msg, now);
        let is_answer = |e: &&Effect| {
            matches!(
                e,
                Effect::NetSendControl {
                    to: 1,
                    msg: NetMsg::CtrlRepairResp { .. }
                }
            )
        };
        assert_eq!(effects.iter().filter(is_answer).count(), 1);
        offers_in(&effects)
    };
    assert_eq!(ask(4, START), 0, "the snapshot does not contain entry 4");
    assert_eq!(ask(3, START), 1);
    assert_eq!(ask(2, START + DETECT_TICKS - 1), 0);
    assert_eq!(ask(2, START + DETECT_TICKS), 1);
}

#[test]
fn peer_makes_no_offer_that_nobody_needs() {
    let log = chain(&[1, 1, 1]);
    let request = |index| NetMsg::CtrlRepairReq { term: 1, index };

    let mut peer = compacted_replica(&log[2]);
    let heartbeat = NetMsg::AppendReq {
        term: 1,
        prev_idx: 3,
        prev_term: 1,
        prev_hash: log[2].entry_hash,
        entry: None,
        leader_commit: 3,
    };
    receive(&mut peer, 3, heartbeat, START);
    let answer = receive(&mut peer, 1, request(2), START + 1);
    assert_eq!(offers_in(&answer), 0, "the leader sends its own");
    let answer = receive(&mut peer, 1, request(2), START + DETECT_TICKS);
    assert_eq!(offers_in(&answer), 1, "the leader is gone");

    let mut persisted = PersistedState::bootstrap(voters());
    persisted.log.push_new(log[0], 10).unwrap();
    let mut peer = restart(2, persisted);
    let answer = receive(&mut peer, 1, request(0), START);
    assert_eq!(offers_in(&answer), 0, "it has no snapshot");

    let mut anchor = snapshot_at(&log[2]);
    anchor.membership = Membership::simple(NodeSet::EMPTY.insert(2).insert(3));
    let mut persisted = PersistedState::bootstrap(voters());
    persisted.log.install_snapshot(anchor, START);
    let mut peer = restart(2, persisted);
    let answer = receive(&mut peer, 1, request(2), START);
    assert_eq!(
        offers_in(&answer),
        0,
        "the replica is not a member any more"
    );
}

#[test]
fn offered_snapshot_repairs_every_slot_that_it_contains() {
    let log = chain(&[1, 1, 1, 1, 1]);
    for last in 2..=5 {
        let mut state = damaged_replica(1, &log, &[1, 2]);
        assert_eq!(state.volatile.role, Role::RecoveringHead);
        assert!(takes(&mut state, snapshot_at(&log[last - 1])));
        assert_eq!(state.volatile.role, Role::Follower);
        assert!(!state.persisted.log.has_any_faulty());
        assert_eq!(state.volatile.applied_index, last as u64);
        let rest: Vec<u64> = (last as u64 + 1..=5).collect();
        assert_eq!(entries_of(&state), rest);
    }
    let mut state = damaged_replica(1, &log, &[1, 4]);
    assert!(takes(&mut state, snapshot_at(&log[1])));
    assert_eq!(state.persisted.log.lowest_faulty_index(), Some(4));
    assert_eq!(state.volatile.role, Role::RecoveringHead);
}

#[test]
fn replica_ignores_an_offer_that_it_cannot_use() {
    let log = chain(&[1, 1, 1, 1]);
    let anchor = snapshot_at(&log[2]);
    let mut intact = damaged_replica(1, &log, &[]);
    assert!(!takes(&mut intact, anchor));
    let mut damaged_above = damaged_replica(1, &log, &[4]);
    assert!(!takes(&mut damaged_above, anchor));

    let mut state = damaged_replica(1, &log, &[2]);
    let mut without_it = anchor;
    without_it.membership = Membership::simple(NodeSet::EMPTY.insert(2).insert(3));
    assert!(!takes(&mut state, without_it));
    for sender in [1, 4] {
        let before = state;
        assert_eq!(receive(&mut state, sender, offer(anchor), START), []);
        assert_eq!(state, before, "sender {sender}");
    }

    // The leader has just been here, so it sends its own snapshot if that is needed.
    let heartbeat = NetMsg::AppendReq {
        term: 1,
        prev_idx: 1,
        prev_term: 1,
        prev_hash: log[0].entry_hash,
        entry: None,
        leader_commit: 0,
    };
    let mut led = state;
    receive(&mut led, 3, heartbeat, START);
    assert!(!takes(&mut led, anchor));

    // An offer that is on its way to the disk is not stored again, but a newer one replaces it.
    let effects = receive(&mut state, 2, offer(anchor), START);
    let (first, _) = stored_snapshot(&effects).unwrap();
    assert!(!takes(&mut state, anchor));
    assert!(takes(&mut state, snapshot_at(&log[3])));
    confirm_snapshot(&mut state, first, 3);
    assert_eq!(state.persisted.log.anchor.index, 4);
}

/// An entry above a lost slot can be older than what this replica stored there and acknowledged. If
/// the lost slot goes, the old entry would count, and the replica could vote for a log that lacks
/// the acknowledged entry.
#[test]
fn offer_does_not_hide_that_an_acknowledged_entry_is_lost() {
    let old = chain(&[1, 1, 1, 1]);
    let new_2 = entry(2, 5, &old[0]);
    let new_3 = entry(3, 5, &old[1]);
    let new_4 = entry(4, 5, &new_3);
    let left = [old[0], lost(2), old[2], old[3]];
    let mut state = damaged_replica(5, &left, &[]);
    assert!(!takes(&mut state, snapshot_at(&old[1])), "4 can be old");
    assert!(!takes(&mut state, snapshot_at(&new_2)), "3 is old");
    assert!(takes(&mut state, snapshot_at(&new_4)), "nothing is left");
    assert_eq!(entries_of(&state), []);

    // Entry 4 is of the newest term, and its leader had entries 2 and 3.
    let mut state = damaged_replica(5, &[old[0], lost(2), new_3, new_4], &[]);
    assert!(takes(&mut state, snapshot_at(&old[1])));
    assert_eq!(entries_of(&state), [3, 4]);

    // The snapshot is of the newest term too, but entry 3 is lost as well.
    let mut state = damaged_replica(5, &[old[0], lost(2), lost(3)], &[]);
    assert!(takes(&mut state, snapshot_at(&new_2)));
    assert_eq!(state.persisted.log.lowest_faulty_index(), Some(3));

    // The lost slot is above the snapshot, so it stays.
    let mut state = damaged_replica(5, &[old[0], old[1], lost(3), old[3]], &[2]);
    // With another entry 2, the snapshot would replace the whole log, and the lost slot with it.
    assert!(!takes(&mut state, snapshot_at(&new_2)), "3 is lost");
    assert!(takes(&mut state, snapshot_at(&old[1])));
    assert_eq!(state.persisted.log.lowest_faulty_index(), Some(3));

    // It also stays if entry 2 is intact and the snapshot ends with it.
    let left = [old[0], old[1], lost(3), old[3]];
    let mut state = damaged_replica(5, &left, &[1]);
    assert!(takes(&mut state, snapshot_at(&old[1])));
    assert_eq!(state.persisted.log.lowest_faulty_index(), Some(3));
    assert_eq!(entries_of(&state), [3, 4]);
    // If the snapshot ends with another entry 2, nothing that this replica stored above can commit.
    let mut state = damaged_replica(5, &left, &[1]);
    assert!(takes(&mut state, snapshot_at(&new_2)));
    assert_eq!(entries_of(&state), []);
}

/// The replica has stored nothing in the term of the snapshot, so nothing that it lost is newer.
#[test]
fn offer_of_a_newer_term_replaces_the_rest_of_the_log() {
    let old = chain(&[1, 1, 1, 1]);
    let new_2 = entry(2, 5, &old[0]);
    for left in [
        [old[0], lost(2), old[2], lost(4)],
        [old[0], old[1], old[2], old[3]],
    ] {
        let mut state = damaged_replica(4, &left, &[2]);
        let anchor = snapshot_at(&new_2);
        let effects = receive(&mut state, 2, offer(anchor), START);
        let is_new_term = matches!(effects[0], Effect::PersistHardState { term: 5, .. });
        assert!(is_new_term, "{effects:?}");
        assert_eq!(state.persisted.log.last_index(), 2);
        let mut state = damaged_replica(4, &left, &[2]);
        assert!(takes(&mut state, anchor));
        assert_eq!(state.persisted.term, 5);
        assert_eq!(entries_of(&state), []);
        assert_eq!(state.volatile.role, Role::Follower);
    }
}

/// Without a lost slot, entries that do not follow the snapshot can never commit.
#[test]
fn offer_replaces_entries_that_do_not_follow_it() {
    let old = chain(&[1, 2, 3, 3]);
    let new_2 = entry(2, 3, &old[0]);
    let mut state = damaged_replica(3, &old, &[1]);
    state.volatile.commit_index = 2;
    assert!(takes(&mut state, snapshot_at(&new_2)));
    assert_eq!(entries_of(&state), []);

    let mut state = damaged_replica(3, &old, &[1]);
    state.volatile.commit_index = 3;
    assert!(
        !takes(&mut state, snapshot_at(&new_2)),
        "entry 3 is committed"
    );
    assert!(takes(&mut state, snapshot_at(&old[1])));
    assert_eq!(entries_of(&state), [3, 4]);
}

/// A leader comes back while the host stores the offered snapshot. It repairs the slot and goes on.
#[test]
fn late_confirmation_of_an_offer_keeps_what_the_leader_sent() {
    let log = chain(&[1, 1, 1, 1]);
    let mut state = damaged_replica(1, &log[..2], &[1]);
    let effects = receive(&mut state, 2, offer(snapshot_at(&log[1])), START);
    let (snapshot_id, _) = stored_snapshot(&effects).unwrap();
    for i in [0usize, 2, 3] {
        let before = i.checked_sub(1).map_or(EntryMeta::ZERO, |i| log[i]);
        let append = NetMsg::AppendReq {
            term: 1,
            prev_idx: before.index,
            prev_term: before.term,
            prev_hash: before.entry_hash,
            entry: Some(log[i]),
            leader_commit: 4,
        };
        let effects = receive(&mut state, 3, append, START);
        let write = effects.iter().find_map(|e| match e {
            Effect::PersistWalEntry { persist_id, .. } => Some(*persist_id),
            _ => None,
        });
        let kind = PersistAckKind::Wal {
            durable_index: i as u64 + 1,
            durable_term: 1,
        };
        assert!(write.is_some(), "{effects:?}");
        confirm(&mut state, write.unwrap(), kind);
    }
    confirm_snapshot(&mut state, snapshot_id, 2);
    assert_eq!(state.persisted.log.anchor.index, 2);
    assert_eq!(entries_of(&state), [3, 4]);
    assert_eq!(state.persisted.log.get(4), Some(log[3]));
    assert!(!state.persisted.log.has_any_faulty());
}

/// The sender of an offer does not wait for an answer, and an answer would tell it the term of this
/// replica.
#[test]
fn stored_offer_is_not_answered() {
    let log = chain(&[1, 1, 1]);
    let mut state = damaged_replica(1, &log, &[1]);
    let effects = receive(&mut state, 2, offer(snapshot_at(&log[2])), START);
    let (persist_id, anchor) = stored_snapshot(&effects).unwrap();
    let ack = PersistAckKind::Snapshot {
        anchor_index: anchor.index,
    };
    let effects = confirm(&mut state, persist_id, ack);
    let is_answer = |e: &Effect| {
        matches!(
            e,
            Effect::NetSendControl { .. } | Effect::NetSendData { .. }
        )
    };
    assert!(!effects.iter().any(is_answer), "{effects:?}");
}

/// The host has applied more than the snapshot contains, so it stores its own state instead.
#[test]
fn replica_that_applied_more_makes_its_own_snapshot() {
    let log = chain(&[1, 1, 1, 1]);
    let mut state = damaged_replica(1, &log, &[2]);
    state.volatile.commit_index = 4;
    state.volatile.applied_index = 4;
    let effects = receive(&mut state, 2, offer(snapshot_at(&log[2])), START);
    let (persist_id, anchor) = stored_snapshot(&effects).unwrap();
    assert_eq!((anchor.index, anchor.entry_hash), (4, log[3].entry_hash));
    let again = receive(&mut state, 2, offer(snapshot_at(&log[2])), START);
    assert_eq!(again, []);
    confirm_snapshot(&mut state, persist_id, 4);
    assert_eq!(state.volatile.role, Role::Follower);
    assert!(!state.persisted.log.has_any_faulty());
}

/// The write of a repair starts only when its term is stored. If an even newer term arrives before
/// that, the write never starts, so the replica has to ask for the entry again.
#[test]
fn repair_whose_write_has_not_started_is_forgotten_in_a_new_term() {
    let log = chain(&[1, 1]);
    let new_2 = entry(2, 2, &log[0]);
    let from_leader = |term, entry| NetMsg::AppendReq {
        term,
        prev_idx: 1,
        prev_term: 1,
        prev_hash: log[0].entry_hash,
        entry,
        leader_commit: 0,
    };
    let is_write = |e: &Effect| matches!(e, Effect::PersistWalEntry { .. });
    let mut state = damaged_replica(1, &[log[0], lost(2)], &[]);
    let effects = receive(&mut state, 2, from_leader(2, Some(new_2)), START);
    assert!(!effects.iter().any(is_write), "{effects:?}");
    assert_eq!(state.volatile.vol_log.get(2), Some(new_2));
    assert!(!state.volatile.vol_log.is_faulty(2));

    let effects = receive(&mut state, 3, from_leader(3, None), START);
    assert!(!effects.iter().any(is_write), "{effects:?}");
    assert!(state.volatile.vol_log.is_faulty(2));
}

/// Versions before 0.1.7 refuse an offer, and the refusal carries their term. A damaged replica that
/// takes over this term has no entry of it, so it could not prove any more what it lost.
#[test]
fn damaged_replica_keeps_its_term_if_its_offer_is_refused() {
    let log = chain(&[1, 1, 1]);
    let refusal = NetMsg::AppendResp {
        term: 5,
        success: false,
        match_idx: 0,
        conflict_idx: 0,
        conflict_term: 0,
    };
    let is_new_term = |e: &Effect| matches!(e, Effect::PersistHardState { term: 5, .. });
    let mut state = damaged_replica(1, &[log[0], lost(2), log[2]], &[]);
    let before = state;
    assert_eq!(receive(&mut state, 3, refusal, START), []);
    assert_eq!(state, before);
    let answer = NetMsg::CtrlRepairResp {
        term: 1,
        index: 2,
        status: CtrlSlotStatus::Present(log[1]),
    };
    let effects = receive(&mut state, 2, answer, START);
    let is_repair =
        |e: &Effect| matches!(e, Effect::PersistWalEntry { entry, .. } if *entry == log[1]);
    assert!(effects.iter().any(is_repair), "{effects:?}");

    // The repair is on its way to the disk. Until it is there, the slot can still need the proof.
    let before = state;
    assert!(!state.volatile.vol_log.has_any_faulty());
    assert_eq!(receive(&mut state, 3, refusal, START), []);
    assert_eq!(state, before);

    // A leader of the new term repairs the log itself, so the replica follows it.
    let heartbeat = NetMsg::AppendReq {
        term: 5,
        prev_idx: 3,
        prev_term: 1,
        prev_hash: log[2].entry_hash,
        entry: None,
        leader_commit: 0,
    };
    let effects = receive(&mut state, 3, heartbeat, START);
    assert!(effects.iter().any(is_new_term), "{effects:?}");
}

/// A replica that has lost nothing takes over a newer term from an answer, and so does a leader with
/// a damaged slot: nobody else would tell it that it does not lead any more.
#[test]
fn answer_of_a_newer_term_ends_a_leadership_also_with_a_damaged_slot() {
    let log = chain(&[1, 1, 1]);
    let refusal = NetMsg::AppendResp {
        term: 5,
        success: false,
        match_idx: 0,
        conflict_idx: 0,
        conflict_term: 0,
    };
    let is_new_term = |e: &Effect| matches!(e, Effect::PersistHardState { term: 5, .. });
    for (damaged, role) in [(&[][..], Role::Follower), (&[2], Role::Leader)] {
        let mut state = damaged_replica(1, &log, damaged);
        state.volatile.role = role;
        let effects = receive(&mut state, 3, refusal, START);
        assert!(effects.iter().any(is_new_term), "{role:?}: {effects:?}");
        assert_eq!(state.volatile.staged_term, 5);
        assert_ne!(state.volatile.role, Role::Leader);
    }
}

/// The snapshot does not repair a lost slot without a proof, and the proof is in a higher slot.
#[test]
fn replica_asks_for_its_highest_damaged_slot_if_the_lowest_is_compacted() {
    let log = chain(&[1, 1, 2, 2]);
    let mut state = damaged_replica(2, &[log[0], lost(2), lost(3), log[3]], &[]);
    let answer = NetMsg::CtrlRepairResp {
        term: 2,
        index: 2,
        status: CtrlSlotStatus::Compacted,
    };
    let effects = receive(&mut state, 2, answer, START);
    let request = Effect::NetSendControl {
        to: 2,
        msg: NetMsg::CtrlRepairReq { term: 2, index: 3 },
    };
    assert_eq!(effects, [request]);
}
/// The peer that has compacted the lowest slot can have lost the higher one itself. So the replica also
/// asks the others for it, and takes the snapshot once that slot is repaired.
#[test]
fn replica_takes_an_offer_once_the_lost_slot_above_it_is_repaired() {
    let log = chain(&[1, 1, 2, 2]);
    let mut state = damaged_replica(2, &[log[0], lost(2), lost(3), log[3]], &[]);
    assert!(!takes(&mut state, snapshot_at(&log[1])));

    let mut asks_for_slot_3 = |now| {
        let now = ClockInterval::exact(now);
        let tick = Input::Tick {
            now,
            retry_jitter: 0,
        };
        let request = |to| Effect::NetSendControl {
            to,
            msg: NetMsg::CtrlRepairReq { term: 2, index: 3 },
        };
        let effects = run(&mut state, tick);
        effects.contains(&request(2)) && effects.contains(&request(3))
    };
    assert!((START + 1..START + 20).any(&mut asks_for_slot_3));

    let present = NetMsg::CtrlRepairResp {
        term: 2,
        index: 3,
        status: CtrlSlotStatus::Present(log[2]),
    };
    let effects = receive(&mut state, 3, present, START + 20);
    let write = effects.iter().find_map(|e| match e {
        Effect::PersistWalEntry { persist_id, .. } => Some(*persist_id),
        _ => None,
    });
    assert!(write.is_some(), "{effects:?}");
    let stored = PersistAckKind::Wal {
        durable_index: 3,
        durable_term: 2,
    };
    confirm(&mut state, write.unwrap(), stored);
    assert!(takes(&mut state, snapshot_at(&log[1])));
}
