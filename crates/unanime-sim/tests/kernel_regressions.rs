//! Targeted regression suite for kernel protocol edge cases:
//! Bugs 1, 2 (3-node + 5-node), 3 (3a/3b/3c), 4 (kernel seam), 5, 6, 7, 8, 9, 10,
//! 13, 16, 17, 19, and 20.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing,
    clippy::too_many_lines
)]

use std::collections::{BTreeMap, BTreeSet};

use unanime_kernel::{
    ClockInterval, ClockMode, CtrlSlotStatus, DedupEntry, DedupRing, Effect, EntryKind, EntryMeta,
    FaultMutants, Input, KernelConfig, LOG_WINDOW_CONTROL_HEADROOM, LogIndex, MAX_DEDUP_ENTRIES,
    MAX_LOG_WINDOW, MAX_PEERS, Membership, NetMsg, NodeId, NodeSet, NodeState, PersistAckKind,
    PersistedState, ReadAuth, Role, SnapshotAnchor, StepEffects, authorize_read, begin_wal_write,
    build_local_snapshot_anchor, compaction_needed_for_members, crash_recover, failover_rank,
    next_owned_term, start_pre_vote_canary, step,
};
use unanime_sim::{SimCluster, SwarmConfig};

fn fx_vec(fx: &StepEffects) -> Vec<Effect> {
    (0..fx.len()).filter_map(|i| fx.get(i)).collect()
}

fn cfg_for(id: NodeId, clock_mode: ClockMode) -> KernelConfig {
    KernelConfig {
        self_id: id,
        clock_mode,
        lease_delta: 20,
        drift_epsilon: 2,
        detect_ticks: 30,
        rank_stagger_ticks: 6,
        max_uncommitted_bytes: 1024 * 1024,
        max_inflight_msgs: 64,
        max_inflight_bytes: 1024 * 1024,
        liveness_fabric_enabled: false,
    }
}

fn make_entry(index: u64, term: u64, parent_hash: u128, client_id: u64, seq_no: u64) -> EntryMeta {
    let ts = ClockInterval::exact(10 + index);
    let digest = (index as u128) << 64 | (term as u128) ^ ((client_id as u128) << 16);
    let entry_hash = EntryMeta::compute_full_hash(
        index,
        term,
        parent_hash,
        digest,
        64,
        ts,
        1,
        client_id,
        seq_no,
        EntryKind::Data,
    );
    EntryMeta {
        index,
        term,
        parent_hash,
        entry_hash,
        payload_digest: digest,
        payload_bytes: 64,
        ts,
        key_hint: 1,
        client_id,
        seq_no,
        kind: EntryKind::Data,
    }
}

fn make_cfg_entry(index: u64, term: u64, parent_hash: u128, kind: EntryKind) -> EntryMeta {
    let ts = ClockInterval::exact(10 + index);
    let entry_hash =
        EntryMeta::compute_full_hash(index, term, parent_hash, 0, 0, ts, 0, 0, 0, kind);
    EntryMeta {
        index,
        term,
        parent_hash,
        entry_hash,
        payload_digest: 0,
        payload_bytes: 0,
        ts,
        key_hint: 0,
        client_id: 0,
        seq_no: 0,
        kind,
    }
}

fn make_leader(id: NodeId, voters: NodeSet, term: u64, clock_mode: ClockMode) -> NodeState {
    let mut pers = PersistedState::bootstrap(voters);
    pers.term = term;
    pers.voted_for = id;
    let mut st = crash_recover(cfg_for(id, clock_mode), pers, ClockInterval::exact(10));
    st.volatile.role = Role::Leader;
    st.volatile.current_leader = id;
    st.volatile.staged_term = term;
    st.volatile.staged_voted_for = id;
    st.volatile.last_quorum_ack_tick = 10;
    for peer_id in 1..=(MAX_PEERS as NodeId) {
        if voters.contains(peer_id) {
            st.volatile.peers[(peer_id - 1) as usize].last_ack_tick = 10;
            st.volatile.peers[(peer_id - 1) as usize].next_index = 1;
        }
    }
    st
}

// =============================================================================
// Bug 1 (Critical): CTRL MUST NOT fill a lost-header placeholder (term=0, hash=0)
// with an entry that nothing local vouches for; a leader AppendReq still repairs it.
// =============================================================================
#[test]
fn bug1_ctrl_refuses_unproven_copy_of_a_lost_header_even_from_current_term_peer() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    // Replica 3 holds uncommitted entry X from term 1, later bumped to term 2 via heartbeat.
    let entry_x = make_entry(1, 1, 0, 10, 1);
    // Leader 2 committed entry Y at index 1 in term 2 on replicas 1 and 2.
    let entry_y = make_entry(1, 2, 0, 20, 1);

    // Replica 1 restarts at term 9 with unreadable header -> placeholder (term=0, hash=0).
    // No later slot names the lost entry and no peer has an entry from term 9.
    let lost_header = EntryMeta {
        index: 1,
        term: 0,
        parent_hash: 0,
        entry_hash: 0,
        ..EntryMeta::ZERO
    };
    let mut pers = PersistedState::bootstrap(voters);
    pers.term = 9;
    pers.log.push_new(lost_header, 10).unwrap();
    assert!(pers.log.mark_faulty(1));
    let mut r1 = crash_recover(
        cfg_for(1, ClockMode::BoundedUncertainty),
        pers,
        ClockInterval::exact(20),
    );
    assert_eq!(r1.volatile.role, Role::RecoveringHead);

    // Replica 3 (at current term 9!) replies with stale uncommitted entry X (term 1).
    let fx_bad = step(
        &mut r1,
        Input::NetRecv {
            from: 3,
            msg: NetMsg::CtrlRepairResp {
                term: 9, // Responder's current term matches staged_term!
                index: 1,
                status: CtrlSlotStatus::Present(entry_x),
            },
            now: ClockInterval::exact(21),
        },
    );
    assert!(
        fx_bad.is_empty(),
        "Bug 1: CTRL MUST NOT overwrite lost-header placeholder with stale entry X"
    );
    assert!(r1.volatile.vol_log.is_faulty(1));
    assert!(r1.persisted.log.is_faulty(1));

    // Y is the committed entry, but replica 1 cannot tell it from X, so it is refused too.
    let fx_ctrl_y = step(
        &mut r1,
        Input::NetRecv {
            from: 2,
            msg: NetMsg::CtrlRepairResp {
                term: 9,
                index: 1,
                status: CtrlSlotStatus::Present(entry_y),
            },
            now: ClockInterval::exact(22),
        },
    );
    assert!(
        fx_ctrl_y.is_empty(),
        "Bug 1: CTRL MUST reject a copy that nothing in the local log proves"
    );

    // Leader 2 sends authoritative AppendReq(term=9, prev=0, entry=Y) -> repairs cleanly!
    let fx_app = step(
        &mut r1,
        Input::NetRecv {
            from: 2,
            msg: NetMsg::AppendReq {
                term: 9,
                prev_idx: 0,
                prev_term: 0,
                prev_hash: 0,
                entry: Some(entry_y),
                leader_commit: 1,
            },
            now: ClockInterval::exact(23),
        },
    );
    let wal_pid = fx_vec(&fx_app)
        .into_iter()
        .find_map(|e| match e {
            Effect::PersistWalEntry {
                persist_id,
                entry,
                truncate_suffix: false,
            } if entry == entry_y => Some(persist_id),
            _ => None,
        })
        .expect("Leader AppendReq MUST repair lost-header slot without truncating suffix");
    let _ = step(
        &mut r1,
        Input::PersistAck {
            persist_id: wal_pid,
            kind: PersistAckKind::Wal {
                durable_index: 1,
                durable_term: 2,
            },
            now: ClockInterval::exact(24),
        },
    );
    assert!(!r1.persisted.log.is_faulty(1));
    assert_eq!(r1.persisted.log.get(1), Some(entry_y));
    assert_eq!(r1.volatile.role, Role::Follower);
}

/// Replica 1 at `term` with slot 2 of `log` replaced by a lost-header placeholder, as WAL
/// recovery builds it. Entries of term 0 become placeholders too.
fn replica_with_lost_slot_2(term: u64, log: &[EntryMeta]) -> NodeState {
    let mut pers = PersistedState::bootstrap(NodeSet::EMPTY.insert(1).insert(2).insert(3));
    pers.term = term;
    for &entry in log {
        if entry.index == 2 || entry.term == 0 {
            let placeholder = EntryMeta {
                index: entry.index,
                parent_hash: entry.parent_hash,
                ..EntryMeta::ZERO
            };
            pers.log.push_new(placeholder, 10).unwrap();
            assert!(pers.log.mark_faulty(entry.index));
        } else {
            pers.log.push_new(entry, 10).unwrap();
        }
    }
    crash_recover(
        cfg_for(1, ClockMode::BoundedUncertainty),
        pers,
        ClockInterval::exact(20),
    )
}

fn offer_slot_2(state: &mut NodeState, from: NodeId, entry: EntryMeta) -> Vec<Effect> {
    let fx = step(
        state,
        Input::NetRecv {
            from,
            msg: NetMsg::CtrlRepairResp {
                term: state.persisted.term,
                index: 2,
                status: CtrlSlotStatus::Present(entry),
            },
            now: ClockInterval::exact(21),
        },
    );
    fx_vec(&fx)
}

#[test]
fn ctrl_fills_a_lost_header_only_with_a_proven_copy() {
    let e1 = make_entry(1, 1, 0, 1, 1);
    let e2 = make_entry(2, 1, e1.entry_hash, 1, 2);
    let e3 = make_entry(3, 1, e2.entry_hash, 1, 3);
    let other = make_entry(2, 1, e1.entry_hash, 7, 9);

    let e4 = make_entry(4, 9, e3.entry_hash, 1, 4);

    // Later slots link the entry to one from the persisted term.
    let mut by_chain = replica_with_lost_slot_2(9, &[e1, e2, e3, e4]);
    assert!(offer_slot_2(&mut by_chain, 2, other).is_empty());
    let fx = offer_slot_2(&mut by_chain, 2, e2);
    let persist_id = match fx.as_slice() {
        [
            Effect::PersistWalEntry {
                persist_id,
                entry,
                truncate_suffix: false,
            },
        ] if *entry == e2 => *persist_id,
        other => panic!("expected one repair write, got {other:?}"),
    };
    // Nothing counts as repaired until the write is durable.
    assert!(by_chain.persisted.log.is_faulty(2));
    assert_eq!(by_chain.volatile.role, Role::RecoveringHead);
    let _ = step(
        &mut by_chain,
        Input::PersistAck {
            persist_id,
            kind: PersistAckKind::Wal {
                durable_index: 2,
                durable_term: 1,
            },
            now: ClockInterval::exact(22),
        },
    );
    assert_eq!(by_chain.persisted.log.get(2), Some(e2));
    assert_eq!(by_chain.persisted.log.last_index(), 4);
    assert_eq!(by_chain.volatile.role, Role::Follower);

    // The lost slot is the last one, and the entry has the persisted term.
    let mut by_term = replica_with_lost_slot_2(1, &[e1, e2]);
    assert_eq!(offer_slot_2(&mut by_term, 3, e2).len(), 1);

    // Without an entry from the persisted term, the slot may have been overwritten since. The
    // next slot proves nothing: its own overwrite may be the write that was lost.
    for log in [&[e1, e2][..], &[e1, e2, e3]] {
        let mut later = replica_with_lost_slot_2(9, log);
        assert!(offer_slot_2(&mut later, 3, e2).is_empty());
        assert!(
            offer_slot_2(&mut later, 2, e2).is_empty(),
            "agreement is not proof"
        );
        assert_eq!(later.volatile.role, Role::RecoveringHead);
    }
}

/// The slots that a tick asks the two other replicas for, in the order of the questions.
fn slots_asked_for(state: &NodeState, now: u64) -> Vec<LogIndex> {
    let fx = step(
        &mut state.clone(),
        Input::Tick {
            now: ClockInterval::exact(now),
            retry_jitter: 0,
        },
    );
    let mut asked = [Vec::new(), Vec::new()];
    for effect in fx_vec(&fx) {
        match effect {
            Effect::NetSendControl {
                to: to @ (2 | 3),
                msg: NetMsg::CtrlRepairReq { term, index },
            } if term == state.persisted.term => asked[usize::from(to) - 2].push(index),
            other => panic!("expected only questions, got {other:?}"),
        }
    }
    let [of_2, of_3] = asked;
    assert_eq!(of_2, of_3, "every voter gets the same questions");
    of_2
}

/// Each tick asks for one more damaged slot and then for slot 2, the lowest one. About every second time it is the one
/// that the proof for slot 2 needs first, and every other slot gets its turn too: perhaps no peer
/// has that first one, or a peer that has another one is gone later.
#[test]
fn ctrl_asks_every_voter_for_the_slot_that_the_proof_needs_first_and_for_all_others() {
    const TICKS: u64 = 600;
    let e1 = make_entry(1, 1, 0, 1, 1);
    let e2 = make_entry(2, 1, e1.entry_hash, 1, 2);
    let e3 = make_entry(3, 1, e2.entry_hash, 1, 3);
    let e4 = make_entry(4, 1, e3.entry_hash, 1, 4);
    let e5 = make_entry(5, 9, e4.entry_hash, 1, 5);
    let e6 = make_entry(6, 9, e5.entry_hash, 1, 6);
    let lost = |index, parent_hash| EntryMeta {
        index,
        parent_hash,
        ..EntryMeta::ZERO
    };
    let (lost_3, lost_4) = (lost(3, 0), lost(4, 0));
    let (lost_5, lost_6) = (lost(5, e4.entry_hash), lost(6, e5.entry_hash));
    for (log, damaged, first, others) in [
        (&[e1, e2, e3, e4, e5][..], None, None, &[][..]),
        // Entry 5 has the term of the replica: the proof begins there, and slot 4 comes first.
        (&[e1, e2, lost_3, lost_4, e5], None, Some(4), &[3]),
        (&[e1, e2, lost_3, e4, e5], None, Some(3), &[]),
        (&[e1, e2, lost_3, e4, e5, lost_6], None, Some(3), &[6]),
        // Slot 2 can be proven at once.
        (&[e1, e2, e3, e4, e5, lost_6], None, None, &[6]),
        // No known entry has that term, but slot 5 may have held one.
        (&[e1, e2, lost_3, e4, lost_5], None, Some(5), &[3]),
        (
            &[e1, e2, lost_3, lost_4, lost(5, 0)],
            None,
            Some(5),
            &[3, 4],
        ),
        // The header of slot 4 is good, so the proof does not need its entry.
        (&[e1, e2, e3, e4, e5, e6], Some(4), None, &[4]),
        (&[e1, e2, lost_3, e4, e5, e6], Some(4), Some(3), &[4]),
    ] {
        let mut state = replica_with_lost_slot_2(9, log);
        if let Some(index) = damaged {
            assert!(state.persisted.log.mark_faulty(index));
            assert!(state.volatile.vol_log.mark_faulty(index));
        }
        for period in [1, 2, 3, 4, 8, 10, 64, 100, 1_000, 1 << 33] {
            let mut asked = BTreeMap::new();
            for tick in 1..=TICKS {
                match slots_asked_for(&state, 20 + tick * period)[..] {
                    [2] if first.is_none() && others.is_empty() => {}
                    [index, 2] => *asked.entry(index).or_insert(0) += 1,
                    ref slots => panic!("{slots:?} for {log:?}"),
                }
            }
            let case = format!("a tick every {period}, first {first:?}: {asked:?}");
            let wanted = first.iter().chain(others).copied();
            assert!(
                asked.keys().copied().eq(wanted.collect::<BTreeSet<_>>()),
                "{case}"
            );
            assert!(
                first.is_none_or(|index| asked[&index] > TICKS * 2 / 5),
                "{case}"
            );
            assert!(
                others.iter().all(|index| asked[index] > TICKS / 12),
                "{case}"
            );
        }
    }
}

/// The same in a full log window, where a search must stop at the last slot.
#[test]
fn ctrl_asks_for_damaged_slots_in_a_full_window() {
    let mut log: Vec<EntryMeta> = Vec::new();
    for index in 1..=MAX_LOG_WINDOW as u64 {
        let parent_hash = log.last().map_or(0, |e| e.entry_hash);
        log.push(make_entry(index, 1, parent_hash, 1, index));
    }
    let mut state = replica_with_lost_slot_2(9, &log);
    for now in 21..40 {
        assert_eq!(slots_asked_for(&state, now), [2]);
    }
    let last = MAX_LOG_WINDOW as u64;
    assert!(state.persisted.log.mark_faulty(last) && state.volatile.vol_log.mark_faulty(last));
    for now in 21..40 {
        assert_eq!(slots_asked_for(&state, now), [last, 2]);
    }
}

/// A second lost slot in between breaks the links, so the replica asks for that one first.
#[test]
fn ctrl_repairs_the_higher_of_two_lost_headers_first() {
    let e1 = make_entry(1, 1, 0, 1, 1);
    let e2 = make_entry(2, 1, e1.entry_hash, 1, 2);
    let e3 = make_entry(3, 1, e2.entry_hash, 1, 3);
    let e4 = make_entry(4, 9, e3.entry_hash, 1, 4);
    let lost_3 = EntryMeta {
        index: 3,
        ..EntryMeta::ZERO
    };
    let mut r1 = replica_with_lost_slot_2(9, &[e1, e2, lost_3, e4]);
    let ask_for_3 = Effect::NetSendControl {
        to: 2,
        msg: NetMsg::CtrlRepairReq { term: 9, index: 3 },
    };
    assert_eq!(offer_slot_2(&mut r1, 2, e2), [ask_for_3]);

    let fx = step(
        &mut r1,
        Input::NetRecv {
            from: 2,
            msg: NetMsg::CtrlRepairResp {
                term: 9,
                index: 3,
                status: CtrlSlotStatus::Present(e3),
            },
            now: ClockInterval::exact(21),
        },
    );
    let fx = fx_vec(&fx);
    let [Effect::PersistWalEntry { persist_id, .. }] = fx[..] else {
        panic!("expected one repair write, got {fx:?}");
    };
    // The write proves nothing until it is durable.
    assert_eq!(offer_slot_2(&mut r1, 2, e2), [ask_for_3]);
    let fx = step(
        &mut r1,
        Input::PersistAck {
            persist_id,
            kind: PersistAckKind::Wal {
                durable_index: 3,
                durable_term: 1,
            },
            now: ClockInterval::exact(22),
        },
    );
    assert_eq!(fx_vec(&fx), [], "nothing may be acknowledged past slot 2");
    assert_eq!(r1.persisted.log.get(3), Some(e3));
    assert_eq!(r1.persisted.log.lowest_faulty_index(), Some(2));
    assert_eq!(r1.volatile.role, Role::RecoveringHead);
    let fx = offer_slot_2(&mut r1, 2, e2);
    assert!(matches!(fx[..], [Effect::PersistWalEntry { entry, .. }] if entry == e2));
}

/// Answers can arrive late, when the replica already asks for another slot. If one of them counted
/// for that slot, the replica could cut committed entries.
#[test]
fn ctrl_counts_a_missing_entry_only_for_the_slot_in_question() {
    let e1 = make_entry(1, 1, 0, 1, 1);
    let e2 = make_entry(2, 1, e1.entry_hash, 1, 2);
    let e3 = make_entry(3, 1, e2.entry_hash, 1, 3);
    let e4 = make_entry(4, 9, e3.entry_hash, 1, 4);
    let mut r1 = replica_with_lost_slot_2(9, &[e1, e2, e3, e4]);
    for (index, last) in [(1, 4), (3, 4), (2, 1)] {
        for from in [2, 3] {
            let _ = step(
                &mut r1,
                Input::NetRecv {
                    from,
                    msg: NetMsg::CtrlRepairResp {
                        term: 10,
                        index,
                        status: CtrlSlotStatus::Nack,
                    },
                    now: ClockInterval::exact(21),
                },
            );
        }
        assert_eq!(r1.persisted.log.last_index(), last, "answers for {index}");
    }
    assert_eq!(r1.persisted.log.highest_faulty_index(), None);
}

fn wal_ack(entry: EntryMeta) -> Input {
    Input::PersistAck {
        persist_id: 99,
        kind: PersistAckKind::Wal {
            durable_index: entry.index,
            durable_term: entry.term,
        },
        now: ClockInterval::exact(22),
    }
}

fn confirm_write(state: &mut NodeState, entry: EntryMeta) {
    assert_eq!(fx_vec(&step(state, wal_ack(entry))), []);
}

/// The host confirms a repair before the one of a lower slot. It counts only if the log around it
/// is still the same.
#[test]
fn a_repair_above_a_damaged_slot_counts_only_in_the_same_log() {
    let e1 = make_entry(1, 1, 0, 1, 1);
    let e2 = make_entry(2, 1, e1.entry_hash, 1, 2);
    let e3 = make_entry(3, 1, e2.entry_hash, 1, 3);
    let e4 = make_entry(4, 1, e3.entry_hash, 1, 4);
    let e5 = make_entry(5, 9, e4.entry_hash, 1, 5);
    let lost = |index, parent_hash| EntryMeta {
        index,
        parent_hash,
        ..EntryMeta::ZERO
    };

    // Slot 3 became doubtful in memory, but it does not contradict the entry on disk.
    let mut same = replica_with_lost_slot_2(9, &[e1, e2, e3, lost(4, e3.entry_hash), e5]);
    let log = &mut same.volatile.vol_log;
    assert!(log.repair_faulty_slot(e4) && log.mark_faulty(3));
    confirm_write(&mut same, e4);
    assert_eq!(same.persisted.log.get(4), Some(e4));
    assert_eq!(same.persisted.log.highest_faulty_index(), Some(2));

    // A leader replaced entry 3 and all after it. Only the last of those writes is confirmed.
    let new_3 = make_entry(3, 9, e2.entry_hash, 2, 1);
    let new_4 = make_entry(4, 9, new_3.entry_hash, 2, 2);
    let new_5 = make_entry(5, 9, new_4.entry_hash, 2, 3);
    let lost_4_and_5 = [e1, e2, e3, lost(4, e3.entry_hash), lost(5, 0)];
    let mut replaced = replica_with_lost_slot_2(9, &lost_4_and_5);
    replaced.volatile.vol_log.truncate_tail_to(1);
    for entry in [e2, new_3, new_4, new_5] {
        replaced.volatile.vol_log.push_new(entry, 21).unwrap();
    }
    confirm_write(&mut replaced, new_5);
    assert_eq!(replaced.persisted.log.get(3), Some(e3));
    assert_eq!(replaced.persisted.log.highest_faulty_index(), Some(5));

    // A leader cut the log below the confirmed write.
    let mut cut = replica_with_lost_slot_2(9, &[e1, e2, lost(3, 0), e4, e5]);
    let log = &mut cut.volatile.vol_log;
    log.truncate_tail_to(3);
    assert!(log.repair_faulty_slot(e3));
    confirm_write(&mut cut, e3);
    assert!(cut.persisted.log.is_faulty(3));
}

#[test]
fn ctrl_refuses_a_damaged_foreign_or_future_copy_of_a_lost_header() {
    let e1 = make_entry(1, 1, 0, 1, 1);
    let e2 = make_entry(2, 1, e1.entry_hash, 1, 2);
    let e3 = make_entry(3, 1, e2.entry_hash, 1, 3);

    // Fields that do not match the entry's own hash.
    for forged in [
        EntryMeta { client_id: 5, ..e2 },
        EntryMeta {
            kind: EntryKind::NoOp,
            ..e2
        },
        EntryMeta {
            ts: ClockInterval::exact(1),
            ..e2
        },
    ] {
        let mut r1 = replica_with_lost_slot_2(1, &[e1, e2, e3]);
        assert!(offer_slot_2(&mut r1, 2, forged).is_empty(), "{forged:?}");
    }

    // The persisted term matches, but a known neighbour contradicts the entry.
    let wrong_parent = make_entry(2, 1, e1.entry_hash ^ 1, 1, 2);
    let mut r1 = replica_with_lost_slot_2(1, &[e1, e2]);
    assert!(offer_slot_2(&mut r1, 2, wrong_parent).is_empty());
    let sibling = make_entry(2, 1, e1.entry_hash, 7, 9);
    let mut r1 = replica_with_lost_slot_2(1, &[e1, e2, e3]);
    assert!(offer_slot_2(&mut r1, 2, sibling).is_empty());

    // An entry from a term this replica has not persisted, and a sender that is no voter.
    let future = make_entry(2, 2, e1.entry_hash, 1, 2);
    let mut r1 = replica_with_lost_slot_2(1, &[e1, e2]);
    assert!(offer_slot_2(&mut r1, 2, future).is_empty());
    assert!(offer_slot_2(&mut r1, 4, e2).is_empty());
    assert_eq!(offer_slot_2(&mut r1, 2, e2).len(), 1);
}

// =============================================================================
// Bug 2 (Critical): Same-term Nacks (3-node) AND higher-suffix-term Nacks
// (5-node!) MUST NOT truncate a committed entry; strictly greater term Nacks DO
// truncate a genuinely uncommitted entry.
// =============================================================================
#[test]
fn bug2_same_term_and_5node_nacks_never_truncate_committed_entry() {
    // Part A: 3-node counterexample (`MC_hunt_s2_nack.cfg`).
    // Replica 2 holds slot 1 (term 1, faulty). Peers 3 and 1 send Nack at term 1 (== min_term).
    let v3 = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let e1 = make_entry(1, 1, 0, 1, 1);
    let mut pers2 = PersistedState::bootstrap(v3);
    pers2.term = 1;
    pers2.log.push_new(e1, 10).unwrap();
    assert!(pers2.log.mark_faulty(1));
    let mut r2 = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        pers2,
        ClockInterval::exact(20),
    );
    for peer in [1u16, 3u16] {
        let _ = step(
            &mut r2,
            Input::NetRecv {
                from: peer,
                msg: NetMsg::CtrlRepairResp {
                    term: 1, // same term == min_term(1): peer 3 might still receive e1 in term 1!
                    index: 1,
                    status: CtrlSlotStatus::Nack,
                },
                now: ClockInterval::exact(21),
            },
        );
    }
    assert_eq!(
        r2.persisted.log.last_index(),
        1,
        "Bug 2 (3-node): term == min_term Nacks MUST NOT truncate slot 1"
    );

    // Strictly higher term (term 2 > min_term 1) from both peers DOES truncate uncommitted slot 1!
    for peer in [1u16, 3u16] {
        let _ = step(
            &mut r2,
            Input::NetRecv {
                from: peer,
                msg: NetMsg::CtrlRepairResp {
                    term: 2,
                    index: 1,
                    status: CtrlSlotStatus::Nack,
                },
                now: ClockInterval::exact(22),
            },
        );
    }
    assert_eq!(
        r2.persisted.log.last_index(),
        0,
        "Bug 2: strictly higher term Nacks from a nack quorum truncate uncommitted slot 1"
    );
    assert_eq!(r2.volatile.role, Role::Follower);

    // Part B: 5-node counterexample!
    // Slot 1 has term 1 (damaged), slot 2 has term 2 (intact, committed in term 2 by {1,2,3}!).
    // Peers {3, 4, 5} all answer Nack at term 2 (which is > slot_term=1, but == suffix term 2!).
    // Because `max_term_from(1) == 2`, `term=2` is NOT > `min_term=2`, so slot 1 is NOT truncated!
    let v5 = NodeSet::EMPTY
        .insert(1)
        .insert(2)
        .insert(3)
        .insert(4)
        .insert(5);
    let e2_t2 = make_entry(2, 2, e1.entry_hash, 1, 2);
    let mut pers5 = PersistedState::bootstrap(v5);
    pers5.term = 2;
    pers5.log.push_new(e1, 10).unwrap();
    pers5.log.push_new(e2_t2, 11).unwrap();
    assert!(pers5.log.mark_faulty(1));
    let mut r2_5 = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        pers5,
        ClockInterval::exact(30),
    );
    for peer in [3u16, 4u16, 5u16] {
        let _ = step(
            &mut r2_5,
            Input::NetRecv {
                from: peer,
                msg: NetMsg::CtrlRepairResp {
                    term: 2, // > slot_term(1), yet == max_term_from(1) = 2!
                    index: 1,
                    status: CtrlSlotStatus::Nack,
                },
                now: ClockInterval::exact(31),
            },
        );
    }
    assert_eq!(
        r2_5.persisted.log.last_index(),
        2,
        "Bug 2 (5-node): term=2 Nacks MUST NOT truncate slot 1 when slot 2 has term 2!"
    );
    assert_eq!(r2_5.persisted.log.get(2), Some(e2_t2));

    // Only strictly greater term (3 > 2) from a 5-node nack quorum (3 peers) may truncate!
    for peer in [3u16, 4u16, 5u16] {
        let _ = step(
            &mut r2_5,
            Input::NetRecv {
                from: peer,
                msg: NetMsg::CtrlRepairResp {
                    term: 3,
                    index: 1,
                    status: CtrlSlotStatus::Nack,
                },
                now: ClockInterval::exact(32),
            },
        );
    }
    assert_eq!(r2_5.persisted.log.last_index(), 0);
}

/// A slot with a lost header can hold an entry from any term up to the current one. The slots
/// after it say nothing about that, because they may be stale.
#[test]
fn nacks_from_the_current_term_do_not_drop_a_slot_with_a_lost_header() {
    let voters = (1..=5).fold(NodeSet::EMPTY, NodeSet::insert);
    let e1 = make_entry(1, 1, 0, 1, 1);
    let e2 = make_entry(2, 1, e1.entry_hash, 1, 2);
    let e3 = make_entry(3, 1, e2.entry_hash, 1, 3);
    // Slot 1 or slot 2 is lost. Slot 1 is damaged, so the replica asks about it first.
    for lost in [1, 2] {
        let mut pers = PersistedState::bootstrap(voters);
        pers.term = 2;
        for entry in [e1, e2, e3] {
            let known = if entry.index == lost {
                EntryMeta {
                    index: lost,
                    parent_hash: entry.parent_hash,
                    ..EntryMeta::ZERO
                }
            } else {
                entry
            };
            pers.log.push_new(known, 10).unwrap();
            if entry.index == 1 || entry.index == lost {
                assert!(pers.log.mark_faulty(entry.index));
            }
        }
        let config = cfg_for(1, ClockMode::BoundedUncertainty);
        let mut state = crash_recover(config, pers, ClockInterval::exact(20));
        for (term, last_index) in [(2, 3), (3, 0)] {
            for from in [3, 4, 5] {
                let msg = NetMsg::CtrlRepairResp {
                    term,
                    index: 1,
                    status: CtrlSlotStatus::Nack,
                };
                let now = ClockInterval::exact(21);
                step(&mut state, Input::NetRecv { from, msg, now });
            }
            let left = state.persisted.log.last_index();
            assert_eq!(left, last_index, "slot {lost} lost, nacks of term {term}");
        }
    }
}

// =============================================================================
// Bug 13 (Medium): Stale/replaced snapshot confirmation (> applied_index) MUST
// NOT compact an uncommitted local entry!
// =============================================================================
#[test]
fn bug13_stale_snapshot_confirmation_above_applied_index_is_ignored() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let e1_uncommitted = make_entry(1, 1, 0, 99, 1);
    let mut pers = PersistedState::bootstrap(voters);
    pers.term = 1;
    pers.log.push_new(e1_uncommitted, 10).unwrap();
    let mut r3 = crash_recover(
        cfg_for(3, ClockMode::BoundedUncertainty),
        pers,
        ClockInterval::exact(20),
    );
    assert_eq!(r3.volatile.applied_index, 0);

    // Leader 2 sends snapshot 1 (index 1, term 2, DIFFERENT entry_hash!)
    let snap1 = SnapshotAnchor {
        index: 1,
        term: 2,
        entry_hash: 0xAAAA,
        parent_hash: 0,
        state_checksum: 0x1111,
        last_included_ts: ClockInterval::exact(20),
        max_compacted_ts_latest: 20,
        membership: Membership::simple(voters),
        dedup_ring: DedupRing::new(),
    };
    let fx1 = step(
        &mut r3,
        Input::NetRecv {
            from: 2,
            msg: NetMsg::InstallSnapshot {
                term: 2,
                anchor: snap1,
            },
            now: ClockInterval::exact(21),
        },
    );
    let snap1_pid = fx_vec(&fx1)
        .into_iter()
        .find_map(|e| match e {
            Effect::PersistSnapshot { persist_id, .. } => Some(persist_id),
            _ => None,
        })
        .expect("snap1 staged");

    // Before snap1 completes on disk, Leader 2 sends newer snapshot 2 (index 2, term 2).
    let snap2 = SnapshotAnchor {
        index: 2,
        term: 2,
        entry_hash: 0xBBBB,
        parent_hash: 0xAAAA,
        state_checksum: 0x2222,
        last_included_ts: ClockInterval::exact(25),
        max_compacted_ts_latest: 25,
        membership: Membership::simple(voters),
        dedup_ring: DedupRing::new(),
    };
    let fx2 = step(
        &mut r3,
        Input::NetRecv {
            from: 2,
            msg: NetMsg::InstallSnapshot {
                term: 2,
                anchor: snap2,
            },
            now: ClockInterval::exact(26),
        },
    );
    let snap2_pid = fx_vec(&fx2)
        .into_iter()
        .find_map(|e| match e {
            Effect::PersistSnapshot { persist_id, .. } => Some(persist_id),
            _ => None,
        })
        .expect("snap2 staged");

    // Now stale disk ack for snap1 arrives! Because staged_snapshot_id is snap2_pid and
    // applied_index == 0 < 1, it MUST be ignored instead of compacting uncommitted e1!
    let fx_stale = step(
        &mut r3,
        Input::PersistAck {
            persist_id: snap1_pid,
            kind: PersistAckKind::Snapshot { anchor_index: 1 },
            now: ClockInterval::exact(27),
        },
    );
    assert!(
        fx_stale.is_empty(),
        "Bug 13: stale replaced snapshot ack MUST be ignored"
    );
    assert_eq!(r3.persisted.log.anchor.index, 0);
    assert_eq!(r3.volatile.commit_index, 0);
    assert_eq!(r3.volatile.applied_index, 0);

    // Confirming snap2 installs snap2 cleanly.
    let _ = step(
        &mut r3,
        Input::PersistAck {
            persist_id: snap2_pid,
            kind: PersistAckKind::Snapshot { anchor_index: 2 },
            now: ClockInterval::exact(28),
        },
    );
    assert_eq!(r3.persisted.log.anchor, snap2);
    assert_eq!(r3.volatile.commit_index, 2);
}

// =============================================================================
// Bug 3 (Critical):
// 3a: Snapshot over a faulty slot preserves compatible committed entries above it.
// 3b: Outdated snapshot (< commit_index) incompatible with suffix is refused.
// 3c: start_real_election cancels in-flight staged snapshot so candidate log never shrinks.
// =============================================================================
#[test]
fn bug3_snapshot_over_faulty_preserves_committed_suffix_and_election_cancels_staged_snapshot() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let e1 = make_entry(1, 1, 0, 1, 1);
    let e2 = make_entry(2, 1, e1.entry_hash, 1, 2);

    // 3a (intact faulty header): slot 1 damaged, committed slot 2 intact above it!
    let mut pers3 = PersistedState::bootstrap(voters);
    pers3.term = 1;
    pers3.log.push_new(e1, 11).unwrap();
    pers3.log.push_new(e2, 12).unwrap();
    assert!(pers3.log.mark_faulty(1));
    let mut r3 = crash_recover(
        cfg_for(3, ClockMode::BoundedUncertainty),
        pers3,
        ClockInterval::exact(20),
    );
    r3.volatile.commit_index = 2;

    let snap1 = SnapshotAnchor {
        index: 1,
        term: 1,
        entry_hash: e1.entry_hash,
        parent_hash: 0,
        state_checksum: 0x55,
        last_included_ts: e1.ts,
        max_compacted_ts_latest: e1.ts.latest,
        membership: Membership::simple(voters),
        dedup_ring: DedupRing::new(),
    };
    let fx_in = step(
        &mut r3,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::InstallSnapshot {
                term: 1,
                anchor: snap1,
            },
            now: ClockInterval::exact(21),
        },
    );
    let snap_pid = fx_vec(&fx_in)
        .into_iter()
        .find_map(|e| match e {
            Effect::PersistSnapshot { persist_id, .. } => Some(persist_id),
            _ => None,
        })
        .expect("compatible snapshot over faulty slot 1 staged");
    let _ = step(
        &mut r3,
        Input::PersistAck {
            persist_id: snap_pid,
            kind: PersistAckKind::Snapshot { anchor_index: 1 },
            now: ClockInterval::exact(22),
        },
    );
    assert_eq!(r3.persisted.log.anchor, snap1);
    assert!(!r3.persisted.log.has_any_faulty());
    assert_eq!(
        r3.persisted.log.last_index(),
        2,
        "Bug 3a: committed slot 2 above faulty slot 1 MUST be preserved!"
    );
    assert_eq!(r3.persisted.log.get(2), Some(e2));

    // 3a (lost-header placeholder `(0, 0)` at slot 1): compatible `e2.parent_hash == snap1.entry_hash`
    // MUST preserve e2, while divergent `e2_bad.parent_hash != snap1.entry_hash` MUST drop e2_bad!
    let placeholder1 = EntryMeta {
        index: 1,
        term: 0,
        parent_hash: 0,
        entry_hash: 0,
        ..EntryMeta::ZERO
    };
    let mut lw_ok = PersistedState::bootstrap(voters).log;
    lw_ok.push_new(placeholder1, 10).unwrap();
    assert!(lw_ok.mark_faulty(1));
    lw_ok.push_new(e2, 12).unwrap();
    lw_ok.install_snapshot(snap1, 22);
    assert_eq!(lw_ok.last_index(), 2);
    assert_eq!(lw_ok.get(2), Some(e2));

    let e2_bad = make_entry(2, 1, 0xBAD0_CAFE, 9, 9);
    let mut lw_bad = PersistedState::bootstrap(voters).log;
    lw_bad.push_new(placeholder1, 10).unwrap();
    assert!(lw_bad.mark_faulty(1));
    lw_bad.push_new(e2_bad, 12).unwrap();
    lw_bad.install_snapshot(snap1, 22);
    assert_eq!(
        lw_bad.last_index(),
        1,
        "proven-divergent suffix above lost-header slot MUST be dropped"
    );

    // 3b: Outdated snapshot (< commit_index) that conflicts with committed suffix is refused!
    let mut pers_3b = PersistedState::bootstrap(voters);
    pers_3b.term = 2;
    pers_3b.log.push_new(placeholder1, 10).unwrap();
    assert!(pers_3b.log.mark_faulty(1));
    pers_3b.log.push_new(e2, 12).unwrap();
    let mut r_3b = crash_recover(
        cfg_for(3, ClockMode::BoundedUncertainty),
        pers_3b,
        ClockInterval::exact(20),
    );
    r_3b.volatile.commit_index = 2;
    let bad_snap = SnapshotAnchor {
        index: 1,
        term: 1,
        entry_hash: 0xDEAD_0000, // conflicts with committed e2.parent_hash!
        parent_hash: 0,
        state_checksum: 0,
        last_included_ts: ClockInterval::exact(11),
        max_compacted_ts_latest: 11,
        membership: Membership::simple(voters),
        dedup_ring: DedupRing::new(),
    };
    let fx_refused = step(
        &mut r_3b,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::InstallSnapshot {
                term: 2,
                anchor: bad_snap,
            },
            now: ClockInterval::exact(21),
        },
    );
    assert!(
        !fx_vec(&fx_refused)
            .iter()
            .any(|e| matches!(e, Effect::PersistSnapshot { .. })),
        "Bug 3b: incompatible snapshot < commit_index MUST be refused"
    );

    // 3c: Candidate starts election while a conflicting snapshot is in-flight on disk ->
    // `start_real_election` cancels staged snapshot, and late PersistAck(Snapshot) MUST NOT
    // shrink the candidate's log after VoteReq was emitted!
    let mut pers_cand = PersistedState::bootstrap(voters);
    pers_cand.term = 1;
    pers_cand.log.push_new(e1, 11).unwrap();
    pers_cand.log.push_new(e2, 12).unwrap();
    let mut cand = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        pers_cand,
        ClockInterval::exact(20),
    );
    assert_eq!(cand.volatile.applied_index, 0);
    // Stage a conflicting snapshot at index 1 (term 2) while Follower.
    let snap_t2 = SnapshotAnchor {
        index: 1,
        term: 2,
        entry_hash: 0x7777,
        parent_hash: 0,
        state_checksum: 0x8888,
        last_included_ts: ClockInterval::exact(20),
        max_compacted_ts_latest: 20,
        membership: Membership::simple(voters),
        dedup_ring: DedupRing::new(),
    };
    let fx_stage = step(
        &mut cand,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::InstallSnapshot {
                term: 2,
                anchor: snap_t2,
            },
            now: ClockInterval::exact(21),
        },
    );
    let inflight_snap_pid = fx_vec(&fx_stage)
        .into_iter()
        .find_map(|e| match e {
            Effect::PersistSnapshot { persist_id, .. } => Some(persist_id),
            _ => None,
        })
        .expect("snapshot staged");
    // Entry 2 follows an entry that the snapshot replaces, so it is gone before the election.
    assert_eq!(cand.persisted.log.last_index(), 1);
    // Now cand starts a real election (e.g., via TakeoverHandoff) advertising last_log_idx = 1!
    let _ = step(
        &mut cand,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::TakeoverHandoff {
                term: 2,
                target: 2,
                last_log_idx: 1,
            },
            now: ClockInterval::exact(22),
        },
    );
    assert_eq!(cand.volatile.role, Role::Candidate);
    assert_eq!(cand.persisted.log.get(1), Some(e1));

    // Late PersistAck for the cancelled snapshot arrives while Candidate!
    let fx_late = step(
        &mut cand,
        Input::PersistAck {
            persist_id: inflight_snap_pid,
            kind: PersistAckKind::Snapshot { anchor_index: 1 },
            now: ClockInterval::exact(23),
        },
    );
    assert!(
        fx_late.is_empty(),
        "Bug 3c + Bug 13: cancelled in-flight snapshot ack MUST be ignored after election starts"
    );
    assert_eq!(
        cand.persisted.log.get(1),
        Some(e1),
        "Bug 3c: candidate log MUST NOT change after emitting VoteReq!"
    );
    assert_eq!(cand.persisted.log.anchor.index, 0);
}

// =============================================================================
// Bug 4 (Critical — kernel seam): Effect::PersistWalEntry.truncate_suffix is
// true ONLY on genuine conflict truncation, and false on appends, repairs, and
// duplicates.
// =============================================================================
#[test]
fn bug4_kernel_persist_wal_truncate_suffix_flag_semantics() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let e1 = make_entry(1, 1, 0, 1, 1);
    let e2 = make_entry(2, 1, e1.entry_hash, 1, 2);
    let e3 = make_entry(3, 1, e2.entry_hash, 1, 3);

    // 1. Normal tail append -> truncate_suffix == false
    let mut pers = PersistedState::bootstrap(voters);
    pers.term = 1;
    let mut follower = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        pers,
        ClockInterval::exact(10),
    );
    let fx_app = step(
        &mut follower,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 1,
                prev_idx: 0,
                prev_term: 0,
                prev_hash: 0,
                entry: Some(e1),
                leader_commit: 0,
            },
            now: ClockInterval::exact(11),
        },
    );
    assert!(fx_vec(&fx_app).iter().any(|e| matches!(
        e,
        Effect::PersistWalEntry {
            entry,
            truncate_suffix: false,
            ..
        } if entry.index == 1
    )));

    // 2. CTRL repair of faulty slot 1 above faulty slot 2 and intact slot 3 -> truncate_suffix == false!
    let mut pers_fault = PersistedState::bootstrap(voters);
    pers_fault.term = 1;
    pers_fault.log.push_new(e1, 11).unwrap();
    pers_fault.log.push_new(e2, 12).unwrap();
    pers_fault.log.push_new(e3, 13).unwrap();
    assert!(pers_fault.log.mark_faulty(1));
    assert!(pers_fault.log.mark_faulty(2));
    let mut n_ctrl = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        pers_fault,
        ClockInterval::exact(20),
    );
    let fx_ctrl = step(
        &mut n_ctrl,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::CtrlRepairResp {
                term: 1,
                index: 1,
                status: CtrlSlotStatus::Present(e1),
            },
            now: ClockInterval::exact(21),
        },
    );
    assert!(
        fx_vec(&fx_ctrl).iter().any(|e| matches!(
            e,
            Effect::PersistWalEntry {
                entry,
                truncate_suffix: false,
                ..
            } if entry.index == 1
        )),
        "Bug 4: CTRL repair MUST emit truncate_suffix=false"
    );

    // 3. Leader AppendReq repairing faulty slot 1 (with faulty slot 2 + intact slot 3) -> truncate_suffix == false!
    let mut n_rep = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        pers_fault,
        ClockInterval::exact(20),
    );
    let fx_rep = step(
        &mut n_rep,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 1,
                prev_idx: 0,
                prev_term: 0,
                prev_hash: 0,
                entry: Some(e1),
                leader_commit: 3,
            },
            now: ClockInterval::exact(21),
        },
    );
    assert!(
        fx_vec(&fx_rep).iter().any(|e| matches!(
            e,
            Effect::PersistWalEntry {
                entry,
                truncate_suffix: false,
                ..
            } if entry.index == 1
        )),
        "Bug 4: AppendReq in-place faulty repair MUST emit truncate_suffix=false"
    );

    // 4. Genuine conflicting term-2 overwrite at index 1 -> truncate_suffix == true!
    let mut pers_conf = PersistedState::bootstrap(voters);
    pers_conf.term = 2;
    pers_conf.log.push_new(e1, 11).unwrap();
    pers_conf.log.push_new(e2, 12).unwrap();
    let mut n_conf = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        pers_conf,
        ClockInterval::exact(30),
    );
    let e1_t2 = make_entry(1, 2, 0, 50, 1);
    let fx_conf = step(
        &mut n_conf,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 2,
                prev_idx: 0,
                prev_term: 0,
                prev_hash: 0,
                entry: Some(e1_t2),
                leader_commit: 0,
            },
            now: ClockInterval::exact(31),
        },
    );
    assert!(
        fx_vec(&fx_conf).iter().any(|e| matches!(
            e,
            Effect::PersistWalEntry {
                entry,
                truncate_suffix: true,
                ..
            } if entry == &e1_t2
        )),
        "Bug 4: genuine term conflict MUST emit truncate_suffix=true"
    );
}

// =============================================================================
// Bug 5 (High): Leader repairing its own faulty slot preserves existing local_ts
// (never renews an expired Mode B lease), while Follower still refreshes local_ts (D-12).
// =============================================================================
#[test]
fn bug5_leader_self_repair_preserves_mode_b_local_ts_and_does_not_renew_expired_lease() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let mut leader = make_leader(1, voters, 1, ClockMode::LocalMonotonic);
    let e1 = make_entry(1, 1, 0, 1, 1);
    leader.persisted.log.push_new(e1, 10).unwrap();
    leader.volatile.vol_log = leader.persisted.log;
    leader.volatile.commit_index = 1;
    leader.volatile.applied_index = 1;

    // Lease is valid at t=20 (20 - 10 = 10 < 20 - 2 = 18).
    assert!(matches!(
        authorize_read(&leader, 1, ClockInterval::exact(20)),
        ReadAuth::LocalImmediate { read_index: 1 }
    ));

    // Slot 1 on partitioned old leader becomes damaged, and time advances past lease expiry (t=50)!
    let _ = step(
        &mut leader,
        Input::LocalCorruptSlot {
            index: 1,
            is_proven_torn_tail: false,
        },
    );
    assert_eq!(leader.volatile.role, Role::Leader);
    assert_eq!(
        authorize_read(&leader, 1, ClockInterval::exact(50)),
        ReadAuth::NoLease
    );

    // Delayed CTRL repair arrives at t=50 -> leader MUST keep old local_ts=10 (NOT bump to 50)!
    let fx_rep = step(
        &mut leader,
        Input::NetRecv {
            from: 2,
            msg: NetMsg::CtrlRepairResp {
                term: 2,
                index: 1,
                status: CtrlSlotStatus::Present(e1),
            },
            now: ClockInterval::exact(50),
        },
    );
    let wal_pid = fx_vec(&fx_rep)
        .into_iter()
        .find_map(|e| match e {
            Effect::PersistWalEntry { persist_id, .. } => Some(persist_id),
            _ => None,
        })
        .expect("leader repair PersistWalEntry");
    let _ = step(
        &mut leader,
        Input::PersistAck {
            persist_id: wal_pid,
            kind: PersistAckKind::Wal {
                durable_index: 1,
                durable_term: 1,
            },
            now: ClockInterval::exact(51),
        },
    );

    assert!(!leader.persisted.log.is_faulty(1));
    assert_eq!(
        leader.volatile.vol_log.local_ts_of(1),
        Some(10),
        "Bug 5: leader self-repair MUST preserve existing local_ts=10"
    );
    assert_eq!(
        leader.persisted.log.local_ts_of(1),
        Some(10),
        "Bug 5: persisted local_ts MUST stay 10 after PersistAck(Wal)"
    );
    assert_eq!(
        authorize_read(&leader, 1, ClockInterval::exact(51)),
        ReadAuth::NoLease,
        "Bug 5: expired Mode B lease MUST NOT be renewed by CTRL repair!"
    );
}

// =============================================================================
// Bug 6 (High): DedupRing survives BOTH InstallSnapshot AND compaction+restart
// via SnapshotAnchor.dedup_ring (zero double-apply!).
// =============================================================================
#[test]
fn bug6_dedup_ring_persists_across_snapshot_install_and_compaction_restart() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let mut leader = make_leader(1, voters, 1, ClockMode::BoundedUncertainty);
    let e1 = make_entry(1, 1, 0, 77, 1);
    let e2_dup = make_entry(2, 1, e1.entry_hash, 77, 1);

    leader.persisted.log.push_new(e1, 11).unwrap();
    leader.volatile.vol_log = leader.persisted.log;
    leader.volatile.commit_index = 1;
    let _ = step(
        &mut leader,
        Input::Tick {
            now: ClockInterval::exact(12),
            retry_jitter: 0,
        },
    );
    assert_eq!(leader.volatile.applied_index, 1);
    assert_eq!(leader.volatile.dedup.lookup(77, 1), Some(1));

    // Leader compacts at index 1 -> SnapshotAnchor embeds DedupRing containing (77, 1) -> 1!
    let _ = step(
        &mut leader,
        Input::PersistAck {
            persist_id: 99,
            kind: PersistAckKind::Snapshot { anchor_index: 1 },
            now: ClockInterval::exact(13),
        },
    );
    let snap = leader.persisted.log.anchor;
    assert_eq!(snap.index, 1);
    assert_eq!(
        snap.dedup_ring.lookup(77, 1),
        Some(1),
        "Bug 6: compacted SnapshotAnchor MUST contain applied dedup entries"
    );

    // Part A: Lagging follower 3 installs `snap`, then receives duplicate (77, 1) at index 2!
    let mut f3 = crash_recover(
        cfg_for(3, ClockMode::BoundedUncertainty),
        PersistedState::bootstrap(voters),
        ClockInterval::exact(10),
    );
    let fx_is = step(
        &mut f3,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::InstallSnapshot {
                term: 1,
                anchor: snap,
            },
            now: ClockInterval::exact(14),
        },
    );
    let mut hs_pid = 0;
    let mut snap_pid = 0;
    for e in fx_vec(&fx_is) {
        match e {
            Effect::PersistHardState { persist_id, .. } => hs_pid = persist_id,
            Effect::PersistSnapshot { persist_id, .. } => snap_pid = persist_id,
            _ => {}
        }
    }
    let _ = step(
        &mut f3,
        Input::PersistAck {
            persist_id: hs_pid,
            kind: PersistAckKind::HardState {
                term: 1,
                voted_for: 0,
            },
            now: ClockInterval::exact(15),
        },
    );
    let _ = step(
        &mut f3,
        Input::PersistAck {
            persist_id: snap_pid,
            kind: PersistAckKind::Snapshot { anchor_index: 1 },
            now: ClockInterval::exact(16),
        },
    );
    assert_eq!(
        f3.volatile.dedup.lookup(77, 1),
        Some(1),
        "Bug 6: InstallSnapshot MUST restore volatile.dedup from anchor.dedup_ring"
    );
    let fx_dup = step(
        &mut f3,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 1,
                prev_idx: 1,
                prev_term: 1,
                prev_hash: e1.entry_hash,
                entry: Some(e2_dup),
                leader_commit: 2,
            },
            now: ClockInterval::exact(17),
        },
    );
    let wal_pid = fx_vec(&fx_dup)
        .into_iter()
        .find_map(|e| match e {
            Effect::PersistWalEntry { persist_id, .. } => Some(persist_id),
            _ => None,
        })
        .expect("PersistWalEntry for dup e2");
    let fx_apply = step(
        &mut f3,
        Input::PersistAck {
            persist_id: wal_pid,
            kind: PersistAckKind::Wal {
                durable_index: 2,
                durable_term: 1,
            },
            now: ClockInterval::exact(18),
        },
    );
    assert!(
        fx_vec(&fx_apply).iter().any(|e| matches!(
            e,
            Effect::ApplyCommitted {
                entry,
                is_duplicate: true,
            } if entry.index == 2
        )),
        "Bug 6: follower 3 MUST detect duplicate (77, 1) at index 2 after InstallSnapshot!"
    );

    // Part B: Restart from superblock/snapshot with empty `persisted.dedup` restores from `anchor.dedup_ring`!
    let mut disk_pers = leader.persisted;
    disk_pers.dedup = DedupRing::new(); // simulate host booting from superblock anchor alone
    disk_pers.log.push_new(e2_dup, 20).unwrap();
    let mut rebooted = crash_recover(
        cfg_for(1, ClockMode::BoundedUncertainty),
        disk_pers,
        ClockInterval::exact(30),
    );
    assert_eq!(rebooted.volatile.dedup.lookup(77, 1), Some(1));
    rebooted.volatile.commit_index = 2;
    let fx_reb = step(
        &mut rebooted,
        Input::Tick {
            now: ClockInterval::exact(31),
            retry_jitter: 0,
        },
    );
    assert!(
        fx_vec(&fx_reb).iter().any(|e| matches!(
            e,
            Effect::ApplyCommitted {
                entry,
                is_duplicate: true,
            } if entry.index == 2
        )),
        "Bug 6: rebooted replica MUST restore DedupRing from anchor.dedup_ring!"
    );

    // Part C: DedupRing::from_parts validates bounds strictly.
    let mut arr = [DedupEntry::ZERO; MAX_DEDUP_ENTRIES];
    arr[0] = DedupEntry {
        client_id: 77,
        seq_no: 1,
        applied_index: 1,
    };
    assert!(DedupRing::from_parts(arr, 1, 1).is_some());
    assert!(DedupRing::from_parts(arr, 1, 0).is_none()); // cursor != len when len < 64
    assert!(DedupRing::from_parts(arr, MAX_DEDUP_ENTRIES + 1, 0).is_none());
    assert!(DedupRing::from_parts(arr, MAX_DEDUP_ENTRIES, MAX_DEDUP_ENTRIES).is_none());
}

// =============================================================================
// Bug 7 (High):
// 7a: Leader demoted to Learner steps down WITHOUT closing RemovalLatch.
// 7b: Replica demoted at index 2 and promoted back to Voter at index 4 does NOT
//     step down or close RemovalLatch on post-restart commit jump 0 -> 5!
// =============================================================================
#[test]
fn bug7_demoted_learner_keeps_latch_open_and_repromoted_leader_survives_restart_jump() {
    let v123 = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let v234 = NodeSet::EMPTY.insert(2).insert(3).insert(4);
    let demote_l1_cfg = Membership {
        voters_old: v234,
        voters_new: NodeSet::EMPTY,
        learners: NodeSet::EMPTY.insert(1),
        outgoing_learners: NodeSet::EMPTY,
    };

    // Part A: Leader 1 demotes itself to a learner -> steps down, RemovalLatch stays OPEN!
    let mut l1 = make_leader(1, v123, 1, ClockMode::BoundedUncertainty);
    let e1 = make_entry(1, 1, 0, 1, 1);
    let joint = Membership {
        voters_old: v123,
        voters_new: v234,
        learners: NodeSet::EMPTY.insert(1),
        outgoing_learners: NodeSet::EMPTY,
    };
    let e2 = make_cfg_entry(2, 1, e1.entry_hash, EntryKind::EnterJoint(joint));
    let e3 = make_cfg_entry(3, 1, e2.entry_hash, EntryKind::LeaveJoint(demote_l1_cfg));
    for e in [e1, e2, e3] {
        l1.persisted.log.push_new(e, 10 + e.index).unwrap();
    }
    l1.volatile.vol_log = l1.persisted.log;
    l1.volatile.commit_index = 2;
    l1.volatile.applied_index = 2;
    for p in [1u16, 2, 3, 4] {
        l1.volatile.peers[(p - 1) as usize].match_index = 3;
        l1.volatile.peers[(p - 1) as usize].last_ack_tick = 15;
    }

    let _ = step(
        &mut l1,
        Input::Tick {
            now: ClockInterval::exact(16),
            retry_jitter: 0,
        },
    );
    assert_eq!(l1.volatile.commit_index, 3);
    assert_ne!(
        l1.volatile.role,
        Role::Leader,
        "demoted leader MUST step down"
    );
    assert!(
        !l1.volatile.removal_latch,
        "Bug 7a: demoted learner MUST keep RemovalLatch OPEN (still in all_members())!"
    );

    // Part B: Replica 3 demoted to learner at index 2, re-promoted to voter at index 4,
    // restarts (`commit_index = 0`), leads term 2, commits index 5 -> jumps 0 -> 5!
    let cfg_demote3 = Membership {
        voters_old: NodeSet::EMPTY.insert(1).insert(2).insert(4),
        voters_new: NodeSet::EMPTY,
        learners: NodeSet::EMPTY.insert(3),
        outgoing_learners: NodeSet::EMPTY,
    };
    let cfg_promote3 = Membership::simple(v123);
    let j1 = Membership {
        voters_old: v123,
        voters_new: cfg_demote3.voters_old,
        learners: NodeSet::EMPTY.insert(3),
        outgoing_learners: NodeSet::EMPTY,
    };
    let j2 = Membership {
        voters_old: cfg_demote3.voters_old,
        voters_new: v123,
        learners: NodeSet::EMPTY,
        outgoing_learners: NodeSet::EMPTY,
    };
    let c1 = make_cfg_entry(1, 1, 0, EntryKind::EnterJoint(j1));
    let c2 = make_cfg_entry(2, 1, c1.entry_hash, EntryKind::LeaveJoint(cfg_demote3));
    let c3 = make_cfg_entry(3, 1, c2.entry_hash, EntryKind::EnterJoint(j2));
    let c4 = make_cfg_entry(4, 1, c3.entry_hash, EntryKind::LeaveJoint(cfg_promote3));
    let c5 = make_entry(5, 2, c4.entry_hash, 1, 1);

    let mut pers3 = PersistedState::bootstrap(v123);
    pers3.term = 2;
    pers3.voted_for = 3;
    for e in [c1, c2, c3, c4, c5] {
        pers3.log.push_new(e, 10 + e.index).unwrap();
    }
    let mut l3 = crash_recover(
        cfg_for(3, ClockMode::BoundedUncertainty),
        pers3,
        ClockInterval::exact(50),
    );
    l3.volatile.role = Role::Leader;
    l3.volatile.current_leader = 3;
    l3.volatile.staged_term = 2;
    for p in [1u16, 2, 3] {
        l3.volatile.peers[(p - 1) as usize].match_index = 5;
        l3.volatile.peers[(p - 1) as usize].last_ack_tick = 50;
    }

    let _ = step(
        &mut l3,
        Input::Tick {
            now: ClockInterval::exact(51),
            retry_jitter: 0,
        },
    );
    assert_eq!(l3.volatile.commit_index, 5);
    assert_eq!(
        l3.volatile.role,
        Role::Leader,
        "Bug 7b: re-promoted leader MUST NOT step down due to historical LeaveJoint at index 2"
    );
    assert!(
        !l3.volatile.removal_latch,
        "Bug 7b: re-promoted leader MUST NOT close RemovalLatch on restart commit jump!"
    );
}

// =============================================================================
// Bug 8 (High): Late joiner (and removed-then-readded replica) catching up past
// historical LeaveJoint entries MUST NOT close RemovalLatch; truly removed
// replica DOES close RemovalLatch once caught up to newest committed config!
// =============================================================================
#[test]
fn bug8_late_joiner_and_readded_replica_keep_latch_open_across_historical_leave_joint() {
    let v123 = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let v12 = NodeSet::EMPTY.insert(1).insert(2);
    let cfg_no_4 = Membership {
        voters_old: v12,
        voters_new: NodeSet::EMPTY,
        learners: NodeSet::EMPTY.insert(3),
        outgoing_learners: NodeSet::EMPTY,
    };
    let cfg_add_4_learner = Membership {
        voters_old: v12,
        voters_new: NodeSet::EMPTY,
        learners: NodeSet::EMPTY.insert(3).insert(4),
        outgoing_learners: NodeSet::EMPTY,
    };
    let j_no_4 = Membership {
        voters_old: v123,
        voters_new: v12,
        learners: NodeSet::EMPTY.insert(3),
        outgoing_learners: NodeSet::EMPTY,
    };
    let j_add_4 = Membership {
        voters_old: v12,
        voters_new: v12,
        learners: NodeSet::EMPTY.insert(3).insert(4),
        outgoing_learners: NodeSet::EMPTY,
    };

    let e1 = make_entry(1, 1, 0, 1, 1);
    let e2 = make_cfg_entry(2, 1, e1.entry_hash, EntryKind::EnterJoint(j_no_4));
    let e3 = make_cfg_entry(3, 1, e2.entry_hash, EntryKind::LeaveJoint(cfg_no_4));
    let e4 = make_cfg_entry(4, 1, e3.entry_hash, EntryKind::EnterJoint(j_add_4));
    let e5 = make_cfg_entry(
        5,
        1,
        e4.entry_hash,
        EntryKind::LeaveJoint(cfg_add_4_learner),
    );
    let log_entries = [e1, e2, e3, e4, e5];

    // New learner 4 boots using `PersistedState::bootstrap_with_learners`!
    let pers4 = PersistedState::bootstrap_with_learners(v12, NodeSet::EMPTY.insert(3).insert(4));
    let mut r4 = crash_recover(
        cfg_for(4, ClockMode::BoundedUncertainty),
        pers4,
        ClockInterval::exact(20),
    );
    assert!(
        !r4.volatile.removal_latch,
        "bootstrap_with_learners MUST open latch for learner 4"
    );

    // Leader replicates entries 1..=5 one-by-one with `leader_commit = 5`!
    for (idx_0, &e) in log_entries.iter().enumerate() {
        let prev_idx = idx_0 as u64;
        let prev_term = if prev_idx == 0 { 0 } else { 1 };
        let prev_hash = if prev_idx == 0 {
            0
        } else {
            log_entries[idx_0 - 1].entry_hash
        };
        let fx = step(
            &mut r4,
            Input::NetRecv {
                from: 1,
                msg: NetMsg::AppendReq {
                    term: 1,
                    prev_idx,
                    prev_term,
                    prev_hash,
                    entry: Some(e),
                    leader_commit: 5,
                },
                now: ClockInterval::exact(21 + e.index),
            },
        );
        // Complete HardState first if emitted (Bug 19!), then WAL persist.
        let mut wal_pid = None;
        for eff in fx_vec(&fx) {
            match eff {
                Effect::PersistHardState {
                    persist_id,
                    term,
                    voted_for,
                } => {
                    let fx_hs = step(
                        &mut r4,
                        Input::PersistAck {
                            persist_id,
                            kind: PersistAckKind::HardState { term, voted_for },
                            now: ClockInterval::exact(21 + e.index),
                        },
                    );
                    for eff2 in fx_vec(&fx_hs) {
                        if let Effect::PersistWalEntry { persist_id: wp, .. } = eff2 {
                            wal_pid = Some(wp);
                        }
                    }
                }
                Effect::PersistWalEntry { persist_id, .. } => {
                    wal_pid = Some(persist_id);
                }
                _ => {}
            }
        }
        let wp = wal_pid.expect("WAL persist emitted");
        let _ = step(
            &mut r4,
            Input::PersistAck {
                persist_id: wp,
                kind: PersistAckKind::Wal {
                    durable_index: e.index,
                    durable_term: e.term,
                },
                now: ClockInterval::exact(21 + e.index),
            },
        );
        assert!(
            !r4.volatile.removal_latch,
            "Bug 8: late joiner 4 MUST NOT close RemovalLatch at historical index {}",
            e.index
        );
    }
    assert_eq!(r4.volatile.applied_index, 5);

    // Restart of replica 4 replaying entries 1..=5 MUST also keep RemovalLatch open!
    let mut r4_reb = crash_recover(
        cfg_for(4, ClockMode::BoundedUncertainty),
        r4.persisted,
        ClockInterval::exact(40),
    );
    let _ = step(
        &mut r4_reb,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 1,
                prev_idx: 5,
                prev_term: 1,
                prev_hash: e5.entry_hash,
                entry: None,
                leader_commit: 5,
            },
            now: ClockInterval::exact(41),
        },
    );
    assert_eq!(r4_reb.volatile.applied_index, 5);
    assert!(
        !r4_reb.volatile.removal_latch,
        "Bug 8: restarted late joiner 4 MUST keep RemovalLatch open"
    );

    // Contrast: truly removed replica 3 (newest committed config at index 6 removes 3) DOES close latch!
    let cfg_remove_3 = Membership {
        voters_old: v12,
        voters_new: NodeSet::EMPTY,
        learners: NodeSet::EMPTY.insert(4),
        outgoing_learners: NodeSet::EMPTY,
    };
    let e6 = make_cfg_entry(6, 1, e5.entry_hash, EntryKind::LeaveJoint(cfg_remove_3));
    let mut pers3 = PersistedState::bootstrap(v123);
    pers3.term = 1;
    for e in [e1, e2, e3, e4, e5, e6] {
        pers3.log.push_new(e, 10 + e.index).unwrap();
    }
    let mut r3 = crash_recover(
        cfg_for(3, ClockMode::BoundedUncertainty),
        pers3,
        ClockInterval::exact(50),
    );
    let _ = step(
        &mut r3,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 1,
                prev_idx: 6,
                prev_term: 1,
                prev_hash: e6.entry_hash,
                entry: None,
                leader_commit: 6,
            },
            now: ClockInterval::exact(51),
        },
    );
    assert!(
        r3.volatile.removal_latch,
        "truly removed replica 3 MUST close RemovalLatch once caught up to newest committed config"
    );
}

// =============================================================================
// Bug 9 (High): A replica with a damaged slot (or non-voter learner) MUST NOT
// send `log_more_up_to_date = true` to veto healthy candidates' PreVote!
// =============================================================================
#[test]
fn bug9_faulty_and_learner_replicas_never_veto_prevote_and_cluster_elects_leader() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let e1 = make_entry(1, 1, 0, 1, 1);
    let e2_t2 = make_entry(2, 2, e1.entry_hash, 1, 2);

    // Unit check: faulty replica 2 with longer log sends `log_more_up_to_date = false`!
    let mut pers2 = PersistedState::bootstrap(voters);
    pers2.term = 2;
    pers2.log.push_new(e1, 11).unwrap();
    pers2.log.push_new(e2_t2, 12).unwrap();
    assert!(pers2.log.mark_faulty(2));
    let mut r2 = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        pers2,
        ClockInterval::exact(100),
    );
    let fx_pv = step(
        &mut r2,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::PreVoteReq {
                term: 8,
                last_log_term: 1,
                last_log_idx: 1,
                bypass_leader_stickiness: false,
            },
            now: ClockInterval::exact(150),
        },
    );
    assert!(
        fx_vec(&fx_pv).iter().any(|e| matches!(
            e,
            Effect::NetSendControl {
                to: 1,
                msg: NetMsg::PreVoteResp {
                    granted: false,
                    log_more_up_to_date: false,
                    ..
                }
            }
        )),
        "Bug 9: replica with a damaged slot MUST set log_more_up_to_date = false!"
    );

    // Unit check: non-voter learner 4 with longer log ALSO sends `log_more_up_to_date = false`!
    let mut pers4 = PersistedState::bootstrap_with_learners(voters, NodeSet::EMPTY.insert(4));
    pers4.term = 2;
    pers4.log.push_new(e1, 11).unwrap();
    pers4.log.push_new(e2_t2, 12).unwrap();
    let mut r4 = crash_recover(
        cfg_for(4, ClockMode::BoundedUncertainty),
        pers4,
        ClockInterval::exact(100),
    );
    let fx_lrn = step(
        &mut r4,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::PreVoteReq {
                term: 8,
                last_log_term: 1,
                last_log_idx: 1,
                bypass_leader_stickiness: false,
            },
            now: ClockInterval::exact(150),
        },
    );
    assert!(
        fx_vec(&fx_lrn).iter().any(|e| matches!(
            e,
            Effect::NetSendControl {
                to: 1,
                msg: NetMsg::PreVoteResp {
                    log_more_up_to_date: false,
                    ..
                }
            }
        )),
        "Bug 9: non-voter learner MUST set log_more_up_to_date = false!"
    );

    // End-to-end 3-node SimCluster test reproducing `traces/veto_corrupt_tail.ndjson`:
    // Node 2 has damaged uncommitted slot 2 (term 2), Node 1 has slot 1 (term 1), Node 3 has empty log.
    // Even with deterministic uniform 1-tick delivery, Node 1 MUST be elected leader!
    let mut swarm = SwarmConfig::calm_3az();
    swarm.max_net_delay = 1;
    swarm.max_disk_delay = 1;
    let mut c = SimCluster::new(
        3,
        909,
        ClockMode::BoundedUncertainty,
        swarm,
        FaultMutants::default(),
    );
    // Set up exact initial state from Bug 9 trace:
    c.nodes[0].state.persisted.term = 1;
    c.nodes[0].state.persisted.log.push_new(e1, 1).unwrap();
    c.nodes[0].state = crash_recover(
        c.nodes[0].state.cfg,
        c.nodes[0].state.persisted,
        ClockInterval::exact(1),
    );
    c.nodes[1].state.persisted.term = 2;
    c.nodes[1].state.persisted.log.push_new(e1, 1).unwrap();
    c.nodes[1].state.persisted.log.push_new(e2_t2, 2).unwrap();
    assert!(c.nodes[1].state.persisted.log.mark_faulty(2));
    c.nodes[1].state = crash_recover(
        c.nodes[1].state.cfg,
        c.nodes[1].state.persisted,
        ClockInterval::exact(1),
    );
    c.nodes[2].state.persisted.term = 1;
    c.nodes[2].state = crash_recover(
        c.nodes[2].state.cfg,
        c.nodes[2].state.persisted,
        ClockInterval::exact(1),
    );

    c.run_ticks(200).expect("safety holds");
    assert_eq!(
        c.current_leader(),
        Some(1),
        "Bug 9: healthy Node 1 MUST win election instead of being vetoed forever by corrupt Node 2!"
    );
}

// =============================================================================
// Bug 10 (High):
// 10a: Leader can locally compact past a committed & applied faulty slot (freeing window space!).
// 10b: Leader receiving `CtrlSlotStatus::Compacted` from a peer steps down so a healthy
//      peer takes over and delivers InstallSnapshot!
// =============================================================================
#[test]
fn bug10_leader_compacts_past_applied_faulty_slot_or_steps_down_on_compacted_peer() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);

    // Part A: Leader 1 fills its client proposal window (`MAX_LOG_WINDOW - LOG_WINDOW_CONTROL_HEADROOM`,
    // all committed & applied), slot 1 becomes damaged, and local compaction at anchor_index = 1
    // SUCCEEDS (clearing faulty slot 1 while preserving entries 2..=cap and reopening proposal room!).
    let client_cap = (MAX_LOG_WINDOW - LOG_WINDOW_CONTROL_HEADROOM) as u64;
    let mut l1 = make_leader(1, voters, 1, ClockMode::BoundedUncertainty);
    let mut prev_h = 0u128;
    for i in 1..=client_cap {
        let e = make_entry(i, 1, prev_h, 1, i);
        prev_h = e.entry_hash;
        l1.persisted.log.push_new(e, 10 + i).unwrap();
    }
    l1.volatile.vol_log = l1.persisted.log;
    l1.volatile.commit_index = client_cap;
    l1.volatile.applied_index = client_cap;

    // Damage committed & applied slot 1
    let _ = step(
        &mut l1,
        Input::LocalCorruptSlot {
            index: 1,
            is_proven_torn_tail: false,
        },
    );
    assert!(l1.persisted.log.is_faulty(1));

    // Local compaction at index 1 MUST succeed and preserve entries 2..=client_cap!
    assert!(build_local_snapshot_anchor(&l1, 1).is_some());
    let _ = step(
        &mut l1,
        Input::PersistAck {
            persist_id: 777,
            kind: PersistAckKind::Snapshot { anchor_index: 1 },
            now: ClockInterval::exact(100),
        },
    );
    assert_eq!(l1.persisted.log.anchor.index, 1);
    assert!(!l1.persisted.log.has_any_faulty());
    assert_eq!(l1.persisted.log.last_index(), client_cap);
    assert_eq!(
        l1.volatile.vol_log.window_len(),
        MAX_LOG_WINDOW - LOG_WINDOW_CONTROL_HEADROOM - 1
    );

    // Leader 1 can now admit proposal `client_cap + 1`!
    let next_idx = client_cap + 1;
    let fx_p = step(
        &mut l1,
        Input::Propose {
            client_id: 1,
            seq_no: next_idx,
            key_hint: 1,
            payload_digest: 0x6565,
            payload_bytes: 32,
            kind: EntryKind::Data,
            now: ClockInterval::exact(101),
        },
    );
    assert!(
        fx_vec(&fx_p)
            .iter()
            .any(|e| matches!(e, Effect::PersistWalEntry { entry, .. } if entry.index == next_idx)),
        "Bug 10a: leader MUST accept proposals after compacting past committed faulty slot 1"
    );

    // Part B: If host has NOT compacted locally and a voter replies `CtrlSlotStatus::Compacted`,
    // Leader steps down so healthy peer can take over and send InstallSnapshot!
    let mut l1_b = make_leader(1, voters, 1, ClockMode::BoundedUncertainty);
    let e1 = make_entry(1, 1, 0, 1, 1);
    l1_b.persisted.log.push_new(e1, 11).unwrap();
    l1_b.volatile.vol_log = l1_b.persisted.log;
    l1_b.volatile.commit_index = 1;
    l1_b.volatile.applied_index = 1;
    let _ = step(
        &mut l1_b,
        Input::LocalCorruptSlot {
            index: 1,
            is_proven_torn_tail: false,
        },
    );
    assert_eq!(l1_b.volatile.role, Role::Leader);
    let _ = step(
        &mut l1_b,
        Input::NetRecv {
            from: 2,
            msg: NetMsg::CtrlRepairResp {
                term: 1,
                index: 1,
                status: CtrlSlotStatus::Compacted,
            },
            now: ClockInterval::exact(20),
        },
    );
    assert_eq!(
        l1_b.volatile.role,
        Role::Follower,
        "Bug 10b: leader MUST step down when peer reports Compacted for its faulty slot!"
    );
}

// =============================================================================
// Bug 16 (Medium): After replacing voter 3 with voter 4 (`{1, 2, 4}`), voters 1
// and 4 MUST NEVER share election terms or failover ranks (stride = MAX_PEERS = 7).
// =============================================================================
#[test]
fn bug16_replaced_cluster_1_2_4_has_disjoint_terms_and_failover_ranks() {
    let replaced_voters = NodeSet::EMPTY.insert(1).insert(2).insert(4);
    assert_eq!(replaced_voters.len(), 3);

    for base in 0u64..100 {
        let t1 = next_owned_term(1, base, replaced_voters.len());
        let t2 = next_owned_term(2, base, replaced_voters.len());
        let t4 = next_owned_term(4, base, replaced_voters.len());
        assert!(t1 > base && t2 > base && t4 > base);
        assert_ne!(
            t1, t4,
            "Bug 16: voters 1 and 4 collided on term at base={base}"
        );
        assert_ne!(t1, t2);
        assert_ne!(t2, t4);
        assert_eq!((t1 - 1) % (MAX_PEERS as u64), 0);
        assert_eq!((t2 - 1) % (MAX_PEERS as u64), 1);
        assert_eq!((t4 - 1) % (MAX_PEERS as u64), 3);

        let r1 = failover_rank(1, base, replaced_voters);
        let r2 = failover_rank(2, base, replaced_voters);
        let r4 = failover_rank(4, base, replaced_voters);
        assert_ne!(
            r1, r4,
            "Bug 16: voters 1 and 4 collided on failover_rank at prev_term={base}"
        );
        assert_ne!(r1, r2);
        assert_ne!(r2, r4);
    }
}

// =============================================================================
// Bug 17 (Medium): A single follower detecting a slow leader rotates leadership
// via `start_pre_vote_canary` / `TriggerCanaryRotation` (bypassing follower
// leader stickiness while active leader itself still refuses PreVote per D-27!).
// =============================================================================
#[test]
fn bug17_single_follower_canary_rotates_slow_leader_while_leader_keeps_d27() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);

    // 1. Active Leader 1 STILL rejects canary PreVoteReq (bypass_leader_stickiness=true) per D-27!
    let mut l1 = make_leader(1, voters, 1, ClockMode::BoundedUncertainty);
    let fx_d27 = step(
        &mut l1,
        Input::NetRecv {
            from: 2,
            msg: NetMsg::PreVoteReq {
                term: 2,
                last_log_term: 0,
                last_log_idx: 0,
                bypass_leader_stickiness: true,
            },
            now: ClockInterval::exact(15),
        },
    );
    assert!(
        fx_vec(&fx_d27).iter().any(|e| matches!(
            e,
            Effect::NetSendControl {
                to: 2,
                msg: NetMsg::PreVoteResp {
                    granted: false,
                    has_active_leader: true,
                    ..
                }
            }
        )),
        "D-27: active Leader MUST refuse even bypass_leader_stickiness=true PreVoteReq!"
    );

    // 2. End-to-end 3-node SimCluster: Leader 1 keeps sending fresh heartbeats (healthy control
    //    plane, slow data plane). Follower 2's canary triggers `TriggerCanaryRotation` alone ->
    //    Follower 3 grants PreVote + force_transfer VoteReq -> Follower 2 becomes new Leader!
    let mut c = SimCluster::new(
        3,
        1717,
        ClockMode::BoundedUncertainty,
        SwarmConfig::calm_3az(),
        FaultMutants::default(),
    );
    for _ in 0..10 {
        c.run_ticks(20).expect("elect");
        if c.current_leader().is_some() {
            break;
        }
    }
    let slow_leader = c.current_leader().expect("initial leader");
    let canary_follower = if slow_leader == 1 { 2 } else { 1 };
    let other_follower = (1..=3u16)
        .find(|&id| id != slow_leader && id != canary_follower)
        .unwrap();

    // Confirm both followers have fresh leader contact (within detect_ticks = 30).
    c.run_ticks(5).expect("fresh heartbeats");
    assert_eq!(
        c.nodes[(other_follower - 1) as usize]
            .state
            .volatile
            .current_leader,
        slow_leader
    );

    // Direct helper check: `start_pre_vote_canary` emits bypass_leader_stickiness=true.
    let mut probe_clone = c.nodes[(canary_follower - 1) as usize].state;
    let probe_fx = start_pre_vote_canary(&mut probe_clone, c.node_clock(canary_follower));
    assert!(fx_vec(&probe_fx).iter().any(|e| matches!(
        e,
        Effect::NetSendControl {
            msg: NetMsg::PreVoteReq {
                bypass_leader_stickiness: true,
                ..
            },
            ..
        }
    )));

    // Trigger canary rotation ONLY on `canary_follower` while `slow_leader` keeps heartbeating!
    let now = c.node_clock(canary_follower);
    c.drive_node(canary_follower, Input::TriggerCanaryRotation { now })
        .expect("canary rotation safe");
    c.run_ticks(30).expect("canary election completes");

    assert_eq!(
        c.current_leader(),
        Some(canary_follower),
        "Bug 17: single follower canary MUST rotate leadership away from slow leader despite fresh heartbeats!"
    );
}

// =============================================================================
// Bug 19 (Medium): Kernel enforces Rule P5 (HardState-before-WAL) — never emits
// PersistWalEntry with entry.term > persisted.term until PersistAck(HardState)!
// =============================================================================
#[test]
fn bug19_kernel_defers_persist_wal_until_hardstate_term_is_durable() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let mut f2 = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        PersistedState::bootstrap(voters),
        ClockInterval::exact(10),
    );
    let e1 = make_entry(1, 2, 0, 1, 1);
    let e2 = make_entry(2, 2, e1.entry_hash, 1, 2);

    // Two pipelined term-2 entries arrive while persisted.term == 0!
    let fx1 = step(
        &mut f2,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 2,
                prev_idx: 0,
                prev_term: 0,
                prev_hash: 0,
                entry: Some(e1),
                leader_commit: 0,
            },
            now: ClockInterval::exact(11),
        },
    );
    let fx2 = step(
        &mut f2,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 2,
                prev_idx: 1,
                prev_term: 2,
                prev_hash: e1.entry_hash,
                entry: Some(e2),
                leader_commit: 0,
            },
            now: ClockInterval::exact(12),
        },
    );
    assert!(
        !fx_vec(&fx1)
            .iter()
            .any(|e| matches!(e, Effect::PersistWalEntry { .. })),
        "Bug 19: e1@t2 MUST NOT emit PersistWalEntry before HardState(term=2)"
    );
    assert!(
        !fx_vec(&fx2)
            .iter()
            .any(|e| matches!(e, Effect::PersistWalEntry { .. })),
        "Bug 19: e2@t2 MUST NOT emit PersistWalEntry before HardState(term=2)"
    );
    let hs_pid = fx_vec(&fx1)
        .into_iter()
        .find_map(|e| match e {
            Effect::PersistHardState { persist_id, .. } => Some(persist_id),
            _ => None,
        })
        .expect("PersistHardState emitted");

    // Completing HardState(term=2) releases BOTH deferred PersistWalEntry(e1, e2) in order!
    let fx_hs = step(
        &mut f2,
        Input::PersistAck {
            persist_id: hs_pid,
            kind: PersistAckKind::HardState {
                term: 2,
                voted_for: 0,
            },
            now: ClockInterval::exact(13),
        },
    );
    let released: Vec<(u64, LogIndex)> = fx_vec(&fx_hs)
        .into_iter()
        .filter_map(|e| match e {
            Effect::PersistWalEntry {
                persist_id, entry, ..
            } => Some((persist_id, entry.index)),
            _ => None,
        })
        .collect();
    assert_eq!(released.len(), 2);
    assert_eq!(released[0].1, 1);
    assert_eq!(released[1].1, 2);
    assert!(f2.persisted.log.last_term() <= f2.persisted.term);
}

// =============================================================================
// Bug 20 (Medium): A newly added learner catches up and joins even after the
// leader has already compacted its log before the add-learner reconfiguration!
// =============================================================================
#[test]
fn bug20_new_learner_joins_and_catches_up_after_leader_compacted_log() {
    let v12 = NodeSet::EMPTY.insert(1).insert(2);
    let mut c = SimCluster::new(
        3,
        2020,
        ClockMode::BoundedUncertainty,
        SwarmConfig::calm_3az(),
        FaultMutants::default(),
    );
    // Cluster initially has ONLY {1, 2} as voters; node 3 is a brand-new joining learner
    // bootstrapped with `bootstrap_with_learners({1, 2}, {3})` so its latch starts open.
    for id in [1u16, 2u16] {
        let pers = PersistedState::bootstrap(v12);
        c.nodes[(id - 1) as usize].state = crash_recover(
            c.nodes[(id - 1) as usize].state.cfg,
            pers,
            ClockInterval::exact(1),
        );
    }
    let pers3 = PersistedState::bootstrap_with_learners(v12, NodeSet::EMPTY.insert(3));
    c.nodes[2].state = crash_recover(c.nodes[2].state.cfg, pers3, ClockInterval::exact(1));
    assert!(!c.nodes[2].state.volatile.removal_latch);

    // 1. Elect leader in {1, 2}, commit entry 1, and compact entry 1 on the leader!
    let mut leader = 0;
    for _ in 0..10 {
        c.run_ticks(20).expect("elect");
        if let Some(l) = c.current_leader() {
            leader = l;
            break;
        }
    }
    assert!(leader == 1 || leader == 2);
    c.propose(leader, 1, 1, 1, 0x1111, 64).expect("propose e1");
    c.run_ticks(20).expect("commit e1");
    assert!(c.nodes[(leader - 1) as usize].state.volatile.applied_index >= 1);

    // Leader compacts log up to index 1 (anchor.membership = {1, 2}, does NOT name 3!).
    let now = c.node_clock(leader);
    c.drive_node(
        leader,
        Input::PersistAck {
            persist_id: 9001,
            kind: PersistAckKind::Snapshot { anchor_index: 1 },
            now,
        },
    )
    .expect("leader compact");
    assert_eq!(
        c.nodes[(leader - 1) as usize]
            .state
            .persisted
            .log
            .anchor
            .index,
        1
    );
    assert!(
        !c.nodes[(leader - 1) as usize]
            .state
            .persisted
            .log
            .anchor
            .membership
            .all_members()
            .contains(3)
    );

    // 2. Leader reconfigures to add replica 3 as a learner!
    c.propose_reconfig(leader, v12, NodeSet::EMPTY.insert(3))
        .expect("propose add learner 3");
    c.run_ticks(30).expect("commit add learner 3");

    // Verify `compaction_needed_for_members` or automatic snapshot refresh kicks in,
    // advancing leader's anchor past the add-learner reconfig so learner 3 receives a
    // snapshot naming 3 and catches up cleanly!
    let _ = compaction_needed_for_members(&c.nodes[(leader - 1) as usize].state);
    c.run_ticks(60)
        .expect("learner 3 catches up via refreshed snapshot");

    let l_state = &c.nodes[(leader - 1) as usize].state;
    let r3_state = &c.nodes[2].state;
    assert!(
        l_state
            .persisted
            .log
            .anchor
            .membership
            .all_members()
            .contains(3),
        "Bug 20: leader MUST refresh its snapshot anchor to include newly added learner 3!"
    );
    assert!(
        !r3_state.volatile.removal_latch,
        "Bug 20: learner 3 MUST keep RemovalLatch open!"
    );
    let r3_anchor_idx = r3_state.persisted.log.anchor.index;
    assert!(
        r3_anchor_idx >= 2,
        "Bug 20: learner 3 MUST install the refreshed snapshot (anchor_index={r3_anchor_idx})",
    );
    assert!(
        l_state.volatile.peers[2].match_index >= 2,
        "Bug 20: leader MUST observe learner 3 caught up (match_index={})",
        l_state.volatile.peers[2].match_index
    );

    // 3. Subsequent proposal replicates and applies on learner 3 too!
    c.propose(leader, 1, 2, 2, 0x2222, 64)
        .expect("post-join propose");
    c.run_ticks(25).expect("post-join commit");
    assert!(
        c.nodes[2].state.volatile.applied_index > r3_anchor_idx,
        "Bug 20: newly joined learner 3 MUST apply subsequent entries!"
    );
}

// =============================================================================
// P0-1 (Bug 6): Snapshot install with `new_anchor.index < prev_applied` MUST
// start from older `new_anchor.dedup_ring` and replay newer `volatile.dedup`
// chronologically on top — NEVER evicting newer entries (`#44` counterexample)!
// =============================================================================
#[test]
fn p0_1_bug6_snapshot_below_applied_merges_dedup_chronologically_preserving_op_21() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);

    // Build canonical chain 1..=70 with unique client ops `(1, i)` at index `i`.
    let mut chain = Vec::with_capacity(70);
    let mut prev_h = 0u128;
    for i in 1..=70u64 {
        let e = make_entry(i, 1, prev_h, 1, i);
        prev_h = e.entry_hash;
        chain.push(e);
    }

    // Replica 3 already compacted at 10 (`anchor=10`) and applied 1..=70 -> full dedup `{7..=70}`!
    let mut dedup_at_10 = DedupRing::new();
    for i in 1..=10u64 {
        dedup_at_10.record(1, i, i);
    }
    let anchor10 = SnapshotAnchor {
        index: 10,
        term: 1,
        entry_hash: chain[9].entry_hash,
        parent_hash: chain[9].parent_hash,
        state_checksum: 0xA10,
        last_included_ts: chain[9].ts,
        max_compacted_ts_latest: chain[9].ts.latest,
        membership: Membership::simple(voters),
        dedup_ring: dedup_at_10,
    };
    let mut pers3 = PersistedState::bootstrap(voters);
    pers3.term = 1;
    pers3.log = unanime_kernel::LogWindow::new(anchor10);
    for e in &chain[10..70] {
        pers3.log.push_new(*e, 10 + e.index).unwrap();
    }
    let mut dedup_at_70 = DedupRing::new();
    for i in 1..=70u64 {
        dedup_at_70.record(1, i, i);
    }
    let mut r3 = crash_recover(
        cfg_for(3, ClockMode::BoundedUncertainty),
        pers3,
        ClockInterval::exact(100),
    );
    r3.volatile.commit_index = 70;
    r3.volatile.applied_index = 70;
    r3.volatile.known_leader_commit = 70;
    r3.volatile.dedup = dedup_at_70;
    assert_eq!(r3.volatile.dedup.len(), MAX_DEDUP_ENTRIES);
    assert_eq!(r3.volatile.dedup.lookup(1, 21), Some(21));

    // Slot 15 corrupts on Replica 3 -> Leader 1 sends compatible InstallSnapshot(anchor=20, dedup={1..=20}).
    let _ = step(
        &mut r3,
        Input::LocalCorruptSlot {
            index: 15,
            is_proven_torn_tail: false,
        },
    );
    assert!(r3.persisted.log.is_faulty(15));

    let mut dedup_at_20 = DedupRing::new();
    for i in 1..=20u64 {
        dedup_at_20.record(1, i, i);
    }
    let anchor20 = SnapshotAnchor {
        index: 20,
        term: 1,
        entry_hash: chain[19].entry_hash,
        parent_hash: chain[19].parent_hash,
        state_checksum: 0xA20,
        last_included_ts: chain[19].ts,
        max_compacted_ts_latest: chain[19].ts.latest,
        membership: Membership::simple(voters),
        dedup_ring: dedup_at_20,
    };
    let fx_snap = step(
        &mut r3,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::InstallSnapshot {
                term: 1,
                anchor: anchor20,
            },
            now: ClockInterval::exact(105),
        },
    );
    let snap_pid = fx_vec(&fx_snap)
        .into_iter()
        .find_map(|e| match e {
            Effect::PersistSnapshot { persist_id, .. } => Some(persist_id),
            _ => None,
        })
        .expect("PersistSnapshot emitted");
    let _ = step(
        &mut r3,
        Input::PersistAck {
            persist_id: snap_pid,
            kind: PersistAckKind::Snapshot { anchor_index: 20 },
            now: ClockInterval::exact(106),
        },
    );

    // Every newer applied op `7..=70` — especially op `21` — MUST still be present in dedup!
    for seq in 7..=70u64 {
        assert_eq!(
            r3.volatile.dedup.lookup(1, seq),
            Some(seq),
            "P0-1: newer dedup entry (1, {seq}) MUST survive snapshot merge (anchor=20 < applied=70)!"
        );
    }

    // Retry of op 21 at index 71 MUST be flagged `is_duplicate == true`!
    let retry21 = make_entry(71, 1, chain[69].entry_hash, 1, 21);
    let fx_app = step(
        &mut r3,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 1,
                prev_idx: 70,
                prev_term: 1,
                prev_hash: chain[69].entry_hash,
                entry: Some(retry21),
                leader_commit: 71,
            },
            now: ClockInterval::exact(107),
        },
    );
    let wal_pid = fx_vec(&fx_app)
        .into_iter()
        .find_map(|e| match e {
            Effect::PersistWalEntry { persist_id, .. } => Some(persist_id),
            _ => None,
        })
        .expect("WAL persist emitted");
    let fx_ack = step(
        &mut r3,
        Input::PersistAck {
            persist_id: wal_pid,
            kind: PersistAckKind::Wal {
                durable_index: 71,
                durable_term: 1,
            },
            now: ClockInterval::exact(108),
        },
    );
    let applied_dup = fx_vec(&fx_ack)
        .into_iter()
        .find_map(|e| match e {
            Effect::ApplyCommitted {
                entry,
                is_duplicate,
            } if entry.index == 71 => Some(is_duplicate),
            _ => None,
        })
        .expect("ApplyCommitted emitted for index 71");
    assert!(
        applied_dup,
        "P0-1: retried op (1, 21) at index 71 MUST be marked is_duplicate=true!"
    );
}

// =============================================================================
// P1-1 (Bug 8): Brand-new late joiner AND removed-and-readded replica catching up
// while their `EnterJoint` at index 4 is still uncommitted (`leader_commit = 3`)
// MUST keep `RemovalLatch` open and join cleanly!
// =============================================================================
#[test]
fn p1_1_bug8_late_joiner_and_readded_node_stay_open_while_enter_joint_uncommitted() {
    let v123 = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let v12 = NodeSet::EMPTY.insert(1).insert(2);
    let v124 = NodeSet::EMPTY.insert(1).insert(2).insert(4);
    let cfg_no_4 = Membership {
        voters_old: v12,
        voters_new: NodeSet::EMPTY,
        learners: NodeSet::EMPTY.insert(3),
        outgoing_learners: NodeSet::EMPTY,
    };
    let j_no_4 = Membership {
        voters_old: v123,
        voters_new: v12,
        learners: NodeSet::EMPTY.insert(3),
        outgoing_learners: NodeSet::EMPTY,
    };

    let e1 = make_entry(1, 1, 0, 1, 1);
    let e2 = make_cfg_entry(2, 1, e1.entry_hash, EntryKind::EnterJoint(j_no_4));
    let e3 = make_cfg_entry(3, 1, e2.entry_hash, EntryKind::LeaveJoint(cfg_no_4));

    // Helper: feed one AppendReq and complete any emitted HardState / WAL persists.
    let deliver_append = |node: &mut NodeState, from: NodeId, msg: NetMsg, tick: u64| {
        let fx = step(
            node,
            Input::NetRecv {
                from,
                msg,
                now: ClockInterval::exact(tick),
            },
        );
        let mut wal_items = Vec::new();
        for eff in fx_vec(&fx) {
            match eff {
                Effect::PersistHardState {
                    persist_id,
                    term,
                    voted_for,
                } => {
                    let fx_hs = step(
                        node,
                        Input::PersistAck {
                            persist_id,
                            kind: PersistAckKind::HardState { term, voted_for },
                            now: ClockInterval::exact(tick),
                        },
                    );
                    for eff2 in fx_vec(&fx_hs) {
                        if let Effect::PersistWalEntry {
                            persist_id: wp,
                            entry,
                            ..
                        } = eff2
                        {
                            wal_items.push((wp, entry));
                        }
                    }
                }
                Effect::PersistWalEntry {
                    persist_id, entry, ..
                } => wal_items.push((persist_id, entry)),
                _ => {}
            }
        }
        for (wp, entry) in wal_items {
            let _ = step(
                node,
                Input::PersistAck {
                    persist_id: wp,
                    kind: PersistAckKind::Wal {
                        durable_index: entry.index,
                        durable_term: entry.term,
                    },
                    now: ClockInterval::exact(tick),
                },
            );
        }
    };

    // Part A: Brand-new late joiner 4 directly receiving historical `1..=3` with `leader_commit = 3`
    // (before `e4 = EnterJoint(adding 4)` arrives) MUST NOT close `RemovalLatch`!
    let pers4 = PersistedState::bootstrap_with_learners(v12, NodeSet::EMPTY.insert(4));
    let mut r4 = crash_recover(
        cfg_for(4, ClockMode::BoundedUncertainty),
        pers4,
        ClockInterval::exact(20),
    );
    for (prev_idx, prev_term, prev_hash, entry) in [
        (0u64, 0u64, 0u128, e1),
        (1, 1, e1.entry_hash, e2),
        (2, 1, e2.entry_hash, e3),
    ] {
        deliver_append(
            &mut r4,
            1,
            NetMsg::AppendReq {
                term: 1,
                prev_idx,
                prev_term,
                prev_hash,
                entry: Some(entry),
                leader_commit: 3,
            },
            20 + entry.index,
        );
        assert!(
            !r4.volatile.removal_latch,
            "P1-1(A): brand-new late joiner 4 MUST NOT close RemovalLatch at index {}!",
            entry.index
        );
    }
    assert_eq!(r4.volatile.applied_index, 3);

    // Part B: Live leader with committed `LeaveJoint` removing 4 at index 3 AND uncommitted
    // `EnterJoint` re-adding 4 (as voter needed for C_new quorum!) at index 4 (`leader_commit = 3`).
    // Leader MUST cap `leader_commit` for peer 4 until it stored `e4` so removed-and-readded 4
    // stays open, persists `e1..=e4`, replies AppendResp(4), and commits `e4`!
    let j_remove_4 = Membership {
        voters_old: v124,
        voters_new: v12,
        learners: NodeSet::EMPTY,
        outgoing_learners: NodeSet::EMPTY,
    };
    let cfg_v12 = Membership::simple(v12);
    let b1 = make_entry(1, 1, 0, 1, 1);
    let b2 = make_cfg_entry(2, 1, b1.entry_hash, EntryKind::EnterJoint(j_remove_4));
    let b3 = make_cfg_entry(3, 1, b2.entry_hash, EntryKind::LeaveJoint(cfg_v12));

    let mut l1 = make_leader(1, v124, 1, ClockMode::BoundedUncertainty);
    for e in [b1, b2, b3] {
        l1.persisted.log.push_new(e, 10 + e.index).unwrap();
    }
    l1.volatile.vol_log = l1.persisted.log;
    l1.volatile.commit_index = 3;
    l1.volatile.applied_index = 3;
    l1.volatile.peers[0].match_index = 3;
    l1.volatile.peers[1].match_index = 3;
    l1.volatile.peers[3].match_index = 0;
    l1.volatile.peers[3].next_index = 1;

    // Leader proposes re-adding 4 as voter (needed for C_new = {1, 2, 4} quorum if peer 2 is slow!).
    let fx_prop = step(
        &mut l1,
        Input::ProposeReconfig {
            target_voters: v124,
            target_learners: NodeSet::EMPTY,
            now: ClockInterval::exact(30),
        },
    );
    assert_eq!(l1.volatile.vol_log.last_index(), 4);
    assert_eq!(l1.volatile.commit_index, 3);
    // Complete leader's own WAL persist for e4.
    for eff in fx_vec(&fx_prop) {
        if let Effect::PersistWalEntry {
            persist_id, entry, ..
        } = eff
        {
            let _ = step(
                &mut l1,
                Input::PersistAck {
                    persist_id,
                    kind: PersistAckKind::Wal {
                        durable_index: entry.index,
                        durable_term: entry.term,
                    },
                    now: ClockInterval::exact(30),
                },
            );
        }
    }

    // Re-added node 4 starts with its old genesis membership `{1, 2, 4}` (empty log at index 0).
    let mut r4_readd = crash_recover(
        cfg_for(4, ClockMode::BoundedUncertainty),
        PersistedState::bootstrap(v124),
        ClockInterval::exact(30),
    );
    // Drive Leader 1 ticking and forwarding entries 1..=4 to node 4 (peer 2 is silent!).
    for step_i in 0..8u64 {
        let tick = 31 + step_i;
        let fx_l = step(
            &mut l1,
            Input::Tick {
                now: ClockInterval::exact(tick),
                retry_jitter: 0,
            },
        );
        for eff in fx_vec(&fx_l) {
            if let Effect::NetSendData { to: 4, msg } | Effect::NetSendControl { to: 4, msg } = eff
            {
                if let NetMsg::AppendReq { leader_commit, .. } = msg
                    && l1.volatile.commit_index == 3
                {
                    let knows_e4 = l1.volatile.peers[3].match_index >= 4;
                    assert_eq!(
                        leader_commit,
                        if knows_e4 { 3 } else { 0 },
                        "P1-1(B): leader MUST cap leader_commit to 0 for re-added peer 4 until it has e4"
                    );
                }
                deliver_append(&mut r4_readd, 1, msg, tick);
                assert!(
                    !r4_readd.volatile.removal_latch,
                    "P1-1(B): removed-and-readded node 4 MUST keep RemovalLatch open while catching up!"
                );
                // Feed peer 4's match back to Leader 1 so C_new quorum `{1, 4}` commits e4!
                let matched = r4_readd.persisted.log.last_index();
                if matched > 0 {
                    let _ = step(
                        &mut l1,
                        Input::NetRecv {
                            from: 4,
                            msg: NetMsg::AppendResp {
                                term: 1,
                                success: true,
                                match_idx: matched,
                                conflict_idx: 0,
                                conflict_term: 0,
                            },
                            now: ClockInterval::exact(tick),
                        },
                    );
                }
            }
        }
    }
    assert!(
        !r4_readd.volatile.removal_latch,
        "P1-1(B): re-added node 4 MUST keep RemovalLatch open after catching up to e4!"
    );
    assert_eq!(r4_readd.persisted.log.last_index(), 4);
}

/// Gives `node` a message from `from` and confirms everything that it stores. Returns the messages
/// it sends.
fn deliver_and_store(node: &mut NodeState, from: NodeId, msg: NetMsg, tick: u64) -> Vec<NetMsg> {
    let now = ClockInterval::exact(tick);
    let mut inputs = vec![Input::NetRecv { from, msg, now }];
    let mut sent = Vec::new();
    while let Some(input) = inputs.pop() {
        for effect in fx_vec(&step(node, input)) {
            let (persist_id, kind) = match effect {
                Effect::PersistHardState {
                    persist_id,
                    term,
                    voted_for,
                } => (persist_id, PersistAckKind::HardState { term, voted_for }),
                Effect::PersistWalEntry {
                    persist_id, entry, ..
                } => {
                    let (durable_index, durable_term) = (entry.index, entry.term);
                    let kind = PersistAckKind::Wal {
                        durable_index,
                        durable_term,
                    };
                    (persist_id, kind)
                }
                Effect::NetSendControl { msg, .. } | Effect::NetSendData { msg, .. } => {
                    sent.push(msg);
                    continue;
                }
                _ => continue,
            };
            inputs.push(Input::PersistAck {
                persist_id,
                kind,
                now,
            });
        }
    }
    sent
}

fn append_after(
    prev: Option<EntryMeta>,
    entry: Option<EntryMeta>,
    term: u64,
    commit: u64,
) -> NetMsg {
    NetMsg::AppendReq {
        term,
        prev_idx: prev.map_or(0, |e| e.index),
        prev_term: prev.map_or(0, |e| e.term),
        prev_hash: prev.map_or(0, |e| e.entry_hash),
        entry,
        leader_commit: commit,
    }
}

fn joint(old: NodeSet, new: NodeSet, learners: NodeSet) -> EntryKind {
    EntryKind::EnterJoint(Membership {
        voters_old: old,
        voters_new: new,
        learners,
        outgoing_learners: NodeSet::EMPTY,
    })
}

/// Replica 4 joins and hears the commit index, which covers an older change without it. Then a new
/// leader replaces the entry that adds it. It was never removed, and the group can add it again.
#[test]
fn a_joining_replica_stays_open_if_a_new_leader_replaces_the_change_that_adds_it() {
    let three = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let four = three.insert(4);
    for before in [three, four] {
        let e1 = make_entry(1, 1, 0, 1, 1);
        let older = joint(before, three, NodeSet::EMPTY.insert(5));
        let e2 = make_cfg_entry(2, 1, e1.entry_hash, older);
        let mut without_4 = Membership::simple(three);
        without_4.learners = NodeSet::EMPTY.insert(5);
        let e3 = make_cfg_entry(3, 1, e2.entry_hash, EntryKind::LeaveJoint(without_4));
        let adds_4 = joint(three, four, without_4.learners);
        let e4 = make_cfg_entry(4, 1, e3.entry_hash, adds_4);
        let mut node = crash_recover(
            cfg_for(4, ClockMode::BoundedUncertainty),
            PersistedState::bootstrap_with_learners(three, NodeSet::EMPTY.insert(4)),
            ClockInterval::exact(20),
        );
        let mut prev = None;
        for entry in [e1, e2, e3, e4] {
            deliver_and_store(&mut node, 1, append_after(prev, Some(entry), 1, 0), 21);
            prev = Some(entry);
        }
        deliver_and_store(&mut node, 1, append_after(prev, None, 1, 3), 22);
        assert_eq!(node.persisted.log.last_index(), 4);

        let other = make_cfg_entry(4, 2, e3.entry_hash, EntryKind::NoOp);
        deliver_and_store(&mut node, 2, append_after(Some(e3), Some(other), 2, 0), 23);
        let now = ClockInterval::exact(24);
        let retry_jitter = 0;
        step(&mut node, Input::Tick { now, retry_jitter });
        assert!(!node.volatile.removal_latch, "before: {before:?}");

        let again = make_cfg_entry(5, 2, other.entry_hash, adds_4);
        let msg = append_after(Some(other), Some(again), 2, 0);
        deliver_and_store(&mut node, 2, msg, 25);
        deliver_and_store(&mut node, 2, append_after(Some(again), None, 2, 5), 26);
        assert_eq!(node.volatile.commit_index, 5);
        assert!(!node.volatile.removal_latch);
    }
}

/// Entry 3 removes voter 1. While that can be uncommitted, voter 1 may have to lead. A later change
/// in its log proves that entry 3 is committed, even if voter 1 did not hear so.
#[test]
fn a_removed_voter_does_not_campaign_once_its_log_has_a_later_change() {
    let old = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let new = NodeSet::EMPTY.insert(3).insert(4).insert(5);
    let e1 = make_entry(1, 1, 0, 1, 1);
    let e2 = make_cfg_entry(2, 1, e1.entry_hash, joint(old, new, NodeSet::EMPTY));
    let mut left = Membership::simple(new);
    left.learners = NodeSet::EMPTY.insert(1);
    let e3 = make_cfg_entry(3, 1, e2.entry_hash, EntryKind::LeaveJoint(left));
    let later = joint(new, new.insert(6), left.learners);
    let e4 = make_cfg_entry(4, 1, e3.entry_hash, later);
    let campaigns = |entries: &[EntryMeta]| {
        let mut node = crash_recover(
            cfg_for(1, ClockMode::BoundedUncertainty),
            PersistedState::bootstrap(old),
            ClockInterval::exact(20),
        );
        let mut prev = None;
        for &entry in entries {
            deliver_and_store(&mut node, 3, append_after(prev, Some(entry), 1, 2), 21);
            prev = Some(entry);
        }
        assert_eq!(node.persisted.log.last_index(), entries.len() as u64);
        (22..2_000).any(|tick| {
            let now = ClockInterval::exact(tick);
            let retry_jitter = 0;
            let effects = step(&mut node, Input::Tick { now, retry_jitter });
            fx_vec(&effects).iter().any(|effect| {
                matches!(
                    effect,
                    Effect::NetSendControl {
                        msg: NetMsg::PreVoteReq { .. },
                        ..
                    }
                )
            })
        })
    };
    assert!(campaigns(&[e1, e2, e3]));
    assert!(!campaigns(&[e1, e2, e3, e4]));
}

// =============================================================================
// P1-2 (Bug 3a & Bug 4 Kernel Seam): Multi-faulty-slot suffix `[faulty(1,0,0),
// faulty(2,0,0), intact(3,term=1)]` MUST reject higher-term repair (truncating
// stale suffix with `truncated_conflict=true`) AND reject lower-term suffix on
// `InstallSnapshot(idx=1, term=2)` to preserve `LogTermsSorted`!
// =============================================================================
#[test]
fn p1_2_multi_faulty_slot_suffix_enforces_log_terms_sorted_on_append_and_snapshot() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let e1_t1 = make_entry(1, 1, 0, 1, 1);
    let e2_t1 = make_entry(2, 1, e1_t1.entry_hash, 1, 2);
    let e3_t1 = make_entry(3, 1, e2_t1.entry_hash, 1, 3);
    let y1_t2 = make_entry(1, 2, 0, 2, 1);

    let build_two_lost_headers = || {
        let mut lw = unanime_kernel::LogWindow::new(PersistedState::bootstrap(voters).log.anchor);
        let ph1 = EntryMeta {
            index: 1,
            term: 0,
            parent_hash: 0,
            entry_hash: 0,
            ..EntryMeta::ZERO
        };
        let ph2 = EntryMeta {
            index: 2,
            term: 0,
            parent_hash: 0,
            entry_hash: 0,
            ..EntryMeta::ZERO
        };
        lw.push_new(ph1, 10).unwrap();
        lw.mark_faulty(1);
        lw.push_new(ph2, 10).unwrap();
        lw.mark_faulty(2);
        lw.push_new(e3_t1, 10).unwrap();
        lw
    };

    // Part A: `AppendReq(Y1, idx=1, term=2)` over `[faulty(1,0,0), faulty(2,0,0), intact(3,t=1)]`
    let mut lw_app = build_two_lost_headers();
    assert!(
        !lw_app.can_repair_faulty_slot(y1_t2),
        "P1-2(A): can_repair_faulty_slot MUST reject term-2 repair above intact term-1 slot 3!"
    );
    let out = lw_app.apply_append_entry(0, 0, y1_t2, 20);
    assert!(
        matches!(
            out,
            unanime_kernel::AppendOutcome::Accepted {
                last_index: 1,
                truncated_conflict: true,
                ..
            }
        ),
        "P1-2(A): conflicting term-2 append MUST truncate suffix and set truncated_conflict=true (got {out:?})"
    );
    assert_eq!(lw_app.last_index(), 1);
    assert_eq!(lw_app.get(1), Some(y1_t2));

    // Part B: `InstallSnapshot(anchor=(idx=1, term=2))` over `[faulty(1,0,0), faulty(2,0,0), intact(3,t=1)]`
    let mut lw_snap = build_two_lost_headers();
    let snap_t2 = SnapshotAnchor {
        index: 1,
        term: 2,
        entry_hash: y1_t2.entry_hash,
        parent_hash: 0,
        state_checksum: 0x5555,
        last_included_ts: y1_t2.ts,
        max_compacted_ts_latest: y1_t2.ts.latest,
        membership: Membership::simple(voters),
        dedup_ring: DedupRing::new(),
    };
    assert!(
        !lw_snap.snapshot_compatible_with_suffix(&snap_t2),
        "P1-2(B): snapshot_compatible_with_suffix MUST reject lower-term slot 3 behind faulty slot 2!"
    );
    lw_snap.install_snapshot(snap_t2, 25);
    assert_eq!(
        lw_snap.last_index(),
        1,
        "P1-2(B): install_snapshot MUST discard lower-term slot 3 instead of violating LogTermsSorted!"
    );
}

// =============================================================================
// P1-5 (Bug 20): When `StepEffects` saturates (`MAX_STEP_EFFECTS = 32`) on a
// leader tick, `staged_compaction_index` MUST NOT latch so the next tick
// immediately retries and emits `Effect::PersistSnapshot` naming learner 3!
// =============================================================================
#[test]
fn p1_5_bug20_saturated_step_effects_retries_snapshot_refresh_on_next_tick() {
    let v12 = NodeSet::EMPTY.insert(1).insert(2);
    let mut l1 = make_leader(1, v12, 1, ClockMode::BoundedUncertainty);

    // Compact leader at index 1 (`anchor.membership = {1, 2}`, omits learner 3!).
    let e1 = make_entry(1, 1, 0, 1, 1);
    l1.persisted.log.push_new(e1, 11).unwrap();
    l1.volatile.vol_log = l1.persisted.log;
    l1.volatile.commit_index = 1;
    l1.volatile.applied_index = 1;
    let anchor1 = build_local_snapshot_anchor(&l1, 1).expect("anchor at 1");
    l1.persisted.log.install_snapshot(anchor1, 12);
    l1.volatile.vol_log.install_snapshot(anchor1, 12);

    // Append 31 entries (indices 2..=32): 29 data entries + EnterJoint(31) + LeaveJoint(32) adding learner 3!
    let mut prev_h = anchor1.entry_hash;
    for i in 2..=30u64 {
        let e = make_entry(i, 1, prev_h, 1, i);
        prev_h = e.entry_hash;
        l1.persisted.log.push_new(e, 10 + i).unwrap();
    }
    let j3 = Membership {
        voters_old: v12,
        voters_new: v12,
        learners: NodeSet::EMPTY.insert(3),
        outgoing_learners: NodeSet::EMPTY,
    };
    let c3 = Membership {
        voters_old: v12,
        voters_new: NodeSet::EMPTY,
        learners: NodeSet::EMPTY.insert(3),
        outgoing_learners: NodeSet::EMPTY,
    };
    let e31 = make_cfg_entry(31, 1, prev_h, EntryKind::EnterJoint(j3));
    let e32 = make_cfg_entry(32, 1, e31.entry_hash, EntryKind::LeaveJoint(c3));
    l1.persisted.log.push_new(e31, 41).unwrap();
    l1.persisted.log.push_new(e32, 42).unwrap();
    l1.volatile.vol_log = l1.persisted.log;

    // Peer 1 & 2 both match index 32 -> Tick 1 will commit & apply 31 entries (31 ApplyCommitted
    // effects) + heartbeat to peer 2 (1 effect) = 32 == MAX_STEP_EFFECTS, saturating `out` right
    // before peer 3's Bug 20 snapshot refresh!
    l1.volatile.peers[0].match_index = 32;
    l1.volatile.peers[0].last_ack_tick = 50;
    l1.volatile.peers[1].match_index = 32;
    l1.volatile.peers[1].next_index = 33;
    l1.volatile.peers[1].last_ack_tick = 50;
    l1.volatile.peers[2].match_index = 0;
    l1.volatile.peers[2].next_index = 1;

    let fx1 = step(
        &mut l1,
        Input::Tick {
            now: ClockInterval::exact(51),
            retry_jitter: 0,
        },
    );
    assert_eq!(fx1.len(), unanime_kernel::MAX_STEP_EFFECTS);
    assert_eq!(l1.volatile.applied_index, 32);
    assert!(
        !fx_vec(&fx1)
            .iter()
            .any(|e| matches!(e, Effect::PersistSnapshot { .. })),
        "Tick 1 saturated StepEffects before peer 3 refresh"
    );

    // Tick 2 has room -> MUST immediately emit `Effect::PersistSnapshot` naming learner 3!
    let fx2 = step(
        &mut l1,
        Input::Tick {
            now: ClockInterval::exact(52),
            retry_jitter: 0,
        },
    );
    let snap = fx_vec(&fx2)
        .into_iter()
        .find_map(|e| match e {
            Effect::PersistSnapshot { anchor, .. } => Some(anchor),
            _ => None,
        })
        .expect(
            "P1-5: Tick 2 MUST retry and emit Effect::PersistSnapshot after Tick 1 saturation!",
        );
    assert_eq!(snap.index, 32);
    assert!(snap.membership.learners.contains(3));
}

// =============================================================================
// Local compaction & reboot during catch-up between
// `LeaveJoint@10` (removing X=4) and `EnterJoint@20` (re-adding X=4) MUST keep
// `removal_latch == false`, refuse unsafe local compaction at 12, clear matching
// `staged_compaction_index`, and allow node 4 to complete catch-up cleanly.
// =============================================================================
#[test]
fn compaction_and_reboot_during_catchup_between_removal_and_readd_keeps_latch_open() {
    let v1234 = NodeSet::EMPTY.insert(1).insert(2).insert(3).insert(4);
    let v123 = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let m_1234 = Membership::simple(v1234);
    let m_demote_4 = Membership {
        voters_old: v1234,
        voters_new: v123,
        learners: NodeSet::EMPTY.insert(4),
        outgoing_learners: NodeSet::EMPTY,
    };
    let m_123_l4 = Membership {
        voters_old: v123,
        voters_new: NodeSet::EMPTY,
        learners: NodeSet::EMPTY.insert(4),
        outgoing_learners: NodeSet::EMPTY,
    };
    let m_123 = Membership::simple(v123);
    let m_readd_joint = Membership {
        voters_old: v123,
        voters_new: v1234,
        learners: NodeSet::EMPTY,
        outgoing_learners: NodeSet::EMPTY,
    };

    // Build committed history 1..=21:
    //   1..=7: data in {1,2,3,4}
    //   8: EnterJoint demoting 4 to learner
    //   9: LeaveJoint ({1,2,3}, learner={4})
    //  10: LeaveJoint({1,2,3}) removing 4
    //  11..=19: data in {1,2,3}
    //  20: EnterJoint re-adding 4
    //  21: LeaveJoint({1,2,3,4})
    let mut entries = Vec::new();
    let mut prev_h = 0u128;
    for i in 1..=21u64 {
        let e = match i {
            8 => make_cfg_entry(i, 1, prev_h, EntryKind::EnterJoint(m_demote_4)),
            9 => make_cfg_entry(i, 1, prev_h, EntryKind::LeaveJoint(m_123_l4)),
            10 => make_cfg_entry(i, 1, prev_h, EntryKind::LeaveJoint(m_123)),
            20 => make_cfg_entry(i, 1, prev_h, EntryKind::EnterJoint(m_readd_joint)),
            21 => make_cfg_entry(i, 1, prev_h, EntryKind::LeaveJoint(m_1234)),
            _ => make_entry(i, 1, prev_h, 1, i),
        };
        prev_h = e.entry_hash;
        entries.push(e);
    }

    // Scenario A1: Catching up at applied_index=12 with known_leader_commit=20 (entries 1..=12
    // persisted so far). Local compaction at 12 MUST be refused and removal_latch MUST stay false!
    let mut p_catchup = PersistedState::bootstrap(v1234);
    p_catchup.term = 1;
    for e in &entries[..12] {
        p_catchup.log.push_new(*e, 10 + e.index).unwrap();
    }
    let mut x = crash_recover(
        cfg_for(4, ClockMode::BoundedUncertainty),
        p_catchup,
        ClockInterval::exact(50),
    );
    x.volatile.commit_index = 12;
    x.volatile.applied_index = 12;
    x.volatile.known_leader_commit = 20;
    assert!(
        build_local_snapshot_anchor(&x, 12).is_none(),
        "local compaction at 12 omitting self while catching up to 20 MUST return None!"
    );
    let _ = step(
        &mut x,
        Input::PersistAck {
            persist_id: 0,
            kind: PersistAckKind::Snapshot { anchor_index: 12 },
            now: ClockInterval::exact(51),
        },
    );
    assert!(
        !x.volatile.removal_latch,
        "rejected local compaction at 12 MUST NOT close removal_latch!"
    );

    // Minor #5a: A rejected local compaction ack (`anchor_index >= staged_compaction_index`,
    // `build_local_snapshot_anchor == None`) MUST clear `staged_compaction_index` so the leader's
    // next tick retries Bug 20 `Effect::PersistSnapshot` instead of sticking forever!
    let mut l_minor = make_leader(1, v123, 1, ClockMode::BoundedUncertainty);
    let me1 = make_entry(1, 1, 0, 1, 1);
    l_minor.persisted.log.push_new(me1, 11).unwrap();
    l_minor.volatile.vol_log = l_minor.persisted.log;
    l_minor.volatile.commit_index = 1;
    l_minor.volatile.applied_index = 1;
    let ma1 = build_local_snapshot_anchor(&l_minor, 1).unwrap();
    l_minor.persisted.log.install_snapshot(ma1, 12);
    l_minor.volatile.vol_log.install_snapshot(ma1, 12);
    let j4 = Membership {
        voters_old: v123,
        voters_new: v123,
        learners: NodeSet::EMPTY.insert(4),
        outgoing_learners: NodeSet::EMPTY,
    };
    let c4 = Membership {
        voters_old: v123,
        voters_new: NodeSet::EMPTY,
        learners: NodeSet::EMPTY.insert(4),
        outgoing_learners: NodeSet::EMPTY,
    };
    let me2 = make_cfg_entry(2, 1, ma1.entry_hash, EntryKind::EnterJoint(j4));
    let me3 = make_cfg_entry(3, 1, me2.entry_hash, EntryKind::LeaveJoint(c4));
    l_minor.persisted.log.push_new(me2, 13).unwrap();
    l_minor.persisted.log.push_new(me3, 14).unwrap();
    l_minor.volatile.vol_log = l_minor.persisted.log;
    l_minor.volatile.commit_index = 3;
    l_minor.volatile.applied_index = 3;
    l_minor.volatile.peers[0].match_index = 3;
    l_minor.volatile.peers[0].last_ack_tick = 20;
    l_minor.volatile.peers[1].match_index = 3;
    l_minor.volatile.peers[1].next_index = 4;
    l_minor.volatile.peers[1].last_ack_tick = 20;
    l_minor.volatile.peers[2].match_index = 3;
    l_minor.volatile.peers[2].next_index = 4;
    l_minor.volatile.peers[2].last_ack_tick = 20;
    l_minor.volatile.peers[3].next_index = 1;
    // Tick 1 stages `staged_compaction_index = 3`.
    let fx_m1 = step(
        &mut l_minor,
        Input::Tick {
            now: ClockInterval::exact(21),
            retry_jitter: 0,
        },
    );
    assert!(
        fx_vec(&fx_m1)
            .iter()
            .any(|e| matches!(e, Effect::PersistSnapshot { anchor, .. } if anchor.index == 3))
    );
    // Tick 2 while staged does NOT duplicate PersistSnapshot.
    let fx_m2 = step(
        &mut l_minor,
        Input::Tick {
            now: ClockInterval::exact(22),
            retry_jitter: 0,
        },
    );
    assert!(
        !fx_vec(&fx_m2)
            .iter()
            .any(|e| matches!(e, Effect::PersistSnapshot { .. }))
    );
    // Rejected local snapshot ack (`anchor_index = 4 > applied_index = 3` -> None) MUST clear
    // `staged_compaction_index` so Tick 3 immediately retries `PersistSnapshot { anchor: 3 }`!
    let _ = step(
        &mut l_minor,
        Input::PersistAck {
            persist_id: 0,
            kind: PersistAckKind::Snapshot { anchor_index: 4 },
            now: ClockInterval::exact(23),
        },
    );
    let fx_m3 = step(
        &mut l_minor,
        Input::Tick {
            now: ClockInterval::exact(24),
            retry_jitter: 0,
        },
    );
    assert!(
        fx_vec(&fx_m3)
            .iter()
            .any(|e| matches!(e, Effect::PersistSnapshot { anchor, .. } if anchor.index == 3)),
        "Minor #5a: rejected local compaction ack MUST clear staged_compaction_index so next tick retries!"
    );

    // Scenario A2: Even if known_leader_commit == 12, having EnterJoint@20 already appended in
    // vol_log (`latest_membership().contains(4)`) MUST also refuse compaction at 12!
    for e in &entries[12..20] {
        x.persisted.log.push_new(*e, 10 + e.index).unwrap();
        x.volatile.vol_log.push_new(*e, 10 + e.index).unwrap();
    }
    x.volatile.known_leader_commit = 12;
    assert!(
        build_local_snapshot_anchor(&x, 12).is_none(),
        "local compaction at 12 MUST return None when latest_membership re-adds self!"
    );
    let _ = step(
        &mut x,
        Input::PersistAck {
            persist_id: 0,
            kind: PersistAckKind::Snapshot { anchor_index: 12 },
            now: ClockInterval::exact(52),
        },
    );
    assert!(!x.volatile.removal_latch);

    // Scenario B: Reboot on a pre-re-add anchor@12 omitting 4 while WAL holds 13..=20
    // (ending in EnterJoint@20 re-adding 4) MUST boot with `removal_latch == false` and catch up!
    let anchor12 = SnapshotAnchor {
        index: 12,
        term: 1,
        entry_hash: entries[11].entry_hash,
        parent_hash: entries[11].parent_hash,
        state_checksum: 0x1212,
        last_included_ts: entries[11].ts,
        max_compacted_ts_latest: entries[11].ts.latest,
        membership: m_123,
        dedup_ring: DedupRing::new(),
    };
    let mut p_reboot = PersistedState::bootstrap(v1234);
    p_reboot.term = 1;
    p_reboot.log.install_snapshot(anchor12, 60);
    for e in &entries[12..20] {
        p_reboot.log.push_new(*e, 10 + e.index).unwrap();
    }
    let mut x_reborn = crash_recover(
        cfg_for(4, ClockMode::BoundedUncertainty),
        p_reboot,
        ClockInterval::exact(70),
    );
    assert!(
        !x_reborn.volatile.removal_latch,
        "reboot on anchor@12 omitting 4 with EnterJoint@20 in WAL MUST keep latch open!"
    );
    // Deliver LeaveJoint@21 and commit to 21 -> catch-up completes cleanly!
    let fx21 = step(
        &mut x_reborn,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 1,
                prev_idx: 20,
                prev_term: 1,
                prev_hash: entries[19].entry_hash,
                entry: Some(entries[20]),
                leader_commit: 21,
            },
            now: ClockInterval::exact(71),
        },
    );
    let pid21 = fx_vec(&fx21)
        .into_iter()
        .find_map(|e| match e {
            Effect::PersistWalEntry { persist_id, .. } => Some(persist_id),
            _ => None,
        })
        .expect("reborn node 4 must accept LeaveJoint@21");
    let _ = step(
        &mut x_reborn,
        Input::PersistAck {
            persist_id: pid21,
            kind: PersistAckKind::Wal {
                durable_index: 21,
                durable_term: 1,
            },
            now: ClockInterval::exact(72),
        },
    );
    assert_eq!(x_reborn.volatile.commit_index, 21);
    assert!(!x_reborn.volatile.removal_latch);

    // Scenario C: Genuine removal (anchor@12 omits 4 AND WAL has no re-add) still boots removed.
    let mut p_gone = PersistedState::bootstrap(v1234);
    p_gone.term = 1;
    p_gone.log.install_snapshot(anchor12, 60);
    let x_gone = crash_recover(
        cfg_for(4, ClockMode::BoundedUncertainty),
        p_gone,
        ClockInterval::exact(75),
    );
    assert!(
        x_gone.volatile.removal_latch,
        "genuinely removed node with no re-add in WAL MUST boot with removal_latch=true!"
    );

    // Scenario D: Caught-up genuine removal (`known_leader_commit == 12`, no re-add) still allows
    // local compaction at 12 and closes `removal_latch`.
    let mut p_real_rem = PersistedState::bootstrap(v1234);
    p_real_rem.term = 1;
    for e in &entries[..12] {
        p_real_rem.log.push_new(*e, 10 + e.index).unwrap();
    }
    let mut x_rem = crash_recover(
        cfg_for(4, ClockMode::BoundedUncertainty),
        p_real_rem,
        ClockInterval::exact(80),
    );
    x_rem.volatile.commit_index = 12;
    x_rem.volatile.applied_index = 12;
    x_rem.volatile.known_leader_commit = 12;
    assert!(build_local_snapshot_anchor(&x_rem, 12).is_some());
    let _ = step(
        &mut x_rem,
        Input::PersistAck {
            persist_id: 0,
            kind: PersistAckKind::Snapshot { anchor_index: 12 },
            now: ClockInterval::exact(81),
        },
    );
    assert!(
        x_rem.volatile.removal_latch,
        "genuine caught-up post-removal compaction MUST still close removal_latch!"
    );
}

// =============================================================================
// Compacted 1-node cluster `{1}` -> `{1, 2}` MUST reject direct
// `None -> Voter` (preventing pre-commit snapshot wedge) and premature learner
// promotion before Bug 20 snapshot refresh, then succeed end-to-end via
// `AddLearner -> Bug 20 Refresh -> InstallSnapshot -> PromoteVoter`!
// =============================================================================
#[test]
fn compacted_cluster_single_node_to_two_nodes_rejects_direct_voter_add_and_succeeds_via_learner() {
    let v1 = NodeSet::EMPTY.insert(1);
    let v12 = NodeSet::EMPTY.insert(1).insert(2);
    let mut l1 = make_leader(1, v1, 1, ClockMode::BoundedUncertainty);

    // Commit and compact entries 1..=5 on `{1}` (`anchor.index = 5`, `anchor.membership = {1}`).
    let mut prev_h = 0u128;
    for i in 1..=5u64 {
        let e = make_entry(i, 1, prev_h, 1, i);
        prev_h = e.entry_hash;
        l1.persisted.log.push_new(e, 10 + i).unwrap();
    }
    l1.volatile.vol_log = l1.persisted.log;
    l1.volatile.commit_index = 5;
    l1.volatile.applied_index = 5;
    l1.volatile.peers[0].match_index = 5;
    l1.volatile.peers[0].last_ack_tick = 20;
    let a5 = build_local_snapshot_anchor(&l1, 5).expect("anchor at 5");
    l1.persisted.log.install_snapshot(a5, 20);
    l1.volatile.vol_log.install_snapshot(a5, 20);

    // 1. Direct `{1}` -> `{1, 2}` while compacted MUST be rejected with InvalidMembership!
    let fx_direct = step(
        &mut l1,
        Input::ProposeReconfig {
            target_voters: v12,
            target_learners: NodeSet::EMPTY,
            now: ClockInterval::exact(21),
        },
    );
    assert!(
        fx_vec(&fx_direct).iter().any(|e| matches!(
            e,
            Effect::ProposeRejected {
                reason: unanime_kernel::ProposeError::InvalidMembership,
                ..
            }
        )),
        "direct None->Voter on compacted cluster MUST be rejected with InvalidMembership!"
    );
    assert_eq!(l1.volatile.vol_log.last_index(), 5);

    // 2. Add node 2 as Learner (`{1}, learners={2}`): commits immediately on `{1}`!
    let fx_add = step(
        &mut l1,
        Input::ProposeReconfig {
            target_voters: v1,
            target_learners: NodeSet::EMPTY.insert(2),
            now: ClockInterval::exact(22),
        },
    );
    let pid6 = fx_vec(&fx_add)
        .into_iter()
        .find_map(|e| match e {
            Effect::PersistWalEntry {
                persist_id, entry, ..
            } if entry.index == 6 => Some(persist_id),
            _ => None,
        })
        .expect("EnterJoint@6 adding learner 2");
    let fx_ack6 = step(
        &mut l1,
        Input::PersistAck {
            persist_id: pid6,
            kind: PersistAckKind::Wal {
                durable_index: 6,
                durable_term: 1,
            },
            now: ClockInterval::exact(23),
        },
    );
    let pid7 = fx_vec(&fx_ack6)
        .into_iter()
        .find_map(|e| match e {
            Effect::PersistWalEntry {
                persist_id, entry, ..
            } if entry.index == 7 => Some(persist_id),
            _ => None,
        })
        .expect("AutoLeave@7 committing learner 2");
    let _ = step(
        &mut l1,
        Input::PersistAck {
            persist_id: pid7,
            kind: PersistAckKind::Wal {
                durable_index: 7,
                durable_term: 1,
            },
            now: ClockInterval::exact(24),
        },
    );
    assert_eq!(l1.volatile.applied_index, 7);

    // 3. Premature promotion BEFORE Bug 20 snapshot refresh updates `anchor.membership` MUST
    //    be rejected with ConfigChangeBlocked!
    let fx_premature = step(
        &mut l1,
        Input::ProposeReconfig {
            target_voters: v12,
            target_learners: NodeSet::EMPTY,
            now: ClockInterval::exact(25),
        },
    );
    assert!(
        fx_vec(&fx_premature).iter().any(|e| matches!(
            e,
            Effect::ProposeRejected {
                reason: unanime_kernel::ProposeError::ConfigChangeBlocked,
                ..
            }
        )),
        "promoting learner 2 before anchor.membership names 2 MUST return ConfigChangeBlocked!"
    );

    // 4. The rejected promotion requests PersistSnapshot@7 immediately.
    let (snap_pid, snap_anchor) = fx_vec(&fx_premature)
        .into_iter()
        .find_map(|e| match e {
            Effect::PersistSnapshot { persist_id, anchor } => Some((persist_id, anchor)),
            _ => None,
        })
        .expect("blocked promotion must emit PersistSnapshot@7 naming learner 2");
    assert_eq!(snap_anchor.index, 7);
    assert!(snap_anchor.membership.learners.contains(2));
    let _ = step(
        &mut l1,
        Input::PersistAck {
            persist_id: snap_pid,
            kind: PersistAckKind::Snapshot { anchor_index: 7 },
            now: ClockInterval::exact(27),
        },
    );

    let fx_tick2 = step(
        &mut l1,
        Input::Tick {
            now: ClockInterval::exact(28),
            retry_jitter: 0,
        },
    );
    let inst_anchor = fx_vec(&fx_tick2)
        .into_iter()
        .find_map(|e| match e {
            Effect::NetSendData {
                to: 2,
                msg: NetMsg::InstallSnapshot { anchor, .. },
            } => Some(anchor),
            _ => None,
        })
        .expect("leader must send refreshed InstallSnapshot@7 to learner 2");

    // Node 2 boots fresh, installs snapshot@7, and acks!
    let mut n2 = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        PersistedState::bootstrap(v12),
        ClockInterval::exact(28),
    );
    let fx_n2_snap = step(
        &mut n2,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::InstallSnapshot {
                term: 1,
                anchor: inst_anchor,
            },
            now: ClockInterval::exact(29),
        },
    );
    let mut hs2 = None;
    let mut sp2 = None;
    for ef in fx_vec(&fx_n2_snap) {
        match ef {
            Effect::PersistHardState {
                persist_id,
                term,
                voted_for,
            } => hs2 = Some((persist_id, term, voted_for)),
            Effect::PersistSnapshot { persist_id, .. } => sp2 = Some(persist_id),
            _ => {}
        }
    }
    if let Some((pid, term, voted_for)) = hs2 {
        let _ = step(
            &mut n2,
            Input::PersistAck {
                persist_id: pid,
                kind: PersistAckKind::HardState { term, voted_for },
                now: ClockInterval::exact(29),
            },
        );
    }
    let fx_n2_done = step(
        &mut n2,
        Input::PersistAck {
            persist_id: sp2.expect("n2 must persist snapshot"),
            kind: PersistAckKind::Snapshot { anchor_index: 7 },
            now: ClockInterval::exact(30),
        },
    );
    assert!(!n2.volatile.removal_latch);
    assert_eq!(n2.persisted.log.anchor.index, 7);
    let resp7 = fx_vec(&fx_n2_done)
        .into_iter()
        .find_map(|e| match e {
            Effect::NetSendControl {
                to: 1,
                msg: msg @ NetMsg::AppendResp { .. },
            } => Some(msg),
            _ => None,
        })
        .expect("n2 must ack InstallSnapshot@7");
    let _ = step(
        &mut l1,
        Input::NetRecv {
            from: 2,
            msg: resp7,
            now: ClockInterval::exact(31),
        },
    );

    // 5. Promote learner 2 -> voter `{1, 2}`: succeeds and commits cleanly on `{1, 2}`!
    let fx_promo = step(
        &mut l1,
        Input::ProposeReconfig {
            target_voters: v12,
            target_learners: NodeSet::EMPTY,
            now: ClockInterval::exact(32),
        },
    );
    let (pid8, e8) = fx_vec(&fx_promo)
        .into_iter()
        .find_map(|e| match e {
            Effect::PersistWalEntry {
                persist_id, entry, ..
            } if entry.index == 8 => Some((persist_id, entry)),
            _ => None,
        })
        .expect("promotion EnterJoint@8 must succeed once learner 2 is in anchor.membership!");
    let _ = step(
        &mut l1,
        Input::PersistAck {
            persist_id: pid8,
            kind: PersistAckKind::Wal {
                durable_index: 8,
                durable_term: 1,
            },
            now: ClockInterval::exact(33),
        },
    );
    // Replicate EnterJoint@8 to node 2 and deliver AppendResp -> commits on {1, 2} & emits LeaveJoint@9!
    let fx_n2_8 = step(
        &mut n2,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 1,
                prev_idx: 7,
                prev_term: 1,
                prev_hash: inst_anchor.entry_hash,
                entry: Some(e8),
                leader_commit: 7,
            },
            now: ClockInterval::exact(34),
        },
    );
    let pid8_n2 = fx_vec(&fx_n2_8)
        .into_iter()
        .find_map(|e| match e {
            Effect::PersistWalEntry { persist_id, .. } => Some(persist_id),
            _ => None,
        })
        .expect("n2 wal persist 8");
    let fx_n2_8_ack = step(
        &mut n2,
        Input::PersistAck {
            persist_id: pid8_n2,
            kind: PersistAckKind::Wal {
                durable_index: 8,
                durable_term: 1,
            },
            now: ClockInterval::exact(35),
        },
    );
    let resp8 = fx_vec(&fx_n2_8_ack)
        .into_iter()
        .find_map(|e| match e {
            Effect::NetSendControl {
                to: 1,
                msg: msg @ NetMsg::AppendResp { .. },
            } => Some(msg),
            _ => None,
        })
        .expect("n2 ack 8");
    let fx_l1_commit8 = step(
        &mut l1,
        Input::NetRecv {
            from: 2,
            msg: resp8,
            now: ClockInterval::exact(36),
        },
    );
    assert_eq!(l1.volatile.commit_index, 8);
    assert!(
        fx_vec(&fx_l1_commit8).iter().any(|e| matches!(
            e,
            Effect::PersistWalEntry { entry, .. }
                if entry.index == 9 && matches!(entry.kind, EntryKind::LeaveJoint(m) if m == Membership::simple(v12))
        )),
        "{{1}}->{{1,2}} promotion MUST commit EnterJoint@8 and auto-emit LeaveJoint@9!"
    );
}

// =============================================================================
// Mutant-Killing Suite B1 (#49): `DedupRing` (`is_empty`, `get`, `from_parts`,
// `snapshot_upto` on empty, partial, and wrapped full rings), `crash_recover`
// dual-non-empty wrapped merge, and `PersistAckKind::Snapshot` `anchor < applied`
// chronological merge.
// =============================================================================
#[test]
fn mutants_dedup_ring_snapshot_upto_and_crash_recover_dual_merge() {
    let mut ring = DedupRing::new();
    assert!(ring.is_empty());
    assert_eq!(ring.get(0), None);
    assert_eq!(ring.snapshot_upto(100), DedupRing::new());

    // Non-wrapped boundary checks (`applied_index` <= upto vs > upto)
    ring.record(10, 1, 5);
    ring.record(10, 2, 10);
    ring.record(10, 3, 15);
    ring.record(10, 4, 20);
    assert!(!ring.is_empty());
    assert_eq!(ring.get(0).map(|e| e.applied_index), Some(5));
    assert_eq!(ring.get(3).map(|e| e.applied_index), Some(20));
    assert_eq!(ring.get(4), None);

    let snap_10 = ring.snapshot_upto(10);
    assert_eq!(snap_10.len(), 2);
    assert_eq!(snap_10.cursor(), 2);
    assert_eq!(snap_10.lookup(10, 1), Some(5));
    assert_eq!(snap_10.lookup(10, 2), Some(10));
    assert_eq!(snap_10.lookup(10, 3), None);
    assert_eq!(snap_10.lookup(10, 4), None);
    assert_eq!(ring.snapshot_upto(0).len(), 0);
    assert_eq!(ring.snapshot_upto(20).len(), 4);

    // `from_parts` MUST canonicalize inactive tail slots `[len..MAX_DEDUP_ENTRIES]` to ZERO!
    let mut dirty = [DedupEntry {
        client_id: 999,
        seq_no: 999,
        applied_index: 999,
    }; MAX_DEDUP_ENTRIES];
    dirty[0] = DedupEntry {
        client_id: 1,
        seq_no: 1,
        applied_index: 1,
    };
    let clean = DedupRing::from_parts(dirty, 1, 1).expect("valid parts");
    assert_eq!(clean.entries()[1], DedupEntry::ZERO);
    assert_eq!(clean.entries()[MAX_DEDUP_ENTRIES - 1], DedupEntry::ZERO);

    // Wrapped full ring (70 entries -> len=64, cursor=6, holds applied_index 7..=70)
    let mut wrapped = DedupRing::new();
    for i in 1..=70u64 {
        wrapped.record(1, i, i);
    }
    assert_eq!(wrapped.len(), MAX_DEDUP_ENTRIES);
    assert_eq!(wrapped.cursor(), 6);
    let snap_wrap = wrapped.snapshot_upto(20);
    assert_eq!(snap_wrap.len(), 14);
    assert_eq!(snap_wrap.cursor(), 14);
    assert_eq!(snap_wrap.get(0).map(|e| e.applied_index), Some(7));
    assert_eq!(snap_wrap.get(13).map(|e| e.applied_index), Some(20));
    assert_eq!(snap_wrap.lookup(1, 6), None);
    assert_eq!(snap_wrap.lookup(1, 21), None);
    let snap_all = wrapped.snapshot_upto(70);
    assert_eq!(snap_all.len(), MAX_DEDUP_ENTRIES);
    assert_eq!(snap_all.get(0).map(|e| e.applied_index), Some(7));
    assert_eq!(snap_all.get(63).map(|e| e.applied_index), Some(70));

    // `crash_recover` MUST initialize dedup strictly from `anchor.dedup_ring` so stale
    // post-anchor `persisted.dedup` records never evict anchored ops before WAL replay!
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let mut persisted = PersistedState::bootstrap(voters);
    let mut anchor_ring = DedupRing::new();
    for i in 1..=64u64 {
        anchor_ring.record(1, i, i);
    }
    let anchor64 = SnapshotAnchor {
        index: 64,
        term: 1,
        entry_hash: 0x6464,
        parent_hash: 0x6363,
        state_checksum: 0,
        last_included_ts: ClockInterval::exact(74),
        max_compacted_ts_latest: 74,
        membership: Membership::simple(voters),
        dedup_ring: anchor_ring,
    };
    persisted.term = 1;
    persisted.log = unanime_kernel::LogWindow::new(anchor64);
    let retry65 = make_entry(65, 1, anchor64.entry_hash, 1, 1);
    let fresh66 = make_entry(66, 1, retry65.entry_hash, 1, 65);
    persisted.log.push_new(retry65, 75).unwrap();
    persisted.log.push_new(fresh66, 76).unwrap();
    let mut stale_mem_ring = anchor_ring;
    stale_mem_ring.record(1, 65, 66); // would evict (1, 1) if merged before replay!
    persisted.dedup = stale_mem_ring;
    let mut recovered = crash_recover(
        cfg_for(1, ClockMode::BoundedUncertainty),
        persisted,
        ClockInterval::exact(80),
    );
    assert_eq!(recovered.volatile.dedup, anchor_ring);
    assert_eq!(recovered.persisted.dedup, anchor_ring);
    assert_eq!(recovered.volatile.dedup.lookup(1, 1), Some(1));
    recovered.volatile.commit_index = 66;
    let fx_replay = step(
        &mut recovered,
        Input::Tick {
            now: ClockInterval::exact(81),
            retry_jitter: 0,
        },
    );
    let applied_replay: Vec<(u64, bool)> = fx_vec(&fx_replay)
        .into_iter()
        .filter_map(|e| match e {
            Effect::ApplyCommitted {
                entry,
                is_duplicate,
            } => Some((entry.index, is_duplicate)),
            _ => None,
        })
        .collect();
    assert_eq!(
        applied_replay,
        vec![(65, true), (66, false)],
        "retry at 65 MUST remain deduplicated against anchor64 even when entry 66 was recorded prior to crash!"
    );

    // `PersistAckKind::Snapshot` with `new_anchor.index < prev_applied` (merges wrapped volatile dedup!)
    let mut p_f2 = PersistedState::bootstrap(voters);
    p_f2.term = 1;
    let mut prev_h = 0u128;
    for i in 1..=12u64 {
        let e = make_entry(i, 1, prev_h, 2, i);
        prev_h = e.entry_hash;
        p_f2.log.push_new(e, 10 + i).unwrap();
    }
    let mut f2 = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        p_f2,
        ClockInterval::exact(30),
    );
    f2.volatile.commit_index = 12;
    f2.volatile.applied_index = 12;
    // Fill volatile dedup past 64 entries so it is wrapped with newer entries > 5!
    let mut vol_d = DedupRing::new();
    for k in 1..=68u64 {
        vol_d.record(2, k, if k <= 5 { k } else { 12 });
    }
    f2.volatile.dedup = vol_d;
    f2.persisted.dedup = vol_d;
    // Verify `build_local_snapshot_anchor(5)` calls `snapshot_upto(5)` (excluding applied=12 entries!).
    let a5 = build_local_snapshot_anchor(&f2, 5).expect("anchor at 5");
    assert_eq!(a5.dedup_ring.lookup(2, 5), Some(5));
    assert_eq!(
        a5.dedup_ring.lookup(2, 68),
        None,
        "build_local_snapshot_anchor(5) MUST filter out entries with applied_index > 5!"
    );
    // Mark committed slot 4 faulty (with known metadata) so leader's `InstallSnapshot(anchor=5)`
    // is accepted even while `applied_index == 12` (Bug 3a/3b), exercising the exact
    // `new_anchor.index < prev_applied` chronological dedup merge path!
    f2.persisted.log.mark_faulty(4);
    f2.volatile.vol_log.mark_faulty(4);
    let mut old_snap_d = DedupRing::new();
    old_snap_d.record(9, 1, 3);
    let fx_inst = step(
        &mut f2,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::InstallSnapshot {
                term: 1,
                anchor: SnapshotAnchor {
                    dedup_ring: old_snap_d,
                    ..a5
                },
            },
            now: ClockInterval::exact(49),
        },
    );
    let snap_pid = fx_vec(&fx_inst)
        .into_iter()
        .find_map(|e| match e {
            Effect::PersistSnapshot { persist_id, .. } => Some(persist_id),
            _ => None,
        })
        .expect("follower must accept compatible repair InstallSnapshot@5");
    let _ = step(
        &mut f2,
        Input::PersistAck {
            persist_id: snap_pid,
            kind: PersistAckKind::Snapshot { anchor_index: 5 },
            now: ClockInterval::exact(50),
        },
    );
    // Newest wrapped volatile dedup entries MUST survive chronological merge!
    assert_eq!(f2.volatile.dedup.lookup(2, 68), Some(12));
    assert_eq!(f2.volatile.dedup.lookup(2, 60), Some(12));
}

// =============================================================================
// Mutant-Killing Suite B2 (#49): `LogWindow::max_term_from`,
// `LogWindow::has_unknown_header_upto`, `snapshot_compatible_with_suffix`
// faulty-`next_idx` branches, `install_snapshot` canonical tail zeroing, and
// `CtrlRepairResp::Nack` `min_term` boundaries.
// =============================================================================
#[test]
fn mutants_log_window_max_term_from_has_unknown_header_upto_and_snapshot_compat() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let anchor0 = PersistedState::bootstrap(voters).log.anchor;

    // 1. `max_term_from`: multi-entry max, boundary offsets, middle unknown vs unbounded tail unknown
    let mut lw = unanime_kernel::LogWindow::new(anchor0);
    let e1 = make_entry(1, 2, 0, 1, 1);
    let e2 = make_entry(2, 5, e1.entry_hash, 1, 2);
    let e3 = make_entry(3, 3, e2.entry_hash, 1, 3);
    lw.push_new(e1, 10).unwrap();
    lw.push_new(e2, 11).unwrap();
    lw.push_new(e3, 12).unwrap();
    assert_eq!(lw.max_term_from(1), (5, false));
    assert_eq!(lw.max_term_from(2), (5, false));
    assert_eq!(lw.max_term_from(3), (3, false));
    assert_eq!(lw.max_term_from(4), (0, false));

    let mut lw_unk = unanime_kernel::LogWindow::new(anchor0);
    let ph2 = EntryMeta {
        index: 2,
        term: 0,
        parent_hash: e1.entry_hash,
        entry_hash: 0,
        ..EntryMeta::ZERO
    };
    lw_unk.push_new(e1, 10).unwrap();
    lw_unk.push_new(ph2, 11).unwrap();
    lw_unk.mark_faulty(2);
    assert_eq!(lw_unk.max_term_from(1), (2, true));
    assert_eq!(lw_unk.max_term_from(2), (0, true));
    let e3_t4 = make_entry(3, 4, 0xAAAA, 1, 3);
    lw_unk.push_new(e3_t4, 12).unwrap();
    // The next slot does not bound the unknown one: it may be stale.
    assert_eq!(lw_unk.max_term_from(2), (4, true));

    // 2. `has_unknown_header_upto`: intact vs known faulty vs unknown-term vs unknown-hash vs above upto
    let mut lw_h = unanime_kernel::LogWindow::new(anchor0);
    let known_f1 = make_entry(1, 2, 0, 1, 1);
    let unk_term_2 = EntryMeta {
        index: 2,
        term: 0,
        parent_hash: known_f1.entry_hash,
        entry_hash: 0xBEEF,
        ..EntryMeta::ZERO
    };
    let unk_hash_3 = EntryMeta {
        index: 3,
        term: 2,
        parent_hash: 0xBEEF,
        entry_hash: 0,
        ..EntryMeta::ZERO
    };
    lw_h.push_new(known_f1, 10).unwrap();
    lw_h.mark_faulty(1);
    lw_h.push_new(unk_term_2, 11).unwrap();
    lw_h.mark_faulty(2);
    lw_h.push_new(unk_hash_3, 12).unwrap();
    lw_h.mark_faulty(3);
    assert!(!lw_h.has_unknown_header_upto(0));
    assert!(!lw_h.has_unknown_header_upto(1));
    assert!(lw_h.has_unknown_header_upto(2));
    assert!(lw_h.has_unknown_header_upto(3));
    // Verify unknown-hash alone (with term != 0) triggers true too:
    let mut lw_h2 = unanime_kernel::LogWindow::new(anchor0);
    let e2_h2 = make_entry(2, 2, known_f1.entry_hash, 1, 2);
    let unk_hash_3b = EntryMeta {
        index: 3,
        term: 2,
        parent_hash: e2_h2.entry_hash,
        entry_hash: 0,
        ..EntryMeta::ZERO
    };
    lw_h2.push_new(known_f1, 10).unwrap();
    lw_h2.push_new(e2_h2, 11).unwrap();
    lw_h2.push_new(unk_hash_3b, 12).unwrap();
    lw_h2.mark_faulty(3);
    assert!(!lw_h2.has_unknown_header_upto(2));
    assert!(lw_h2.has_unknown_header_upto(3));

    // 3. `snapshot_compatible_with_suffix` faulty `next_idx` branches
    let snap1 = SnapshotAnchor {
        index: 1,
        term: 2,
        entry_hash: known_f1.entry_hash,
        parent_hash: 0,
        state_checksum: 0x1111,
        last_included_ts: known_f1.ts,
        max_compacted_ts_latest: known_f1.ts.latest,
        membership: Membership::simple(voters),
        dedup_ring: DedupRing::new(),
    };
    let check_next = |next_e: EntryMeta| -> bool {
        let mut w = unanime_kernel::LogWindow::new(anchor0);
        w.push_new(known_f1, 10).unwrap();
        w.mark_faulty(1);
        w.push_new(next_e, 11).unwrap();
        w.mark_faulty(2);
        w.snapshot_compatible_with_suffix(&snap1)
    };
    assert!(check_next(EntryMeta {
        index: 2,
        term: 0,
        parent_hash: 0,
        entry_hash: 0,
        ..EntryMeta::ZERO
    }));
    assert!(check_next(EntryMeta {
        index: 2,
        term: 2,
        parent_hash: snap1.entry_hash,
        entry_hash: 0x1234,
        ..EntryMeta::ZERO
    }));
    assert!(!check_next(EntryMeta {
        index: 2,
        term: 1,
        parent_hash: snap1.entry_hash,
        entry_hash: 0x1234,
        ..EntryMeta::ZERO
    }));
    assert!(!check_next(EntryMeta {
        index: 2,
        term: 2,
        parent_hash: snap1.entry_hash ^ 1,
        entry_hash: 0x1234,
        ..EntryMeta::ZERO
    }));

    // 4. `install_snapshot` canonical tail zeroing + full 64-entry window compaction!
    let mut full = unanime_kernel::LogWindow::new(anchor0);
    let mut ph = 0u128;
    let mut all64 = Vec::new();
    for i in 1..=(MAX_LOG_WINDOW as u64) {
        let e = make_entry(i, 1, ph, 1, i);
        ph = e.entry_hash;
        full.push_new(e, 100 + i).unwrap();
        all64.push(e);
    }
    let a60 = SnapshotAnchor {
        index: 60,
        term: 1,
        entry_hash: all64[59].entry_hash,
        parent_hash: all64[59].parent_hash,
        state_checksum: 0x6060,
        last_included_ts: all64[59].ts,
        max_compacted_ts_latest: all64[59].ts.latest,
        membership: Membership::simple(voters),
        dedup_ring: DedupRing::new(),
    };
    full.install_snapshot(a60, 0);
    assert_eq!(
        full.local_ts_of(60),
        Some(160),
        "live local compaction MUST preserve Mode B local_ts at anchor.index"
    );
    assert_eq!(full.local_ts_of(61), Some(161));
    assert_eq!(full.local_ts_of(64), Some(164));
    let mut fresh = unanime_kernel::LogWindow::new(a60);
    for e in &all64[60..] {
        fresh.push_new(*e, 100 + e.index).unwrap();
    }
    // Reboot invalidates `anchor_local_ts` and stamps surviving window slots (0..len),
    // leaving tail slots `len..MAX_LOG_WINDOW` untouched so canonical tail zeroing is verified.
    full.stamp_reboot_local_ts(160);
    fresh.stamp_reboot_local_ts(160);
    assert_eq!(full.local_ts_of(60), None);
    assert_eq!(
        full, fresh,
        "install_snapshot MUST zero compacted tail slots canonically to match fresh LogWindow!"
    );

    // 5. `CtrlRepairResp::Nack` `min_term` boundary: `term == max_t` MUST NOT truncate, `max_t + 1` DOES!
    let mut p = PersistedState::bootstrap(voters);
    p.term = 2;
    let f1 = make_entry(1, 2, 0, 1, 1);
    let f2 = make_entry(2, 4, f1.entry_hash, 1, 2);
    p.log.push_new(f1, 10).unwrap();
    p.log.mark_faulty(1);
    p.log.push_new(f2, 11).unwrap();
    let mut node = crash_recover(
        cfg_for(1, ClockMode::BoundedUncertainty),
        p,
        ClockInterval::exact(20),
    );
    assert_eq!(node.volatile.role, Role::RecoveringHead);
    // Nacks at term == 4 (== max_t) from peers 2 & 3 MUST be ignored!
    for peer in [2u16, 3] {
        let _ = step(
            &mut node,
            Input::NetRecv {
                from: peer,
                msg: NetMsg::CtrlRepairResp {
                    term: 4,
                    index: 1,
                    status: CtrlSlotStatus::Nack,
                },
                now: ClockInterval::exact(21),
            },
        );
    }
    assert_eq!(
        node.persisted.log.last_index(),
        2,
        "CtrlRepairResp::Nack at term == max_t MUST NOT truncate!"
    );
    // Nacks at term == 5 (> max_t == 4) from peers 2 & 3 reach quorum_nack_prepare and truncate!
    for peer in [2u16, 3] {
        let _ = step(
            &mut node,
            Input::NetRecv {
                from: peer,
                msg: NetMsg::CtrlRepairResp {
                    term: 5,
                    index: 1,
                    status: CtrlSlotStatus::Nack,
                },
                now: ClockInterval::exact(22),
            },
        );
    }
    assert_eq!(node.persisted.log.last_index(), 0);
    assert_eq!(node.volatile.role, Role::Follower);
}

// =============================================================================
// Mutant-Killing Suite B3 (#49): Mode B `can_commit_under_lease_guard` negative
// deferral test (`machine.rs:3282` / `< -> <=`), `MAX_PENDING_WAL` backpressure,
// `drop_pending_sends_exact`, and `clear_pending_sends`.
// =============================================================================
#[test]
fn mutants_lease_guard_mode_b_blocks_commit_and_pending_queue_hygiene() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);

    // 1. Mode B `can_commit_under_lease_guard`: prior-term entry at local_ts=100,
    //    wait = lease_delta(20) + drift_epsilon(2) = 22 -> boundary = 122!
    //    Commit MUST stay blocked at now=121 AND exact boundary now=122, then advance at 123!
    let mut lb = make_leader(1, voters, 2, ClockMode::LocalMonotonic);
    let e1_t1 = make_entry(1, 1, 0, 1, 1);
    let e2_t2 = make_entry(2, 2, e1_t1.entry_hash, 1, 2);
    lb.persisted.log.push_new(e1_t1, 100).unwrap();
    lb.persisted.log.push_new(e2_t2, 105).unwrap();
    lb.volatile.vol_log = lb.persisted.log;
    lb.volatile.peers[0].match_index = 2;
    lb.volatile.peers[0].last_ack_tick = 110;
    lb.volatile.peers[1].match_index = 2;
    lb.volatile.peers[1].last_ack_tick = 110;

    for t in [121u64, 122] {
        let _ = step(
            &mut lb,
            Input::Tick {
                now: ClockInterval::exact(t),
                retry_jitter: 0,
            },
        );
        assert_eq!(
            lb.volatile.commit_index, 0,
            "Mode B LeaseGuard MUST block commit at now={t} <= max_local(100)+wait(22)!"
        );
    }
    let _ = step(
        &mut lb,
        Input::Tick {
            now: ClockInterval::exact(123),
            retry_jitter: 0,
        },
    );
    assert_eq!(
        lb.volatile.commit_index, 2,
        "Mode B LeaseGuard MUST allow commit once now(123) > 122!"
    );

    // 2. `MAX_PENDING_WAL` backpressure + `flush_pending_wal_writes` full-16 drain!
    let mut f = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        PersistedState::bootstrap(voters),
        ClockInterval::exact(10),
    );
    let mut prev_h = 0u128;
    let mut hs_pid = 0u64;
    for i in 1..=(unanime_kernel::MAX_PENDING_WAL as u64) {
        let e = make_entry(i, 2, prev_h, 1, i);
        let fx = step(
            &mut f,
            Input::NetRecv {
                from: 1,
                msg: NetMsg::AppendReq {
                    term: 2,
                    prev_idx: i - 1,
                    prev_term: if i == 1 { 0 } else { 2 },
                    prev_hash: prev_h,
                    entry: Some(e),
                    leader_commit: 0,
                },
                now: ClockInterval::exact(10 + i),
            },
        );
        for ef in fx_vec(&fx) {
            if let Effect::PersistHardState { persist_id, .. } = ef {
                hs_pid = persist_id;
            }
            assert!(
                !matches!(ef, Effect::PersistWalEntry { .. }),
                "Rule P5: WAL write MUST stay deferred before HardState(term=2) persists!"
            );
        }
        prev_h = e.entry_hash;
    }
    assert_eq!(
        f.volatile.pending_wal_writes_len(),
        unanime_kernel::MAX_PENDING_WAL
    );
    // 17th entry while HardState is still in flight MUST trigger backpressure rejection (success=false)!
    let e17 = make_entry(17, 2, prev_h, 1, 17);
    let _fx17 = step(
        &mut f,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 2,
                prev_idx: 16,
                prev_term: 2,
                prev_hash: prev_h,
                entry: Some(e17),
                leader_commit: 0,
            },
            now: ClockInterval::exact(30),
        },
    );
    assert_eq!(
        f.volatile.pending_wal_writes_len(),
        unanime_kernel::MAX_PENDING_WAL
    );
    assert_eq!(
        f.volatile.vol_log.last_index(),
        unanime_kernel::MAX_PENDING_WAL as u64,
        "MAX_PENDING_WAL backpressure MUST NOT append 17th entry into vol_log!"
    );
    // PersistAck(HardState { term: 2 }) flushes all 16 deferred WAL entries cleanly!
    let fx_hs = step(
        &mut f,
        Input::PersistAck {
            persist_id: hs_pid,
            kind: PersistAckKind::HardState {
                term: 2,
                voted_for: 0,
            },
            now: ClockInterval::exact(31),
        },
    );
    assert_eq!(f.volatile.pending_wal_writes_len(), 0);
    let flushed_wal: Vec<u64> = fx_vec(&fx_hs)
        .into_iter()
        .filter_map(|e| match e {
            Effect::PersistWalEntry { entry, .. } => Some(entry.index),
            _ => None,
        })
        .collect();
    assert_eq!(flushed_wal, (1..=16u64).collect::<Vec<_>>());

    // Also kill `< -> <=` on `state.persisted.term < e.term`: with `persisted.term == 2` and 16
    // deferred term-3 entries filling `pending_wal_writes`, a term-3 AppendReq carrying a term-2
    // conflict entry at index 1 (`e.term == 2 == persisted.term`) MUST NOT hit backpressure and
    // MUST emit `Effect::PersistWalEntry` immediately (Rule P5 already satisfied)!
    let mut f_eq = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        {
            let mut p = PersistedState::bootstrap(voters);
            p.term = 2;
            p
        },
        ClockInterval::exact(10),
    );
    let mut ph_eq = 0u128;
    for i in 1..=(unanime_kernel::MAX_PENDING_WAL as u64) {
        let e = make_entry(i, 3, ph_eq, 1, i);
        let _ = step(
            &mut f_eq,
            Input::NetRecv {
                from: 1,
                msg: NetMsg::AppendReq {
                    term: 3,
                    prev_idx: i - 1,
                    prev_term: if i == 1 { 0 } else { 3 },
                    prev_hash: ph_eq,
                    entry: Some(e),
                    leader_commit: 0,
                },
                now: ClockInterval::exact(10 + i),
            },
        );
        ph_eq = e.entry_hash;
    }
    assert_eq!(
        f_eq.volatile.pending_wal_writes_len(),
        unanime_kernel::MAX_PENDING_WAL
    );
    let e1_t2_eq = make_entry(1, 2, 0, 9, 1);
    let fx_eq = step(
        &mut f_eq,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 3,
                prev_idx: 0,
                prev_term: 0,
                prev_hash: 0,
                entry: Some(e1_t2_eq),
                leader_commit: 0,
            },
            now: ClockInterval::exact(40),
        },
    );
    assert!(
        fx_vec(&fx_eq)
            .iter()
            .any(|e| matches!(e, Effect::PersistWalEntry { entry, .. } if entry.index == 1 && entry.term == 2)),
        "entry with e.term == persisted.term MUST bypass MAX_PENDING_WAL backpressure and persist immediately!"
    );

    // 3. `drop_pending_sends_exact` (stale WAL ack drops ONLY matching pid while preserving others!)
    //    and `clear_pending_sends` (higher-term step-down clears remaining pending sends cleanly!).
    let mut f2 = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        PersistedState::bootstrap(voters),
        ClockInterval::exact(10),
    );
    f2.persisted.term = 2;
    f2.volatile.staged_term = 2;
    let ea = make_entry(1, 2, 0, 1, 1);
    let eb = make_entry(2, 2, ea.entry_hash, 1, 2);
    let fxa = step(
        &mut f2,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 2,
                prev_idx: 0,
                prev_term: 0,
                prev_hash: 0,
                entry: Some(ea),
                leader_commit: 0,
            },
            now: ClockInterval::exact(11),
        },
    );
    let pid_a = fx_vec(&fxa)
        .into_iter()
        .find_map(|e| match e {
            Effect::PersistWalEntry { persist_id, .. } => Some(persist_id),
            _ => None,
        })
        .unwrap();
    let fxb = step(
        &mut f2,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 2,
                prev_idx: 1,
                prev_term: 2,
                prev_hash: ea.entry_hash,
                entry: Some(eb),
                leader_commit: 0,
            },
            now: ClockInterval::exact(12),
        },
    );
    let pid_b = fx_vec(&fxb)
        .into_iter()
        .find_map(|e| match e {
            Effect::PersistWalEntry { persist_id, .. } => Some(persist_id),
            _ => None,
        })
        .unwrap();
    // Deliver STALE WAL ack for `pid_a` (wrong term=1 != staged entry term=2): MUST drop ONLY
    // `pid_a`'s pending send and keep `pid_b` intact at slot 0!
    let fx_stale = step(
        &mut f2,
        Input::PersistAck {
            persist_id: pid_a,
            kind: PersistAckKind::Wal {
                durable_index: 1,
                durable_term: 1,
            },
            now: ClockInterval::exact(13),
        },
    );
    assert!(fx_vec(&fx_stale).is_empty());
    // Re-delivering a valid WAL ack with `pid_a` MUST emit ZERO AppendResp (proving `pid_a`
    // was actually dropped by `drop_pending_sends_exact`), while `pid_b` MUST still flush!
    let fx_a_after = step(
        &mut f2,
        Input::PersistAck {
            persist_id: pid_a,
            kind: PersistAckKind::Wal {
                durable_index: 1,
                durable_term: 2,
            },
            now: ClockInterval::exact(13),
        },
    );
    assert!(
        !fx_vec(&fx_a_after).iter().any(|e| matches!(
            e,
            Effect::NetSendControl {
                msg: NetMsg::AppendResp { match_idx: 1, .. },
                ..
            }
        )),
        "drop_pending_sends_exact MUST have dropped pid_a's pending send!"
    );
    // Queue a third entry `ec` (index 3) so we can verify `pid_b` still flushes BEFORE step-down
    // AND `pid_c` is cleared by `clear_pending_sends` on step-down!
    let ec = make_entry(3, 2, eb.entry_hash, 1, 3);
    let fxc = step(
        &mut f2,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 2,
                prev_idx: 2,
                prev_term: 2,
                prev_hash: eb.entry_hash,
                entry: Some(ec),
                leader_commit: 0,
            },
            now: ClockInterval::exact(13),
        },
    );
    let pid_c = fx_vec(&fxc)
        .into_iter()
        .find_map(|e| match e {
            Effect::PersistWalEntry { persist_id, .. } => Some(persist_id),
            _ => None,
        })
        .unwrap();
    let fx_b_ok = step(
        &mut f2,
        Input::PersistAck {
            persist_id: pid_b,
            kind: PersistAckKind::Wal {
                durable_index: 2,
                durable_term: 2,
            },
            now: ClockInterval::exact(14),
        },
    );
    assert!(
        fx_vec(&fx_b_ok).iter().any(|e| matches!(
            e,
            Effect::NetSendControl {
                msg: NetMsg::AppendResp {
                    success: true,
                    match_idx: 2,
                    ..
                },
                ..
            }
        )),
        "drop_pending_sends_exact MUST preserve non-matching pid_b pending send!"
    );

    // Now advance term via higher-term AppendReq (term=3) -> `become_follower` calls
    // `clear_pending_sends` so stale term-2 `pid_c` send is cleared cleanly!
    let _ = step(
        &mut f2,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 3,
                prev_idx: 0,
                prev_term: 0,
                prev_hash: 0,
                entry: None,
                leader_commit: 0,
            },
            now: ClockInterval::exact(15),
        },
    );
    let fx_old_c = step(
        &mut f2,
        Input::PersistAck {
            persist_id: pid_c,
            kind: PersistAckKind::Wal {
                durable_index: 3,
                durable_term: 2,
            },
            now: ClockInterval::exact(16),
        },
    );
    assert!(
        !fx_vec(&fx_old_c).iter().any(|e| matches!(
            e,
            Effect::NetSendControl {
                msg: NetMsg::AppendResp { term: 2, .. },
                ..
            }
        )),
        "clear_pending_sends MUST clear old term-2 pending sends on term step-down!"
    );
}

#[test]
fn caught_up_learner_can_promote_after_compaction_before_its_addition() {
    let voters = NodeSet::EMPTY.insert(1);
    let learner = NodeSet::EMPTY.insert(2);
    let now = ClockInterval::exact(15);
    let mut leader = make_leader(1, voters, 1, ClockMode::BoundedUncertainty);
    let one = make_entry(1, 1, 0, 1, 1);
    leader.persisted.log.push_new(one, 11).unwrap();
    leader.volatile.vol_log = leader.persisted.log;
    leader.volatile.commit_index = 1;
    leader.volatile.applied_index = 1;
    leader.volatile.peers[0].match_index = 1;

    let mut joining = PersistedState::bootstrap_with_learners(voters, learner);
    joining.term = 1;
    joining.log.push_new(one, 11).unwrap();
    let mut follower = crash_recover(cfg_for(2, leader.cfg.clock_mode), joining, now);

    let mut replication = step(
        &mut leader,
        Input::ProposeReconfig {
            target_voters: voters,
            target_learners: learner,
            now,
        },
    );
    // Deliver EnterJoint and LeaveJoint to the learner and return their durable acknowledgments.
    for index in [2, 3] {
        let effects = fx_vec(&replication);
        let leader_pid = effects
            .iter()
            .find_map(|effect| match *effect {
                Effect::PersistWalEntry {
                    persist_id, entry, ..
                } if entry.index == index => Some(persist_id),
                _ => None,
            })
            .unwrap();
        let append = effects
            .iter()
            .find_map(|effect| match *effect {
                Effect::NetSendData {
                    to: 2,
                    msg:
                        msg @ NetMsg::AppendReq {
                            entry: Some(entry), ..
                        },
                } if entry.index == index => Some(msg),
                _ => None,
            })
            .unwrap();
        let wal_ack = |persist_id| Input::PersistAck {
            persist_id,
            kind: PersistAckKind::Wal {
                durable_index: index,
                durable_term: 1,
            },
            now,
        };
        replication = step(&mut leader, wal_ack(leader_pid));
        let remote = step(
            &mut follower,
            Input::NetRecv {
                from: 1,
                msg: append,
                now,
            },
        );
        let follower_pid = fx_vec(&remote)
            .into_iter()
            .find_map(|effect| match effect {
                Effect::PersistWalEntry {
                    persist_id, entry, ..
                } if entry.index == index => Some(persist_id),
                _ => None,
            })
            .unwrap();
        let remote = step(&mut follower, wal_ack(follower_pid));
        let response = fx_vec(&remote)
            .into_iter()
            .find_map(|effect| match effect {
                Effect::NetSendControl {
                    to: 1,
                    msg:
                        msg @ NetMsg::AppendResp {
                            success: true,
                            match_idx,
                            ..
                        },
                } if match_idx == index => Some(msg),
                _ => None,
            })
            .unwrap();
        step(
            &mut leader,
            Input::NetRecv {
                from: 2,
                msg: response,
                now,
            },
        );
    }
    assert_eq!(leader.volatile.applied_index, 3);
    assert_eq!(follower.persisted.log.last_index(), 3);
    assert_eq!(leader.volatile.peers[1].match_index, 3);

    step(
        &mut leader,
        Input::PersistAck {
            persist_id: 0,
            kind: PersistAckKind::Snapshot { anchor_index: 1 },
            now,
        },
    );
    assert_eq!(leader.persisted.log.anchor.index, 1);
    assert!(
        !leader
            .persisted
            .log
            .anchor
            .membership
            .all_members()
            .contains(2)
    );
    assert!(leader.volatile.peers[1].next_index > leader.persisted.log.anchor.index);

    let promote = Input::ProposeReconfig {
        target_voters: voters.union(learner),
        target_learners: NodeSet::EMPTY,
        now,
    };
    let tick = Input::Tick {
        now,
        retry_jitter: 0,
    };
    for (trigger, retry) in [(promote, tick), (tick, promote)] {
        let mut node = leader;
        let effects = fx_vec(&step(&mut node, trigger));
        if matches!(trigger, Input::ProposeReconfig { .. }) {
            assert!(effects.iter().any(|effect| matches!(
                effect,
                Effect::ProposeRejected {
                    reason: unanime_kernel::ProposeError::ConfigChangeBlocked,
                    ..
                }
            )));
        }
        let (persist_id, anchor) = effects
            .into_iter()
            .find_map(|effect| match effect {
                Effect::PersistSnapshot { persist_id, anchor } => Some((persist_id, anchor)),
                _ => None,
            })
            .expect("caught-up learner still needs an updated anchor");
        assert_eq!(anchor.index, 3);
        assert!(anchor.membership.learners.contains(2));
        let repeat = fx_vec(&step(&mut node, retry));
        assert!(
            !repeat
                .iter()
                .any(|effect| matches!(effect, Effect::PersistSnapshot { .. }))
        );

        step(
            &mut node,
            Input::PersistAck {
                persist_id,
                kind: PersistAckKind::Snapshot {
                    anchor_index: anchor.index,
                },
                now,
            },
        );
        let promoted = fx_vec(&step(&mut node, promote));
        assert!(promoted.iter().any(|effect| matches!(effect,
            Effect::PersistWalEntry {
                entry: EntryMeta { kind: EntryKind::EnterJoint(membership), .. },
                ..
            } if membership.voters_new == voters.union(learner) && !membership.learners.contains(2)
        )));
    }
}

#[test]
fn sim_cluster_crash_and_restart_after_checkpoint_64_never_double_executes_evicted_retry() {
    let mut c = SimCluster::new(
        3,
        0xDED0_6480,
        ClockMode::LocalMonotonic,
        SwarmConfig::calm_3az(),
        FaultMutants::default(),
    );
    c.run_ticks(60).expect("initial election");
    let leader = c
        .nodes
        .iter()
        .find(|n| n.state.volatile.role == Role::Leader)
        .map(|n| n.state.cfg.self_id)
        .expect("leader");

    for seq in 1..=32u64 {
        c.propose(leader, 1, seq, 1, u128::from(seq), 16)
            .expect("propose 1..=32");
        c.run_ticks(8).expect("commit 1..=32");
    }
    for id in [1u16, 2, 3] {
        let now = c.node_clock(id);
        let node = &mut c.nodes[(id - 1) as usize];
        let _ = step(
            &mut node.state,
            Input::PersistAck {
                persist_id: 0,
                kind: PersistAckKind::Snapshot { anchor_index: 32 },
                now,
            },
        );
    }

    for seq in 33..=64u64 {
        c.propose(leader, 1, seq, 1, u128::from(seq), 16)
            .expect("propose 33..=64");
        c.run_ticks(8).expect("commit 33..=64");
    }
    // Entry 65 retries (client 1, seq 10); entries 66..=80 evict seq 1..=15 from live dedup.
    c.propose(leader, 1, 10, 1, 10, 16)
        .expect("propose retry 65");
    c.run_ticks(8).expect("commit retry 65");
    for seq in 66..=80u64 {
        c.propose(leader, 1, seq, 1, u128::from(seq), 16)
            .expect("propose 66..=80");
        c.run_ticks(8).expect("commit 66..=80");
    }

    // Compact follower at entry 64 AFTER entries 65..=80 already applied & evicted seq 10.
    let follower = [1u16, 2, 3]
        .into_iter()
        .find(|&id| id != leader)
        .expect("follower");
    {
        let now = c.node_clock(follower);
        let node = &mut c.nodes[(follower - 1) as usize];
        assert_eq!(node.state.volatile.dedup.lookup(1, 10), None);
        let _ = step(
            &mut node.state,
            Input::PersistAck {
                persist_id: 0,
                kind: PersistAckKind::Snapshot { anchor_index: 64 },
                now,
            },
        );
        assert_eq!(
            node.state.persisted.log.anchor.dedup_ring.lookup(1, 10),
            Some(10)
        );
    }

    // Crash and restart the follower via SimCluster::crash_and_restart and replay 65..=80.
    c.crash_and_restart(follower);
    c.run_ticks(40)
        .expect("replay 65..=80 without double-apply");
    let node = &c.nodes[(follower - 1) as usize];
    assert_eq!(node.state.volatile.applied_index, 80);
    assert_eq!(
        node.executed_client_ops.get(&(1, 10)),
        Some(&10),
        "replayed retry at entry 65 must not double-execute (1, 10)"
    );
}

#[test]
fn audit_p0_1_ctrl_nack_epoch_reset_and_wal_ack_past_faulty_blocked() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let mut p = PersistedState::bootstrap(voters);
    p.term = 2;
    let e1 = make_entry(1, 1, 0, 1, 1);
    let e2 = make_entry(2, 1, e1.entry_hash, 1, 2);
    p.log.push_new(e1, 10).unwrap();
    p.log.mark_faulty(1);
    p.log.push_new(e2, 11).unwrap();
    let mut node = crash_recover(
        cfg_for(1, ClockMode::BoundedUncertainty),
        p,
        ClockInterval::exact(20),
    );
    assert_eq!(node.volatile.role, Role::RecoveringHead);

    // 1. Peer 2 sends NACK at term 2 (valid when min_term == 1 -> recorded in ctrl_query.nack_peers).
    let fx1 = fx_vec(&step(
        &mut node,
        Input::NetRecv {
            from: 2,
            msg: NetMsg::CtrlRepairResp {
                term: 2,
                index: 1,
                status: CtrlSlotStatus::Nack,
            },
            now: ClockInterval::exact(21),
        },
    ));
    assert!(
        fx1.is_empty(),
        "single NACK in 3-node cluster must not truncate"
    );

    // 2. Raise term of slot 2 to term 3 (simulating a higher-term entry above faulty slot 1).
    let e2_hi = make_entry(2, 3, e1.entry_hash, 1, 2);
    node.volatile.vol_log.truncate_tail_to(1);
    node.volatile.vol_log.push_new(e2_hi, 22).unwrap();
    node.persisted.term = 3;
    node.volatile.staged_term = 3;

    // 2a. PersistAck(Wal) at durable_index=2 while slot 1 is still .faulty MUST NOT advance persisted.log
    //     or flush any AppendResp(success: true, match_idx: 2)!
    let fx_wal = fx_vec(&step(
        &mut node,
        Input::PersistAck {
            persist_id: 99,
            kind: PersistAckKind::Wal {
                durable_index: 2,
                durable_term: 3,
            },
            now: ClockInterval::exact(23),
        },
    ));
    assert!(
        !fx_wal.iter().any(|e| matches!(
            e,
            Effect::NetSendControl {
                msg: NetMsg::AppendResp { success: true, .. },
                ..
            }
        )),
        "WAL ack past a .faulty predecessor must NEVER ack AppendResp(success: true)"
    );
    assert_eq!(
        node.persisted.log.get(2).map(|e| e.term),
        Some(1),
        "persisted.log must not promote slot 2 while slot 1 is still .faulty"
    );

    // 2b. Peer 3 sends NACK at term 4 (> new min_term=3). Because min_term rose from 1 to 3,
    //     Peer 2's stale term-2 NACK MUST have been cleared, so Peer 3 alone MUST NOT reach quorum!
    let _ = step(
        &mut node,
        Input::NetRecv {
            from: 3,
            msg: NetMsg::CtrlRepairResp {
                term: 4,
                index: 1,
                status: CtrlSlotStatus::Nack,
            },
            now: ClockInterval::exact(24),
        },
    );
    assert_eq!(
        node.volatile.vol_log.last_index(),
        2,
        "stale term-2 NACK must NOT combine with term-4 NACK after min_term rose to 3"
    );
    assert!(node.volatile.vol_log.is_faulty(1));
}

#[test]
fn audit_p0_2_duplicate_deferred_append_never_truncates_newer_suffix_and_p1_9_corrupt_drops_votes()
{
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let mut p = PersistedState::bootstrap(voters);
    p.term = 1;
    let e1_old = make_entry(1, 1, 0, 1, 1);
    p.log.push_new(e1_old, 10).unwrap();
    let mut follower = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        p,
        ClockInterval::exact(20),
    );

    // Conflicting term-2 batch: 1' then 2', then duplicate 1' while term-2 HardState is still pending!
    let e1_new = make_entry(1, 2, 0, 2, 1);
    let e2_new = make_entry(2, 2, e1_new.entry_hash, 2, 2);
    let fx_a = fx_vec(&step(
        &mut follower,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 2,
                prev_idx: 0,
                prev_term: 0,
                prev_hash: 0,
                entry: Some(e1_new),
                leader_commit: 0,
            },
            now: ClockInterval::exact(21),
        },
    ));
    let hs_pid = fx_a
        .iter()
        .find_map(|e| match *e {
            Effect::PersistHardState { persist_id, .. } => Some(persist_id),
            _ => None,
        })
        .expect("PersistHardState for term 2");
    assert_eq!(follower.volatile.pending_wal_writes_len(), 1);

    let _ = step(
        &mut follower,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 2,
                prev_idx: 1,
                prev_term: 2,
                prev_hash: e1_new.entry_hash,
                entry: Some(e2_new),
                leader_commit: 0,
            },
            now: ClockInterval::exact(22),
        },
    );
    assert_eq!(follower.volatile.pending_wal_writes_len(), 2);

    // Duplicate AppendReq for 1' arrives BEFORE HardState ack!
    let _ = step(
        &mut follower,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 2,
                prev_idx: 0,
                prev_term: 0,
                prev_hash: 0,
                entry: Some(e1_new),
                leader_commit: 0,
            },
            now: ClockInterval::exact(23),
        },
    );
    assert_eq!(
        follower.volatile.pending_wal_writes_len(),
        2,
        "duplicate deferred AppendReq(1') must coalesce instead of appending trailing truncate_suffix"
    );

    let fx_hs = fx_vec(&step(
        &mut follower,
        Input::PersistAck {
            persist_id: hs_pid,
            kind: PersistAckKind::HardState {
                term: 2,
                voted_for: 0,
            },
            now: ClockInterval::exact(24),
        },
    ));
    let wal_effects: Vec<(u64, bool)> = fx_hs
        .iter()
        .filter_map(|e| match *e {
            Effect::PersistWalEntry {
                entry,
                truncate_suffix,
                ..
            } => Some((entry.index, truncate_suffix)),
            _ => None,
        })
        .collect();
    assert_eq!(wal_effects, vec![(1, true), (2, false)]);

    // P1-9: LocalCorruptSlot while VoteResp is queued behind HardState MUST drop the queued VoteResp!
    // Advance past `detect_ticks` so CheckQuorum does not suppress the VoteReq before PersistHardState.
    let fx_vote = fx_vec(&step(
        &mut follower,
        Input::NetRecv {
            from: 3,
            msg: NetMsg::VoteReq {
                term: 5,
                last_log_term: 5,
                last_log_idx: 10,
                force_transfer: false,
            },
            now: ClockInterval::exact(100),
        },
    ));
    let vote_hs_pid = fx_vote
        .iter()
        .find_map(|e| match *e {
            Effect::PersistHardState { persist_id, .. } => Some(persist_id),
            _ => None,
        })
        .expect("PersistHardState for term 5 vote");
    let _ = step(
        &mut follower,
        Input::LocalCorruptSlot {
            index: 1,
            is_proven_torn_tail: false,
        },
    );
    assert_eq!(follower.volatile.role, Role::RecoveringHead);
    let fx_after = fx_vec(&step(
        &mut follower,
        Input::PersistAck {
            persist_id: vote_hs_pid,
            kind: PersistAckKind::HardState {
                term: 5,
                voted_for: 3,
            },
            now: ClockInterval::exact(101),
        },
    ));
    assert!(
        !fx_after.iter().any(|e| matches!(
            e,
            Effect::NetSendControl {
                msg: NetMsg::VoteResp { .. } | NetMsg::VoteReq { .. },
                ..
            }
        )),
        "RecoveringHead MUST NOT flush queued VoteResp/VoteReq after LocalCorruptSlot"
    );
}

#[test]
fn audit_p1_3_out_of_order_wal_ack_and_p1_8_no_pending_send_leak_and_end_lease_mode_a() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let mut p = PersistedState::bootstrap(voters);
    p.term = 2;
    let e1 = make_entry(1, 2, 0, 1, 1);
    let e2 = make_entry(2, 2, e1.entry_hash, 1, 2);
    let e3 = make_entry(3, 2, e2.entry_hash, 1, 3);
    p.log.push_new(e1, 10).unwrap();
    p.log.push_new(e2, 11).unwrap();
    p.log.push_new(e3, 12).unwrap();
    let mut node = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        p,
        ClockInterval::exact(20),
    );

    // P1-3: Out-of-order delayed WAL ack for index 1 MUST NOT truncate durable entries 2 & 3!
    let _ = step(
        &mut node,
        Input::PersistAck {
            persist_id: 777,
            kind: PersistAckKind::Wal {
                durable_index: 1,
                durable_term: 2,
            },
            now: ClockInterval::exact(21),
        },
    );
    assert_eq!(node.persisted.log.last_index(), 3);
    assert_eq!(node.persisted.log.get(2), Some(e2));
    assert_eq!(node.persisted.log.get(3), Some(e3));

    // P1-8: Repeated deferred WAL writes cancelled by higher-term step-down MUST NOT leak pending_sends!
    let mut cur_term = 3u64;
    for round in 0..40u64 {
        let e4 = make_entry(4, cur_term, e3.entry_hash, 1, 100 + round);
        let _ = step(
            &mut node,
            Input::NetRecv {
                from: 1,
                msg: NetMsg::AppendReq {
                    term: cur_term,
                    prev_idx: 3,
                    prev_term: 2,
                    prev_hash: e3.entry_hash,
                    entry: Some(e4),
                    leader_commit: 0,
                },
                now: ClockInterval::exact(30 + round * 2),
            },
        );
        cur_term += 1;
        // Higher-term heartbeat cancels the deferred WAL write before HardState acks.
        let _ = step(
            &mut node,
            Input::NetRecv {
                from: 3,
                msg: NetMsg::AppendReq {
                    term: cur_term,
                    prev_idx: 3,
                    prev_term: 2,
                    prev_hash: e3.entry_hash,
                    entry: None,
                    leader_commit: 0,
                },
                now: ClockInterval::exact(31 + round * 2),
            },
        );
        cur_term += 1;
    }
    assert_eq!(node.volatile.pending_wal_writes_len(), 0);
    // Final real vote still gets queued and flushed cleanly (pending_sends was NOT exhausted!).
    let fx_v = fx_vec(&step(
        &mut node,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::VoteReq {
                term: cur_term + 5,
                last_log_term: cur_term + 5,
                last_log_idx: 10,
                force_transfer: false,
            },
            now: ClockInterval::exact(200),
        },
    ));
    let hs_pid = fx_v
        .iter()
        .find_map(|e| match *e {
            Effect::PersistHardState { persist_id, .. } => Some(persist_id),
            _ => None,
        })
        .expect("PersistHardState for vote");
    let fx_flush = fx_vec(&step(
        &mut node,
        Input::PersistAck {
            persist_id: hs_pid,
            kind: PersistAckKind::HardState {
                term: cur_term + 5,
                voted_for: 1,
            },
            now: ClockInterval::exact(201),
        },
    ));
    assert!(
        fx_flush.iter().any(|e| matches!(
            e,
            Effect::NetSendControl {
                msg: NetMsg::VoteResp { granted: true, .. },
                ..
            }
        )),
        "pending_sends must not leak across 40 cancelled deferred WAL writes"
    );

    // Mode A EndLease inheritance fence: committed EndLease in term 1 MUST NOT grant inherited lease in term 2!
    let mut lp = PersistedState::bootstrap(voters);
    lp.term = 2;
    let end_lease = EntryMeta {
        index: 1,
        term: 1,
        parent_hash: 0,
        entry_hash: EntryMeta::compute_full_hash(
            1,
            1,
            0,
            0,
            0,
            ClockInterval::exact(100),
            0,
            0,
            0,
            EntryKind::EndLease,
        ),
        payload_digest: 0,
        payload_bytes: 0,
        ts: ClockInterval::exact(100),
        key_hint: 0,
        client_id: 0,
        seq_no: 0,
        kind: EntryKind::EndLease,
    };
    lp.log.push_new(end_lease, 100).unwrap();
    let mut leader = crash_recover(
        cfg_for(1, ClockMode::BoundedUncertainty),
        lp,
        ClockInterval::exact(105),
    );
    leader.volatile.role = Role::Leader;
    leader.volatile.current_leader = 1;
    leader.volatile.commit_index = 1;
    leader.volatile.end_lease_committed_term = 1;
    assert_eq!(
        authorize_read(&leader, 1, ClockInterval::exact(105)),
        ReadAuth::NoLease,
        "Mode A leader MUST NOT inherit a read lease from a committed EndLease entry/term"
    );

    // Removed replica rejects PreVoteReq and VoteReq.
    leader.volatile.removal_latch = true;
    let fx_pv = fx_vec(&step(
        &mut leader,
        Input::NetRecv {
            from: 2,
            msg: NetMsg::PreVoteReq {
                term: 10,
                last_log_term: 10,
                last_log_idx: 10,
                bypass_leader_stickiness: true,
            },
            now: ClockInterval::exact(110),
        },
    ));
    assert!(fx_pv.iter().any(|e| matches!(
        e,
        Effect::NetSendControl {
            msg: NetMsg::PreVoteResp { granted: false, .. },
            ..
        }
    )));
    let fx_vr = fx_vec(&step(
        &mut leader,
        Input::NetRecv {
            from: 2,
            msg: NetMsg::VoteReq {
                term: 10,
                last_log_term: 10,
                last_log_idx: 10,
                force_transfer: false,
            },
            now: ClockInterval::exact(111),
        },
    ));
    assert!(
        fx_vr.is_empty(),
        "removed replica MUST drop VoteReq silently without persisting or voting"
    );

    // Term u64::MAX exhaustion fails closed without panic or wrap!
    let mut max_p = PersistedState::bootstrap(voters);
    max_p.term = u64::MAX;
    let mut max_node = crash_recover(
        cfg_for(1, ClockMode::BoundedUncertainty),
        max_p,
        ClockInterval::exact(10),
    );
    let _ = step(
        &mut max_node,
        Input::Tick {
            now: ClockInterval::exact(10_000),
            retry_jitter: 0,
        },
    );
    assert_eq!(max_node.volatile.staged_term, u64::MAX);
    assert_eq!(max_node.volatile.role, Role::Follower);
}

#[test]
fn self_addressed_append_resp_ignored_inside_kernel() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let mut leader = crash_recover(
        cfg_for(1, ClockMode::BoundedUncertainty),
        PersistedState::bootstrap(voters),
        ClockInterval::exact(10),
    );
    leader.persisted.term = 1;
    leader.persisted.voted_for = 1;
    leader.volatile.staged_term = 1;
    leader.volatile.staged_voted_for = 1;
    leader.volatile.role = Role::Leader;
    // Stage an unpersisted entry in vol_log (persisted.log still empty, peers[0].match_index == 0).
    let e1 = make_entry(1, 1, 0, 1, 1);
    leader.volatile.vol_log.push_new(e1, 10).unwrap();
    leader.volatile.peers[0].match_index = 0;
    leader.volatile.peers[1].match_index = 1;
    leader.volatile.commit_index = 0;

    // A self-addressed AppendResp MUST be ignored inside the kernel itself (Rule P2 defense-in-depth),
    // preventing both self-match overwrite and premature commit of an unpersisted leader write.
    let fx_same = step(
        &mut leader,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendResp {
                term: 1,
                success: true,
                match_idx: 1,
                conflict_idx: 0,
                conflict_term: 0,
            },
            now: ClockInterval::exact(11),
        },
    );
    assert!(fx_vec(&fx_same).is_empty());
    assert_eq!(leader.volatile.peers[0].match_index, 0);
    assert_eq!(leader.volatile.commit_index, 0);
    assert_eq!(leader.volatile.role, Role::Leader);

    // Higher-term self-addressed AppendResp MUST also be ignored without stepping down.
    let fx_higher = step(
        &mut leader,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendResp {
                term: 99,
                success: false,
                match_idx: 0,
                conflict_idx: 0,
                conflict_term: 0,
            },
            now: ClockInterval::exact(12),
        },
    );
    assert!(fx_vec(&fx_higher).is_empty());
    assert_eq!(leader.volatile.role, Role::Leader);
    assert_eq!(leader.volatile.staged_term, 1);
}

#[test]
fn sync_persisted_log_detects_same_term_hash_divergence() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let e1_bad = make_entry(1, 2, 0, 1, 1);
    let e1_good = make_entry(1, 2, 0, 2, 1);
    assert_ne!(e1_bad.entry_hash, e1_good.entry_hash);
    let e2_good = make_entry(2, 2, e1_good.entry_hash, 2, 2);

    let mut persisted = PersistedState::bootstrap(voters);
    persisted.term = 2;
    persisted.log.push_new(e1_bad, 10).unwrap();

    let mut follower = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        persisted,
        ClockInterval::exact(10),
    );
    follower.volatile.staged_term = 2;
    follower.volatile.vol_log = PersistedState::bootstrap(voters).log;
    follower.volatile.vol_log.push_new(e1_good, 11).unwrap();
    follower.volatile.vol_log.push_new(e2_good, 12).unwrap();

    let _ = step(
        &mut follower,
        Input::PersistAck {
            persist_id: 1,
            kind: PersistAckKind::Wal {
                durable_index: 2,
                durable_term: 2,
            },
            now: ClockInterval::exact(13),
        },
    );
    assert_eq!(follower.persisted.log.last_index(), 2);
    assert_eq!(follower.persisted.log.hash_of(1), Some(e1_good.entry_hash));
    assert_eq!(follower.persisted.log.hash_of(2), Some(e2_good.entry_hash));
}

#[test]
fn log_window_u64_indices_above_u32_max_do_not_truncate() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let mut win = PersistedState::bootstrap(voters).log;
    let e1 = make_entry(1, 1, 0, 1, 1);
    let e2 = make_entry(2, 1, e1.entry_hash, 1, 2);
    win.push_new(e1, 10).unwrap();
    win.push_new(e2, 11).unwrap();

    // Indices whose `(index - anchor.index - 1)` wraps to `0` or `1` when truncated to 32-bit `usize`.
    let wrap_zero = (u32::MAX as u64) + 2; // diff == 1 << 32
    let wrap_one = (u32::MAX as u64) + 3; // diff == (1 << 32) + 1
    for probe in [wrap_zero, wrap_one, u64::MAX] {
        assert_eq!(win.get(probe), None);
        assert_eq!(win.term_of(probe), None);
        assert_eq!(win.hash_of(probe), None);
        assert_eq!(win.local_ts_of(probe), None);
        assert_eq!(win.ts_of(probe), None);
        assert!(!win.is_faulty(probe));
        assert!(!win.mark_faulty(probe));
        assert!(!win.clear_faulty(probe));
    }

    // `truncate_tail_to` with `new_last_index >= last_index()` (including 32-bit wrap boundaries)
    // MUST be a no-op.
    win.truncate_tail_to((u32::MAX as u64) + 1);
    win.truncate_tail_to(u64::MAX);
    assert_eq!(win.window_len(), 2);
    assert_eq!(win.get(1), Some(e1));
    assert_eq!(win.get(2), Some(e2));

    // `install_snapshot` with anchor distance >= 2^32 MUST cleanly discard the stale tail.
    let mut far_anchor = PersistedState::bootstrap(voters).log.anchor;
    far_anchor.index = (u32::MAX as u64) + 1;
    far_anchor.term = 5;
    far_anchor.entry_hash = 0xDEAD_BEEF;
    win.install_snapshot(far_anchor, 100);
    assert_eq!(win.anchor.index, (u32::MAX as u64) + 1);
    assert_eq!(win.window_len(), 0);
    assert_eq!(win.get((u32::MAX as u64) + 2), None);
}

/// Elects replica 1 in term 8 over `log`, commits nothing yet, and returns whether a
/// current-term entry held by replicas 1 and 2 commits at `now`.
fn commits_after_end_lease(log: &[EntryMeta], now: u64) -> bool {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let mut persisted = PersistedState::bootstrap(voters);
    persisted.term = log.last().unwrap().term;
    for &entry in log {
        persisted.log.push_new(entry, entry.ts.latest).unwrap();
    }
    let config = cfg_for(1, ClockMode::BoundedUncertainty);
    let mut s = crash_recover(config, persisted, ClockInterval::exact(now));
    let at = ClockInterval::exact(now);
    let last = log.last().unwrap().index;
    let handoff = NetMsg::TakeoverHandoff {
        term: s.persisted.term,
        target: 1,
        last_log_idx: last,
    };
    let recv =
        |s: &mut NodeState, from, msg| fx_vec(&step(s, Input::NetRecv { from, msg, now: at }));
    for effect in recv(&mut s, 2, handoff) {
        if let Effect::PersistHardState {
            persist_id,
            term,
            voted_for,
        } = effect
        {
            let kind = PersistAckKind::HardState { term, voted_for };
            step(
                &mut s,
                Input::PersistAck {
                    persist_id,
                    kind,
                    now: at,
                },
            );
        }
    }
    let term = s.volatile.staged_term;
    let vote = NetMsg::VoteResp {
        term,
        granted: true,
        voter_clock: 0,
    };
    recv(&mut s, 2, vote);
    assert_eq!((s.volatile.role, term), (Role::Leader, 8));
    // The group learned that the term 1 `EndLease` at index 2 committed.
    s.volatile.end_lease_committed_term = 1;

    let noop = Input::Propose {
        client_id: 0,
        seq_no: 0,
        key_hint: 0,
        payload_digest: 0,
        payload_bytes: 0,
        kind: EntryKind::NoOp,
        now: at,
    };
    for effect in fx_vec(&step(&mut s, noop)) {
        if let Effect::PersistWalEntry {
            persist_id, entry, ..
        } = effect
        {
            let kind = PersistAckKind::Wal {
                durable_index: entry.index,
                durable_term: entry.term,
            };
            step(
                &mut s,
                Input::PersistAck {
                    persist_id,
                    kind,
                    now: at,
                },
            );
        }
    }
    let ack = NetMsg::AppendResp {
        term,
        success: true,
        match_idx: last + 1,
        conflict_idx: 0,
        conflict_term: 0,
    };
    recv(&mut s, 2, ack);
    s.volatile.commit_index == last + 1
}

#[test]
fn end_lease_skips_the_wait_only_when_no_later_term_wrote_to_the_log() {
    let write = make_entry(1, 1, 0, 1, 1);
    let end = make_cfg_entry(2, 1, write.entry_hash, EntryKind::EndLease);
    // Entry timestamps are 10 + index and the lease lasts 20.
    assert!(commits_after_end_lease(&[write, end], 13));

    // Another leader wrote in term 3. It may hold a lease, so the wait applies again.
    let later = make_entry(3, 3, end.entry_hash, 1, 2);
    assert!(!commits_after_end_lease(&[write, end, later], 14));
    assert!(!commits_after_end_lease(&[write, end, later], 33));
    assert!(commits_after_end_lease(&[write, end, later], 34));
}

#[test]
fn end_lease_entry_never_names_a_single_key() {
    // A later leader treats key 0 as "all keys". With another hint it could inherit the
    // lease that this entry ends.
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let persisted = PersistedState::bootstrap(voters);
    let config = cfg_for(1, ClockMode::BoundedUncertainty);
    let now = ClockInterval::exact(13);
    let mut s = crash_recover(config, persisted, now);
    s.volatile.role = Role::Leader;
    s.volatile.current_leader = 1;
    let propose = Input::Propose {
        client_id: 0,
        seq_no: 0,
        key_hint: 99,
        payload_digest: 0,
        payload_bytes: 0,
        kind: EntryKind::EndLease,
        now,
    };
    step(&mut s, propose);
    let entry = s.volatile.vol_log.get(1).unwrap();
    assert_eq!((entry.kind, entry.key_hint), (EntryKind::EndLease, 0));
}

#[test]
fn leader_that_has_not_learned_of_end_lease_cannot_inherit_the_lease() {
    // Replica 1 leads term 2 and knows only that index 1 committed. Its successor may skip
    // the lease wait, so replica 1 must not serve any inherited read.
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let write = make_entry(1, 1, 0, 1, 1);
    let end = make_cfg_entry(2, 1, write.entry_hash, EntryKind::EndLease);
    let mut persisted = PersistedState::bootstrap(voters);
    persisted.term = 2;
    persisted.log.push_new(write, 11).unwrap();
    let config = cfg_for(1, ClockMode::BoundedUncertainty);
    let now = ClockInterval::exact(13);
    let lead = |persisted: PersistedState| {
        let mut s = crash_recover(config, persisted, now);
        s.volatile.role = Role::Leader;
        s.volatile.current_leader = 1;
        s.volatile.commit_index = 1;
        s
    };
    let inherits =
        |s: &NodeState, key| matches!(authorize_read(s, key, now), ReadAuth::LocalImmediate { .. });
    assert!(
        inherits(&lead(persisted), 1),
        "control: a plain lease is inherited"
    );

    persisted.log.push_new(end, 12).unwrap();
    let s = lead(persisted);
    for key in [0, 1, 7] {
        assert!(!inherits(&s, key), "key {key}");
    }
}

/// A leader with a slow disk applies older entries only after the group committed newer ones. An
/// old `EndLease` among them must not hide that its own `EndLease` committed: the planned
/// handover waits for that.
#[test]
fn applying_an_older_end_lease_does_not_hide_a_newer_one() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let old = make_cfg_entry(1, 1, 0, EntryKind::EndLease);
    let new = make_cfg_entry(2, 8, old.entry_hash, EntryKind::EndLease);
    let mut s = make_leader(1, voters, 8, ClockMode::BoundedUncertainty);
    s.persisted.log.push_new(old, 11).unwrap();
    s.volatile.vol_log.push_new(old, 11).unwrap();
    s.volatile.vol_log.push_new(new, 12).unwrap();
    let mut applied = Vec::new();
    for from in [2, 3] {
        let msg = NetMsg::AppendResp {
            term: 8,
            success: true,
            match_idx: 2,
            conflict_idx: 0,
            conflict_term: 0,
        };
        let now = ClockInterval::exact(34);
        let effects = fx_vec(&step(&mut s, Input::NetRecv { from, msg, now }));
        applied.extend(effects.iter().filter_map(|e| match e {
            Effect::ApplyCommitted { entry, .. } => Some(entry.index),
            _ => None,
        }));
    }
    assert_eq!((s.volatile.commit_index, applied), (2, vec![1]));
    assert_eq!(s.volatile.end_lease_committed_term, 8);
}

/// `AppendReq` of leader 3 in `term` with `entry`, which follows `prev`.
fn append_from_3(term: u64, prev: EntryMeta, entry: EntryMeta) -> Input {
    Input::NetRecv {
        from: 3,
        msg: NetMsg::AppendReq {
            term,
            prev_idx: prev.index,
            prev_term: prev.term,
            prev_hash: prev.entry_hash,
            entry: Some(entry),
            leader_commit: prev.index,
        },
        now: ClockInterval::exact(21),
    }
}

fn slots(log: &unanime_kernel::LogWindow) -> Vec<(u64, bool)> {
    (1..=log.last_index())
        .map(|i| (log.term_of(i).unwrap(), log.is_faulty(i)))
        .collect()
}

#[test]
fn a_replaced_entry_does_not_come_back_when_a_new_term_overtakes_the_write() {
    // Slot 2 holds x. The host takes the write that replaces x by y, so the disk can lose x.
    let e1 = make_entry(1, 1, 0, 1, 1);
    let x = make_entry(2, 1, e1.entry_hash, 1, 2);
    let after_x = make_entry(3, 1, x.entry_hash, 1, 3);
    let y = make_entry(2, 2, e1.entry_hash, 1, 4);
    let mut persisted = PersistedState::bootstrap(NodeSet::EMPTY.insert(1).insert(2).insert(3));
    persisted.term = 2;
    for e in [e1, x, after_x] {
        persisted.log.push_new(e, 10).unwrap();
    }
    let config = cfg_for(1, ClockMode::BoundedUncertainty);
    let mut s = crash_recover(config, persisted, ClockInterval::exact(20));
    let fx = fx_vec(&step(&mut s, append_from_3(2, e1, y)));
    let writes = fx.iter().filter_map(|effect| match effect {
        Effect::PersistWalEntry {
            persist_id, entry, ..
        } => Some((*persist_id, *entry)),
        _ => None,
    });
    let [(persist_id, entry)] = writes.collect::<Vec<_>>()[..] else {
        panic!("expected one WAL write, got {fx:?}");
    };
    assert_eq!(entry, y);
    begin_wal_write(&mut s, entry);
    assert_eq!(s.persisted.log.last_index(), 1);

    // A new term starts before the acknowledgement, and the log goes back to what is durable.
    let vote = Input::NetRecv {
        from: 3,
        msg: NetMsg::VoteReq {
            term: 6,
            last_log_idx: 2,
            last_log_term: 2,
            force_transfer: false,
        },
        now: ClockInterval::exact(70),
    };
    step(&mut s, vote);
    assert_eq!(s.volatile.staged_term, 6);
    assert_eq!(
        s.volatile.vol_log.last_index(),
        1,
        "x and its successor are gone"
    );
    let ack = Input::PersistAck {
        persist_id,
        kind: PersistAckKind::Wal {
            durable_index: 2,
            durable_term: 2,
        },
        now: ClockInterval::exact(71),
    };
    step(&mut s, ack);
    assert_ne!(s.persisted.log.get(2), Some(x));

    // Writing the same entry again replaces nothing.
    let mut same = crash_recover(config, persisted, ClockInterval::exact(20));
    begin_wal_write(&mut same, x);
    assert_eq!(same.persisted.log.last_index(), 3);
}

/// A follower on a host that stores and confirms every write at once, except for new terms.
struct Follower {
    state: NodeState,
    /// The entries that are intact on disk.
    disk: BTreeMap<u64, EntryMeta>,
    new_term: Option<Input>,
}

impl Follower {
    fn new(term: u64, log: &[EntryMeta]) -> Self {
        let mut persisted = PersistedState::bootstrap(NodeSet::EMPTY.insert(1).insert(2).insert(3));
        persisted.term = term;
        for &entry in log {
            persisted.log.push_new(entry, 10).unwrap();
        }
        let config = cfg_for(1, ClockMode::BoundedUncertainty);
        Self {
            state: crash_recover(config, persisted, ClockInterval::exact(20)),
            disk: log.iter().map(|e| (e.index, *e)).collect(),
            new_term: None,
        }
    }

    fn step(&mut self, input: Input) {
        let mut inputs = vec![input];
        while let Some(input) = inputs.pop() {
            for effect in fx_vec(&step(&mut self.state, input)) {
                let (persist_id, kind) = match effect {
                    Effect::PersistWalEntry {
                        persist_id,
                        entry,
                        truncate_suffix,
                    } => {
                        begin_wal_write(&mut self.state, entry);
                        if truncate_suffix {
                            self.disk.split_off(&entry.index);
                        }
                        self.disk.insert(entry.index, entry);
                        let kind = PersistAckKind::Wal {
                            durable_index: entry.index,
                            durable_term: entry.term,
                        };
                        (persist_id, kind)
                    }
                    Effect::PersistHardState {
                        persist_id,
                        term,
                        voted_for,
                    } => (persist_id, PersistAckKind::HardState { term, voted_for }),
                    _ => continue,
                };
                let ack = Input::PersistAck {
                    persist_id,
                    kind,
                    now: ClockInterval::exact(22),
                };
                if matches!(kind, PersistAckKind::HardState { .. }) {
                    self.new_term = Some(ack);
                } else {
                    inputs.insert(0, ack);
                }
            }
            let log = &self.state.persisted.log;
            for index in 1..=log.last_index() {
                let is_stored = self.disk.get(&index).copied() == log.get(index);
                assert!(
                    log.is_faulty(index) || is_stored,
                    "entry {index} is not on disk"
                );
            }
        }
    }

    fn damage(&mut self, index: u64) {
        self.disk.remove(&index);
        self.step(Input::LocalCorruptSlot {
            index,
            is_proven_torn_tail: false,
        });
    }

    fn store_new_term(&mut self) {
        let ack = self.new_term.take().unwrap();
        self.step(ack);
    }
}

/// Two entries of a new term arrive before the host has stored that term, so their writes wait. The
/// host finds an older entry damaged. The replica must not lose one of these writes and then count
/// the entry with the next one.
#[test]
fn damage_does_not_lose_a_write_that_waits_for_the_new_term() {
    let e1 = make_entry(1, 1, 0, 1, 1);
    let x2 = make_entry(2, 1, e1.entry_hash, 1, 2);
    let y2 = make_entry(2, 2, e1.entry_hash, 1, 3);
    let y3 = make_entry(3, 2, y2.entry_hash, 1, 4);
    let y4 = make_entry(4, 2, y3.entry_hash, 1, 5);
    for damaged in [2, 1] {
        let mut follower = Follower::new(1, &[e1, x2]);
        follower.step(append_from_3(2, e1, y2));
        follower.step(append_from_3(2, y2, y3));
        follower.damage(damaged);
        follower.store_new_term();
        if damaged == 1 {
            follower.step(Input::NetRecv {
                from: 3,
                msg: NetMsg::CtrlRepairResp {
                    term: 2,
                    index: 1,
                    status: CtrlSlotStatus::Present(e1),
                },
                now: ClockInterval::exact(22),
            });
            assert!(!follower.state.persisted.log.is_faulty(1));
        }
        follower.step(append_from_3(2, y3, y4));
        // The leader sends what the replica has not acknowledged again.
        follower.step(append_from_3(2, e1, y2));
        follower.step(append_from_3(2, y2, y3));
        follower.step(append_from_3(2, y3, y4));
        assert_eq!(follower.state.persisted.log.get(4), Some(y4));
        assert_eq!(follower.state.volatile.role, Role::Follower);
    }
}

/// More entries of a new term arrive than writes can wait for it.
#[test]
fn a_full_queue_of_waiting_writes_does_not_count_an_unwritten_entry() {
    let e1 = make_entry(1, 1, 0, 1, 1);
    let mut follower = Follower::new(1, &[e1]);
    let mut entries = vec![e1];
    for index in 2..=30 {
        let last = entries[entries.len() - 1];
        let entry = make_entry(index, 2, last.entry_hash, 1, index);
        follower.step(append_from_3(2, last, entry));
        entries.push(entry);
    }
    follower.store_new_term();
    for _ in 0..2 {
        for pair in entries.windows(2) {
            follower.step(append_from_3(2, pair[0], pair[1]));
        }
    }
    assert_eq!(follower.state.persisted.log.last_index(), 30);
}

/// As many writes wait for the new term as can wait. A repair that would also have to wait must not
/// be taken for done, or the entry stays damaged on disk for good.
#[test]
fn a_repair_is_not_lost_while_the_queue_of_waiting_writes_is_full() {
    // The store of term 2 failed after the first entry of that term was written.
    let mut entries = vec![make_entry(1, 2, 0, 1, 1)];
    let mut follower = Follower::new(1, &entries);
    for index in 2..=20 {
        let last = entries[entries.len() - 1];
        let entry = make_entry(index, 2, last.entry_hash, 1, index);
        follower.step(append_from_3(2, last, entry));
        entries.push(entry);
    }
    let repair = Input::NetRecv {
        from: 3,
        msg: NetMsg::CtrlRepairResp {
            term: 2,
            index: 1,
            status: CtrlSlotStatus::Present(entries[0]),
        },
        now: ClockInterval::exact(22),
    };
    follower.damage(1);
    follower.step(repair);
    follower.store_new_term();
    assert!(follower.state.persisted.log.is_faulty(1));
    follower.step(repair);
    assert!(!follower.state.persisted.log.is_faulty(1));
}

/// A repair of an entry whose term is stored does not have to wait, so a full queue does not stop it.
#[test]
fn a_full_queue_of_waiting_writes_does_not_stop_the_repair_of_an_older_entry() {
    let e1 = make_entry(1, 1, 0, 1, 1);
    let mut follower = Follower::new(1, &[e1]);
    let mut last = e1;
    for index in 2..=20 {
        let entry = make_entry(index, 2, last.entry_hash, 1, index);
        follower.step(append_from_3(2, last, entry));
        last = entry;
    }
    follower.damage(1);
    follower.step(Input::NetRecv {
        from: 3,
        msg: NetMsg::CtrlRepairResp {
            term: 2,
            index: 1,
            status: CtrlSlotStatus::Present(e1),
        },
        now: ClockInterval::exact(22),
    });
    assert!(!follower.state.persisted.log.is_faulty(1));
}

/// The host finds an entry damaged that is already being replaced or repaired.
#[test]
fn damage_does_not_spread_to_the_entry_that_replaces_the_damaged_one() {
    let e1 = make_entry(1, 1, 0, 1, 1);
    let x = make_entry(2, 1, e1.entry_hash, 1, 2);
    let y = make_entry(2, 2, e1.entry_hash, 1, 3);
    let damage = Input::LocalCorruptSlot {
        index: 2,
        is_proven_torn_tail: false,
    };
    let mut persisted = PersistedState::bootstrap(NodeSet::EMPTY.insert(1).insert(2).insert(3));
    persisted.term = 2;
    for e in [e1, x] {
        persisted.log.push_new(e, 10).unwrap();
    }
    let config = cfg_for(1, ClockMode::BoundedUncertainty);
    let mut replaced = crash_recover(config, persisted, ClockInterval::exact(20));
    step(&mut replaced, append_from_3(2, e1, y));
    step(&mut replaced, damage);
    assert!(replaced.persisted.log.is_faulty(2));
    begin_wal_write(&mut replaced, y);
    let _ = step(&mut replaced, wal_ack(y));
    assert_eq!(replaced.persisted.log.get(2), Some(y));
    assert!(!replaced.volatile.vol_log.has_any_faulty());
    assert_eq!(replaced.volatile.role, Role::Follower);

    // The write of a repair can be damaged as well, so its confirmation must not count.
    let e2 = make_entry(2, 1, e1.entry_hash, 1, 2);
    let e3 = make_entry(3, 2, e2.entry_hash, 1, 3);
    let mut repaired = replica_with_lost_slot_2(2, &[e1, e2, e3]);
    offer_slot_2(&mut repaired, 2, e2);
    assert_eq!(repaired.volatile.vol_log.get(2), Some(e2));
    step(&mut repaired, damage);
    let _ = step(&mut repaired, wal_ack(e2));
    assert!(repaired.persisted.log.is_faulty(2));
}

#[test]
fn append_below_a_leftover_entry_keeps_the_lost_slots_above_it() {
    // Slots 2 and 4 lost their headers. Slot 3 shows an entry from before a write that the disk
    // lost, so slot 4 can hold an entry of term 2 that this replica acknowledged.
    let e1 = make_entry(1, 1, 0, 1, 1);
    let old_2 = make_entry(2, 1, e1.entry_hash, 1, 2);
    let old_3 = make_entry(3, 1, old_2.entry_hash, 1, 3);
    let lost_4 = EntryMeta {
        index: 4,
        parent_hash: old_3.entry_hash,
        ..EntryMeta::ZERO
    };
    let new_2 = make_entry(2, 2, e1.entry_hash, 1, 4);
    let mut s = replica_with_lost_slot_2(2, &[e1, old_2, old_3, lost_4]);
    // Until a leader sends an entry, slot 3 can be the last copy of a committed entry.
    assert_eq!(s.persisted.log.get(3), Some(old_3));

    let fx = fx_vec(&step(&mut s, append_from_3(2, e1, new_2)));
    let repaired = [(1, false), (2, false), (0, true), (0, true)];
    assert_eq!(slots(&s.volatile.vol_log), repaired);
    begin_wal_write(&mut s, new_2);
    assert_eq!(s.persisted.log.last_index(), 4);
    assert_eq!(s.volatile.role, Role::RecoveringHead);

    // Slot 4 no longer names the entry that was forgotten, so the new entry 3 can precede it.
    let write = fx.iter().find_map(|effect| match effect {
        Effect::PersistWalEntry { persist_id, .. } => Some(*persist_id),
        _ => None,
    });
    let ack = Input::PersistAck {
        persist_id: write.unwrap(),
        kind: PersistAckKind::Wal {
            durable_index: 2,
            durable_term: 2,
        },
        now: ClockInterval::exact(21),
    };
    step(&mut s, ack);
    let new_3 = make_entry(3, 2, new_2.entry_hash, 1, 5);
    step(&mut s, append_from_3(2, new_2, new_3));
    let repaired = [(1, false), (2, false), (2, false), (0, true)];
    assert_eq!(slots(&s.volatile.vol_log), repaired);
}

#[test]
fn snapshot_below_a_leftover_entry_keeps_the_lost_slots_above_it() {
    let e1 = make_entry(1, 1, 0, 1, 1);
    let old_2 = make_entry(2, 1, e1.entry_hash, 1, 2);
    let old_3 = make_entry(3, 1, old_2.entry_hash, 1, 3);
    let lost_4 = EntryMeta {
        index: 4,
        parent_hash: old_3.entry_hash,
        ..EntryMeta::ZERO
    };
    let new_2 = make_entry(2, 2, e1.entry_hash, 1, 4);
    let new_3 = make_entry(3, 2, new_2.entry_hash, 1, 5);
    let mut s = replica_with_lost_slot_2(2, &[e1, old_2, old_3, lost_4]);
    let anchor = SnapshotAnchor {
        index: 3,
        term: 2,
        entry_hash: new_3.entry_hash,
        parent_hash: new_3.parent_hash,
        ..s.persisted.log.anchor
    };
    let snapshot = Input::NetRecv {
        from: 3,
        msg: NetMsg::InstallSnapshot { term: 2, anchor },
        now: ClockInterval::exact(21),
    };
    let fx = fx_vec(&step(&mut s, snapshot));
    let staged = fx.iter().find_map(|effect| match effect {
        Effect::PersistSnapshot { persist_id, .. } => Some(*persist_id),
        _ => None,
    });
    let ack = Input::PersistAck {
        persist_id: staged.unwrap(),
        kind: PersistAckKind::Snapshot { anchor_index: 3 },
        now: ClockInterval::exact(22),
    };
    step(&mut s, ack);
    for log in [&s.volatile.vol_log, &s.persisted.log] {
        assert_eq!((log.anchor.index, log.last_index()), (3, 4));
        assert!(log.is_faulty(4));
    }
}

#[test]
fn append_keeps_entries_that_are_certainly_in_the_log_of_the_leader() {
    let e1 = make_entry(1, 1, 0, 1, 1);
    let e2 = make_entry(2, 2, e1.entry_hash, 1, 2);
    let e3 = make_entry(3, 2, e2.entry_hash, 1, 3);
    let mut s = replica_with_lost_slot_2(2, &[e1, e2, e3]);
    step(&mut s, append_from_3(2, e1, e2));
    assert_eq!(s.volatile.vol_log.get(3), Some(e3));
    assert!(!s.volatile.vol_log.has_any_faulty());
}
