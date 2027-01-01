//! Protocol regression suite (`P0-0`..`P0-7` & `P1-1`..`P1-8`).
//!
//! Every test below reproduces a protocol edge case and proves the kernel
//! fails closed or converges safely.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing
)]

use unanime_kernel::{
    ClockInterval, ClockMode, CtrlSlotStatus, DedupRing, Effect, EntryKind, EntryMeta, Input,
    KernelConfig, MAX_STEP_EFFECTS, Membership, NetMsg, NodeId, NodeSet, NodeState, PersistAckKind,
    PersistedState, ProposeError, ReadAuth, Role, SnapshotAnchor, StepEffects, authorize_read,
    crash_recover, step,
};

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
    let digest = (index as u128) << 64 | (term as u128);
    let entry_hash =
        EntryMeta::compute_hash(index, term, parent_hash, digest, ts, client_id, seq_no);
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

fn make_leader(id: NodeId, term: u64, clock_mode: ClockMode) -> NodeState {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let mut pers = PersistedState::bootstrap(voters);
    pers.term = term;
    pers.voted_for = id;
    let mut st = crash_recover(cfg_for(id, clock_mode), pers, ClockInterval::exact(10));
    st.volatile.role = Role::Leader;
    st.volatile.current_leader = id;
    st.volatile.staged_term = term;
    st.volatile.staged_voted_for = id;
    st.volatile.last_quorum_ack_tick = 10;
    for peer in st.volatile.peers.iter_mut().take(3) {
        peer.last_ack_tick = 10;
    }
    st
}

#[test]
fn p0_0_drain_committed_applies_never_drops_entries_past_max_step_effects() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let mut pers = PersistedState::bootstrap(voters);
    pers.term = 1;
    let total = (MAX_STEP_EFFECTS as u64) + 12;
    let mut prev_h = 0u128;
    for i in 1..=total {
        let e = make_entry(i, 1, prev_h, 7, i);
        prev_h = e.entry_hash;
        pers.log.push_new(e, 10 + i).unwrap();
    }
    let mut st = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        pers,
        ClockInterval::exact(100),
    );
    // Heartbeat jumps commit_index from 0 -> total (> MAX_STEP_EFFECTS)
    let mut applied = Vec::new();
    let fx1 = step(
        &mut st,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 1,
                prev_idx: total,
                prev_term: 1,
                prev_hash: prev_h,
                entry: None,
                leader_commit: total,
            },
            now: ClockInterval::exact(101),
        },
    );
    for e in fx_vec(&fx1) {
        if let Effect::ApplyCommitted { entry, .. } = e {
            applied.push(entry.index);
        }
    }
    assert!(
        (applied.len() as u64) < total,
        "first step should cap at MAX_STEP_EFFECTS and defer remainder"
    );
    assert_eq!(st.volatile.applied_index, applied.len() as u64);

    // Subsequent Tick drains the deferred remainder without losing a single index!
    let fx2 = step(
        &mut st,
        Input::Tick {
            now: ClockInterval::exact(102),
            retry_jitter: 0,
        },
    );
    for e in fx_vec(&fx2) {
        if let Effect::ApplyCommitted { entry, .. } = e {
            applied.push(entry.index);
        }
    }
    let expected: Vec<u64> = (1..=total).collect();
    assert_eq!(
        applied, expected,
        "every committed entry 1..=total MUST be emitted"
    );
    assert_eq!(st.volatile.applied_index, total);
}

#[test]
fn p0_1_proposing_end_lease_immediately_fences_reads_and_blocks_proposals() {
    let mut st = make_leader(1, 1, ClockMode::BoundedUncertainty);
    // Commit slot 1 so leader holds an active lease
    let e1 = make_entry(1, 1, 0, 1, 1);
    st.persisted.log.push_new(e1, 11).unwrap();
    st.volatile.vol_log = st.persisted.log;
    st.volatile.commit_index = 1;
    st.volatile.applied_index = 1;
    assert!(matches!(
        authorize_read(&st, 1, ClockInterval::exact(15)),
        ReadAuth::LocalImmediate { .. }
    ));

    // Propose EndLease -> lease MUST be revoked immediately before commit!
    let _ = step(
        &mut st,
        Input::Propose {
            client_id: 0,
            seq_no: 0,
            key_hint: 0,
            payload_digest: 0,
            payload_bytes: 0,
            kind: EntryKind::EndLease,
            now: ClockInterval::exact(15),
        },
    );
    assert_eq!(
        authorize_read(&st, 1, ClockInterval::exact(15)),
        ReadAuth::NoLease,
        "old leader MUST immediately lose read lease upon proposing EndLease"
    );

    // Subsequent proposal in the same term MUST be rejected
    let fx = step(
        &mut st,
        Input::Propose {
            client_id: 1,
            seq_no: 2,
            key_hint: 1,
            payload_digest: 99,
            payload_bytes: 64,
            kind: EntryKind::Data,
            now: ClockInterval::exact(16),
        },
    );
    assert!(
        fx_vec(&fx).iter().any(|e| matches!(
            e,
            Effect::ProposeRejected {
                reason: ProposeError::NotLeader,
                ..
            }
        )),
        "leader MUST reject new writes after proposing EndLease in same term"
    );
}

#[test]
fn p0_2_repair_faulty_slot_rejects_wrong_term_and_successor_hash_mismatch() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let mut lw = PersistedState::bootstrap(voters).log;
    let e1 = make_entry(1, 1, 0, 1, 1);
    let e2_real = make_entry(2, 2, e1.entry_hash, 1, 2);
    let e3 = make_entry(3, 2, e2_real.entry_hash, 1, 3);
    lw.push_new(e1, 11).unwrap();
    lw.push_new(e2_real, 12).unwrap();
    lw.push_new(e3, 13).unwrap();

    assert!(lw.mark_faulty(2));
    // Deposed leader from term 1 offers conflicting entry at index 2 with valid parent_hash
    let e2_bogus_term = make_entry(2, 1, e1.entry_hash, 99, 99);
    assert!(
        !lw.repair_faulty_slot(e2_bogus_term),
        "must reject wrong-term entry from deposed leader"
    );
    // Same term 2 but different payload/hash breaks intact successor e3.parent_hash
    let e2_bogus_hash = make_entry(2, 2, e1.entry_hash, 88, 88);
    assert!(
        !lw.repair_faulty_slot(e2_bogus_hash),
        "must reject entry whose hash disagrees with intact successor parent_hash"
    );
    assert!(lw.is_faulty(2));
    assert!(
        lw.repair_faulty_slot(e2_real),
        "exact matching entry must repair slot 2"
    );
    assert!(!lw.is_faulty(2));
}

#[test]
fn p0_3_ctrl_never_false_nacks_compacted_or_vol_log_and_enforces_joint_nack_quorum() {
    // Part A: Compacted slot returns Compacted (never Nack)
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let mut pers = PersistedState::bootstrap(voters);
    let anchor = SnapshotAnchor {
        index: 5,
        term: 2,
        entry_hash: 0xABCD,
        parent_hash: 0x1234,
        state_checksum: 0x5678,
        last_included_ts: ClockInterval::exact(50),
        max_compacted_ts_latest: 50,
        membership: Membership::simple(voters),
        dedup_ring: DedupRing::new(),
    };
    pers.log.install_snapshot(anchor, 50);
    let mut compacted_peer = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        pers,
        ClockInterval::exact(51),
    );
    let fx = step(
        &mut compacted_peer,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::CtrlRepairReq { term: 2, index: 3 },
            now: ClockInterval::exact(52),
        },
    );
    assert!(
        fx_vec(&fx).iter().any(|e| matches!(
            e,
            Effect::NetSendControl {
                msg: NetMsg::CtrlRepairResp {
                    index: 3,
                    status: CtrlSlotStatus::Compacted,
                    ..
                },
                ..
            }
        )),
        "compacted slot <= anchor.index MUST return CtrlSlotStatus::Compacted, never Nack"
    );

    // Part B (D-10): Leader with transiently unsynced vol_log entry defers reply
    // (NEVER returns false Nack and NEVER returns permanent Faulty that would SafeHalt peer!)
    let mut leader = make_leader(1, 2, ClockMode::BoundedUncertainty);
    let _ = step(
        &mut leader,
        Input::Propose {
            client_id: 1,
            seq_no: 1,
            key_hint: 1,
            payload_digest: 77,
            payload_bytes: 64,
            kind: EntryKind::Data,
            now: ClockInterval::exact(20),
        },
    );
    assert_eq!(leader.volatile.vol_log.last_index(), 1);
    assert_eq!(leader.persisted.log.last_index(), 0);
    let fx_vol = step(
        &mut leader,
        Input::NetRecv {
            from: 2,
            msg: NetMsg::CtrlRepairReq { term: 2, index: 1 },
            now: ClockInterval::exact(21),
        },
    );
    assert!(
        fx_vol.is_empty(),
        "unsynced vol_log slot MUST defer reply (never false Nack or spurious Faulty)"
    );

    // Part C: Joint consensus nack_quorum requires BOTH C_old and C_new voters!
    let c_old = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let c_new = NodeSet::EMPTY.insert(1).insert(4).insert(5);
    let joint = Membership {
        voters_old: c_old,
        voters_new: c_new,
        learners: NodeSet::EMPTY,
        outgoing_learners: NodeSet::EMPTY,
    };
    assert!(
        !joint.is_nack_quorum(NodeSet::EMPTY.insert(4).insert(5)),
        "C_new-only nacks MUST NOT satisfy C_old nack quorum"
    );
    assert!(
        !joint.is_nack_quorum(NodeSet::EMPTY.insert(2).insert(3)),
        "C_old-only nacks MUST NOT satisfy C_new nack quorum"
    );
    assert!(
        joint.is_nack_quorum(NodeSet::EMPTY.insert(2).insert(3).insert(4).insert(5)),
        "nacks in BOTH C_old and C_new satisfy joint nack quorum"
    );
}

#[test]
fn p0_4_p0_5_p1_1_snapshot_preserves_received_anchor_replies_and_keeps_leader_vol_log() {
    // Part A (P0-4 + P1-1): Lagging follower installs exact received SnapshotAnchor & replies AppendResp
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let mut follower = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        PersistedState::bootstrap(voters),
        ClockInterval::exact(10),
    );
    let new_voters = NodeSet::EMPTY.insert(1).insert(2).insert(4);
    let remote_anchor = SnapshotAnchor {
        index: 42,
        term: 5,
        entry_hash: 0xDEAD_BEEF,
        parent_hash: 0xCAFE_BABE,
        state_checksum: 0x1111_2222,
        last_included_ts: ClockInterval::exact(99),
        max_compacted_ts_latest: 99,
        membership: Membership::simple(new_voters),
        dedup_ring: DedupRing::new(),
    };
    let fx1 = step(
        &mut follower,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::InstallSnapshot {
                term: 5,
                anchor: remote_anchor,
            },
            now: ClockInterval::exact(100),
        },
    );
    let mut hs_pid = 0;
    let mut snap_pid = 0;
    for e in fx_vec(&fx1) {
        match e {
            Effect::PersistHardState { persist_id, .. } => hs_pid = persist_id,
            Effect::PersistSnapshot { persist_id, .. } => snap_pid = persist_id,
            _ => {}
        }
    }
    assert!(hs_pid > 0 && snap_pid > 0);
    // Complete Snapshot BEFORE HardState to verify P0-6 also gates snapshot AppendResp!
    let fx2 = step(
        &mut follower,
        Input::PersistAck {
            persist_id: snap_pid,
            kind: PersistAckKind::Snapshot { anchor_index: 42 },
            now: ClockInterval::exact(101),
        },
    );
    assert_eq!(follower.persisted.log.anchor, remote_anchor);
    assert_eq!(follower.volatile.vol_log.anchor, remote_anchor);
    assert!(
        !fx_vec(&fx2).iter().any(|e| matches!(
            e,
            Effect::NetSendControl {
                msg: NetMsg::AppendResp { .. },
                ..
            }
        )),
        "AppendResp for snapshot MUST wait for PersistHardState(term=5)"
    );
    // Now complete HardState -> AppendResp(success=true, match_idx=42) is released!
    let fx3 = step(
        &mut follower,
        Input::PersistAck {
            persist_id: hs_pid,
            kind: PersistAckKind::HardState {
                term: 5,
                voted_for: 0,
            },
            now: ClockInterval::exact(102),
        },
    );
    assert!(
        fx_vec(&fx3).iter().any(|e| matches!(
            e,
            Effect::NetSendControl {
                to: 1,
                msg: NetMsg::AppendResp {
                    term: 5,
                    success: true,
                    match_idx: 42,
                    ..
                }
            }
        )),
        "follower MUST acknowledge InstallSnapshot once both Snapshot & HardState are durable"
    );

    // Part B (P0-5): Leader local compaction MUST NOT wipe unsynced forwarded vol_log entries!
    let mut leader = make_leader(1, 2, ClockMode::BoundedUncertainty);
    let e1 = make_entry(1, 2, 0, 1, 1);
    leader.persisted.log.push_new(e1, 11).unwrap();
    leader.volatile.vol_log = leader.persisted.log;
    leader.volatile.commit_index = 1;
    leader.volatile.applied_index = 1;
    // Propose slot 2 (in vol_log only, not yet WAL-synced!)
    let _ = step(
        &mut leader,
        Input::Propose {
            client_id: 1,
            seq_no: 2,
            key_hint: 1,
            payload_digest: 222,
            payload_bytes: 64,
            kind: EntryKind::Data,
            now: ClockInterval::exact(12),
        },
    );
    assert_eq!(leader.volatile.vol_log.last_index(), 2);
    assert_eq!(leader.persisted.log.last_index(), 1);
    let _ = step(
        &mut leader,
        Input::PersistAck {
            persist_id: 999,
            kind: PersistAckKind::Snapshot { anchor_index: 1 },
            now: ClockInterval::exact(13),
        },
    );
    assert_eq!(
        leader.volatile.vol_log.last_index(),
        2,
        "local snapshot compaction MUST preserve leader's forwarded slot 2 in vol_log"
    );
}

#[test]
fn p0_6_wal_ack_overtaking_hardstate_holds_append_resp_until_term_persisted() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    // Part A (Bug 19 / Rule P5): When entry.term (3) > persisted.term (0), kernel MUST defer
    // PersistWalEntry until PersistAck(HardState { term: 3 }) completes!
    let mut follower_b19 = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        PersistedState::bootstrap(voters),
        ClockInterval::exact(10),
    );
    let e1_t3 = make_entry(1, 3, 0, 1, 1);
    let fx_b19 = step(
        &mut follower_b19,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 3,
                prev_idx: 0,
                prev_term: 0,
                prev_hash: 0,
                entry: Some(e1_t3),
                leader_commit: 0,
            },
            now: ClockInterval::exact(11),
        },
    );
    let mut hs_pid_b19 = 0;
    for e in fx_vec(&fx_b19) {
        match e {
            Effect::PersistHardState { persist_id, .. } => hs_pid_b19 = persist_id,
            Effect::PersistWalEntry { .. } => {
                panic!("Bug 19: PersistWalEntry(term=3) MUST NOT emit while persisted.term == 0")
            }
            _ => {}
        }
    }
    assert!(hs_pid_b19 > 0);
    // Completing HardState(term=3) releases the deferred PersistWalEntry(e1_t3)!
    let fx_hs_b19 = step(
        &mut follower_b19,
        Input::PersistAck {
            persist_id: hs_pid_b19,
            kind: PersistAckKind::HardState {
                term: 3,
                voted_for: 0,
            },
            now: ClockInterval::exact(12),
        },
    );
    let wal_pid_b19 = fx_vec(&fx_hs_b19)
        .into_iter()
        .find_map(|e| match e {
            Effect::PersistWalEntry {
                persist_id,
                entry,
                truncate_suffix: false,
            } if entry.index == 1 && entry.term == 3 => Some(persist_id),
            _ => None,
        })
        .expect("deferred PersistWalEntry MUST flush once PersistAck(HardState) completes");
    let fx_wal_b19 = step(
        &mut follower_b19,
        Input::PersistAck {
            persist_id: wal_pid_b19,
            kind: PersistAckKind::Wal {
                durable_index: 1,
                durable_term: 3,
            },
            now: ClockInterval::exact(13),
        },
    );
    assert!(fx_vec(&fx_wal_b19).iter().any(|e| matches!(
        e,
        Effect::NetSendControl {
            to: 1,
            msg: NetMsg::AppendResp {
                term: 3,
                success: true,
                match_idx: 1,
                ..
            }
        }
    )));

    // Part B (P0-6): Replicated prior-term entry (e1.term=1 <= persisted.term=1) inside a
    // higher-term AppendReq(term=3) may emit PersistWalEntry immediately, yet WAL ack overtaking
    // HardState(term=3) MUST still hold AppendResp(term=3) until PersistHardState(term=3)!
    let mut pers = PersistedState::bootstrap(voters);
    pers.term = 1;
    let mut follower = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        pers,
        ClockInterval::exact(10),
    );
    let e1 = make_entry(1, 1, 0, 1, 1);
    let fx1 = step(
        &mut follower,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 3,
                prev_idx: 0,
                prev_term: 0,
                prev_hash: 0,
                entry: Some(e1),
                leader_commit: 0,
            },
            now: ClockInterval::exact(11),
        },
    );
    let mut hs_pid = 0;
    let mut wal_pid = 0;
    for e in fx_vec(&fx1) {
        match e {
            Effect::PersistHardState { persist_id, .. } => hs_pid = persist_id,
            Effect::PersistWalEntry { persist_id, .. } => wal_pid = persist_id,
            _ => {}
        }
    }
    assert!(hs_pid > 0 && wal_pid > 0);

    // WAL ack overtakes HardState ack!
    let fx_wal = step(
        &mut follower,
        Input::PersistAck {
            persist_id: wal_pid,
            kind: PersistAckKind::Wal {
                durable_index: 1,
                durable_term: 1,
            },
            now: ClockInterval::exact(12),
        },
    );
    assert!(
        !fx_vec(&fx_wal).iter().any(|e| matches!(
            e,
            Effect::NetSendControl {
                msg: NetMsg::AppendResp { .. },
                ..
            }
        )),
        "AppendResp(term=3, ok) MUST NOT leave while persisted.term == 1"
    );

    // Now HardState ack arrives -> held AppendResp is flushed!
    let fx_hs = step(
        &mut follower,
        Input::PersistAck {
            persist_id: hs_pid,
            kind: PersistAckKind::HardState {
                term: 3,
                voted_for: 0,
            },
            now: ClockInterval::exact(13),
        },
    );
    assert!(
        fx_vec(&fx_hs).iter().any(|e| matches!(
            e,
            Effect::NetSendControl {
                to: 1,
                msg: NetMsg::AppendResp {
                    term: 3,
                    success: true,
                    match_idx: 1,
                    ..
                }
            }
        )),
        "held AppendResp MUST flush once PersistHardState(term=3) completes"
    );
}

#[test]
fn p0_7_dedup_ring_survives_crash_recovery() {
    let mut leader = make_leader(1, 1, ClockMode::BoundedUncertainty);
    let e1 = make_entry(1, 1, 0, 42, 7);
    let e2_dup = make_entry(2, 1, e1.entry_hash, 42, 7);
    leader.persisted.log.push_new(e1, 11).unwrap();
    leader.volatile.vol_log = leader.persisted.log;
    leader.volatile.commit_index = 1;

    // Apply slot 1 (records (42, 7) in BOTH volatile and persisted dedup rings)
    let fx1 = step(
        &mut leader,
        Input::Tick {
            now: ClockInterval::exact(12),
            retry_jitter: 0,
        },
    );
    assert!(fx_vec(&fx1).iter().any(|e| matches!(
        e,
        Effect::ApplyCommitted {
            is_duplicate: false,
            ..
        }
    )));

    // Crash & recover, then replay committed slot 1 and duplicate (42, 7) at slot 2
    let mut pers = leader.persisted;
    pers.log.push_new(e2_dup, 20).unwrap();
    let mut rebooted = crash_recover(
        cfg_for(1, ClockMode::BoundedUncertainty),
        pers,
        ClockInterval::exact(50),
    );
    rebooted.volatile.commit_index = 2;
    let fx2 = step(
        &mut rebooted,
        Input::Tick {
            now: ClockInterval::exact(51),
            retry_jitter: 0,
        },
    );
    assert!(
        fx_vec(&fx2).iter().any(|e| matches!(
            e,
            Effect::ApplyCommitted {
                entry,
                is_duplicate: true,
            } if entry.index == 2
        )),
        "duplicate (42, 7) MUST still be detected after crash_recover!"
    );
}

#[test]
fn p1_6_p1_7_p1_8_propose_reconfig_guard_takeover_guard_and_heartbeat_faulty_prefix() {
    // P1-6: Input::Propose MUST reject raw EnterJoint / LeaveJoint
    let mut leader = make_leader(1, 1, ClockMode::BoundedUncertainty);
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let fx_ej = step(
        &mut leader,
        Input::Propose {
            client_id: 1,
            seq_no: 1,
            key_hint: 0,
            payload_digest: 0,
            payload_bytes: 0,
            kind: EntryKind::EnterJoint(Membership::simple(voters)),
            now: ClockInterval::exact(15),
        },
    );
    assert!(fx_vec(&fx_ej).iter().any(|e| matches!(
        e,
        Effect::ProposeRejected {
            reason: ProposeError::InvalidMembership,
            ..
        }
    )));

    // P1-7: TakeoverHandoff MUST be ignored if removal_latch is set
    let mut removed = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        PersistedState::bootstrap(voters),
        ClockInterval::exact(10),
    );
    removed.volatile.removal_latch = true;
    let fx_to = step(
        &mut removed,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::TakeoverHandoff {
                term: 1,
                target: 2,
                last_log_idx: 0,
            },
            now: ClockInterval::exact(15),
        },
    );
    assert_eq!(removed.volatile.role, Role::Follower);
    assert!(fx_to.is_empty());

    // P1-8: Heartbeat with prev_idx=2 MUST reject when slot 1 < prev_idx is faulty!
    let mut pers = PersistedState::bootstrap(voters);
    pers.term = 1;
    let e1 = make_entry(1, 1, 0, 1, 1);
    let e2 = make_entry(2, 1, e1.entry_hash, 1, 2);
    pers.log.push_new(e1, 11).unwrap();
    pers.log.push_new(e2, 12).unwrap();
    assert!(pers.log.mark_faulty(1));
    let mut follower = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        pers,
        ClockInterval::exact(20),
    );
    let fx_hb = step(
        &mut follower,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 1,
                prev_idx: 2,
                prev_term: 1,
                prev_hash: e2.entry_hash,
                entry: None,
                leader_commit: 2,
            },
            now: ClockInterval::exact(21),
        },
    );
    assert!(
        fx_vec(&fx_hb).iter().any(|e| matches!(
            e,
            Effect::NetSendControl {
                msg: NetMsg::AppendResp { success: false, .. },
                ..
            }
        )),
        "heartbeat MUST fail prev_ok when an earlier slot <= prev_idx is faulty"
    );
    assert_eq!(follower.volatile.commit_index, 0);
}

#[test]
fn p0_r1_apply_append_on_faulty_placeholder_preserves_intact_committed_suffix() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let e1 = make_entry(1, 1, 0, 1, 1);
    let e2 = make_entry(2, 1, e1.entry_hash, 1, 2);
    let e3 = make_entry(3, 1, e2.entry_hash, 1, 3);

    // CorruptHeader placeholder at slot 2 (`term == 0, entry_hash == 0`) with intact suffix slot 3!
    let placeholder2 = EntryMeta {
        index: 2,
        term: 0,
        parent_hash: e1.entry_hash,
        entry_hash: 0,
        ..EntryMeta::ZERO
    };
    let mut pers = PersistedState::bootstrap(voters);
    pers.term = 1;
    pers.log.push_new(e1, 11).unwrap();
    pers.log.push_new(placeholder2, 12).unwrap();
    assert!(pers.log.mark_faulty(2));
    pers.log.push_new(e3, 13).unwrap();

    let mut follower = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        pers,
        ClockInterval::exact(20),
    );
    assert_eq!(follower.volatile.role, Role::RecoveringHead);
    assert_eq!(follower.persisted.log.last_index(), 3);

    // Leader sends AppendReq(prev=1, entry=e2) matching e3.parent_hash -> MUST repair slot 2
    // in place WITHOUT truncating committed slot 3 across vol_log OR persisted.log!
    let fx = step(
        &mut follower,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 1,
                prev_idx: 1,
                prev_term: 1,
                prev_hash: e1.entry_hash,
                entry: Some(e2),
                leader_commit: 3,
            },
            now: ClockInterval::exact(21),
        },
    );
    let wal_pid = fx_vec(&fx)
        .into_iter()
        .find_map(|e| match e {
            Effect::PersistWalEntry {
                persist_id,
                entry,
                truncate_suffix: false,
            } if entry.index == 2 => Some(persist_id),
            _ => None,
        })
        .expect("must emit PersistWalEntry(truncate_suffix=false) for repaired faulty slot 2");

    assert_eq!(
        follower.volatile.vol_log.last_index(),
        3,
        "vol_log MUST retain intact suffix slot 3 when repairing faulty placeholder slot 2"
    );
    assert_eq!(follower.volatile.vol_log.get(3), Some(e3));
    assert!(!follower.volatile.vol_log.is_faulty(2));
    // Persisted log stays faulty until PersistAck(Wal)
    assert!(follower.persisted.log.is_faulty(2));

    // Complete PersistAck(Wal) -> persisted.log repairs slot 2 AND preserves intact slot 3!
    let _ = step(
        &mut follower,
        Input::PersistAck {
            persist_id: wal_pid,
            kind: PersistAckKind::Wal {
                durable_index: 2,
                durable_term: 1,
            },
            now: ClockInterval::exact(22),
        },
    );
    assert!(!follower.persisted.log.is_faulty(2));
    assert_eq!(follower.persisted.log.get(2), Some(e2));
    assert_eq!(
        follower.persisted.log.last_index(),
        3,
        "PersistAck(Wal) D-8 scan MUST NOT truncate intact committed suffix slot 3!"
    );
    assert_eq!(follower.persisted.log.get(3), Some(e3));
    assert_eq!(follower.volatile.role, Role::Follower);

    // Genuine conflict check: incompatible term-2 e2' against uncommitted slot 3(t1) DOES truncate!
    let mut conflict_lw = PersistedState::bootstrap(voters).log;
    conflict_lw.push_new(e1, 11).unwrap();
    conflict_lw.push_new(placeholder2, 12).unwrap();
    assert!(conflict_lw.mark_faulty(2));
    conflict_lw.push_new(e3, 13).unwrap();
    let e2_conflict = make_entry(2, 2, e1.entry_hash, 99, 99);
    let outcome = conflict_lw.apply_append_entry(1, 1, e2_conflict, 30);
    assert!(matches!(
        outcome,
        unanime_kernel::AppendOutcome::Accepted {
            last_index: 2,
            was_matching_duplicate: false,
            truncated_conflict: true
        }
    ));
    assert_eq!(conflict_lw.last_index(), 2);
    assert_eq!(conflict_lw.get(2), Some(e2_conflict));
}

#[test]
fn p0_r2_compacted_index_zero_returns_none_and_append_below_anchor_replies_without_wal_write() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let anchor = SnapshotAnchor {
        index: 5,
        term: 2,
        entry_hash: 0xABCD_1234,
        parent_hash: 0x1111_2222,
        state_checksum: 0x3333_4444,
        last_included_ts: ClockInterval::exact(50),
        max_compacted_ts_latest: 50,
        membership: Membership::simple(voters),
        dedup_ring: DedupRing::new(),
    };
    let mut pers = PersistedState::bootstrap(voters);
    pers.term = 2;
    pers.log.install_snapshot(anchor, 50);

    // P0 #2: When anchor.index > 0, term_of(0) and hash_of(0) MUST return None!
    assert_eq!(pers.log.term_of(0), None);
    assert_eq!(pers.log.hash_of(0), None);
    assert_eq!(pers.log.term_of(4), None);
    assert_eq!(pers.log.hash_of(4), None);
    assert_eq!(pers.log.term_of(5), Some(2));
    assert_eq!(pers.log.hash_of(5), Some(0xABCD_1234));

    let mut follower = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        pers,
        ClockInterval::exact(51),
    );
    let e1 = make_entry(1, 1, 0, 1, 1);

    // Backtracked AppendReq(prev=0, entry=e1) with same term=2: MUST NOT emit PersistWalEntry,
    // and MUST reply AppendResp(success=true, match_idx=anchor.index=5)!
    let fx = step(
        &mut follower,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 2,
                prev_idx: 0,
                prev_term: 0,
                prev_hash: 0,
                entry: Some(e1),
                leader_commit: 5,
            },
            now: ClockInterval::exact(52),
        },
    );
    let effs = fx_vec(&fx);
    assert!(
        !effs
            .iter()
            .any(|e| matches!(e, Effect::PersistWalEntry { .. })),
        "compacted duplicate e.index <= anchor.index MUST NEVER emit PersistWalEntry"
    );
    assert!(
        effs.iter().any(|e| matches!(
            e,
            Effect::NetSendControl {
                to: 1,
                msg: NetMsg::AppendResp {
                    term: 2,
                    success: true,
                    match_idx: 5,
                    ..
                }
            }
        )),
        "MUST reply AppendResp(success=true, match_idx=anchor.index)"
    );

    // With higher term=3: P0-6 MUST still gate the idempotent AppendResp behind PersistHardState!
    let fx_t3 = step(
        &mut follower,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 3,
                prev_idx: 0,
                prev_term: 0,
                prev_hash: 0,
                entry: Some(e1),
                leader_commit: 5,
            },
            now: ClockInterval::exact(53),
        },
    );
    let effs_t3 = fx_vec(&fx_t3);
    assert!(
        !effs_t3
            .iter()
            .any(|e| matches!(e, Effect::PersistWalEntry { .. }))
    );
    assert!(
        !effs_t3
            .iter()
            .any(|e| matches!(e, Effect::NetSendControl { .. })),
        "P0-6: AppendResp(term=3) MUST wait for PersistHardState(term=3)"
    );
    let hs_pid = effs_t3
        .iter()
        .find_map(|e| match *e {
            Effect::PersistHardState { persist_id, .. } => Some(persist_id),
            _ => None,
        })
        .expect("PersistHardState emitted");
    let fx_ack = step(
        &mut follower,
        Input::PersistAck {
            persist_id: hs_pid,
            kind: PersistAckKind::HardState {
                term: 3,
                voted_for: 0,
            },
            now: ClockInterval::exact(54),
        },
    );
    assert!(fx_vec(&fx_ack).iter().any(|e| matches!(
        e,
        Effect::NetSendControl {
            to: 1,
            msg: NetMsg::AppendResp {
                term: 3,
                success: true,
                match_idx: 5,
                ..
            }
        }
    )));
}

#[test]
fn p1_r3_p1_r4_d4_d7b_d12_ctrl_repair_boot_query_wal_barrier_and_mode_b_ts() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let e1 = make_entry(1, 2, 0, 1, 1);
    let placeholder1 = EntryMeta {
        index: 1,
        term: 0,
        parent_hash: 0,
        entry_hash: 0,
        ..EntryMeta::ZERO
    };
    let mut pers = PersistedState::bootstrap(voters);
    pers.term = 2;
    pers.log.push_new(placeholder1, 10).unwrap();
    assert!(pers.log.mark_faulty(1));

    // P1 #4 / D-9: crash_recover MUST initialize ctrl_query.target_index immediately on boot!
    let mut node = crash_recover(
        cfg_for(2, ClockMode::LocalMonotonic),
        pers,
        ClockInterval::exact(100),
    );
    assert_eq!(node.volatile.role, Role::RecoveringHead);
    assert_eq!(node.volatile.ctrl_query.target_index, 1);

    // Tick immediately emits CtrlRepairReq without needing external report_local_corruption!
    let fx_tick = step(
        &mut node,
        Input::Tick {
            now: ClockInterval::exact(101),
            retry_jitter: 0,
        },
    );
    assert!(
        fx_vec(&fx_tick).iter().any(|e| matches!(
            e,
            Effect::NetSendControl {
                msg: NetMsg::CtrlRepairReq { index: 1, .. },
                ..
            }
        )),
        "P1 #4: handle_tick MUST emit CtrlRepairReq immediately after crash_recover!"
    );

    // D-7b: Partitioned stale-term peer (term=1 < staged_term=2) offering e1@t1 on unknown
    // placeholder (term=0, hash=0) MUST be rejected!
    let stale_e1 = make_entry(1, 1, 0, 99, 99);
    let fx_stale = step(
        &mut node,
        Input::NetRecv {
            from: 3,
            msg: NetMsg::CtrlRepairResp {
                term: 1,
                index: 1,
                status: CtrlSlotStatus::Present(stale_e1),
            },
            now: ClockInterval::exact(150),
        },
    );
    assert!(
        fx_stale.is_empty(),
        "D-7b: stale-term peer MUST NOT repair unknown tail placeholder"
    );
    assert!(node.volatile.vol_log.is_faulty(1));

    // Bug 1: Lost-header placeholder (term=0, entry_hash=0) MUST reject ALL CTRL repairs
    // (even from a same-term peer!); only a leader AppendReq may repair an unknown-header slot!
    let fx_lost_hdr_ctrl = step(
        &mut node,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::CtrlRepairResp {
                term: 2,
                index: 1,
                status: CtrlSlotStatus::Present(e1),
            },
            now: ClockInterval::exact(151),
        },
    );
    assert!(
        fx_lost_hdr_ctrl.is_empty(),
        "Bug 1: CTRL MUST NOT repair a lost-header (term=0, hash=0) placeholder"
    );
    assert!(node.volatile.vol_log.is_faulty(1));

    // Now test intact-header hollow placeholder (known term=2, entry_hash=e1.entry_hash):
    // P1 #3 / D-7a: Valid CtrlRepairResp::Present(e1@t2) stages repair in vol_log and emits
    // PersistWalEntry, keeping persisted.log faulty and role == RecoveringHead until PersistAck!
    let intact_hdr_placeholder = EntryMeta {
        index: 1,
        term: 2,
        parent_hash: 0,
        entry_hash: e1.entry_hash,
        ..EntryMeta::ZERO
    };
    let mut pers_hdr = PersistedState::bootstrap(voters);
    pers_hdr.term = 2;
    pers_hdr.log.push_new(intact_hdr_placeholder, 10).unwrap();
    assert!(pers_hdr.log.mark_faulty(1));
    let mut node = crash_recover(
        cfg_for(2, ClockMode::LocalMonotonic),
        pers_hdr,
        ClockInterval::exact(100),
    );
    let fx_rep = step(
        &mut node,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::CtrlRepairResp {
                term: 2,
                index: 1,
                status: CtrlSlotStatus::Present(e1),
            },
            now: ClockInterval::exact(196),
        },
    );
    let wal_pid = fx_vec(&fx_rep)
        .into_iter()
        .find_map(|e| match e {
            Effect::PersistWalEntry {
                persist_id,
                entry,
                truncate_suffix: false,
            } if entry.index == 1 => Some(persist_id),
            _ => None,
        })
        .expect("CtrlRepairResp::Present must emit PersistWalEntry(truncate_suffix=false)");
    assert!(!node.volatile.vol_log.is_faulty(1));
    assert!(
        node.persisted.log.is_faulty(1),
        "P1 #3: persisted.log MUST remain faulty until PersistAck(Wal)"
    );
    assert_eq!(
        node.volatile.role,
        Role::RecoveringHead,
        "P1 #3: node MUST stay RecoveringHead until PersistAck(Wal)"
    );

    // D-4: Same-term heartbeat arriving while RecoveringHead awaits WAL sync MUST NOT wipe vol_log!
    let _ = step(
        &mut node,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 2,
                prev_idx: 1,
                prev_term: 2,
                prev_hash: e1.entry_hash,
                entry: None,
                leader_commit: 1,
            },
            now: ClockInterval::exact(197),
        },
    );
    assert!(
        !node.volatile.vol_log.is_faulty(1),
        "D-4: same-term heartbeat in RecoveringHead MUST NOT wipe staged vol_log repair"
    );

    // Now PersistAck(Wal) completes -> persisted.log clears faulty, role exits RecoveringHead,
    // AND D-12 refreshes Mode B local_ts to repair time (196, not stale reboot time 100)!
    let _ = step(
        &mut node,
        Input::PersistAck {
            persist_id: wal_pid,
            kind: PersistAckKind::Wal {
                durable_index: 1,
                durable_term: 2,
            },
            now: ClockInterval::exact(198),
        },
    );
    assert!(!node.persisted.log.is_faulty(1));
    assert_eq!(node.volatile.role, Role::Follower);
    assert_eq!(node.volatile.ctrl_query.target_index, 0);
    assert_eq!(
        node.persisted.log.local_ts_of(1),
        Some(196),
        "D-12: Mode B local_ts MUST update on repair so LeaseGuard deferral cannot be bypassed"
    );
}

#[test]
fn d22_crash_restart_replays_post_snapshot_entry_as_non_duplicate_while_deduping_later_retry() {
    let mut leader = make_leader(1, 1, ClockMode::BoundedUncertainty);
    let e1 = make_entry(1, 1, 0, 42, 7);
    let e2_retry = make_entry(2, 1, e1.entry_hash, 42, 7);
    leader.persisted.log.push_new(e1, 11).unwrap();
    leader.persisted.log.push_new(e2_retry, 12).unwrap();
    leader.volatile.vol_log = leader.persisted.log;
    leader.volatile.commit_index = 1;

    // Apply slot 1 -> records (42, 7) -> applied_index 1 in persisted.dedup
    let fx1 = step(
        &mut leader,
        Input::Tick {
            now: ClockInterval::exact(12),
            retry_jitter: 0,
        },
    );
    assert!(fx_vec(&fx1).iter().any(|e| matches!(
        e,
        Effect::ApplyCommitted {
            entry,
            is_duplicate: false,
        } if entry.index == 1
    )));

    // Crash-restart WITHOUT advancing applied_index manually (applied_index resets to 0!)
    let mut rebooted = crash_recover(
        cfg_for(1, ClockMode::BoundedUncertainty),
        leader.persisted,
        ClockInterval::exact(50),
    );
    assert_eq!(rebooted.volatile.applied_index, 0);
    rebooted.volatile.commit_index = 2;

    let fx2 = step(
        &mut rebooted,
        Input::Tick {
            now: ClockInterval::exact(51),
            retry_jitter: 0,
        },
    );
    let applies: Vec<(u64, bool)> = fx_vec(&fx2)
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
        applies,
        vec![(1, false), (2, true)],
        "D-22: replay of original slot 1 MUST have is_duplicate=false while retry slot 2 MUST have is_duplicate=true!"
    );
}

#[test]
fn d1_append_req_defers_commit_index_until_wal_ack_immune_to_become_follower() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let e1_old = make_entry(1, 1, 0, 1, 1);
    let e1_new = make_entry(1, 2, 0, 2, 2);

    let mut pers = PersistedState::bootstrap(voters);
    pers.term = 1;
    pers.log.push_new(e1_old, 10).unwrap();
    let mut follower = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        pers,
        ClockInterval::exact(20),
    );

    // Term-2 leader sends conflicting e1_new with leader_commit = 1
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
                leader_commit: 1,
            },
            now: ClockInterval::exact(21),
        },
    );
    assert_eq!(
        follower.volatile.commit_index, 0,
        "D-1: commit_index MUST NOT advance to unpersisted e1_new before PersistAck(Wal)"
    );

    // Higher-term VoteReq triggers become_follower (vol_log = persisted.log = [e1_old])
    let _ = step(
        &mut follower,
        Input::NetRecv {
            from: 3,
            msg: NetMsg::VoteReq {
                term: 3,
                last_log_term: 2,
                last_log_idx: 1,
                force_transfer: true,
            },
            now: ClockInterval::exact(22),
        },
    );
    // Tick MUST NOT apply uncommitted conflicting e1_old!
    let fx_tick = step(
        &mut follower,
        Input::Tick {
            now: ClockInterval::exact(23),
            retry_jitter: 0,
        },
    );
    assert!(
        !fx_vec(&fx_tick)
            .iter()
            .any(|e| matches!(e, Effect::ApplyCommitted { .. })),
        "D-1: uncommitted conflicting e1_old MUST NEVER be applied after become_follower!"
    );
}

#[test]
fn d3_d5_d8_d13_d14_d24_d25_d27_d28_d40_kernel_hardening_regressions() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);

    // D-5: apply_append_entry MUST reject when slot 1 < prev_idx=2 is faulty!
    let mut lw = PersistedState::bootstrap(voters).log;
    let e1 = make_entry(1, 1, 0, 1, 1);
    let e2 = make_entry(2, 1, e1.entry_hash, 1, 2);
    let e3 = make_entry(3, 1, e2.entry_hash, 1, 3);
    lw.push_new(e1, 11).unwrap();
    lw.push_new(e2, 12).unwrap();
    assert!(lw.mark_faulty(1));
    assert!(matches!(
        lw.apply_append_entry(2, 1, e3, 13),
        unanime_kernel::AppendOutcome::PrevMismatch {
            conflict_idx: 1,
            conflict_term: 0
        }
    ));

    // D-3: start_real_election resets vol_log = persisted.log (dropping unpersisted config)
    let mut pers3 = PersistedState::bootstrap(voters);
    pers3.term = 1;
    let mut cand = crash_recover(
        cfg_for(1, ClockMode::BoundedUncertainty),
        pers3,
        ClockInterval::exact(10),
    );
    let bogus_cfg = Membership::simple(NodeSet::EMPTY.insert(1));
    let unpersisted_cfg = EntryMeta {
        index: 1,
        term: 1,
        parent_hash: 0,
        entry_hash: EntryMeta::compute_full_hash(
            1,
            1,
            0,
            0,
            0,
            ClockInterval::exact(11),
            0,
            0,
            0,
            EntryKind::LeaveJoint(bogus_cfg),
        ),
        payload_digest: 0,
        payload_bytes: 0,
        ts: ClockInterval::exact(11),
        key_hint: 0,
        client_id: 0,
        seq_no: 0,
        kind: EntryKind::LeaveJoint(bogus_cfg),
    };
    cand.volatile.vol_log.push_new(unpersisted_cfg, 11).unwrap();
    // Trigger election via TakeoverHandoff (persisted.log is still 3-voter!)
    let _ = step(
        &mut cand,
        Input::NetRecv {
            from: 2,
            msg: NetMsg::TakeoverHandoff {
                term: 1,
                target: 1,
                last_log_idx: 0,
            },
            now: ClockInterval::exact(12),
        },
    );
    assert_eq!(cand.volatile.role, Role::Candidate);
    assert_eq!(
        cand.volatile.vol_log.last_index(),
        0,
        "D-3: start_real_election MUST discard unpersisted vol_log entries"
    );

    // D-8: Delayed lower-term CtrlRepairResp::Nack MUST NOT truncate committed term-2 slot!
    let mut pers8 = PersistedState::bootstrap(voters);
    pers8.term = 2;
    let e1_t2 = make_entry(1, 2, 0, 1, 1);
    pers8.log.push_new(e1_t2, 10).unwrap();
    assert!(pers8.log.mark_faulty(1));
    let mut node8 = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        pers8,
        ClockInterval::exact(20),
    );
    for peer in [1u16, 3u16] {
        let _ = step(
            &mut node8,
            Input::NetRecv {
                from: peer,
                msg: NetMsg::CtrlRepairResp {
                    term: 1, // stale term < slot_term(2)
                    index: 1,
                    status: CtrlSlotStatus::Nack,
                },
                now: ClockInterval::exact(21),
            },
        );
    }
    assert_eq!(
        node8.persisted.log.last_index(),
        1,
        "D-8: stale-term Nacks MUST NOT satisfy nack_quorum and truncate term-2 slot"
    );

    // D-13 & D-14: Duplicate InstallSnapshot resend MUST NOT overwrite staged_snapshot_id,
    // and faulty prefix <= anchor.index MUST NOT skip snapshot install!
    let mut pers13 = PersistedState::bootstrap(voters);
    pers13.term = 2;
    pers13.log.push_new(e1, 11).unwrap();
    assert!(pers13.log.mark_faulty(1));
    let mut node13 = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        pers13,
        ClockInterval::exact(20),
    );
    node13.volatile.commit_index = 1; // committed but faulty slot 1!
    let snap_anchor = SnapshotAnchor {
        index: 1,
        term: 1,
        entry_hash: e1.entry_hash,
        parent_hash: 0,
        state_checksum: 0x99,
        last_included_ts: e1.ts,
        max_compacted_ts_latest: e1.ts.latest,
        membership: Membership::simple(voters),
        dedup_ring: DedupRing::new(),
    };
    let fx_s1 = step(
        &mut node13,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::InstallSnapshot {
                term: 2,
                anchor: snap_anchor,
            },
            now: ClockInterval::exact(21),
        },
    );
    let snap_pid1 = fx_vec(&fx_s1)
        .into_iter()
        .find_map(|e| match e {
            Effect::PersistSnapshot { persist_id, .. } => Some(persist_id),
            _ => None,
        })
        .expect("D-14: faulty prefix MUST install snapshot rather than skipping");
    // Second per-tick InstallSnapshot resend for same anchor MUST NOT overwrite staged_snapshot_id
    let fx_s2 = step(
        &mut node13,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::InstallSnapshot {
                term: 2,
                anchor: snap_anchor,
            },
            now: ClockInterval::exact(22),
        },
    );
    assert!(
        !fx_vec(&fx_s2)
            .iter()
            .any(|e| matches!(e, Effect::PersistSnapshot { .. })),
        "D-13: duplicate InstallSnapshot resend MUST NOT overwrite in-flight staged_snapshot_id"
    );
    let _ = step(
        &mut node13,
        Input::PersistAck {
            persist_id: snap_pid1,
            kind: PersistAckKind::Snapshot { anchor_index: 1 },
            now: ClockInterval::exact(23),
        },
    );
    assert_eq!(node13.persisted.log.anchor, snap_anchor);
    assert!(!node13.persisted.log.has_any_faulty());

    // D-24: AutoLeave MUST wait when liveness_fabric_enabled && current_lsu < max_lsu!
    let mut cfg24 = cfg_for(1, ClockMode::BoundedUncertainty);
    cfg24.liveness_fabric_enabled = true;
    let mut pers24 = PersistedState::bootstrap(voters);
    pers24.term = 1;
    pers24.voted_for = 1;
    let joint = Membership {
        voters_old: voters,
        voters_new: NodeSet::EMPTY.insert(1).insert(2).insert(4),
        learners: NodeSet::EMPTY.insert(3),
        outgoing_learners: NodeSet::EMPTY,
    };
    let ej = EntryMeta {
        index: 1,
        term: 1,
        parent_hash: 0,
        entry_hash: EntryMeta::compute_full_hash(
            1,
            1,
            0,
            0,
            0,
            ClockInterval::exact(10),
            0,
            0,
            0,
            EntryKind::EnterJoint(joint),
        ),
        payload_digest: 0,
        payload_bytes: 0,
        ts: ClockInterval::exact(10),
        key_hint: 0,
        client_id: 0,
        seq_no: 0,
        kind: EntryKind::EnterJoint(joint),
    };
    pers24.log.push_new(ej, 10).unwrap();
    let mut l24 = crash_recover(cfg24, pers24, ClockInterval::exact(10));
    l24.volatile.role = Role::Leader;
    l24.volatile.current_leader = 1;
    l24.volatile.commit_index = 1;
    l24.volatile.applied_index = 1;
    l24.volatile.max_lsu = 100;
    l24.volatile.current_lsu = 50; // LSU < MaxLSU!
    for p in l24.volatile.peers.iter_mut().take(4) {
        p.last_ack_tick = 10;
    }
    let _ = step(
        &mut l24,
        Input::Tick {
            now: ClockInterval::exact(11),
            retry_jitter: 0,
        },
    );
    assert_eq!(
        l24.volatile.vol_log.last_index(),
        1,
        "D-24: AutoLeave MUST NOT propose LeaveJoint while current_lsu < max_lsu"
    );
    l24.volatile.current_lsu = 100; // LSU == MaxLSU now!
    let _ = step(
        &mut l24,
        Input::Tick {
            now: ClockInterval::exact(12),
            retry_jitter: 0,
        },
    );
    assert_eq!(
        l24.volatile.vol_log.last_index(),
        2,
        "D-24: AutoLeave MUST propose LeaveJoint once current_lsu == max_lsu"
    );

    // D-25a: Uncommitted config removing self_id MUST NOT set removal_latch on crash_recover!
    let mut pers25 = PersistedState::bootstrap(voters);
    pers25.term = 1;
    let drop2 = EntryMeta {
        index: 1,
        term: 1,
        parent_hash: 0,
        entry_hash: EntryMeta::compute_full_hash(
            1,
            1,
            0,
            0,
            0,
            ClockInterval::exact(10),
            0,
            0,
            0,
            EntryKind::LeaveJoint(Membership::simple(NodeSet::EMPTY.insert(1).insert(3))),
        ),
        payload_digest: 0,
        payload_bytes: 0,
        ts: ClockInterval::exact(10),
        key_hint: 0,
        client_id: 0,
        seq_no: 0,
        kind: EntryKind::LeaveJoint(Membership::simple(NodeSet::EMPTY.insert(1).insert(3))),
    };
    pers25.log.push_new(drop2, 10).unwrap();
    let n25 = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        pers25,
        ClockInterval::exact(20),
    );
    assert!(
        !n25.volatile.removal_latch,
        "D-25a: uncommitted config entry MUST NOT brick live member via removal_latch on boot"
    );

    // D-27: Active Leader operating >= detect_ticks MUST NOT grant PreVote against itself!
    let mut l27 = make_leader(1, 1, ClockMode::BoundedUncertainty);
    let fx_pv = step(
        &mut l27,
        Input::NetRecv {
            from: 3,
            msg: NetMsg::PreVoteReq {
                term: 3,
                last_log_term: 0,
                last_log_idx: 0,
                bypass_leader_stickiness: false,
            },
            now: ClockInterval::exact(100), // >> detect_ticks after boot!
        },
    );
    assert!(
        fx_vec(&fx_pv).iter().any(|e| matches!(
            e,
            Effect::NetSendControl {
                to: 3,
                msg: NetMsg::PreVoteResp {
                    granted: false,
                    has_active_leader: true,
                    ..
                }
            }
        )),
        "D-27: active Leader MUST refuse unsolicited PreVote against itself"
    );

    // D-28: Heartbeat with >= MAX_STEP_EFFECTS pending applies MUST still emit AppendResp!
    let mut pers28 = PersistedState::bootstrap(voters);
    pers28.term = 1;
    let total28 = (MAX_STEP_EFFECTS as u64) + 5;
    let mut ph28 = 0u128;
    for i in 1..=total28 {
        let e = make_entry(i, 1, ph28, 3, i);
        ph28 = e.entry_hash;
        pers28.log.push_new(e, 10 + i).unwrap();
    }
    let mut f28 = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        pers28,
        ClockInterval::exact(100),
    );
    let fx28 = step(
        &mut f28,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 1,
                prev_idx: total28,
                prev_term: 1,
                prev_hash: ph28,
                entry: None,
                leader_commit: total28,
            },
            now: ClockInterval::exact(101),
        },
    );
    assert!(
        fx_vec(&fx28).iter().any(|e| matches!(
            e,
            Effect::NetSendControl {
                to: 1,
                msg: NetMsg::AppendResp {
                    success: true,
                    match_idx,
                    ..
                },
            } if *match_idx == total28
        )),
        "D-28: AppendResp MUST NOT be starved by >= MAX_STEP_EFFECTS pending applies"
    );

    // D-40: compute_full_hash distinguishes NoOp vs EndLease vs EnterJoint,
    // and heartbeat rejects mismatched prev_hash!
    let ts40 = ClockInterval::exact(10);
    let h_noop = EntryMeta::compute_full_hash(1, 1, 0, 0, 0, ts40, 0, 0, 0, EntryKind::NoOp);
    let h_end = EntryMeta::compute_full_hash(1, 1, 0, 0, 0, ts40, 0, 0, 0, EntryKind::EndLease);
    assert_ne!(
        h_noop, h_end,
        "D-40a: distinct entry kinds MUST produce distinct entry_hash"
    );
    let mut pers40 = PersistedState::bootstrap(voters);
    pers40.term = 1;
    pers40.log.push_new(e1, 10).unwrap();
    let mut f40 = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        pers40,
        ClockInterval::exact(20),
    );
    let fx40 = step(
        &mut f40,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::AppendReq {
                term: 1,
                prev_idx: 1,
                prev_term: 1,
                prev_hash: e1.entry_hash ^ 0xFF, // tampered prev_hash!
                entry: None,
                leader_commit: 1,
            },
            now: ClockInterval::exact(21),
        },
    );
    assert!(
        fx_vec(&fx40).iter().any(|e| matches!(
            e,
            Effect::NetSendControl {
                msg: NetMsg::AppendResp { success: false, .. },
                ..
            }
        )),
        "D-40c: heartbeat with mismatched prev_hash MUST reject"
    );
    assert_eq!(f40.volatile.commit_index, 0);
}

#[test]
fn verifier_r20_faulty_placeholder_self_repair_race_and_snapshot_short_circuit_match_idx() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);

    // 1. P0 (#20-1): Hollow `.faulty` placeholder with intact header `(term=2, entry_hash=H)`
    //    MUST NOT self-repair `persisted.log` after an intervening `become_follower` reverts `vol_log`!
    let e1_real = make_entry(1, 2, 0, 7, 1);
    let hollow_placeholder = EntryMeta {
        index: 1,
        term: 2,
        parent_hash: 0,
        entry_hash: e1_real.entry_hash,
        payload_digest: 0,
        payload_bytes: 0,
        ts: ClockInterval::exact(0),
        key_hint: 0,
        client_id: 0,
        seq_no: 0,
        kind: EntryKind::Data,
    };
    let mut pers = PersistedState::bootstrap(voters);
    pers.term = 2;
    pers.log.push_new(hollow_placeholder, 10).unwrap();
    assert!(pers.log.mark_faulty(1));

    let mut node = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        pers,
        ClockInterval::exact(20),
    );
    assert_eq!(node.volatile.role, Role::RecoveringHead);

    // CtrlRepairResp::Present(e1_real) repairs vol_log and emits PersistWalEntry(pid, e1_real)
    let fx_rep = step(
        &mut node,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::CtrlRepairResp {
                term: 2,
                index: 1,
                status: CtrlSlotStatus::Present(e1_real),
            },
            now: ClockInterval::exact(21),
        },
    );
    let wal_pid = fx_rep_pid(&fx_rep);
    assert!(!node.volatile.vol_log.is_faulty(1));
    assert_eq!(node.volatile.vol_log.get(1), Some(e1_real));

    // Higher-term AppendReq heartbeat triggers become_follower -> reverts vol_log = persisted.log,
    // but keeps the repair, whose write is still on its way.
    let mut kept = node;
    // Without the repair, vol_log holds the hollow_placeholder with its faulty bit set.
    assert!(node.volatile.vol_log.mark_faulty(1));
    for node in [&mut kept, &mut node] {
        let heartbeat = NetMsg::AppendReq {
            term: 3,
            prev_idx: 0,
            prev_term: 0,
            prev_hash: 0,
            entry: None,
            leader_commit: 0,
        };
        let input = Input::NetRecv {
            from: 3,
            msg: heartbeat,
            now: ClockInterval::exact(22),
        };
        let _ = step(node, input);
    }
    assert_eq!(kept.volatile.vol_log.get(1), Some(e1_real));
    assert!(!kept.volatile.vol_log.is_faulty(1));
    let ack = Input::PersistAck {
        persist_id: wal_pid,
        kind: PersistAckKind::Wal {
            durable_index: 1,
            durable_term: 2,
        },
        now: ClockInterval::exact(23),
    };
    let _ = step(&mut kept, ack);
    assert!(!kept.persisted.log.is_faulty(1));
    assert_eq!(kept.persisted.log.get(1), Some(e1_real));
    let _ = step(
        &mut node,
        Input::NetRecv {
            from: 3,
            msg: NetMsg::AppendReq {
                term: 3,
                prev_idx: 0,
                prev_term: 0,
                prev_hash: 0,
                entry: None,
                leader_commit: 0,
            },
            now: ClockInterval::exact(22),
        },
    );
    assert!(node.volatile.vol_log.is_faulty(1));

    // Delayed PersistAck(Wal, durable_index=1, durable_term=2) MUST be rejected as stale
    // instead of clearing faulty bit with hollow_placeholder!
    let _ = step(
        &mut node,
        Input::PersistAck {
            persist_id: wal_pid,
            kind: PersistAckKind::Wal {
                durable_index: 1,
                durable_term: 2,
            },
            now: ClockInterval::exact(23),
        },
    );
    assert!(
        node.persisted.log.is_faulty(1),
        "P0 (#20-1): stale PersistAck(Wal) MUST NOT clear faulty bit using hollow vol_log placeholder"
    );
    assert_eq!(node.volatile.role, Role::RecoveringHead);
    assert_eq!(node.persisted.log.get(1), Some(hollow_placeholder));

    // 2. P1 (#20-2): InstallSnapshot short-circuit MUST reply `match_idx: anchor.index`,
    //    NEVER volatile `commit_index` when commit_index exceeds persisted.log or crosses a faulty slot!
    let e1 = make_entry(1, 1, 0, 1, 1);
    let e2 = make_entry(2, 1, e1.entry_hash, 1, 2);
    let mut pers2 = PersistedState::bootstrap(voters);
    pers2.term = 2;
    pers2.log.push_new(e1, 11).unwrap();
    pers2.log.push_new(e2, 12).unwrap();
    assert!(pers2.log.mark_faulty(2)); // slot 1 intact, slot 2 faulty!

    let mut follower = crash_recover(
        cfg_for(2, ClockMode::BoundedUncertainty),
        pers2,
        ClockInterval::exact(30),
    );
    // Suppose commit_index = 3 (> persisted.log.last_index() = 2 AND crossing faulty slot 2!)
    follower.volatile.commit_index = 3;

    let snap_anchor = SnapshotAnchor {
        index: 1,
        term: 1,
        entry_hash: e1.entry_hash,
        parent_hash: 0,
        state_checksum: 0xAA,
        last_included_ts: e1.ts,
        max_compacted_ts_latest: e1.ts.latest,
        membership: Membership::simple(voters),
        dedup_ring: DedupRing::new(),
    };
    let fx_snap = step(
        &mut follower,
        Input::NetRecv {
            from: 1,
            msg: NetMsg::InstallSnapshot {
                term: 2,
                anchor: snap_anchor,
            },
            now: ClockInterval::exact(31),
        },
    );
    assert!(
        fx_vec(&fx_snap).iter().any(|e| matches!(
            e,
            Effect::NetSendControl {
                to: 1,
                msg: NetMsg::AppendResp {
                    term: 2,
                    success: true,
                    match_idx: 1,
                    ..
                }
            }
        )),
        "P1 (#20-2): InstallSnapshot short-circuit MUST advertise match_idx == anchor.index (1), NEVER undurable/faulty commit_index (3)"
    );
}

#[test]
fn handle_append_resp_advances_stalled_next_index_past_snapshot_anchor() {
    // Regression for InstallSnapshot livelock when next_index falls below anchor:
    // If peer 2 already matched up to `match_index = 10` (above compacted `anchor = 5`),
    // a stale conflict or backtrack can leave `p.next_index <= anchor.index <= p.match_index`.
    // When follower 2 short-circuits `InstallSnapshot(anchor=5)` with
    // `AppendResp { success: true, match_idx: 5 }`, `match_idx <= p.match_index`, so
    // `HandleAppendResp` MUST still advance `p.next_index` to at least `match_idx + 1` (6)
    // to break the `InstallSnapshot` livelock.
    let mut leader = make_leader(1, 2, ClockMode::LocalMonotonic);
    leader.volatile.peers[1].match_index = 10;
    leader.volatile.peers[1].next_index = 5;
    leader.volatile.peers[1].inflight_msgs = 1;

    let _ = step(
        &mut leader,
        Input::NetRecv {
            from: 2,
            msg: NetMsg::AppendResp {
                term: 2,
                success: true,
                match_idx: 5,
                conflict_idx: 0,
                conflict_term: 0,
            },
            now: ClockInterval::exact(50),
        },
    );

    assert_eq!(leader.volatile.peers[1].match_index, 10);
    assert_eq!(
        leader.volatile.peers[1].next_index, 6,
        "HandleAppendResp(success: true) must advance stalled next_index to at least match_idx + 1"
    );
}

fn fx_rep_pid(fx: &StepEffects) -> u64 {
    fx_vec(fx)
        .into_iter()
        .find_map(|e| match e {
            Effect::PersistWalEntry { persist_id, .. } => Some(persist_id),
            _ => None,
        })
        .expect("PersistWalEntry emitted")
}
