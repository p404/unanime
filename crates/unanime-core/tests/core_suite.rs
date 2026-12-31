//! End-to-end Phase-2 integration tests for `unanime-core`:
//! - Full 3-node cluster running `UnanimeReplica<NoopLiveness>` over `SuperblockStore` +
//!   `TwoRingWal` + `unanime-net` binary wire framing (64 KiB streaming payloads,
//!   LeaseGuard 0-RTT reads, leader RAM eviction, crash-restart straight from 2-ring WAL!),
//! - Avicenna/ADR `FailSlowCanary` (graded slowdown, severe stall early-report,
//!   `n=3` quorum-liveness guard, exponential anti-ping-pong cooldown),
//! - `NoopLiveness` zero-sized / zero-cost check & `StoreLivenessFabric` Joint LSU math.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::indexing_slicing)]

use std::collections::{BTreeMap, VecDeque};

use unanime_core::{
    CanaryDecision, ClockSource, FailSlowCanary, FailSlowConfig, FailSlowReason, LivenessProvider,
    ManualClock, NoopLiveness, StoreLivenessFabric, UnanimeReplica,
};
use unanime_kernel::{
    ClockMode, DedupRing, KernelConfig, Membership, NodeId, NodeSet, PersistAckKind,
    PersistedState, ReadAuth, Role,
};
use unanime_net::{DEFAULT_MAX_BODY_BYTES, LaneLimits, decode_envelope, encode_envelope};
use unanime_storage::{
    FaultyMemDevice, HEADER_SLOT_SIZE, SUPERBLOCK_TOTAL_BYTES, SuperblockRecord, SuperblockStore,
    TwoRingWal,
};

struct FullNode {
    replica: UnanimeReplica<NoopLiveness>,
    sb: SuperblockStore<FaultyMemDevice>,
    wal: TwoRingWal<FaultyMemDevice, FaultyMemDevice>,
    applied_bodies: BTreeMap<u64, Vec<u8>>,
}

fn make_cfg(id: NodeId) -> KernelConfig {
    KernelConfig {
        self_id: id,
        clock_mode: ClockMode::BoundedUncertainty,
        lease_delta: 40,
        drift_epsilon: 2,
        detect_ticks: 20,
        rank_stagger_ticks: 5,
        max_uncommitted_bytes: 32 * 1024 * 1024,
        max_inflight_msgs: 64,
        max_inflight_bytes: 16 * 1024 * 1024,
        liveness_fabric_enabled: false,
    }
}

fn make_full_node(id: NodeId, voters: NodeSet, clock: &ManualClock) -> FullNode {
    let sb_dev = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
    let sb_rec = SuperblockRecord::bootstrap(voters);
    let sb = SuperblockStore::format(sb_dev, sb_rec).unwrap();

    let prep_dev = FaultyMemDevice::new(4 * 1024 * 1024);
    let hdr_dev = FaultyMemDevice::new(64 * HEADER_SLOT_SIZE);
    let wal = TwoRingWal::new(prep_dev, hdr_dev, 1);

    let persisted = PersistedState::bootstrap(voters);
    let replica = UnanimeReplica::open(
        make_cfg(id),
        persisted,
        BTreeMap::new(),
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        clock.now(),
    )
    .expect("valid replica config");
    FullNode {
        replica,
        sb,
        wal,
        applied_bodies: BTreeMap::new(),
    }
}

fn pump_cluster(nodes: &mut [FullNode], clock: &ManualClock, ticks: u64) {
    let mut wire_queue: VecDeque<Vec<u8>> = VecDeque::new();
    for _ in 0..ticks {
        let now_ms = clock.advance(1);
        let now = clock.now();

        for node in nodes.iter_mut() {
            let _ = node.replica.tick(now, 0, now_ms);
        }

        // Drain ReadyWork -> real 4-copy Superblock + 2-ring WAL + binary wire codec!
        for _ in 0..8 {
            let mut progressed = false;
            for node in nodes.iter_mut() {
                let work = node.replica.take_ready();
                if work.is_empty() {
                    continue;
                }
                progressed = true;

                // 1. Persist HardStates on 4-copy serial write-verify superblock
                for (pid, term, voted_for) in work.persist_hard_states {
                    let mut next = node.sb.current().next_update();
                    next.term = term;
                    next.voted_for = voted_for;
                    node.sb.commit_update(next).expect("4-copy superblock 3/4");
                    node.replica.step_persist_ack(
                        pid,
                        PersistAckKind::HardState { term, voted_for },
                        now,
                    );
                }

                // 2. Persist WAL entries on 2-ring WAL (`wal_prepares` -> `wal_headers` -> single sync)
                for (pid, entry, body, truncate_suffix) in work.persist_wal {
                    node.wal
                        .append_and_sync_with_truncate(entry, &body, truncate_suffix)
                        .expect("2-ring WAL sync");
                    node.replica.step_persist_ack(
                        pid,
                        PersistAckKind::Wal {
                            durable_index: entry.index,
                            durable_term: entry.term,
                        },
                        now,
                    );
                }

                // 3. Apply locally durable committed entries
                for (entry, body, is_dup) in work.applies {
                    if !is_dup {
                        node.applied_bodies.insert(entry.index, body);
                    }
                }

                // 4. Encode outbound envelopes through zero-protoc CRC32C wire codec
                for env in work.sends {
                    wire_queue.push_back(encode_envelope(&env));
                }
            }

            // Deliver wire frames through decode_envelope
            while let Some(raw) = wire_queue.pop_front() {
                progressed = true;
                let env = decode_envelope(&raw, DEFAULT_MAX_BODY_BYTES).expect("wire decode");
                let dst = (env.to - 1) as usize;
                nodes[dst].replica.step_wire(env, now, now_ms, 300);
            }

            if !progressed {
                break;
            }
        }
    }
}

#[test]
fn full_3az_stack_end_to_end_streaming_wal_lease_reads_eviction_and_disk_recovery() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let clock = ManualClock::new(ClockMode::BoundedUncertainty, 10, 1);
    let mut nodes = vec![
        make_full_node(1, voters, &clock),
        make_full_node(2, voters, &clock),
        make_full_node(3, voters, &clock),
    ];

    // Elect leader
    pump_cluster(&mut nodes, &clock, 40);
    let leader_idx = nodes
        .iter()
        .position(|n| n.replica.role() == Role::Leader)
        .expect("leader elected");

    // Propose 4 streaming 64 KiB WAL payloads
    let mut expected_payloads = Vec::new();
    for seq in 1..=4u64 {
        let body = vec![(seq as u8).wrapping_mul(37); 64 * 1024];
        let assigned = nodes[leader_idx]
            .replica
            .propose(77, seq, 1, body.clone(), clock.now())
            .expect("proposal admitted");
        assert_eq!(assigned, seq);
        expected_payloads.push((seq, body));
        pump_cluster(&mut nodes, &clock, 6);
    }

    // Verify ALL 3 replicas applied the exact 64 KiB bodies in log order
    for n in &nodes {
        assert_eq!(n.replica.commit_index(), 4);
        assert_eq!(n.replica.applied_index(), 4);
        for (idx, expected) in &expected_payloads {
            assert_eq!(n.applied_bodies.get(idx), Some(expected));
        }
    }

    // Verify 0-RTT LeaseGuard read succeeds on leader
    let auth = nodes[leader_idx].replica.authorize_read(1, clock.now());
    assert!(matches!(auth, ReadAuth::LocalImmediate { read_index: 4 }));

    // Verify Layer 3 zero-unbounded-leader-RAM eviction
    let evicted = nodes[leader_idx].replica.evict_committed_payloads(1);
    assert!(
        evicted >= 3,
        "older committed payloads must be evicted from leader RAM"
    );

    // Crash & recover follower from its REAL 4-copy superblock + 2-ring WAL on disk!
    let follower_idx = (leader_idx + 1) % 3;
    let sb_clone = nodes[follower_idx].sb.device().clone();
    let (sb_reopen, plan) = SuperblockStore::open(sb_clone).expect("reopen 4-copy superblock");
    assert!(plan.is_clean());
    let sb_rec = sb_reopen.current();

    let wal_report = nodes[follower_idx]
        .wal
        .recover(sb_rec.snapshot_anchor, 4, clock.now().earliest)
        .expect("recover 2-ring WAL");
    assert!(wal_report.faulty_indices.is_empty());
    assert_eq!(wal_report.log.last_index(), 4);
    assert_eq!(wal_report.payloads.get(&4), Some(&expected_payloads[3].1));

    let recovered_persisted = PersistedState {
        term: sb_rec.term,
        voted_for: sb_rec.voted_for,
        log: wal_report.log,
        fortified_lead: sb_rec.fortified_lead,
        fortified_lead_epoch: sb_rec.fortified_lead_epoch,
        dedup: DedupRing::new(),
    };
    nodes[follower_idx].replica = UnanimeReplica::open(
        make_cfg((follower_idx + 1) as NodeId),
        recovered_persisted,
        wal_report.payloads,
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        clock.now(),
    )
    .expect("valid recovered config");
    nodes[follower_idx].applied_bodies.clear();

    // Leader proposes entry 5 -> recovered follower replicates & commits smoothly!
    let body5 = vec![0xEE; 64 * 1024];
    nodes[leader_idx]
        .replica
        .propose(77, 5, 1, body5.clone(), clock.now())
        .expect("propose 5");
    pump_cluster(&mut nodes, &clock, 12);
    assert_eq!(nodes[follower_idx].replica.commit_index(), 5);
    assert_eq!(nodes[follower_idx].applied_bodies.get(&5), Some(&body5));
}

#[test]
fn fail_slow_canary_detects_graded_and_severe_stalls_with_quorum_guard_and_cooldown() {
    let mut canary = FailSlowCanary::new(FailSlowConfig::default());

    // 1. Healthy baseline across 10 buckets (real ~3 ms, shadow ~2 ms)
    for b in 0..10u64 {
        let t = 1000 + b * 50;
        canary.record_shadow_probe_ack(t, 1200, 1300, 800, 10);
        canary.record_real_latency_us(t, 3000);
    }
    assert_eq!(canary.evaluate(1450, 10, 10), CanaryDecision::Healthy);

    // 2. Graded leader slowdown across 6 buckets (real = 30 ms, shadow = 2 ms)
    for b in 0..6u64 {
        let t = 2000 + b * 50;
        canary.record_shadow_probe_ack(t, 1000, 1100, 700, 10);
        canary.record_real_latency_us(t, 30_000);
    }
    // Check n=3 quorum-liveness guard: if lag > 4, MUST suppress!
    assert_eq!(
        canary.evaluate(2260, 10, 20),
        CanaryDecision::SuppressedQuorumGuard
    );
    // Check n=3 quorum-liveness guard: if R2 silent > 100 ms, MUST suppress!
    assert_eq!(
        canary.evaluate(2400, 10, 10),
        CanaryDecision::SuppressedQuorumGuard
    );

    // With fresh R2 ack & bounded lag -> MUST trigger sustained graded rotation!
    canary.record_shadow_probe_ack(2280, 1000, 1100, 700, 10);
    assert!(matches!(
        canary.evaluate(2280, 10, 10),
        CanaryDecision::RotateLeader(FailSlowReason::SustainedGradedSlowdown { slow_buckets: 6 })
    ));

    // Immediately re-evaluating MUST hit 10 s anti-ping-pong cooldown!
    assert!(matches!(
        canary.evaluate(2300, 10, 10),
        CanaryDecision::SuppressedCooldown { until_ms: 12_280 }
    ));

    // 3. Severe NVMe stall via ADR *at-least* early-report (2 buckets > 250 ms while shadow < 20 ms)
    let t_after_cd = 13_000;
    for b in 0..2u64 {
        let t = t_after_cd + b * 50;
        canary.record_shadow_probe_ack(t, 1500, 1500, 800, 20);
        canary.record_inflight_real_age_us(t, 300_000);
    }
    assert!(matches!(
        canary.evaluate(t_after_cd + 60, 20, 20),
        CanaryDecision::RotateLeader(FailSlowReason::SevereLeaderStall { severe_buckets: 2 })
    ));
    // 2nd consecutive rotation doubles cooldown to 20 s!
    assert!(matches!(
        canary.evaluate(t_after_cd + 70, 20, 20),
        CanaryDecision::SuppressedCooldown { until_ms: 33_060 }
    ));
}

#[test]
fn liveness_provider_noop_is_zero_cost_and_fabric_computes_joint_lsu() {
    const { assert!(std::mem::size_of::<NoopLiveness>() == 0) };
    const { assert!(!NoopLiveness::ENABLED) };
    const { assert!(StoreLivenessFabric::ENABLED) };

    let mut fab = StoreLivenessFabric::new();
    fab.note_peer_support(1, 100);
    fab.note_peer_support(2, 80);
    fab.note_peer_support(3, 40);
    fab.note_peer_support(4, 10);

    let simple = Membership::simple(NodeSet::EMPTY.insert(1).insert(2).insert(3));
    // Majority of {100, 80, 40} has min = 80 (quorum {1, 2})
    assert_eq!(fab.current_lsu(simple), 80);

    // Joint Consensus ({1,2,3}, {1,2,4}): C_old LSU=80, C_new {100, 80, 10} LSU=80 -> min=80
    let joint = Membership {
        voters_old: NodeSet::EMPTY.insert(1).insert(2).insert(3),
        voters_new: NodeSet::EMPTY.insert(1).insert(2).insert(4),
        learners: NodeSet::EMPTY.insert(3),
        outgoing_learners: NodeSet::EMPTY,
    };
    assert_eq!(fab.current_lsu(joint), 80);

    // Drop peer 2 support -> C_old {100, 40, 0} LSU=40, C_new {100, 10, 0} LSU=10 -> min=10!
    fab.drop_peer_support(2);
    assert_eq!(fab.current_lsu(joint), 10);
}

#[test]
fn stage0_defects_d1_d4_d5_rejected_fail_closed() {
    use unanime_core::ConfigError;
    use unanime_kernel::{EntryKind, EntryMeta, NetMsg};
    use unanime_net::{Lane, WireEnvelope, WirePayload};

    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let clock = ManualClock::new(ClockMode::BoundedUncertainty, 10, 1);

    // D-5: Fail-closed config validation rejects self_id=0, lease_delta=0, detect_ticks=0,
    // LocalMonotonic lease_delta<=drift_epsilon, and each zero flow-control cap individually.
    assert!(unanime_core::ReadyWork::default().is_empty());
    let mut bad_id = make_cfg(0);
    let err_id = UnanimeReplica::open(
        bad_id,
        PersistedState::bootstrap(voters),
        BTreeMap::new(),
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        clock.now(),
    )
    .err()
    .unwrap();
    assert_eq!(err_id, ConfigError::InvalidSelfId(0));
    assert!(err_id.to_string().contains("self_id"));

    bad_id.self_id = 1;
    bad_id.lease_delta = 0;
    assert_eq!(
        UnanimeReplica::open(
            bad_id,
            PersistedState::bootstrap(voters),
            BTreeMap::new(),
            NoopLiveness,
            LaneLimits::default(),
            FailSlowConfig::default(),
            clock.now(),
        )
        .err(),
        Some(ConfigError::ZeroLeaseDelta)
    );
    let mut bad_mono = make_cfg(1);
    bad_mono.clock_mode = ClockMode::LocalMonotonic;
    bad_mono.lease_delta = 2;
    bad_mono.drift_epsilon = 2;
    assert_eq!(
        UnanimeReplica::open(
            bad_mono,
            PersistedState::bootstrap(voters),
            BTreeMap::new(),
            NoopLiveness,
            LaneLimits::default(),
            FailSlowConfig::default(),
            clock.now(),
        )
        .err(),
        Some(ConfigError::LeaseDeltaNotAboveDrift {
            lease_delta: 2,
            drift_epsilon: 2,
        })
    );
    // BoundedUncertainty with drift_epsilon == lease_delta is still valid (kills `&& -> ||`).
    let mut ok_mode_a = make_cfg(1);
    ok_mode_a.clock_mode = ClockMode::BoundedUncertainty;
    ok_mode_a.lease_delta = 5;
    ok_mode_a.drift_epsilon = 5;
    assert!(
        UnanimeReplica::open(
            ok_mode_a,
            PersistedState::bootstrap(voters),
            BTreeMap::new(),
            NoopLiveness,
            LaneLimits::default(),
            FailSlowConfig::default(),
            clock.now(),
        )
        .is_ok()
    );
    // Valid LocalMonotonic with lease_delta > drift_epsilon is also accepted.
    let mut ok_mode_b = make_cfg(1);
    ok_mode_b.clock_mode = ClockMode::LocalMonotonic;
    ok_mode_b.lease_delta = 10;
    ok_mode_b.drift_epsilon = 2;
    assert!(
        UnanimeReplica::open(
            ok_mode_b,
            PersistedState::bootstrap(voters),
            BTreeMap::new(),
            NoopLiveness,
            LaneLimits::default(),
            FailSlowConfig::default(),
            clock.now(),
        )
        .is_ok()
    );
    // Each zero flow-control cap MUST be rejected individually (kills `|| -> &&`).
    for zero_field in 0..3 {
        let mut bad_fc = make_cfg(1);
        match zero_field {
            0 => bad_fc.max_inflight_msgs = 0,
            1 => bad_fc.max_inflight_bytes = 0,
            _ => bad_fc.max_uncommitted_bytes = 0,
        }
        assert_eq!(
            UnanimeReplica::open(
                bad_fc,
                PersistedState::bootstrap(voters),
                BTreeMap::new(),
                NoopLiveness,
                LaneLimits::default(),
                FailSlowConfig::default(),
                clock.now(),
            )
            .err(),
            Some(ConfigError::ZeroFlowControlBound)
        );
    }

    // D-4: Inbound AppendReq with forged/mismatched payload digest MUST be dropped before kernel!
    let mut r = UnanimeReplica::open(
        make_cfg(2),
        PersistedState::bootstrap(voters),
        BTreeMap::new(),
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        clock.now(),
    )
    .unwrap();
    assert_eq!(r.rejected_corrupt_wire_frames(), 0);
    let forged_entry = EntryMeta {
        index: 1,
        term: 1,
        parent_hash: 0,
        entry_hash: 0x1234,
        payload_digest: 0xDEAD_BEEF, // does NOT match b"forged"
        payload_bytes: 6,
        ts: clock.now(),
        key_hint: 1,
        client_id: 1,
        seq_no: 1,
        kind: EntryKind::Data,
    };
    let forged_env = WireEnvelope {
        from: 1,
        to: 2,
        lane: Lane::Data,
        payload: WirePayload::Consensus {
            msg: NetMsg::AppendReq {
                term: 1,
                prev_idx: 0,
                prev_term: 0,
                prev_hash: 0,
                entry: Some(forged_entry),
                leader_commit: 0,
            },
            body: b"forged".to_vec(),
        },
    };
    r.step_wire(forged_env.clone(), clock.now(), 10, 200);
    assert_eq!(r.rejected_corrupt_wire_frames(), 1);
    r.step_wire(forged_env, clock.now(), 10, 200);
    assert_eq!(r.rejected_corrupt_wire_frames(), 2);
    assert_eq!(r.kernel_state().volatile.vol_log.last_index(), 0);

    // D-1: Evicted hot payload reports missing_payload_fetches instead of hollow body,
    // and `provide_wal_payload` hydrates subsequent outbound CtrlRepairResp!
    let body_bytes = b"hydrated-wal-body".to_vec();
    let digest = unanime_storage::payload_digest_128(&body_bytes);
    let ts = clock.now();
    let entry_hash = EntryMeta::compute_hash(1, 1, 0, digest, ts, 9, 1);
    let mut persisted = PersistedState::bootstrap(voters);
    persisted.term = 1;
    let entry = EntryMeta {
        index: 1,
        term: 1,
        parent_hash: 0,
        entry_hash,
        payload_digest: digest,
        payload_bytes: body_bytes.len() as u32,
        ts,
        key_hint: 1,
        client_id: 9,
        seq_no: 1,
        kind: EntryKind::Data,
    };
    persisted.log.push_new(entry, ts.earliest).unwrap();
    let mut r_rep = UnanimeReplica::open(
        make_cfg(1),
        persisted,
        BTreeMap::new(), // evicted hot cache!
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        clock.now(),
    )
    .unwrap();
    let repair_req = WireEnvelope {
        from: 2,
        to: 1,
        lane: Lane::Control,
        payload: WirePayload::Consensus {
            msg: NetMsg::CtrlRepairReq { term: 1, index: 1 },
            body: Vec::new(),
        },
    };
    r_rep.step_wire(repair_req.clone(), clock.now(), 10, 200);
    let w_miss = r_rep.take_ready();
    assert!(
        w_miss
            .missing_payload_fetches
            .iter()
            .any(|(idx, _, _, _)| *idx == 1)
    );
    assert!(w_miss.sends.is_empty());

    // Now hydrate from WAL via `provide_wal_payload` and retry CtrlRepairReq:
    r_rep.provide_wal_payload(1, body_bytes.clone());
    r_rep.step_wire(repair_req, clock.now(), 10, 200);
    let w_hit = r_rep.take_ready();
    assert!(w_hit.missing_payload_fetches.is_empty());
    let sent = w_hit
        .sends
        .into_iter()
        .find(|e| e.to == 2)
        .expect("hydrated CtrlRepairResp sent");
    assert!(matches!(
        sent.payload,
        WirePayload::Consensus {
            msg: NetMsg::CtrlRepairResp { index: 1, .. },
            ref body
        } if body == &body_bytes
    ));
}

#[test]
fn regression_digest_keyed_cache_cross_peer_control_removal_latch_and_fail_slow() {
    use unanime_core::ConfigError;
    use unanime_kernel::{EntryKind, EntryMeta, NetMsg};
    use unanime_net::{Lane, WireEnvelope, WirePayload};

    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let clock = ManualClock::new(ClockMode::BoundedUncertainty, 10, 1);

    // 1. P1-12: Zero LaneLimits or zero FailSlowConfig bucket caps MUST fail closed at open!
    let bad_lane = LaneLimits {
        max_data_msgs: 0,
        ..LaneLimits::default()
    };
    assert_eq!(
        UnanimeReplica::open(
            make_cfg(1),
            PersistedState::bootstrap(voters),
            BTreeMap::new(),
            NoopLiveness,
            bad_lane,
            FailSlowConfig::default(),
            clock.now(),
        )
        .err(),
        Some(ConfigError::ZeroFlowControlBound)
    );
    let bad_fs = FailSlowConfig {
        min_severe_buckets: 0,
        ..FailSlowConfig::default()
    };
    assert_eq!(
        UnanimeReplica::open(
            make_cfg(1),
            PersistedState::bootstrap(voters),
            BTreeMap::new(),
            NoopLiveness,
            LaneLimits::default(),
            bad_fs,
            clock.now(),
        )
        .err(),
        Some(ConfigError::ZeroFlowControlBound)
    );

    // 2. S5-P0-8: Delayed term-1 AppendReq MUST NOT poison hot_payloads for term-2 entry at index 1!
    let mut r = UnanimeReplica::open(
        make_cfg(2),
        PersistedState::bootstrap(voters),
        BTreeMap::new(),
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        clock.now(),
    )
    .unwrap();
    let body_t2 = b"authoritative-term-2-body".to_vec();
    let dig_t2 = unanime_storage::payload_digest_128(&body_t2);
    let e_t2 = EntryMeta {
        index: 1,
        term: 2,
        parent_hash: 0,
        entry_hash: EntryMeta::compute_hash(1, 2, 0, dig_t2, clock.now(), 1, 1),
        payload_digest: dig_t2,
        payload_bytes: body_t2.len() as u32,
        ts: clock.now(),
        key_hint: 1,
        client_id: 1,
        seq_no: 1,
        kind: EntryKind::Data,
    };
    r.step_wire(
        WireEnvelope {
            from: 1,
            to: 2,
            lane: Lane::Data,
            payload: WirePayload::Consensus {
                msg: NetMsg::AppendReq {
                    term: 2,
                    prev_idx: 0,
                    prev_term: 0,
                    prev_hash: 0,
                    entry: Some(e_t2),
                    leader_commit: 0,
                },
                body: body_t2.clone(),
            },
        },
        clock.now(),
        10,
        200,
    );
    let w1 = r.take_ready();
    assert!(
        w1.persist_wal.is_empty(),
        "Bug 19: WAL entry of term 2 MUST wait until HardState(term=2) is acknowledged"
    );
    for (pid, term, voted_for) in w1.persist_hard_states {
        r.step_persist_ack(
            pid,
            PersistAckKind::HardState { term, voted_for },
            clock.now(),
        );
    }
    let w2 = r.take_ready();
    assert_eq!(w2.persist_wal.len(), 1);
    for (pid, entry, body, _trunc) in w2.persist_wal {
        assert_eq!(body, body_t2);
        r.step_persist_ack(
            pid,
            PersistAckKind::Wal {
                durable_index: entry.index,
                durable_term: entry.term,
            },
            clock.now(),
        );
    }
    let _ = r.take_ready();

    // Now a delayed term-1 leader sends a self-consistent AppendReq at index 1 with a DIFFERENT body!
    let body_t1 = b"stale-term-1-poison".to_vec();
    let dig_t1 = unanime_storage::payload_digest_128(&body_t1);
    let e_t1 = EntryMeta {
        index: 1,
        term: 1,
        parent_hash: 0,
        entry_hash: EntryMeta::compute_hash(1, 1, 0, dig_t1, clock.now(), 9, 9),
        payload_digest: dig_t1,
        payload_bytes: body_t1.len() as u32,
        ts: clock.now(),
        key_hint: 1,
        client_id: 9,
        seq_no: 9,
        kind: EntryKind::Data,
    };
    r.step_wire(
        WireEnvelope {
            from: 3,
            to: 2,
            lane: Lane::Data,
            payload: WirePayload::Consensus {
                msg: NetMsg::AppendReq {
                    term: 1,
                    prev_idx: 0,
                    prev_term: 0,
                    prev_hash: 0,
                    entry: Some(e_t1),
                    leader_commit: 0,
                },
                body: body_t1,
            },
        },
        clock.now(),
        11,
        200,
    );
    // Commit term-2 entry 1 via heartbeat -> ApplyCommitted MUST deliver body_t2, NOT body_t1!
    r.step_wire(
        WireEnvelope {
            from: 1,
            to: 2,
            lane: Lane::Control,
            payload: WirePayload::Consensus {
                msg: NetMsg::AppendReq {
                    term: 2,
                    prev_idx: 1,
                    prev_term: 2,
                    prev_hash: e_t2.entry_hash,
                    entry: None,
                    leader_commit: 1,
                },
                body: Vec::new(),
            },
        },
        clock.now(),
        12,
        200,
    );
    let w_apply = r.take_ready();
    assert_eq!(w_apply.applies.len(), 1);
    assert_eq!(
        w_apply.applies[0].1, body_t2,
        "S5-P0-8: ApplyCommitted MUST deliver exact term-2 body, immune to stale term-1 cache poison!"
    );

    // 3. P1-10: Once RemovalLatch closes, driver suppresses zombie ShadowProbeAck & proposals!
    r.removal_latch().close();
    assert!(
        r.propose(1, 99, 1, b"zombie".to_vec(), clock.now())
            .is_none()
    );
    r.step_wire(
        WireEnvelope {
            from: 3,
            to: 2,
            lane: Lane::Control,
            payload: WirePayload::ShadowProbe {
                probe_id: 1,
                sender_ts_us: 1000,
                sender_scratch_fsync_us: 200,
            },
        },
        clock.now(),
        13,
        200,
    );
    let w_removed = r.take_ready();
    assert!(
        w_removed.sends.is_empty(),
        "P1-10: removed replica MUST emit zero zombie sends!"
    );

    // 4. P1-12: FailSlowCanary::on_leader_change clears old leader's slow samples & enforces cooldown!
    let mut canary = FailSlowCanary::new(FailSlowConfig::default());
    for b in 0..6u64 {
        let t = 1000 + b * 50;
        canary.record_shadow_probe_ack(t, 1500, 1500, 800, 10);
        canary.record_real_latency_us(t, 25_000);
    }
    canary.on_leader_change(1300);
    assert!(matches!(
        canary.evaluate(1310, 10, 10),
        CanaryDecision::SuppressedCooldown { .. }
    ));
}

fn establish_follower_leader(
    replica: &mut UnanimeReplica<NoopLiveness>,
    leader: NodeId,
    term: u64,
    leader_commit: u64,
    clock: &ManualClock,
    now_ms: u64,
) {
    use unanime_kernel::NetMsg;
    use unanime_net::{Lane, WireEnvelope, WirePayload};

    let self_id = replica.kernel_state().cfg.self_id;
    replica.step_wire(
        WireEnvelope {
            from: leader,
            to: self_id,
            lane: Lane::Control,
            payload: WirePayload::Consensus {
                msg: NetMsg::AppendReq {
                    term,
                    prev_idx: 0,
                    prev_term: 0,
                    prev_hash: 0,
                    entry: None,
                    leader_commit,
                },
                body: Vec::new(),
            },
        },
        clock.now(),
        now_ms,
        200,
    );
    let w = replica.take_ready();
    for (pid, hs_term, voted_for) in w.persist_hard_states {
        replica.step_persist_ack(
            pid,
            PersistAckKind::HardState {
                term: hs_term,
                voted_for,
            },
            clock.now(),
        );
    }
    let _ = replica.take_ready();
}

#[test]
fn shadow_probe_nonce_correlation_and_rejections() {
    use unanime_core::driver::MAX_PENDING_SHADOW_PROBES;
    use unanime_net::{Lane, WireEnvelope, WirePayload};

    let voters4 = NodeSet::EMPTY.insert(1).insert(2).insert(3).insert(4);
    let clock = ManualClock::new(ClockMode::BoundedUncertainty, 10, 1);

    let mut r2 = UnanimeReplica::open(
        make_cfg(2),
        PersistedState::bootstrap(voters4),
        BTreeMap::new(),
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        clock.now(),
    )
    .unwrap();
    let mut r3 = UnanimeReplica::open(
        make_cfg(3),
        PersistedState::bootstrap(voters4),
        BTreeMap::new(),
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        clock.now(),
    )
    .unwrap();

    establish_follower_leader(&mut r2, 1, 1, 0, &clock, 900);
    establish_follower_leader(&mut r3, 1, 1, 0, &clock, 900);
    assert_eq!(r2.role(), Role::Follower);
    assert_eq!(r2.current_leader(), 1);

    // send_shadow_probe rejects self, current leader, and non-voters.
    assert_eq!(r2.send_shadow_probe(2, 1000, 1000), None);
    assert_eq!(r2.send_shadow_probe(1, 1000, 1000), None);
    assert_eq!(r2.send_shadow_probe(5, 1000, 1000), None);
    assert_eq!(r2.send_shadow_probe(0, 1000, 1000), None);
    assert!(r2.take_ready().sends.is_empty());

    // Valid send_shadow_probe allocates monotonic probe_id = 1 and enqueues on Lane::Control.
    let pid1 = r2
        .send_shadow_probe(3, 1000, 1000)
        .expect("probe to distinct non-leader voter");
    assert_eq!(pid1, 1);
    let sends = r2.take_ready().sends;
    assert_eq!(sends.len(), 1);
    assert_eq!(sends[0].from, 2);
    assert_eq!(sends[0].to, 3);
    assert_eq!(sends[0].lane, Lane::Control);
    assert_eq!(
        sends[0].payload,
        WirePayload::ShadowProbe {
            probe_id: 1,
            sender_ts_us: 1_000_000,
            sender_scratch_fsync_us: 1000,
        }
    );

    // Roundtrip through real peer r3 to produce the authentic ShadowProbeAck.
    r3.step_wire(sends[0].clone(), clock.now(), 1001, 1200);
    let r3_sends = r3.take_ready().sends;
    assert_eq!(r3_sends.len(), 1);
    let valid_ack = r3_sends[0].clone();
    assert_eq!(valid_ack.lane, Lane::Control);

    // 1. Unknown probe_id ack is rejected (does NOT feed FailSlowCanary).
    r2.step_wire(
        WireEnvelope {
            from: 3,
            to: 2,
            lane: Lane::Control,
            payload: WirePayload::ShadowProbeAck {
                probe_id: 999,
                sender_ts_us: 1_000_000,
                responder_scratch_fsync_us: 1200,
                responder_commit_index: 0,
            },
        },
        clock.now(),
        1002,
        1000,
    );
    assert_eq!(
        r2.canary_mut().evaluate(1002, 0, 0),
        CanaryDecision::SuppressedQuorumGuard
    );

    // 2. Wrong-peer ack (from distinct non-leader voter 4 spoofing probe_id 1) is rejected
    //    AND must NOT evict peer 3's pending probe!
    r2.step_wire(
        WireEnvelope {
            from: 4,
            to: 2,
            lane: Lane::Control,
            payload: WirePayload::ShadowProbeAck {
                probe_id: pid1,
                sender_ts_us: 1_000_000,
                responder_scratch_fsync_us: 1200,
                responder_commit_index: 0,
            },
        },
        clock.now(),
        1002,
        1000,
    );
    assert_eq!(
        r2.canary_mut().evaluate(1002, 0, 0),
        CanaryDecision::SuppressedQuorumGuard
    );

    // 3. Leader ack spoofing probe_id 1 is rejected AND must NOT evict peer 3's pending probe!
    r2.step_wire(
        WireEnvelope {
            from: 1,
            to: 2,
            lane: Lane::Control,
            payload: WirePayload::ShadowProbeAck {
                probe_id: pid1,
                sender_ts_us: 1_000_000,
                responder_scratch_fsync_us: 1200,
                responder_commit_index: 0,
            },
        },
        clock.now(),
        1002,
        1000,
    );
    assert_eq!(
        r2.canary_mut().evaluate(1002, 0, 0),
        CanaryDecision::SuppressedQuorumGuard
    );

    // 4. Genuine correlated ack from peer 3 feeds FailSlowCanary!
    r2.step_wire(valid_ack.clone(), clock.now(), 1002, 1000);
    assert_eq!(
        r2.canary_mut().evaluate(1002, 0, 0),
        CanaryDecision::Healthy
    );

    // 5. Duplicate late replay of probe_id 1 after silence window is rejected!
    assert_eq!(
        r2.canary_mut().evaluate(1200, 0, 0),
        CanaryDecision::SuppressedQuorumGuard
    );
    r2.step_wire(valid_ack, clock.now(), 1200, 1000);
    assert_eq!(
        r2.canary_mut().evaluate(1200, 0, 0),
        CanaryDecision::SuppressedQuorumGuard
    );

    // 6. Correlated RTT calculation uses locally recorded sent_ms (`(now_ms - sent_ms) * 1000`):
    //    25 ms RTT => shadow_total = 26_000 us >= healthy_shadow_max_us (20_000), so no severe stall;
    //    2 ms RTT  => shadow_total = 3_200 us < 20_000, triggering SevereLeaderStall!
    for b in 0..2u64 {
        let sent_ms = 2000 + b * 50;
        let pid = r2.send_shadow_probe(3, sent_ms, 1000).unwrap();
        assert_eq!(pid, 2 + b);
        let _ = r2.take_ready();
        r2.step_wire(
            WireEnvelope {
                from: 3,
                to: 2,
                lane: Lane::Control,
                payload: WirePayload::ShadowProbeAck {
                    probe_id: pid,
                    sender_ts_us: 0, // ignored in favor of locally recorded sent_ms
                    responder_scratch_fsync_us: 1000,
                    responder_commit_index: 0,
                },
            },
            clock.now(),
            sent_ms + 25,
            1000,
        );
        r2.canary_mut()
            .record_inflight_real_age_us(sent_ms + 25, 300_000);
    }
    assert_eq!(
        r2.canary_mut().evaluate(2075, 0, 0),
        CanaryDecision::Healthy
    );

    for b in 0..2u64 {
        let sent_ms = 3000 + b * 50;
        let pid = r2.send_shadow_probe(3, sent_ms, 1000).unwrap();
        let _ = r2.take_ready();
        r2.step_wire(
            WireEnvelope {
                from: 3,
                to: 2,
                lane: Lane::Control,
                payload: WirePayload::ShadowProbeAck {
                    probe_id: pid,
                    sender_ts_us: sent_ms * 1000,
                    responder_scratch_fsync_us: 1200,
                    responder_commit_index: 0,
                },
            },
            clock.now(),
            sent_ms + 2,
            1000,
        );
        r2.canary_mut()
            .record_inflight_real_age_us(sent_ms + 2, 300_000);
    }
    assert!(matches!(
        r2.canary_mut().evaluate(3052, 0, 0),
        CanaryDecision::RotateLeader(FailSlowReason::SevereLeaderStall { severe_buckets: 2 })
    ));

    // 7. Mid-flight leader promotion: probe sent to follower 3, then peer 3 becomes leader;
    //    late ShadowProbeAck from new leader 3 MUST be rejected despite matching pending probe_id!
    let voters3 = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let mut r_mid = UnanimeReplica::open(
        make_cfg(2),
        PersistedState::bootstrap(voters3),
        BTreeMap::new(),
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        clock.now(),
    )
    .unwrap();
    establish_follower_leader(&mut r_mid, 1, 1, 0, &clock, 1000);
    let mid_pid = r_mid.send_shadow_probe(3, 1000, 1000).unwrap();
    let _ = r_mid.take_ready();
    establish_follower_leader(&mut r_mid, 3, 2, 0, &clock, 1010);
    assert_eq!(r_mid.current_leader(), 3);
    // Past on_leader_change cooldown (10s): ack from leader 3 is STILL rejected!
    r_mid.step_wire(
        WireEnvelope {
            from: 3,
            to: 2,
            lane: Lane::Control,
            payload: WirePayload::ShadowProbeAck {
                probe_id: mid_pid,
                sender_ts_us: 1_000_000,
                responder_scratch_fsync_us: 1000,
                responder_commit_index: 0,
            },
        },
        clock.now(),
        12_000,
        1000,
    );
    assert_eq!(
        r_mid.canary_mut().evaluate(12_000, 0, 0),
        CanaryDecision::SuppressedQuorumGuard
    );

    // 8. Bounded 64-entry pending table: exact cap 64 retains probe 1; 65th probe evicts probe 1!
    let mut r_cap = UnanimeReplica::open(
        make_cfg(2),
        PersistedState::bootstrap(voters3),
        BTreeMap::new(),
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        clock.now(),
    )
    .unwrap();
    establish_follower_leader(&mut r_cap, 1, 1, 0, &clock, 1000);
    for i in 1..=(MAX_PENDING_SHADOW_PROBES as u64) {
        assert_eq!(r_cap.send_shadow_probe(3, 2000, 1000), Some(i));
    }
    let _ = r_cap.take_ready();
    // Probe 1 MUST still be accepted at exact cap 64.
    r_cap.step_wire(
        WireEnvelope {
            from: 3,
            to: 2,
            lane: Lane::Control,
            payload: WirePayload::ShadowProbeAck {
                probe_id: 1,
                sender_ts_us: 2_000_000,
                responder_scratch_fsync_us: 1000,
                responder_commit_index: 0,
            },
        },
        clock.now(),
        2002,
        1000,
    );
    assert_eq!(
        r_cap.canary_mut().evaluate(2002, 0, 0),
        CanaryDecision::Healthy
    );

    let mut r_evict = UnanimeReplica::open(
        make_cfg(2),
        PersistedState::bootstrap(voters3),
        BTreeMap::new(),
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        clock.now(),
    )
    .unwrap();
    establish_follower_leader(&mut r_evict, 1, 1, 0, &clock, 1000);
    for i in 1..=((MAX_PENDING_SHADOW_PROBES as u64) + 1) {
        assert_eq!(r_evict.send_shadow_probe(3, 3000, 1000), Some(i));
    }
    let _ = r_evict.take_ready();
    // Probe 1 was evicted by 65th insert -> rejected!
    r_evict.step_wire(
        WireEnvelope {
            from: 3,
            to: 2,
            lane: Lane::Control,
            payload: WirePayload::ShadowProbeAck {
                probe_id: 1,
                sender_ts_us: 3_000_000,
                responder_scratch_fsync_us: 1000,
                responder_commit_index: 0,
            },
        },
        clock.now(),
        3002,
        1000,
    );
    assert_eq!(
        r_evict.canary_mut().evaluate(3002, 0, 0),
        CanaryDecision::SuppressedQuorumGuard
    );
    // Probe 2 (oldest surviving) IS accepted!
    r_evict.step_wire(
        WireEnvelope {
            from: 3,
            to: 2,
            lane: Lane::Control,
            payload: WirePayload::ShadowProbeAck {
                probe_id: 2,
                sender_ts_us: 3_000_000,
                responder_scratch_fsync_us: 1000,
                responder_commit_index: 0,
            },
        },
        clock.now(),
        3002,
        1000,
    );
    assert_eq!(
        r_evict.canary_mut().evaluate(3002, 0, 0),
        CanaryDecision::Healthy
    );

    // Removed replica refuses send_shadow_probe.
    r_evict.removal_latch().close();
    assert_eq!(r_evict.send_shadow_probe(3, 4000, 1000), None);
}

#[test]
fn control_evicted_count_increments_deterministically_on_overflow() {
    use unanime_net::WirePayload;

    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let clock = ManualClock::new(ClockMode::BoundedUncertainty, 10, 1);

    let mut r2 = UnanimeReplica::open(
        make_cfg(2),
        PersistedState::bootstrap(voters),
        BTreeMap::new(),
        NoopLiveness,
        LaneLimits {
            max_control_msgs: 2,
            max_data_msgs: 8,
            max_data_bytes: 64 * 1024,
        },
        FailSlowConfig::default(),
        clock.now(),
    )
    .unwrap();
    establish_follower_leader(&mut r2, 1, 1, 0, &clock, 100);
    assert_eq!(r2.control_evicted_count(), 0);

    // First 2 probes fit within max_control_msgs = 2.
    assert_eq!(r2.send_shadow_probe(3, 1000, 500), Some(1));
    assert_eq!(r2.send_shadow_probe(3, 1010, 500), Some(2));
    assert_eq!(r2.control_evicted_count(), 0);

    // 3rd and 4th probes overflow control lane -> oldest evicted, counter increments 1 -> 2!
    assert_eq!(r2.send_shadow_probe(3, 1020, 500), Some(3));
    assert_eq!(r2.control_evicted_count(), 1);
    assert_eq!(r2.send_shadow_probe(3, 1030, 500), Some(4));
    assert_eq!(r2.control_evicted_count(), 2);

    // Draining yields only the 2 newest probes (3 and 4), while counter stays cumulative at 2.
    let work = r2.take_ready();
    assert_eq!(work.sends.len(), 2);
    assert!(matches!(
        work.sends[0].payload,
        WirePayload::ShadowProbe { probe_id: 3, .. }
    ));
    assert!(matches!(
        work.sends[1].payload,
        WirePayload::ShadowProbe { probe_id: 4, .. }
    ));
    assert_eq!(r2.control_evicted_count(), 2);
}

#[test]
fn cross_peer_take_ready_orders_peer2_control_ahead_of_peer1_bulk_data() {
    use unanime_net::{Lane, WireEnvelope, WirePayload};

    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let clock = ManualClock::new(ClockMode::BoundedUncertainty, 10, 1);

    // Configure node 3 with shortest election timeout so node 3 deterministically wins as Leader!
    let make_custom_node = |id: NodeId, detect_ticks: u64| {
        let mut cfg = make_cfg(id);
        cfg.detect_ticks = detect_ticks;
        cfg.rank_stagger_ticks = 0;
        let sb_dev = FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES);
        let sb = SuperblockStore::format(sb_dev, SuperblockRecord::bootstrap(voters)).unwrap();
        let wal = TwoRingWal::new(
            FaultyMemDevice::new(4 * 1024 * 1024),
            FaultyMemDevice::new(64 * HEADER_SLOT_SIZE),
            1,
        );
        let replica = UnanimeReplica::open(
            cfg,
            PersistedState::bootstrap(voters),
            BTreeMap::new(),
            NoopLiveness,
            LaneLimits::default(),
            FailSlowConfig::default(),
            clock.now(),
        )
        .unwrap();
        FullNode {
            replica,
            sb,
            wal,
            applied_bodies: BTreeMap::new(),
        }
    };

    let mut nodes = vec![
        make_custom_node(1, 50),
        make_custom_node(2, 50),
        make_custom_node(3, 5),
    ];
    pump_cluster(&mut nodes, &clock, 20);
    assert_eq!(nodes[2].replica.role(), Role::Leader);
    let _ = nodes[2].replica.take_ready();

    // Leader 3 proposes a bulk 64 KiB Data frame (queues Lane::Data to Peer 1 and Peer 2).
    let bulk_body = vec![0xCC; 64 * 1024];
    let idx = nodes[2]
        .replica
        .propose(42, 1, 1, bulk_body, clock.now())
        .expect("bulk proposal admitted on leader 3");
    assert_eq!(idx, 1);

    // Before take_ready(), Peer 2 sends a ShadowProbe -> Leader 3 enqueues Lane::Control
    // ShadowProbeAck to Peer 2 (higher NodeId than Peer 1!).
    nodes[2].replica.step_wire(
        WireEnvelope {
            from: 2,
            to: 3,
            lane: Lane::Control,
            payload: WirePayload::ShadowProbe {
                probe_id: 77,
                sender_ts_us: 500_000,
                sender_scratch_fsync_us: 300,
            },
        },
        clock.now(),
        500,
        250,
    );

    let work = nodes[2].replica.take_ready();
    let peer2_ctrl_pos = work
        .sends
        .iter()
        .position(|e| {
            e.to == 2
                && e.lane == Lane::Control
                && matches!(e.payload, WirePayload::ShadowProbeAck { probe_id: 77, .. })
        })
        .expect("Peer 2 Control ShadowProbeAck must be present");
    let peer1_data_pos = work
        .sends
        .iter()
        .position(|e| e.to == 1 && e.lane == Lane::Data)
        .expect("Peer 1 bulk Data AppendReq must be present");

    assert!(
        peer2_ctrl_pos < peer1_data_pos,
        "Peer 2 Control frame (pos {peer2_ctrl_pos}) MUST strictly precede Peer 1 bulk Data frame (pos {peer1_data_pos})"
    );
}

#[test]
fn replica_tick_suppresses_fail_slow_rotation_when_follower_lags_leader_commit() {
    use unanime_kernel::NetMsg;
    use unanime_net::{Lane, WireEnvelope, WirePayload};

    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let clock = ManualClock::new(ClockMode::BoundedUncertainty, 10, 1);
    let fs_cfg = FailSlowConfig::default(); // max_lag_entries = 4, min_severe_buckets = 2

    let feed_severe_stall = |r: &mut UnanimeReplica<NoopLiveness>| {
        for b in 0..2u64 {
            let sent_ms = 1000 + b * 50;
            let pid = r.send_shadow_probe(3, sent_ms, 1000).unwrap();
            let _ = r.take_ready();
            r.step_wire(
                WireEnvelope {
                    from: 3,
                    to: 2,
                    lane: Lane::Control,
                    payload: WirePayload::ShadowProbeAck {
                        probe_id: pid,
                        sender_ts_us: sent_ms * 1000,
                        responder_scratch_fsync_us: 1000,
                        responder_commit_index: 0,
                    },
                },
                clock.now(),
                sent_ms + 2,
                1000,
            );
            r.canary_mut()
                .record_inflight_real_age_us(sent_ms + 2, 300_000);
        }
        let _ = r.take_ready();
    };

    // Case A: Follower commit_index = 0 lags observed last_leader_commit = 5 (> max_lag_entries = 4)
    //         -> tick() MUST suppress fail-slow rotation with SuppressedQuorumGuard!
    let mut r_lagging = UnanimeReplica::open(
        make_cfg(2),
        PersistedState::bootstrap(voters),
        BTreeMap::new(),
        NoopLiveness,
        LaneLimits::default(),
        fs_cfg,
        clock.now(),
    )
    .unwrap();
    establish_follower_leader(&mut r_lagging, 1, 1, 5, &clock, 950);
    assert_eq!(r_lagging.role(), Role::Follower);
    assert_eq!(r_lagging.commit_index(), 0);
    feed_severe_stall(&mut r_lagging);

    let decision_lag = r_lagging.tick(clock.now(), 0, 1060);
    assert_eq!(decision_lag, CanaryDecision::SuppressedQuorumGuard);
    let lag_sends = r_lagging.take_ready().sends;
    assert!(
        !lag_sends.iter().any(|e| matches!(
            e.payload,
            WirePayload::Consensus {
                msg: NetMsg::PreVoteReq { .. } | NetMsg::VoteReq { .. },
                ..
            }
        )),
        "lagging follower MUST NOT trigger PreVote/Vote failover rotation"
    );

    // Case B (positive control): Follower lag == max_lag_entries (4 <= 4) with identical stall
    //         -> tick() MUST trigger RotateLeader and emit PreVoteReq!
    let mut r_caught_up = UnanimeReplica::open(
        make_cfg(2),
        PersistedState::bootstrap(voters),
        BTreeMap::new(),
        NoopLiveness,
        LaneLimits::default(),
        fs_cfg,
        clock.now(),
    )
    .unwrap();
    establish_follower_leader(&mut r_caught_up, 1, 1, 4, &clock, 950);
    assert_eq!(r_caught_up.commit_index(), 0);
    feed_severe_stall(&mut r_caught_up);

    let decision_ok = r_caught_up.tick(clock.now(), 0, 1060);
    assert!(matches!(
        decision_ok,
        CanaryDecision::RotateLeader(FailSlowReason::SevereLeaderStall { severe_buckets: 2 })
    ));
    let ok_sends = r_caught_up.take_ready().sends;
    assert!(
        ok_sends.iter().any(|e| matches!(
            e.payload,
            WirePayload::Consensus {
                msg: NetMsg::PreVoteReq { .. },
                ..
            }
        )),
        "healthy bounded-lag follower MUST trigger PreVote failover rotation on severe stall"
    );
}

#[test]
fn leader_change_reset_fires_across_intermediate_leaderless_election_and_cache_miss_halts_kernel() {
    use unanime_kernel::{EntryKind, EntryMeta, NetMsg, SafeHaltReason};
    use unanime_net::{Lane, WireEnvelope, WirePayload};

    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let clock = ManualClock::new(ClockMode::BoundedUncertainty, 10, 1);

    // 1. P1-12 regression: normal election passes through `(T1, L1) -> (T2, 0) -> (T2, L3)`.
    //    `check_leader_change_reset` MUST preserve `last_observed_leader = (1, 1)` across `(2, 0)`
    //    and invoke `canary.on_leader_change(now_ms)` when `(2, 3)` takes over!
    let mut r2 = UnanimeReplica::open(
        make_cfg(2),
        PersistedState::bootstrap(voters),
        BTreeMap::new(),
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        clock.now(),
    )
    .unwrap();

    // Initial leader discovery `(0, 0) -> (1, 1)` MUST NOT trigger cooldown.
    establish_follower_leader(&mut r2, 1, 1, 0, &clock, 1000);
    assert_eq!(r2.current_leader(), 1);
    let pid = r2.send_shadow_probe(3, 1010, 1000).unwrap();
    let _ = r2.take_ready();
    r2.step_wire(
        WireEnvelope {
            from: 3,
            to: 2,
            lane: Lane::Control,
            payload: WirePayload::ShadowProbeAck {
                probe_id: pid,
                sender_ts_us: 1_010_000,
                responder_scratch_fsync_us: 1000,
                responder_commit_index: 0,
            },
        },
        clock.now(),
        1012,
        1000,
    );
    assert_eq!(r2.tick(clock.now(), 0, 1015), CanaryDecision::Healthy);
    // Repeated heartbeat from the SAME leader `(1, 1)` MUST NOT trigger cooldown either.
    establish_follower_leader(&mut r2, 1, 1, 0, &clock, 1020);
    assert_eq!(r2.tick(clock.now(), 0, 1025), CanaryDecision::Healthy);

    // Accumulate severe stall evidence against old leader 1.
    for b in 0..2u64 {
        let sent_ms = 1100 + b * 50;
        let p = r2.send_shadow_probe(3, sent_ms, 1000).unwrap();
        let _ = r2.take_ready();
        r2.step_wire(
            WireEnvelope {
                from: 3,
                to: 2,
                lane: Lane::Control,
                payload: WirePayload::ShadowProbeAck {
                    probe_id: p,
                    sender_ts_us: sent_ms * 1000,
                    responder_scratch_fsync_us: 1000,
                    responder_commit_index: 0,
                },
            },
            clock.now(),
            sent_ms + 2,
            1000,
        );
        r2.canary_mut()
            .record_inflight_real_age_us(sent_ms + 2, 300_000);
    }

    // Intermediate leaderless election state `(2, 0)` via VoteReq from candidate 3 in term 2
    // after leader-stickiness window (`detect_ticks = 20`) elapses!
    clock.advance(25);
    r2.step_wire(
        WireEnvelope {
            from: 3,
            to: 2,
            lane: Lane::Control,
            payload: WirePayload::Consensus {
                msg: NetMsg::VoteReq {
                    term: 2,
                    last_log_term: 0,
                    last_log_idx: 0,
                    force_transfer: false,
                },
                body: Vec::new(),
            },
        },
        clock.now(),
        1200,
        1000,
    );
    let w_vote = r2.take_ready();
    for (p, t, v) in w_vote.persist_hard_states {
        r2.step_persist_ack(
            p,
            PersistAckKind::HardState {
                term: t,
                voted_for: v,
            },
            clock.now(),
        );
    }
    let _ = r2.take_ready();
    assert_eq!(r2.term(), 2);
    assert_eq!(
        r2.current_leader(),
        0,
        "follower MUST pass through leaderless (T2, 0) state during election"
    );

    // New leader 3 sends AppendReq in term 2 -> `(2, 3)`: MUST clear old samples & start cooldown!
    establish_follower_leader(&mut r2, 3, 2, 0, &clock, 1210);
    assert_eq!(r2.current_leader(), 3);
    assert_eq!(
        r2.tick(clock.now(), 0, 1220),
        CanaryDecision::SuppressedCooldown { until_ms: 11_210 },
        "P1-12: leader change across (T1,L1)->(T2,0)->(T2,L3) MUST reset canary and apply cooldown"
    );

    // 2. Cache-miss SafeHalt on ApplyCommitted MUST also latch `state.volatile.halted = Some(reason)`
    //    so subsequent kernel steps fail closed!
    let body = b"missing-from-hot-cache".to_vec();
    let digest = unanime_storage::payload_digest_128(&body);
    let ts = clock.now();
    let entry = EntryMeta {
        index: 1,
        term: 1,
        parent_hash: 0,
        entry_hash: EntryMeta::compute_hash(1, 1, 0, digest, ts, 1, 1),
        payload_digest: digest,
        payload_bytes: body.len() as u32,
        ts,
        key_hint: 1,
        client_id: 1,
        seq_no: 1,
        kind: EntryKind::Data,
    };
    let mut persisted = PersistedState::bootstrap(voters);
    persisted.term = 1;
    persisted.log.push_new(entry, ts.earliest).unwrap();

    let mut r_halt = UnanimeReplica::open(
        make_cfg(2),
        persisted,
        BTreeMap::new(), // intentionally missing body for entry 1!
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        clock.now(),
    )
    .unwrap();
    r_halt.step_wire(
        WireEnvelope {
            from: 1,
            to: 2,
            lane: Lane::Control,
            payload: WirePayload::Consensus {
                msg: NetMsg::AppendReq {
                    term: 1,
                    prev_idx: 1,
                    prev_term: 1,
                    prev_hash: entry.entry_hash,
                    entry: None,
                    leader_commit: 1,
                },
                body: Vec::new(),
            },
        },
        clock.now(),
        2000,
        200,
    );
    let w_halt = r_halt.take_ready();
    let expected_reason = SafeHaltReason::HashChainIntegrityError { index: 1 };
    assert!(w_halt.applies.is_empty());
    assert_eq!(w_halt.safe_halt, Some(expected_reason));
    assert_eq!(r_halt.kernel_state().volatile.halted, Some(expected_reason));

    // Subsequent consensus wire input MUST be ignored fail-closed because kernel is halted!
    r_halt.step_wire(
        WireEnvelope {
            from: 1,
            to: 2,
            lane: Lane::Control,
            payload: WirePayload::Consensus {
                msg: NetMsg::AppendReq {
                    term: 2,
                    prev_idx: 1,
                    prev_term: 1,
                    prev_hash: entry.entry_hash,
                    entry: None,
                    leader_commit: 1,
                },
                body: Vec::new(),
            },
        },
        clock.now(),
        2010,
        200,
    );
    let w_after = r_halt.take_ready();
    assert!(
        w_after.is_empty(),
        "halted replica MUST emit zero effects on subsequent consensus inputs"
    );
    assert_eq!(r_halt.term(), 1);
}

#[test]
fn regression_d38_d39_d42_d43_hardening() {
    use unanime_core::driver::MAX_PROPOSE_PAYLOAD_BYTES;
    use unanime_kernel::{
        CtrlSlotStatus, EntryKind, EntryMeta, NetMsg, ProposeError, SafeHaltReason,
    };
    use unanime_net::{Lane, WireEnvelope, WirePayload};

    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let clock = ManualClock::new(ClockMode::BoundedUncertainty, 10, 1);

    // 1. D-38: propose() reserves framing headroom so every admitted payload decodes under
    //    DEFAULT_MAX_BODY_BYTES, while [MAX_PROPOSE_PAYLOAD_BYTES + 1 .. DEFAULT_MAX_BODY_BYTES]
    //    is rejected before admitting into vol_log!
    let mut nodes = vec![
        make_full_node(1, voters, &clock),
        make_full_node(2, voters, &clock),
        make_full_node(3, voters, &clock),
    ];
    pump_cluster(&mut nodes, &clock, 40);
    let leader_idx = nodes
        .iter()
        .position(|n| n.replica.role() == Role::Leader)
        .expect("leader elected");

    assert!(
        nodes[leader_idx]
            .replica
            .propose(
                1,
                1,
                1,
                vec![0x11; MAX_PROPOSE_PAYLOAD_BYTES + 1],
                clock.now()
            )
            .is_none()
    );
    assert!(
        nodes[leader_idx]
            .replica
            .propose(
                1,
                2,
                1,
                vec![0x11; DEFAULT_MAX_BODY_BYTES - 100],
                clock.now()
            )
            .is_none()
    );
    let w_rej = nodes[leader_idx].replica.take_ready();
    assert_eq!(
        w_rej.rejected_proposals,
        vec![
            (1, 1, ProposeError::Backpressure),
            (1, 2, ProposeError::Backpressure),
        ]
    );
    assert_eq!(nodes[leader_idx].replica.hot_payload_count(), 0);

    // Exact cap MAX_PROPOSE_PAYLOAD_BYTES MUST admit and encode/decode under DEFAULT_MAX_BODY_BYTES!
    let max_body = vec![0x22; MAX_PROPOSE_PAYLOAD_BYTES];
    let admitted = nodes[leader_idx]
        .replica
        .propose(1, 3, 1, max_body, clock.now())
        .expect("exact MAX_PROPOSE_PAYLOAD_BYTES must be admitted");
    assert_eq!(admitted, 1);
    assert_eq!(nodes[leader_idx].replica.hot_payload_count(), 1);
    let w_max = nodes[leader_idx].replica.take_ready();
    let data_env = w_max
        .sends
        .iter()
        .find(|e| e.lane == Lane::Data)
        .expect("outbound AppendReq for max payload");
    let raw = encode_envelope(data_env);
    let decoded = decode_envelope(&raw, DEFAULT_MAX_BODY_BYTES)
        .expect("admitted max-size proposal MUST decode cleanly under DEFAULT_MAX_BODY_BYTES");
    assert_eq!(&decoded, data_env);

    // 2. D-39: Cache-miss SafeHalt in drive() MUST break the ApplyCommitted loop (so entry 2
    //    is NOT applied out-of-order past missing entry 1!), suppress pending sends in take_ready(),
    //    and short-circuit propose/tick/step_wire/send_shadow_probe while halted!
    let b1 = b"missing-entry-1".to_vec();
    let d1 = unanime_storage::payload_digest_128(&b1);
    let ts = clock.now();
    let e1 = EntryMeta {
        index: 1,
        term: 1,
        parent_hash: 0,
        entry_hash: EntryMeta::compute_hash(1, 1, 0, d1, ts, 1, 1),
        payload_digest: d1,
        payload_bytes: b1.len() as u32,
        ts,
        key_hint: 1,
        client_id: 1,
        seq_no: 1,
        kind: EntryKind::Data,
    };
    let b2 = b"present-entry-2".to_vec();
    let d2 = unanime_storage::payload_digest_128(&b2);
    let e2 = EntryMeta {
        index: 2,
        term: 1,
        parent_hash: e1.entry_hash,
        entry_hash: EntryMeta::compute_hash(2, 1, e1.entry_hash, d2, ts, 1, 2),
        payload_digest: d2,
        payload_bytes: b2.len() as u32,
        ts,
        key_hint: 1,
        client_id: 1,
        seq_no: 2,
        kind: EntryKind::Data,
    };
    let mut persisted = PersistedState::bootstrap(voters);
    persisted.term = 1;
    persisted.log.push_new(e1, ts.earliest).unwrap();
    persisted.log.push_new(e2, ts.earliest).unwrap();
    let mut partial_payloads = BTreeMap::new();
    partial_payloads.insert(2, b2); // entry 2 present, entry 1 missing!

    let mut r_halt = UnanimeReplica::open(
        make_cfg(2),
        persisted,
        partial_payloads,
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        clock.now(),
    )
    .unwrap();
    // Queue a valid ShadowProbeAck into router BEFORE SafeHalt triggers in the same batch.
    r_halt.step_wire(
        WireEnvelope {
            from: 3,
            to: 2,
            lane: Lane::Control,
            payload: WirePayload::ShadowProbe {
                probe_id: 5,
                sender_ts_us: 1000,
                sender_scratch_fsync_us: 200,
            },
        },
        clock.now(),
        100,
        200,
    );
    // Commit both entry 1 and entry 2 in one heartbeat -> entry 1 hits cache-miss SafeHalt!
    r_halt.step_wire(
        WireEnvelope {
            from: 1,
            to: 2,
            lane: Lane::Control,
            payload: WirePayload::Consensus {
                msg: NetMsg::AppendReq {
                    term: 1,
                    prev_idx: 2,
                    prev_term: 1,
                    prev_hash: e2.entry_hash,
                    entry: None,
                    leader_commit: 2,
                },
                body: Vec::new(),
            },
        },
        clock.now(),
        101,
        200,
    );
    let w_halt = r_halt.take_ready();
    let expected_halt = SafeHaltReason::HashChainIntegrityError { index: 1 };
    assert_eq!(w_halt.safe_halt, Some(expected_halt));
    assert_eq!(r_halt.kernel_state().volatile.halted, Some(expected_halt));
    assert!(
        w_halt.applies.is_empty(),
        "D-39: entry 2 MUST NOT apply out-of-order after entry 1 cache-miss SafeHalt!"
    );
    assert!(
        w_halt.sends.is_empty(),
        "D-39: halted take_ready() MUST clear router and emit zero zombie sends!"
    );

    // Short-circuit checks while halted (with RemovalLatch still open):
    assert!(!r_halt.removal_latch().is_removed());
    assert!(
        r_halt
            .propose(1, 9, 1, vec![0; MAX_PROPOSE_PAYLOAD_BYTES + 1], clock.now())
            .is_none()
    );
    assert_eq!(r_halt.tick(clock.now(), 0, 200), CanaryDecision::Healthy);
    assert_eq!(r_halt.send_shadow_probe(3, 200, 100), None);
    r_halt.step_wire(
        WireEnvelope {
            from: 3,
            to: 2,
            lane: Lane::Control,
            payload: WirePayload::ShadowProbe {
                probe_id: 6,
                sender_ts_us: 2000,
                sender_scratch_fsync_us: 200,
            },
        },
        clock.now(),
        201,
        200,
    );
    let w_halted_noop = r_halt.take_ready();
    assert!(w_halted_noop.is_empty());

    // 3. D-42: Rejected inbound AppendReq / CtrlRepairResp MUST NOT leak into hot_payloads,
    //    and inbound ShadowProbe MUST reject self_id and non-members!
    let mut r_mem = UnanimeReplica::open(
        make_cfg(2),
        PersistedState::bootstrap(voters),
        BTreeMap::new(),
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        clock.now(),
    )
    .unwrap();
    establish_follower_leader(&mut r_mem, 1, 2, 0, &clock, 500);
    assert_eq!(r_mem.hot_payload_count(), 0);

    let make_entry = |idx: u64, term: u64, body: &[u8]| {
        let dig = unanime_storage::payload_digest_128(body);
        EntryMeta {
            index: idx,
            term,
            parent_hash: 0,
            entry_hash: EntryMeta::compute_hash(idx, term, 0, dig, clock.now(), 1, idx),
            payload_digest: dig,
            payload_bytes: body.len() as u32,
            ts: clock.now(),
            key_hint: 1,
            client_id: 1,
            seq_no: idx,
            kind: EntryKind::Data,
        }
    };
    // (a) Stale-term AppendReq at high index -> rejected, hot_payloads stays 0!
    let stale_body = vec![0xAA; 1024];
    let stale_e = make_entry(99, 1, &stale_body);
    r_mem.step_wire(
        WireEnvelope {
            from: 3,
            to: 2,
            lane: Lane::Data,
            payload: WirePayload::Consensus {
                msg: NetMsg::AppendReq {
                    term: 1,
                    prev_idx: 98,
                    prev_term: 1,
                    prev_hash: 0,
                    entry: Some(stale_e),
                    leader_commit: 0,
                },
                body: stale_body,
            },
        },
        clock.now(),
        510,
        200,
    );
    assert_eq!(r_mem.hot_payload_count(), 0);

    // (b) Current-term log-gap AppendReq -> rejected by kernel, hot_payloads stays 0!
    let gap_body = vec![0xBB; 1024];
    let gap_e = make_entry(51, 2, &gap_body);
    r_mem.step_wire(
        WireEnvelope {
            from: 1,
            to: 2,
            lane: Lane::Data,
            payload: WirePayload::Consensus {
                msg: NetMsg::AppendReq {
                    term: 2,
                    prev_idx: 50,
                    prev_term: 2,
                    prev_hash: 0,
                    entry: Some(gap_e),
                    leader_commit: 0,
                },
                body: gap_body,
            },
        },
        clock.now(),
        520,
        200,
    );
    assert_eq!(r_mem.hot_payload_count(), 0);

    // (c) Unsolicited CtrlRepairResp::Present -> rejected by kernel, hot_payloads stays 0!
    let repair_body = vec![0xCC; 1024];
    let repair_e = make_entry(77, 2, &repair_body);
    r_mem.step_wire(
        WireEnvelope {
            from: 3,
            to: 2,
            lane: Lane::Data,
            payload: WirePayload::Consensus {
                msg: NetMsg::CtrlRepairResp {
                    term: 2,
                    index: 77,
                    status: CtrlSlotStatus::Present(repair_e),
                },
                body: repair_body,
            },
        },
        clock.now(),
        530,
        200,
    );
    assert_eq!(r_mem.hot_payload_count(), 0);

    // (d) Valid AppendReq at index 1 IS admitted and retained in hot_payloads (count == 1)!
    let ok_body = b"accepted-term2-entry1".to_vec();
    let ok_e = make_entry(1, 2, &ok_body);
    r_mem.step_wire(
        WireEnvelope {
            from: 1,
            to: 2,
            lane: Lane::Data,
            payload: WirePayload::Consensus {
                msg: NetMsg::AppendReq {
                    term: 2,
                    prev_idx: 0,
                    prev_term: 0,
                    prev_hash: 0,
                    entry: Some(ok_e),
                    leader_commit: 0,
                },
                body: ok_body,
            },
        },
        clock.now(),
        540,
        200,
    );
    assert_eq!(r_mem.hot_payload_count(), 1);
    let _ = r_mem.take_ready();

    // (e) Inbound ShadowProbe from self_id or non-member MUST be ignored; active member answered!
    for bad_from in [2u16, 99u16] {
        r_mem.step_wire(
            WireEnvelope {
                from: bad_from,
                to: 2,
                lane: Lane::Control,
                payload: WirePayload::ShadowProbe {
                    probe_id: 1,
                    sender_ts_us: 1000,
                    sender_scratch_fsync_us: 100,
                },
            },
            clock.now(),
            550,
            200,
        );
    }
    assert!(r_mem.take_ready().sends.is_empty());

    r_mem.step_wire(
        WireEnvelope {
            from: 3,
            to: 2,
            lane: Lane::Control,
            payload: WirePayload::ShadowProbe {
                probe_id: 2,
                sender_ts_us: 2000,
                sender_scratch_fsync_us: 100,
            },
        },
        clock.now(),
        551,
        200,
    );
    let probe_reply = r_mem.take_ready().sends;
    assert_eq!(probe_reply.len(), 1);
    assert_eq!(probe_reply[0].to, 3);

    // 4. D-43: ManualClock::advance saturates at u64::MAX without wrapping, AND FailSlowCanary
    //    enforces monotonic peer ack age (`now_ms >= last_peer_ack_ms`) and `last_peer_commit_index` lag!
    let sat_clock = ManualClock::new(ClockMode::LocalMonotonic, u64::MAX - 3, 0);
    assert_eq!(sat_clock.advance(10), u64::MAX);
    assert_eq!(sat_clock.now().earliest, u64::MAX);
    assert_eq!(sat_clock.now().latest, u64::MAX);

    let mut canary = FailSlowCanary::new(FailSlowConfig::default()); // max_peer_silence_ms=100, max_lag_entries=4
    canary.record_shadow_probe_ack(1500, 1000, 1000, 500, 15);
    // Backward clock (1499 < 1500) MUST NOT be treated as 0ms fresh!
    assert_eq!(
        canary.evaluate(1499, 15, 15),
        CanaryDecision::SuppressedQuorumGuard
    );
    // Exact freshness boundary (1600 - 1500 == 100) is fresh; 1601 is stale.
    assert_eq!(canary.evaluate(1600, 15, 15), CanaryDecision::Healthy);
    assert_eq!(
        canary.evaluate(1601, 15, 15),
        CanaryDecision::SuppressedQuorumGuard
    );
    // Partitioned follower R1 has stale leader_commit=10 == self_commit=10, while R2 reported
    // peer_commit_index=15 (lag 5 > 4) -> MUST suppress rotation!
    assert_eq!(
        canary.evaluate(1510, 10, 10),
        CanaryDecision::SuppressedQuorumGuard
    );
    // Exact peer_commit_index lag boundary (14 - 10 == 4 <= 4) passes quorum guard!
    canary.record_shadow_probe_ack(1520, 1000, 1000, 500, 14);
    assert_eq!(canary.evaluate(1520, 10, 10), CanaryDecision::Healthy);
}

fn elect_lsu_leader(
    leader: &mut UnanimeReplica<StoreLivenessFabric>,
    clock: &ManualClock,
) -> (u64, u64) {
    use unanime_kernel::NetMsg;
    use unanime_net::{Lane, WireEnvelope, WirePayload};

    // Trigger PreVote on node 1 by advancing past its election deadline (accounting for Mode A uncertainty).
    let deadline = leader.kernel_state().volatile.election_deadline_tick;
    let trigger_ts = deadline + 2;
    clock.set(trigger_ts);
    let _ = leader.tick(clock.now(), 0, trigger_ts);
    let w_pv = leader.take_ready();
    let pv_term = w_pv
        .sends
        .iter()
        .find_map(|e| match e.payload {
            WirePayload::Consensus {
                msg: NetMsg::PreVoteReq { term, .. },
                ..
            } => Some(term),
            _ => None,
        })
        .expect("PreVoteReq emitted");

    // Peer 2 grants PreVote -> node 1 enters Candidate and requests HardState persist.
    leader.step_wire(
        WireEnvelope {
            from: 2,
            to: 1,
            lane: Lane::Control,
            payload: WirePayload::Consensus {
                msg: NetMsg::PreVoteResp {
                    term: pv_term,
                    granted: true,
                    has_active_leader: false,
                    log_more_up_to_date: false,
                },
                body: Vec::new(),
            },
        },
        clock.now(),
        deadline + 1,
        200,
    );
    let w_hs = leader.take_ready();
    for (pid, term, voted_for) in w_hs.persist_hard_states {
        leader.step_persist_ack(
            pid,
            PersistAckKind::HardState { term, voted_for },
            clock.now(),
        );
    }
    let _ = leader.take_ready();

    // Peer 2 grants real Vote -> node 1 becomes Leader.
    leader.step_wire(
        WireEnvelope {
            from: 2,
            to: 1,
            lane: Lane::Control,
            payload: WirePayload::Consensus {
                msg: NetMsg::VoteResp {
                    term: pv_term,
                    granted: true,
                    voter_clock: clock.now().latest,
                },
                body: Vec::new(),
            },
        },
        clock.now(),
        deadline + 2,
        200,
    );
    let _ = leader.take_ready();
    assert_eq!(leader.role(), Role::Leader);
    assert_eq!(leader.term(), pv_term);

    // Commit current-term barrier entry at index 1 so reconfiguration is admissible.
    let idx1 = leader
        .propose(1, 1, 1, b"lsu-barrier".to_vec(), clock.now())
        .expect("barrier proposal admitted");
    assert_eq!(idx1, 1);
    let w_wal = leader.take_ready();
    for (pid, entry, _, _) in w_wal.persist_wal {
        leader.step_persist_ack(
            pid,
            PersistAckKind::Wal {
                durable_index: entry.index,
                durable_term: entry.term,
            },
            clock.now(),
        );
    }
    leader.step_wire(
        WireEnvelope {
            from: 2,
            to: 1,
            lane: Lane::Control,
            payload: WirePayload::Consensus {
                msg: NetMsg::AppendResp {
                    term: pv_term,
                    success: true,
                    match_idx: 1,
                    conflict_idx: 0,
                    conflict_term: 0,
                },
                body: Vec::new(),
            },
        },
        clock.now(),
        deadline + 3,
        200,
    );
    let _ = leader.take_ready();
    assert_eq!(leader.commit_index(), 1);
    (pv_term, deadline + 3)
}

#[test]
fn bug18_drive_syncs_liveness_before_net_recv_and_persist_ack_blocking_stale_autoleave() {
    use unanime_kernel::{EntryKind, NetMsg};
    use unanime_net::{Lane, WireEnvelope, WirePayload};

    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let target_voters = NodeSet::EMPTY.insert(1).insert(2).insert(4);
    let target_learners = NodeSet::EMPTY.insert(3);

    // Path A: LSU drops AFTER EnterJoint is proposed and BEFORE follower AppendResp commits it.
    // `step_wire` (NetRecv) MUST sync fresh LSU before step() so AutoLeave is BLOCKED!
    {
        let clock = ManualClock::new(ClockMode::BoundedUncertainty, 10, 1);
        let mut fabric = StoreLivenessFabric::new();
        for id in 1..=4u16 {
            fabric.note_peer_support(id, 1000);
        }
        let mut leader = UnanimeReplica::open(
            make_cfg(1),
            PersistedState::bootstrap(voters),
            BTreeMap::new(),
            fabric,
            LaneLimits::default(),
            FailSlowConfig::default(),
            clock.now(),
        )
        .unwrap();

        let (term, mut now_ms) = elect_lsu_leader(&mut leader, &clock);
        assert_eq!(leader.kernel_state().volatile.max_lsu, 1000);

        // Propose Joint reconfiguration -> EnterJoint at index 2.
        leader.propose_reconfig(target_voters, target_learners, clock.now());
        let w_ej = leader.take_ready();
        assert_eq!(leader.kernel_state().volatile.vol_log.last_index(), 2);
        for (pid, entry, _, _) in w_ej.persist_wal {
            leader.step_persist_ack(
                pid,
                PersistAckKind::Wal {
                    durable_index: entry.index,
                    durable_term: entry.term,
                },
                clock.now(),
            );
        }
        let _ = leader.take_ready();

        // Now voter 2 loses support (e.g. disk stall) AND voter 3/4 drop -> joint LSU drops to 0 < max_lsu (1000)!
        leader.liveness_mut().drop_peer_support(2);
        leader.liveness_mut().drop_peer_support(3);
        leader.liveness_mut().drop_peer_support(4);

        // Deliver AppendResp(match_idx=2) from peer 2 WITHOUT calling tick() or propose() first!
        // Peer 1 (self) + Peer 2 = quorum of BOTH C_old={1,2,3} and C_new={1,2,4}, committing EnterJoint!
        now_ms += 1;
        leader.step_wire(
            WireEnvelope {
                from: 2,
                to: 1,
                lane: Lane::Control,
                payload: WirePayload::Consensus {
                    msg: NetMsg::AppendResp {
                        term,
                        success: true,
                        match_idx: 2,
                        conflict_idx: 0,
                        conflict_term: 0,
                    },
                    body: Vec::new(),
                },
            },
            clock.now(),
            now_ms,
            200,
        );
        let _ = leader.take_ready();

        assert_eq!(leader.commit_index(), 2, "EnterJoint at index 2 committed");
        assert_eq!(
            leader.kernel_state().volatile.current_lsu,
            0,
            "Bug 18: drive() MUST sync dropped LSU into kernel before NetRecv!"
        );
        assert_eq!(
            leader.kernel_state().volatile.vol_log.last_index(),
            2,
            "Bug 18: AutoLeave MUST NOT fire on stale LSU during NetRecv!"
        );

        // Once peer support recovers to max_lsu = 1000, ticking MUST cleanly emit LeaveJoint at index 3.
        leader.liveness_mut().note_peer_support(2, 1000);
        leader.liveness_mut().note_peer_support(4, 1000);
        now_ms += 1;
        let _ = leader.tick(clock.now(), 0, now_ms);
        assert_eq!(leader.kernel_state().volatile.vol_log.last_index(), 3);
        assert!(matches!(
            leader
                .kernel_state()
                .volatile
                .vol_log
                .get(3)
                .map(|e| e.kind),
            Some(EntryKind::LeaveJoint(_))
        ));
    }

    // Path B: Peer 2 already acked EnterJoint first, then LSU drops, and Leader's OWN
    // `step_persist_ack(Wal)` commits EnterJoint -> `drive()` MUST sync fresh LSU before PersistAck!
    {
        let clock = ManualClock::new(ClockMode::BoundedUncertainty, 10, 1);
        let mut fabric = StoreLivenessFabric::new();
        for id in 1..=4u16 {
            fabric.note_peer_support(id, 1000);
        }
        let mut leader = UnanimeReplica::open(
            make_cfg(1),
            PersistedState::bootstrap(voters),
            BTreeMap::new(),
            fabric,
            LaneLimits::default(),
            FailSlowConfig::default(),
            clock.now(),
        )
        .unwrap();

        let (term, mut now_ms) = elect_lsu_leader(&mut leader, &clock);
        leader.propose_reconfig(target_voters, target_learners, clock.now());
        let w_ej = leader.take_ready();
        assert_eq!(w_ej.persist_wal.len(), 1);
        let (wal_pid, wal_entry, _, _) = w_ej.persist_wal[0].clone();

        // Follower 2 acks index 2 BEFORE leader's own WAL fsync returns (not yet quorum without self or peer 4).
        now_ms += 1;
        leader.step_wire(
            WireEnvelope {
                from: 2,
                to: 1,
                lane: Lane::Control,
                payload: WirePayload::Consensus {
                    msg: NetMsg::AppendResp {
                        term,
                        success: true,
                        match_idx: 2,
                        conflict_idx: 0,
                        conflict_term: 0,
                    },
                    body: Vec::new(),
                },
            },
            clock.now(),
            now_ms,
            200,
        );
        let _ = leader.take_ready();
        assert_eq!(
            leader.commit_index(),
            1,
            "still awaiting self WAL PersistAck"
        );

        // Now drop peer support BEFORE calling step_persist_ack(Wal)!
        leader.liveness_mut().drop_peer_support(2);
        leader.liveness_mut().drop_peer_support(3);
        leader.liveness_mut().drop_peer_support(4);

        leader.step_persist_ack(
            wal_pid,
            PersistAckKind::Wal {
                durable_index: wal_entry.index,
                durable_term: wal_entry.term,
            },
            clock.now(),
        );
        let _ = leader.take_ready();

        assert_eq!(leader.commit_index(), 2);
        assert_eq!(leader.kernel_state().volatile.current_lsu, 0);
        assert_eq!(
            leader.kernel_state().volatile.vol_log.last_index(),
            2,
            "Bug 18: AutoLeave MUST NOT fire on stale LSU during PersistAck!"
        );
    }
}

#[test]
fn bug17_single_follower_canary_bypasses_peer_stickiness_and_replaces_slow_leader() {
    use unanime_kernel::NetMsg;
    use unanime_net::{Lane, WireEnvelope, WirePayload};

    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let clock = ManualClock::new(ClockMode::BoundedUncertainty, 100, 1);

    let mut r2 = UnanimeReplica::open(
        make_cfg(2),
        PersistedState::bootstrap(voters),
        BTreeMap::new(),
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        clock.now(),
    )
    .unwrap();
    let mut r3 = UnanimeReplica::open(
        make_cfg(3),
        PersistedState::bootstrap(voters),
        BTreeMap::new(),
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        clock.now(),
    )
    .unwrap();

    // Both followers actively receive fresh heartbeats from slow Leader 1 in term 1.
    establish_follower_leader(&mut r2, 1, 1, 0, &clock, 1000);
    establish_follower_leader(&mut r3, 1, 1, 0, &clock, 1000);

    // Negative control first: a normal (non-canary) election timeout emits bypass=false,
    // which fresh Follower 3 MUST reject because Leader 1 is sending heartbeats!
    let mut r2_normal = UnanimeReplica::open(
        make_cfg(2),
        PersistedState::bootstrap(voters),
        BTreeMap::new(),
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        clock.now(),
    )
    .unwrap();
    establish_follower_leader(&mut r2_normal, 1, 1, 0, &clock, 1000);
    let normal_dl = r2_normal.kernel_state().volatile.election_deadline_tick;
    let normal_now = unanime_kernel::ClockInterval::exact(normal_dl);
    let _ = r2_normal.tick(normal_now, 0, 1050);
    let normal_pv = r2_normal
        .take_ready()
        .sends
        .into_iter()
        .find(|e| {
            e.to == 3
                && matches!(
                    e.payload,
                    WirePayload::Consensus {
                        msg: NetMsg::PreVoteReq { .. },
                        ..
                    }
                )
        })
        .expect("normal PreVoteReq emitted");
    assert!(matches!(
        normal_pv.payload,
        WirePayload::Consensus {
            msg: NetMsg::PreVoteReq {
                bypass_leader_stickiness: false,
                ..
            },
            ..
        }
    ));
    // Refresh Leader 1 heartbeat on r3 at the exact current tick, then deliver normal PreVoteReq:
    establish_follower_leader(&mut r3, 1, 1, 0, &clock, 1050);
    r3.step_wire(normal_pv, clock.now(), 1050, 200);
    let normal_resp = r3.take_ready().sends;
    assert!(
        normal_resp.iter().any(|e| matches!(
            e.payload,
            WirePayload::Consensus {
                msg: NetMsg::PreVoteResp {
                    granted: false,
                    has_active_leader: true,
                    ..
                },
                ..
            }
        )),
        "ordinary non-canary PreVoteReq MUST still be rejected by fresh follower stickiness"
    );

    // Now test Bug 17: ONLY Follower 2's fail-slow canary fires (Follower 3's canary does NOT!).
    for b in 0..2u64 {
        let sent_ms = 2000 + b * 50;
        let pid = r2.send_shadow_probe(3, sent_ms, 1000).unwrap();
        let _ = r2.take_ready();
        r2.step_wire(
            WireEnvelope {
                from: 3,
                to: 2,
                lane: Lane::Control,
                payload: WirePayload::ShadowProbeAck {
                    probe_id: pid,
                    sender_ts_us: sent_ms * 1000,
                    responder_scratch_fsync_us: 1000,
                    responder_commit_index: 0,
                },
            },
            clock.now(),
            sent_ms + 2,
            1000,
        );
        r2.canary_mut()
            .record_inflight_real_age_us(sent_ms + 2, 300_000);
    }

    // Refresh Leader 1 heartbeat on Follower 3 on the EXACT same tick so stickiness is maximal!
    establish_follower_leader(&mut r3, 1, 1, 0, &clock, 2060);

    let decision = r2.tick(clock.now(), 0, 2060);
    assert!(matches!(
        decision,
        CanaryDecision::RotateLeader(FailSlowReason::SevereLeaderStall { severe_buckets: 2 })
    ));

    // Follower 2 MUST emit `PreVoteReq { bypass_leader_stickiness: true }` to Follower 3!
    let pv_to_r3 = r2
        .take_ready()
        .sends
        .into_iter()
        .find(|e| {
            e.to == 3
                && matches!(
                    e.payload,
                    WirePayload::Consensus {
                        msg: NetMsg::PreVoteReq { .. },
                        ..
                    }
                )
        })
        .expect("canary PreVoteReq to peer follower 3");
    assert!(
        matches!(
            pv_to_r3.payload,
            WirePayload::Consensus {
                msg: NetMsg::PreVoteReq {
                    bypass_leader_stickiness: true,
                    ..
                },
                ..
            }
        ),
        "Bug 17: canary PreVoteReq MUST set bypass_leader_stickiness = true"
    );

    // Deliver ONLY to Follower 3 (simulating slow Leader 1 refusing PreVote per D-27):
    r3.step_wire(pv_to_r3, clock.now(), 2061, 200);
    let pv_resp = r3
        .take_ready()
        .sends
        .into_iter()
        .find(|e| e.to == 2)
        .expect("Follower 3 PreVoteResp");
    assert!(
        matches!(
            pv_resp.payload,
            WirePayload::Consensus {
                msg: NetMsg::PreVoteResp {
                    granted: true,
                    has_active_leader: false,
                    ..
                },
                ..
            }
        ),
        "Bug 17: Follower 3 MUST grant canary PreVote despite fresh Leader 1 heartbeat"
    );

    // Deliver Follower 3's PreVoteResp to Follower 2 -> Candidate + HardState persist!
    r2.step_wire(pv_resp, clock.now(), 2062, 200);
    let w_cand = r2.take_ready();
    assert_eq!(r2.role(), Role::Candidate);
    for (pid, term, voted_for) in w_cand.persist_hard_states {
        r2.step_persist_ack(
            pid,
            PersistAckKind::HardState { term, voted_for },
            clock.now(),
        );
    }

    // Follower 2 MUST emit `VoteReq { force_transfer: true }`!
    let vote_to_r3 = r2
        .take_ready()
        .sends
        .into_iter()
        .find(|e| {
            e.to == 3
                && matches!(
                    e.payload,
                    WirePayload::Consensus {
                        msg: NetMsg::VoteReq { .. },
                        ..
                    }
                )
        })
        .expect("canary VoteReq to peer follower 3");
    assert!(
        matches!(
            vote_to_r3.payload,
            WirePayload::Consensus {
                msg: NetMsg::VoteReq {
                    force_transfer: true,
                    ..
                },
                ..
            }
        ),
        "Bug 17: canary-promoted VoteReq MUST set force_transfer = true"
    );

    // Leader 1 sends ANOTHER fresh heartbeat to Follower 3 right before VoteReq arrives!
    establish_follower_leader(&mut r3, 1, 1, 0, &clock, 2063);
    r3.step_wire(vote_to_r3, clock.now(), 2063, 200);
    let w_r3_hs = r3.take_ready();
    for (pid, term, voted_for) in w_r3_hs.persist_hard_states {
        r3.step_persist_ack(
            pid,
            PersistAckKind::HardState { term, voted_for },
            clock.now(),
        );
    }
    let vote_resp = r3
        .take_ready()
        .sends
        .into_iter()
        .find(|e| e.to == 2)
        .expect("Follower 3 VoteResp");
    assert!(
        matches!(
            vote_resp.payload,
            WirePayload::Consensus {
                msg: NetMsg::VoteResp { granted: true, .. },
                ..
            }
        ),
        "Bug 17: Follower 3 MUST grant canary VoteReq despite fresh Leader 1 heartbeat"
    );

    // Deliver VoteResp -> Follower 2 becomes Leader, replacing slow Leader 1!
    r2.step_wire(vote_resp, clock.now(), 2064, 200);
    let _ = r2.take_ready();
    assert_eq!(
        r2.role(),
        Role::Leader,
        "Bug 17: single follower canary MUST elect new leader despite slow leader heartbeats"
    );
    assert!(r2.term() > 1);
}

#[test]
fn bug19_driver_gates_wal_entries_until_term_hardstate_is_durable() {
    use unanime_kernel::{EntryKind, EntryMeta, NetMsg};
    use unanime_net::{Lane, WireEnvelope, WirePayload};

    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let clock = ManualClock::new(ClockMode::BoundedUncertainty, 10, 1);

    let make_entry = |idx: u64, term: u64, parent_hash: u128, body: &[u8]| {
        let dig = unanime_storage::payload_digest_128(body);
        EntryMeta {
            index: idx,
            term,
            parent_hash,
            entry_hash: EntryMeta::compute_hash(idx, term, parent_hash, dig, clock.now(), 1, idx),
            payload_digest: dig,
            payload_bytes: body.len() as u32,
            ts: clock.now(),
            key_hint: 1,
            client_id: 1,
            seq_no: idx,
            kind: EntryKind::Data,
        }
    };

    // Case A: AppendReq bringing a new term (0 -> 2) AND an entry MUST NOT expose `persist_wal`
    // until `PersistAckKind::HardState { term: 2 }` has completed!
    let mut r = UnanimeReplica::open(
        make_cfg(2),
        PersistedState::bootstrap(voters),
        BTreeMap::new(),
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        clock.now(),
    )
    .unwrap();
    assert_eq!(r.persisted_term(), 0);

    let b1 = b"term2-entry1".to_vec();
    let e1 = make_entry(1, 2, 0, &b1);
    r.step_wire(
        WireEnvelope {
            from: 1,
            to: 2,
            lane: Lane::Data,
            payload: WirePayload::Consensus {
                msg: NetMsg::AppendReq {
                    term: 2,
                    prev_idx: 0,
                    prev_term: 0,
                    prev_hash: 0,
                    entry: Some(e1),
                    leader_commit: 0,
                },
                body: b1.clone(),
            },
        },
        clock.now(),
        10,
        200,
    );

    let w1 = r.take_ready();
    assert_eq!(w1.persist_hard_states.len(), 1);
    assert_eq!(w1.persist_hard_states[0].1, 2);
    assert!(
        w1.persist_wal.is_empty(),
        "Bug 19: WAL entry of term 2 MUST be withheld while persisted_term == 0"
    );
    assert_eq!(r.deferred_wal_persist_count(), 1);

    // Re-polling take_ready() before HardState ack MUST still withhold the WAL entry!
    assert!(r.take_ready().persist_wal.is_empty());

    // Acknowledge HardState(term=2) -> deferred WAL entry is now released with persisted_term == 2!
    let (hs_pid, hs_term, hs_vote) = w1.persist_hard_states[0];
    r.step_persist_ack(
        hs_pid,
        PersistAckKind::HardState {
            term: hs_term,
            voted_for: hs_vote,
        },
        clock.now(),
    );
    assert_eq!(r.persisted_term(), 2);
    assert_eq!(r.deferred_wal_persist_count(), 0);

    let w2 = r.take_ready();
    assert_eq!(w2.persist_wal.len(), 1);
    assert_eq!(w2.persist_wal[0].1, e1);
    assert_eq!(w2.persist_wal[0].2, b1);
    r.step_persist_ack(
        w2.persist_wal[0].0,
        PersistAckKind::Wal {
            durable_index: e1.index,
            durable_term: e1.term,
        },
        clock.now(),
    );
    let _ = r.take_ready();

    // Once term 2 is already durable, a second term-2 entry emits immediately without deferral!
    let b2 = b"term2-entry2".to_vec();
    let e2 = make_entry(2, 2, e1.entry_hash, &b2);
    r.step_wire(
        WireEnvelope {
            from: 1,
            to: 2,
            lane: Lane::Data,
            payload: WirePayload::Consensus {
                msg: NetMsg::AppendReq {
                    term: 2,
                    prev_idx: 1,
                    prev_term: 2,
                    prev_hash: e1.entry_hash,
                    entry: Some(e2),
                    leader_commit: 0,
                },
                body: b2.clone(),
            },
        },
        clock.now(),
        11,
        200,
    );
    let w3 = r.take_ready();
    assert!(w3.persist_hard_states.is_empty());
    assert_eq!(w3.persist_wal.len(), 1);
    assert_eq!(w3.persist_wal[0].1, e2);
    assert_eq!(w3.persist_wal[0].2, b2);

    // Case B: Superseded term while deferred -> stale term-2 WAL write MUST be dropped when
    // term-3 overwrites it before term-2 HardState acks!
    let mut r_sup = UnanimeReplica::open(
        make_cfg(2),
        PersistedState::bootstrap(voters),
        BTreeMap::new(),
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        clock.now(),
    )
    .unwrap();
    let stale_b = b"superseded-term2".to_vec();
    let stale_e = make_entry(1, 2, 0, &stale_b);
    r_sup.step_wire(
        WireEnvelope {
            from: 1,
            to: 2,
            lane: Lane::Data,
            payload: WirePayload::Consensus {
                msg: NetMsg::AppendReq {
                    term: 2,
                    prev_idx: 0,
                    prev_term: 0,
                    prev_hash: 0,
                    entry: Some(stale_e),
                    leader_commit: 0,
                },
                body: stale_b,
            },
        },
        clock.now(),
        20,
        200,
    );
    let w_t2 = r_sup.take_ready();
    let (hs2_pid, _, _) = w_t2.persist_hard_states[0];
    assert!(w_t2.persist_wal.is_empty());

    // Higher term 3 arrives BEFORE term-2 HardState completes!
    let fresh_b = b"winning-term3".to_vec();
    let fresh_e = make_entry(1, 3, 0, &fresh_b);
    r_sup.step_wire(
        WireEnvelope {
            from: 3,
            to: 2,
            lane: Lane::Data,
            payload: WirePayload::Consensus {
                msg: NetMsg::AppendReq {
                    term: 3,
                    prev_idx: 0,
                    prev_term: 0,
                    prev_hash: 0,
                    entry: Some(fresh_e),
                    leader_commit: 0,
                },
                body: fresh_b.clone(),
            },
        },
        clock.now(),
        21,
        200,
    );
    let w_t3 = r_sup.take_ready();
    let (hs3_pid, _, _) = w_t3.persist_hard_states[0];
    assert!(w_t3.persist_wal.is_empty());

    // Acking stale term 2 HardState MUST drop superseded term-2 WAL entry and keep term-3 gated!
    r_sup.step_persist_ack(
        hs2_pid,
        PersistAckKind::HardState {
            term: 2,
            voted_for: 0,
        },
        clock.now(),
    );
    assert!(
        r_sup.take_ready().persist_wal.is_empty(),
        "superseded term-2 WAL entry MUST NOT be flushed after term-3 took over"
    );

    // Acking term 3 HardState releases ONLY the winning term-3 entry!
    r_sup.step_persist_ack(
        hs3_pid,
        PersistAckKind::HardState {
            term: 3,
            voted_for: 0,
        },
        clock.now(),
    );
    let w_final = r_sup.take_ready();
    assert_eq!(w_final.persist_wal.len(), 1);
    assert_eq!(w_final.persist_wal[0].1, fresh_e);
    assert_eq!(w_final.persist_wal[0].2, fresh_b);
}

#[test]
fn bug20_compacted_leader_auto_compacts_reconfig_so_new_learner_joins() {
    use unanime_kernel::NetMsg;
    use unanime_net::WirePayload;

    let voters_2 = NodeSet::EMPTY.insert(1).insert(2);
    let clock = ManualClock::new(ClockMode::BoundedUncertainty, 10, 1);

    let mut nodes = vec![
        make_full_node(1, voters_2, &clock),
        make_full_node(2, voters_2, &clock),
    ];

    // 1. Elect leader in 2-node cluster `{1, 2}` and commit entry 1.
    pump_cluster(&mut nodes, &clock, 40);
    let leader_idx = nodes
        .iter()
        .position(|n| n.replica.role() == Role::Leader)
        .expect("leader elected in 2-node cluster");
    assert_eq!(
        nodes[leader_idx]
            .replica
            .propose(1, 1, 1, b"pre-compact-entry-1".to_vec(), clock.now()),
        Some(1)
    );
    pump_cluster(&mut nodes, &clock, 8);
    assert_eq!(nodes[leader_idx].replica.applied_index(), 1);

    // 2. Leader compacts its log at index 1 BEFORE adding learner 3 (`anchor.index == 1`,
    //    `anchor.membership == {1, 2}`, does NOT name replica 3!).
    assert!(
        nodes[leader_idx]
            .replica
            .build_local_snapshot_anchor(0, 0x1111)
            .is_none(),
        "must reject compaction at/below current anchor"
    );
    assert!(
        nodes[leader_idx]
            .replica
            .build_local_snapshot_anchor(2, 0x1111)
            .is_none(),
        "Bug 13 guard: must reject compaction above applied_index"
    );
    let anchor1 = nodes[leader_idx]
        .replica
        .build_local_snapshot_anchor(1, 0x1111)
        .expect("valid local snapshot anchor at index 1");
    let mut sb_next1 = nodes[leader_idx].sb.current().next_update();
    sb_next1.snapshot_anchor = anchor1;
    nodes[leader_idx].sb.commit_update(sb_next1).unwrap();
    nodes[leader_idx]
        .replica
        .complete_local_compaction(1, 0x1111, clock.now());
    let _ = nodes[leader_idx].replica.take_ready();
    assert_eq!(
        nodes[leader_idx]
            .replica
            .kernel_state()
            .persisted
            .log
            .anchor
            .index,
        1
    );
    assert_eq!(
        nodes[leader_idx]
            .replica
            .compaction_needed_for_new_members(),
        None
    );

    // 3. Commit entry 2 in current term, then propose reconfiguration adding replica 3 as Learner.
    assert_eq!(
        nodes[leader_idx]
            .replica
            .propose(1, 2, 1, b"pre-reconfig-entry-2".to_vec(), clock.now()),
        Some(2)
    );
    pump_cluster(&mut nodes, &clock, 8);

    nodes[leader_idx]
        .replica
        .propose_reconfig(voters_2, NodeSet::EMPTY.insert(3), clock.now());

    // Pump `{1, 2}` ONLY (replica 3 not connected yet) until reconfiguration commits & applies.
    // Verify kernel emits EXACTLY ONE leader `persist_snapshots` refresh (zero duplicates across
    // ticks!) and ZERO stale `InstallSnapshot` messages omitting replica 3!
    let mut leader_refresh_snapshots: Vec<(u64, unanime_kernel::SnapshotAnchor)> = Vec::new();
    let mut saw_stale_snapshot_to_3 = false;
    let mut wire_q: VecDeque<Vec<u8>> = VecDeque::new();
    for _ in 0..20 {
        let now_ms = clock.advance(1);
        let now = clock.now();
        for n in nodes.iter_mut() {
            let _ = n.replica.tick(now, 0, now_ms);
        }
        for _ in 0..8 {
            let mut progressed = false;
            for (idx, n) in nodes.iter_mut().enumerate() {
                let work = n.replica.take_ready();
                if work.is_empty() {
                    continue;
                }
                progressed = true;
                for (pid, term, voted_for) in work.persist_hard_states {
                    let mut next = n.sb.current().next_update();
                    next.term = term;
                    next.voted_for = voted_for;
                    n.sb.commit_update(next).unwrap();
                    n.replica.step_persist_ack(
                        pid,
                        PersistAckKind::HardState { term, voted_for },
                        now,
                    );
                }
                for (pid, entry, body, truncate_suffix) in work.persist_wal {
                    n.wal
                        .append_and_sync_with_truncate(entry, &body, truncate_suffix)
                        .unwrap();
                    n.replica.step_persist_ack(
                        pid,
                        PersistAckKind::Wal {
                            durable_index: entry.index,
                            durable_term: entry.term,
                        },
                        now,
                    );
                }
                for (pid, anchor) in work.persist_snapshots {
                    if idx == leader_idx {
                        leader_refresh_snapshots.push((pid, anchor));
                    }
                }
                for (entry, body, is_dup) in work.applies {
                    if !is_dup {
                        n.applied_bodies.insert(entry.index, body);
                    }
                }
                for env in work.sends {
                    if env.to == 3 {
                        if let WirePayload::Consensus {
                            msg: NetMsg::InstallSnapshot { anchor, .. },
                            ..
                        } = env.payload
                            && !anchor.membership.all_members().contains(3)
                        {
                            saw_stale_snapshot_to_3 = true;
                        }
                        continue; // replica 3 not yet connected
                    }
                    wire_q.push_back(encode_envelope(&env));
                }
            }
            while let Some(raw) = wire_q.pop_front() {
                progressed = true;
                let env = decode_envelope(&raw, DEFAULT_MAX_BODY_BYTES).unwrap();
                let dst = (env.to - 1) as usize;
                nodes[dst].replica.step_wire(env, now, now_ms, 300);
            }
            if !progressed {
                break;
            }
        }
    }

    assert!(
        !saw_stale_snapshot_to_3,
        "Bug 20: driver MUST NOT spam stale InstallSnapshot omitting replica 3"
    );
    assert_eq!(
        leader_refresh_snapshots.len(),
        1,
        "Bug 20: leader MUST emit EXACTLY ONE deduplicated PersistSnapshot refresh (got {})",
        leader_refresh_snapshots.len()
    );
    let (refresh_pid, refreshed_anchor) = leader_refresh_snapshots[0];
    let compact_upto = refreshed_anchor.index;
    assert_eq!(
        nodes[leader_idx]
            .replica
            .compaction_needed_for_new_members(),
        Some(compact_upto)
    );
    assert!(compact_upto >= 3);
    assert!(
        refreshed_anchor.membership.learners.contains(3),
        "refreshed snapshot anchor MUST name learner 3"
    );
    assert_eq!(
        refreshed_anchor.dedup_ring.lookup(1, 1),
        Some(1),
        "Bug 6+20: refreshed snapshot anchor MUST carry pre-compaction dedup_ring"
    );
    assert_eq!(
        refreshed_anchor.dedup_ring.lookup(1, 2),
        Some(2),
        "Bug 6+20: refreshed snapshot anchor MUST carry post-compaction dedup_ring"
    );

    // 4. Host honors the single `persist_snapshots` refresh (also verifying
    //    `build_local_snapshot_anchor` produces the matching dedup_ring + membership).
    let anchor_reconfig = nodes[leader_idx]
        .replica
        .build_local_snapshot_anchor(compact_upto, 0xABCD_1234)
        .expect("valid post-reconfig snapshot anchor");
    assert_eq!(anchor_reconfig.membership, refreshed_anchor.membership);
    assert_eq!(anchor_reconfig.dedup_ring, refreshed_anchor.dedup_ring);
    let mut sb_next2 = nodes[leader_idx].sb.current().next_update();
    sb_next2.snapshot_anchor = anchor_reconfig;
    nodes[leader_idx].sb.commit_update(sb_next2).unwrap();
    nodes[leader_idx].replica.step_persist_ack(
        refresh_pid,
        PersistAckKind::Snapshot {
            anchor_index: compact_upto,
        },
        clock.now(),
    );
    // Record custom application checksum via `complete_local_compaction` or anchor checksum sync:
    // (Note: `step_persist_ack` already compacted `anchor.index == compact_upto`, so a redundant
    // `complete_local_compaction` is a safe no-op and ZERO duplicate `persist_snapshots` fire!)
    let w_after_refresh = nodes[leader_idx].replica.take_ready();
    assert!(
        w_after_refresh.persist_snapshots.is_empty(),
        "Bug 20: ZERO duplicate persist_snapshots after acknowledging leader refresh"
    );
    assert_eq!(
        nodes[leader_idx]
            .replica
            .compaction_needed_for_new_members(),
        None,
        "compaction hint MUST clear once anchor.membership names learner 3"
    );

    // 5. Connect fresh Learner 3 (empty log at index 0, bootstrapped naming itself as learner)
    //    and handle `persist_snapshots` during cluster pumping -> Learner 3 catches up & applies!
    let p3 = PersistedState::bootstrap_with_learners(voters_2, NodeSet::EMPTY.insert(3));
    let mut sb3_rec = SuperblockRecord::bootstrap(voters_2);
    sb3_rec.snapshot_anchor.membership.learners = NodeSet::EMPTY.insert(3);
    let node3 = FullNode {
        replica: UnanimeReplica::open(
            make_cfg(3),
            p3,
            BTreeMap::new(),
            NoopLiveness,
            LaneLimits::default(),
            FailSlowConfig::default(),
            clock.now(),
        )
        .unwrap(),
        sb: SuperblockStore::format(FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES), sb3_rec).unwrap(),
        wal: TwoRingWal::new(
            FaultyMemDevice::new(4 * 1024 * 1024),
            FaultyMemDevice::new(64 * HEADER_SLOT_SIZE),
            1,
        ),
        applied_bodies: BTreeMap::new(),
    };
    nodes.push(node3);

    // Pump all 3 nodes including `persist_snapshots` handling so learner 3 installs the snapshot.
    let mut extra_leader_snapshots = 0usize;
    let pump_with_snapshots = |nodes: &mut [FullNode],
                               extra_leader_snapshots: &mut usize,
                               clock: &ManualClock,
                               ticks: u64| {
        let mut wq: VecDeque<Vec<u8>> = VecDeque::new();
        for _ in 0..ticks {
            let now_ms = clock.advance(1);
            let now = clock.now();
            for n in nodes.iter_mut() {
                let _ = n.replica.tick(now, 0, now_ms);
            }
            for _ in 0..8 {
                let mut moved = false;
                for (idx, n) in nodes.iter_mut().enumerate() {
                    let work = n.replica.take_ready();
                    if work.is_empty() {
                        continue;
                    }
                    moved = true;
                    for (pid, term, voted_for) in work.persist_hard_states {
                        let mut next = n.sb.current().next_update();
                        next.term = term;
                        next.voted_for = voted_for;
                        n.sb.commit_update(next).unwrap();
                        n.replica.step_persist_ack(
                            pid,
                            PersistAckKind::HardState { term, voted_for },
                            now,
                        );
                    }
                    for (pid, entry, body, truncate_suffix) in work.persist_wal {
                        n.wal
                            .append_and_sync_with_truncate(entry, &body, truncate_suffix)
                            .unwrap();
                        n.replica.step_persist_ack(
                            pid,
                            PersistAckKind::Wal {
                                durable_index: entry.index,
                                durable_term: entry.term,
                            },
                            now,
                        );
                    }
                    for (pid, anchor) in work.persist_snapshots {
                        if idx == leader_idx {
                            *extra_leader_snapshots += 1;
                        }
                        let mut next = n.sb.current().next_update();
                        next.snapshot_anchor = anchor;
                        n.sb.commit_update(next).unwrap();
                        n.replica.step_persist_ack(
                            pid,
                            PersistAckKind::Snapshot {
                                anchor_index: anchor.index,
                            },
                            now,
                        );
                    }
                    for (entry, body, is_dup) in work.applies {
                        if !is_dup {
                            n.applied_bodies.insert(entry.index, body);
                        }
                    }
                    for env in work.sends {
                        wq.push_back(encode_envelope(&env));
                    }
                }
                while let Some(raw) = wq.pop_front() {
                    moved = true;
                    let env = decode_envelope(&raw, DEFAULT_MAX_BODY_BYTES).unwrap();
                    let dst = (env.to - 1) as usize;
                    nodes[dst].replica.step_wire(env, now, now_ms, 300);
                }
                if !moved {
                    break;
                }
            }
        }
    };

    pump_with_snapshots(&mut nodes, &mut extra_leader_snapshots, &clock, 12);
    assert_eq!(
        extra_leader_snapshots, 0,
        "Bug 20: leader MUST NOT emit duplicate snapshot refreshes once anchor names learner 3"
    );
    assert_eq!(
        nodes[2].replica.kernel_state().persisted.log.anchor.index,
        compact_upto,
        "Bug 20: Learner 3 MUST install leader's post-reconfig snapshot!"
    );
    assert_eq!(
        nodes[2]
            .replica
            .kernel_state()
            .persisted
            .log
            .anchor
            .dedup_ring
            .lookup(1, 1),
        Some(1),
        "Bug 6+20: Learner 3 MUST receive leader's dedup_ring via InstallSnapshot!"
    );
    assert!(!nodes[2].replica.removal_latch().is_removed());

    // Propose a new data entry after snapshot catch-up -> Learner 3 replicates and applies it!
    let post_join_body = b"post-join-after-compaction".to_vec();
    let post_idx = nodes[leader_idx]
        .replica
        .propose(1, 3, 1, post_join_body.clone(), clock.now())
        .expect("post-join proposal admitted");
    pump_with_snapshots(&mut nodes, &mut extra_leader_snapshots, &clock, 10);
    assert_eq!(
        extra_leader_snapshots, 0,
        "Bug 20: leader MUST NOT emit duplicate snapshot refreshes during post-join replication"
    );
    assert_eq!(
        nodes[2].applied_bodies.get(&post_idx),
        Some(&post_join_body),
        "Bug 20: Learner 3 MUST seamlessly receive and apply entries after snapshot catch-up"
    );
}

#[test]
fn integration_bug4_driver_wal_ctrl_repair_and_duplicate_append_with_two_damaged_headers_preserve_suffix()
 {
    use unanime_kernel::{CtrlSlotStatus, EntryKind, EntryMeta, NetMsg};
    use unanime_net::{Lane, WireEnvelope, WirePayload};
    use unanime_storage::BlockDevice;

    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let clock = ManualClock::new(ClockMode::BoundedUncertainty, 10, 1);

    let make_chain_entry = |idx: u64, term: u64, parent_hash: u128, body: &[u8]| {
        let dig = unanime_storage::payload_digest_128(body);
        EntryMeta {
            index: idx,
            term,
            parent_hash,
            entry_hash: EntryMeta::compute_hash(idx, term, parent_hash, dig, clock.now(), 1, idx),
            payload_digest: dig,
            payload_bytes: body.len() as u32,
            ts: clock.now(),
            key_hint: 1,
            client_id: 1,
            seq_no: idx,
            kind: EntryKind::Data,
        }
    };

    let b1 = b"bug4-slot-1".to_vec();
    let b2 = b"bug4-slot-2".to_vec();
    let b3 = b"bug4-slot-3".to_vec();
    let b4 = b"bug4-slot-4-acknowledged".to_vec();
    let e1 = make_chain_entry(1, 1, 0, &b1);
    let e2 = make_chain_entry(2, 1, e1.entry_hash, &b2);
    let e3 = make_chain_entry(3, 1, e2.entry_hash, &b3);
    let e4 = make_chain_entry(4, 1, e3.entry_hash, &b4);

    let seed_wal = || {
        let mut wal = TwoRingWal::new(
            FaultyMemDevice::new(512 * 1024),
            FaultyMemDevice::new(64 * HEADER_SLOT_SIZE),
            1,
        );
        let off1 = wal.append_and_sync_with_truncate(e1, &b1, false).unwrap();
        let off2 = wal.append_and_sync_with_truncate(e2, &b2, false).unwrap();
        let _off3 = wal.append_and_sync_with_truncate(e3, &b3, false).unwrap();
        let _off4 = wal.append_and_sync_with_truncate(e4, &b4, false).unwrap();
        (wal, off1, off2)
    };

    // Part A: CTRL repair (`CtrlRepairResp::Present`) with slot 2 prepare corrupted AND slot 3
    // header completely unreadable MUST propagate `truncate_suffix = false` and MUST NOT tombstone
    // or drop acknowledged slot 4 above them!
    {
        let (mut wal, _off1, off2) = seed_wal();
        // Corrupt slot 2's prepare payload (header 2 stays readable so CTRL knows metadata)
        // AND corrupt slot 3's header so slot 3 is unreadable!
        wal.prepares_device_mut()
            .inject_bit_flip((off2 as usize) + 142, 0xFF);
        let h3_off = wal.header_offset(3);
        wal.headers_device_mut()
            .write_at(h3_off, &[0xDE; HEADER_SLOT_SIZE])
            .unwrap();
        wal.headers_device_mut().sync_data().unwrap();

        let anchor = SuperblockRecord::bootstrap(voters).snapshot_anchor;
        let report = wal.recover(anchor, 4, clock.now().earliest).unwrap();
        assert_eq!(report.faulty_indices, vec![2, 3]);
        assert_eq!(report.log.last_index(), 4);

        let mut r = UnanimeReplica::open(
            make_cfg(2),
            PersistedState {
                term: 1,
                voted_for: 1,
                log: report.log,
                fortified_lead: 0,
                fortified_lead_epoch: 0,
                dedup: unanime_kernel::DedupRing::new(),
            },
            report.payloads,
            NoopLiveness,
            LaneLimits::default(),
            FailSlowConfig::default(),
            clock.now(),
        )
        .unwrap();

        // Deliver CTRL repair for slot 2 through UnanimeReplica::step_wire!
        r.step_wire(
            WireEnvelope {
                from: 1,
                to: 2,
                lane: Lane::Data,
                payload: WirePayload::Consensus {
                    msg: NetMsg::CtrlRepairResp {
                        term: 1,
                        index: 2,
                        status: CtrlSlotStatus::Present(e2),
                    },
                    body: b2.clone(),
                },
            },
            clock.now(),
            20,
            200,
        );
        let work = r.take_ready();
        assert_eq!(work.persist_wal.len(), 1);
        let (pid, entry, body, truncate_suffix) = work.persist_wal[0].clone();
        assert_eq!(entry, e2);
        assert_eq!(body, b2);
        assert!(
            !truncate_suffix,
            "Bug 4: CTRL repair MUST emit truncate_suffix = false"
        );
        wal.append_and_sync_with_truncate(entry, &body, truncate_suffix)
            .unwrap();
        r.step_persist_ack(
            pid,
            PersistAckKind::Wal {
                durable_index: entry.index,
                durable_term: entry.term,
            },
            clock.now(),
        );

        // Reopen WAL from disk -> slot 2 repaired, slot 3 still faulty (NOT tombstoned),
        // AND acknowledged slot 4 MUST survive intact!
        let mut wal_reopen = TwoRingWal::new(
            wal.prepares_device().clone(),
            wal.headers_device().clone(),
            1,
        );
        let rep2 = wal_reopen.recover(anchor, 4, clock.now().earliest).unwrap();
        assert_eq!(rep2.faulty_indices, vec![3]);
        assert_eq!(rep2.log.last_index(), 4);
        assert_eq!(rep2.log.get(2), Some(e2));
        assert_eq!(rep2.log.get(4), Some(e4));
        assert_eq!(rep2.payloads.get(&2), Some(&b2));
        assert_eq!(rep2.payloads.get(&4), Some(&b4));
    }

    // Part B: Duplicate / repair `AppendReq` when BOTH slot 2 AND slot 3 headers are unreadable
    // MUST propagate `truncate_suffix = false` and MUST NOT tombstone acknowledged slot 4!
    {
        let (mut wal, _, _) = seed_wal();
        for bad_idx in [2u64, 3u64] {
            let off = wal.header_offset(bad_idx);
            wal.headers_device_mut()
                .write_at(off, &[0xBA; HEADER_SLOT_SIZE])
                .unwrap();
        }
        wal.headers_device_mut().sync_data().unwrap();

        let anchor = SuperblockRecord::bootstrap(voters).snapshot_anchor;
        let report = wal.recover(anchor, 4, clock.now().earliest).unwrap();
        assert_eq!(report.faulty_indices, vec![2, 3]);
        assert_eq!(report.log.last_index(), 4);

        let mut r = UnanimeReplica::open(
            make_cfg(2),
            PersistedState {
                term: 1,
                voted_for: 1,
                log: report.log,
                fortified_lead: 0,
                fortified_lead_epoch: 0,
                dedup: unanime_kernel::DedupRing::new(),
            },
            report.payloads,
            NoopLiveness,
            LaneLimits::default(),
            FailSlowConfig::default(),
            clock.now(),
        )
        .unwrap();

        // Deliver leader AppendReq repairing slot 2 while slot 3's header is still unreadable!
        r.step_wire(
            WireEnvelope {
                from: 1,
                to: 2,
                lane: Lane::Data,
                payload: WirePayload::Consensus {
                    msg: NetMsg::AppendReq {
                        term: 1,
                        prev_idx: 1,
                        prev_term: 1,
                        prev_hash: e1.entry_hash,
                        entry: Some(e2),
                        leader_commit: 4,
                    },
                    body: b2.clone(),
                },
            },
            clock.now(),
            30,
            200,
        );
        let w2 = r.take_ready();
        assert_eq!(w2.persist_wal.len(), 1);
        let (pid2, entry2, body2, trunc2) = w2.persist_wal[0].clone();
        assert!(
            !trunc2,
            "Bug 4: AppendReq repairing faulty slot 2 MUST set truncate_suffix = false"
        );
        wal.append_and_sync_with_truncate(entry2, &body2, trunc2)
            .unwrap();
        r.step_persist_ack(
            pid2,
            PersistAckKind::Wal {
                durable_index: entry2.index,
                durable_term: entry2.term,
            },
            clock.now(),
        );

        // Crash & reopen mid-repair -> slot 4 MUST still be intact on disk!
        {
            let mut mid_wal = TwoRingWal::new(
                wal.prepares_device().clone(),
                wal.headers_device().clone(),
                1,
            );
            let mid = mid_wal.recover(anchor, 4, clock.now().earliest).unwrap();
            assert_eq!(mid.log.last_index(), 4);
            assert_eq!(mid.log.get(4), Some(e4));
            assert_eq!(mid.payloads.get(&4), Some(&b4));
        }

        // Now deliver AppendReq for slot 3 -> ALSO `truncate_suffix = false` -> all 4 slots clean!
        r.step_wire(
            WireEnvelope {
                from: 1,
                to: 2,
                lane: Lane::Data,
                payload: WirePayload::Consensus {
                    msg: NetMsg::AppendReq {
                        term: 1,
                        prev_idx: 2,
                        prev_term: 1,
                        prev_hash: e2.entry_hash,
                        entry: Some(e3),
                        leader_commit: 4,
                    },
                    body: b3.clone(),
                },
            },
            clock.now(),
            31,
            200,
        );
        let w3 = r.take_ready();
        assert_eq!(w3.persist_wal.len(), 1);
        let (pid3, entry3, body3, trunc3) = w3.persist_wal[0].clone();
        assert!(!trunc3);
        wal.append_and_sync_with_truncate(entry3, &body3, trunc3)
            .unwrap();
        r.step_persist_ack(
            pid3,
            PersistAckKind::Wal {
                durable_index: entry3.index,
                durable_term: entry3.term,
            },
            clock.now(),
        );

        let mut final_wal = TwoRingWal::new(
            wal.prepares_device().clone(),
            wal.headers_device().clone(),
            1,
        );
        let fin = final_wal.recover(anchor, 4, clock.now().earliest).unwrap();
        assert!(fin.faulty_indices.is_empty());
        assert_eq!(fin.log.last_index(), 4);
        assert_eq!(fin.payloads.get(&1), Some(&b1));
        assert_eq!(fin.payloads.get(&2), Some(&b2));
        assert_eq!(fin.payloads.get(&3), Some(&b3));
        assert_eq!(fin.payloads.get(&4), Some(&b4));
    }

    // Part C (Positive control): Genuine conflicting higher-term overwrite at slot 2 MUST set
    // `truncate_suffix = true` and durably tombstone stale conflicting suffix slots 3..4!
    {
        let (mut wal, _, _) = seed_wal();
        let anchor = SuperblockRecord::bootstrap(voters).snapshot_anchor;
        let report = wal.recover(anchor, 4, clock.now().earliest).unwrap();
        let mut r = UnanimeReplica::open(
            make_cfg(2),
            PersistedState {
                term: 1,
                voted_for: 1,
                log: report.log,
                fortified_lead: 0,
                fortified_lead_epoch: 0,
                dedup: unanime_kernel::DedupRing::new(),
            },
            report.payloads,
            NoopLiveness,
            LaneLimits::default(),
            FailSlowConfig::default(),
            clock.now(),
        )
        .unwrap();

        let b2_t2 = b"term2-conflicting-slot-2".to_vec();
        let e2_t2 = make_chain_entry(2, 2, e1.entry_hash, &b2_t2);
        r.step_wire(
            WireEnvelope {
                from: 3,
                to: 2,
                lane: Lane::Data,
                payload: WirePayload::Consensus {
                    msg: NetMsg::AppendReq {
                        term: 2,
                        prev_idx: 1,
                        prev_term: 1,
                        prev_hash: e1.entry_hash,
                        entry: Some(e2_t2),
                        leader_commit: 1,
                    },
                    body: b2_t2.clone(),
                },
            },
            clock.now(),
            40,
            200,
        );
        let w_hs = r.take_ready();
        for (pid, term, voted_for) in w_hs.persist_hard_states {
            r.step_persist_ack(
                pid,
                PersistAckKind::HardState { term, voted_for },
                clock.now(),
            );
        }
        let w_wal = r.take_ready();
        assert_eq!(w_wal.persist_wal.len(), 1);
        let (_, entry, body, truncate_suffix) = w_wal.persist_wal[0].clone();
        assert!(
            truncate_suffix,
            "Genuine conflicting overwrite MUST set truncate_suffix = true"
        );
        wal.append_and_sync_with_truncate(entry, &body, truncate_suffix)
            .unwrap();

        let mut reopen = TwoRingWal::new(
            wal.prepares_device().clone(),
            wal.headers_device().clone(),
            1,
        );
        let fin = reopen.recover(anchor, 4, clock.now().earliest).unwrap();
        assert_eq!(fin.log.last_index(), 2);
        assert_eq!(fin.log.get(2), Some(e2_t2));
        assert_eq!(fin.payloads.get(&2), Some(&b2_t2));
    }
}

#[test]
fn integration_bug6_dedup_ring_survives_compaction_superblock_restart_and_wire_install_snapshot() {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let clock = ManualClock::new(ClockMode::BoundedUncertainty, 10, 1);

    let mut nodes = vec![
        make_full_node(1, voters, &clock),
        make_full_node(2, voters, &clock),
        make_full_node(3, voters, &clock),
    ];

    // Track EVERY `(entry.index, client_id, seq_no, is_duplicate)` emitted by each node!
    let mut apply_events: [Vec<(u64, u64, u64, bool)>; 3] = Default::default();
    let mut isolated_node: Option<usize> = Some(2); // Partition node 3 (idx 2) initially!

    let pump_with_opts = |nodes: &mut [FullNode],
                          apply_events: &mut [Vec<(u64, u64, u64, bool)>; 3],
                          isolated: Option<usize>,
                          clock: &ManualClock,
                          ticks: u64| {
        let mut wq: VecDeque<Vec<u8>> = VecDeque::new();
        for _ in 0..ticks {
            let now_ms = clock.advance(1);
            let now = clock.now();
            for (idx, n) in nodes.iter_mut().enumerate() {
                if isolated == Some(idx) {
                    continue;
                }
                let _ = n.replica.tick(now, 0, now_ms);
            }
            for _ in 0..8 {
                let mut moved = false;
                for (idx, n) in nodes.iter_mut().enumerate() {
                    if isolated == Some(idx) {
                        continue;
                    }
                    let work = n.replica.take_ready();
                    if work.is_empty() {
                        continue;
                    }
                    moved = true;
                    for (pid, term, voted_for) in work.persist_hard_states {
                        let mut next = n.sb.current().next_update();
                        next.term = term;
                        next.voted_for = voted_for;
                        n.sb.commit_update(next).unwrap();
                        n.replica.step_persist_ack(
                            pid,
                            PersistAckKind::HardState { term, voted_for },
                            now,
                        );
                    }
                    for (pid, entry, body, truncate_suffix) in work.persist_wal {
                        n.wal
                            .append_and_sync_with_truncate(entry, &body, truncate_suffix)
                            .unwrap();
                        n.replica.step_persist_ack(
                            pid,
                            PersistAckKind::Wal {
                                durable_index: entry.index,
                                durable_term: entry.term,
                            },
                            now,
                        );
                    }
                    for (pid, anchor) in work.persist_snapshots {
                        let mut next = n.sb.current().next_update();
                        next.snapshot_anchor = anchor;
                        n.sb.commit_update(next).unwrap();
                        n.replica.step_persist_ack(
                            pid,
                            PersistAckKind::Snapshot {
                                anchor_index: anchor.index,
                            },
                            now,
                        );
                    }
                    if let Some(upto) = work.truncate_wal_upto {
                        let _ = n.wal.recycle_upto(upto);
                    }
                    for (entry, body, is_dup) in work.applies {
                        apply_events[idx].push((
                            entry.index,
                            entry.client_id,
                            entry.seq_no,
                            is_dup,
                        ));
                        if !is_dup {
                            n.applied_bodies.insert(entry.index, body);
                        }
                    }
                    for env in work.sends {
                        let dst = (env.to - 1) as usize;
                        if isolated == Some(dst) {
                            continue;
                        }
                        wq.push_back(encode_envelope(&env));
                    }
                }
                while let Some(raw) = wq.pop_front() {
                    moved = true;
                    let env = decode_envelope(&raw, DEFAULT_MAX_BODY_BYTES).unwrap();
                    let dst = (env.to - 1) as usize;
                    if isolated == Some(dst) {
                        continue;
                    }
                    nodes[dst].replica.step_wire(env, now, now_ms, 300);
                }
                if !moved {
                    break;
                }
            }
        }
    };

    // 1. Elect leader among `{1, 2}` while follower 3 is partitioned at index 0.
    pump_with_opts(&mut nodes, &mut apply_events, isolated_node, &clock, 45);
    let leader_idx = [0usize, 1usize]
        .into_iter()
        .find(|&i| nodes[i].replica.role() == Role::Leader)
        .expect("leader elected in {1, 2}");
    let follower_idx = 1 - leader_idx;

    // 2. Commit & apply `(client_id=77, seq_no=1)` at index 1 and `(77, 2)` at index 2 on `{1, 2}`.
    assert_eq!(
        nodes[leader_idx]
            .replica
            .propose(77, 1, 1, b"debit-100".to_vec(), clock.now()),
        Some(1)
    );
    assert_eq!(
        nodes[leader_idx]
            .replica
            .propose(77, 2, 2, b"debit-200".to_vec(), clock.now()),
        Some(2)
    );
    pump_with_opts(&mut nodes, &mut apply_events, isolated_node, &clock, 12);
    assert_eq!(nodes[leader_idx].replica.applied_index(), 2);
    assert_eq!(nodes[follower_idx].replica.applied_index(), 2);
    assert_eq!(nodes[2].replica.applied_index(), 0);

    // 3. Part (a): Local compaction on BOTH leader and follower 2 + persist SnapshotAnchor
    //    (with `dedup_ring`!) into 5-copy `SuperblockStore` + full crash & restart of follower 2!
    for idx in [leader_idx, follower_idx] {
        let anchor = nodes[idx]
            .replica
            .build_local_snapshot_anchor(2, 0xCAFE_BABE)
            .expect("valid local snapshot anchor at index 2");
        assert_eq!(anchor.dedup_ring.lookup(77, 1), Some(1));
        assert_eq!(anchor.dedup_ring.lookup(77, 2), Some(2));
        let mut next = nodes[idx].sb.current().next_update();
        next.snapshot_anchor = anchor;
        nodes[idx].sb.commit_update(next).unwrap();
        nodes[idx]
            .replica
            .complete_local_compaction(2, 0xCAFE_BABE, clock.now());
        let w = nodes[idx].replica.take_ready();
        if let Some(upto) = w.truncate_wal_upto {
            let _ = nodes[idx].wal.recycle_upto(upto);
        }
    }

    // Crash and completely restart `follower_idx` from raw SuperblockStore + TwoRingWal devices!
    {
        let (sb_reopen, plan) =
            SuperblockStore::open(nodes[follower_idx].sb.device().clone()).unwrap();
        assert!(plan.is_clean());
        let sb_rec = sb_reopen.current();
        assert_eq!(
            sb_rec.snapshot_anchor.dedup_ring.lookup(77, 1),
            Some(1),
            "Bug 6(a): superblock MUST persist dedup_ring entry (77, 1) across restart"
        );
        assert_eq!(
            sb_rec.snapshot_anchor.dedup_ring.lookup(77, 2),
            Some(2),
            "Bug 6(a): superblock MUST persist dedup_ring entry (77, 2) across restart"
        );
        let mut wal_reopen = TwoRingWal::new(
            nodes[follower_idx].wal.prepares_device().clone(),
            nodes[follower_idx].wal.headers_device().clone(),
            sb_rec.segment_gen,
        );
        let rep = wal_reopen
            .recover(sb_rec.snapshot_anchor, 4, clock.now().earliest)
            .unwrap();
        let persisted = PersistedState {
            term: sb_rec.term,
            voted_for: sb_rec.voted_for,
            log: rep.log,
            fortified_lead: sb_rec.fortified_lead,
            fortified_lead_epoch: sb_rec.fortified_lead_epoch,
            dedup: sb_rec.snapshot_anchor.dedup_ring,
        };
        let node_id = (follower_idx + 1) as u16;
        nodes[follower_idx].sb = sb_reopen;
        nodes[follower_idx].wal = wal_reopen;
        nodes[follower_idx].replica = UnanimeReplica::open(
            make_cfg(node_id),
            persisted,
            rep.payloads,
            NoopLiveness,
            LaneLimits::default(),
            FailSlowConfig::default(),
            clock.now(),
        )
        .unwrap();
    }

    // Retry `(77, 1)` on leader -> commits at index 3 -> BOTH leader AND restarted follower MUST
    // flag `is_duplicate == true` (NEVER applied twice after compaction + superblock restart!).
    let retry1_idx = nodes[leader_idx]
        .replica
        .propose(77, 1, 1, b"debit-100".to_vec(), clock.now())
        .expect("retry proposal admitted");
    assert_eq!(retry1_idx, 3);
    pump_with_opts(&mut nodes, &mut apply_events, isolated_node, &clock, 12);
    for idx in [leader_idx, follower_idx] {
        let retry_ev = apply_events[idx]
            .iter()
            .find(|&&(i, c, s, _)| i == retry1_idx && c == 77 && s == 1)
            .copied()
            .expect("retry entry applied");
        assert!(
            retry_ev.3,
            "Bug 6(a): node {} MUST mark retried (77, 1) as is_duplicate=true after compaction+restart!",
            idx + 1
        );
    }

    // 4. Part (b): Reconnect lagging follower 3 (still at index 0!) so leader delivers
    //    wire-encoded `NetMsg::InstallSnapshot` carrying `dedup_ring` over `unanime-net`!
    isolated_node = None;
    pump_with_opts(&mut nodes, &mut apply_events, isolated_node, &clock, 20);
    assert!(
        nodes[2].replica.kernel_state().persisted.log.anchor.index >= 2,
        "Bug 6(b): lagging follower 3 MUST install wire-encoded snapshot from leader"
    );
    assert_eq!(
        nodes[2]
            .sb
            .current()
            .snapshot_anchor
            .dedup_ring
            .lookup(77, 1),
        Some(1),
        "Bug 6(b): follower 3's SuperblockStore MUST durably store dedup_ring received via wire InstallSnapshot"
    );
    assert_eq!(
        nodes[2]
            .sb
            .current()
            .snapshot_anchor
            .dedup_ring
            .lookup(77, 2),
        Some(2),
        "Bug 6(b): follower 3's SuperblockStore MUST durably store (77, 2) received via wire InstallSnapshot"
    );

    // Retry `(77, 2)` on leader -> commits at index 4 -> lagging follower 3 MUST flag `is_duplicate == true`!
    let retry2_idx = nodes[leader_idx]
        .replica
        .propose(77, 2, 2, b"debit-200".to_vec(), clock.now())
        .expect("retry2 admitted");
    pump_with_opts(&mut nodes, &mut apply_events, isolated_node, &clock, 12);
    let f3_retry2 = apply_events[2]
        .iter()
        .find(|&&(i, c, s, _)| i == retry2_idx && c == 77 && s == 2)
        .copied()
        .expect("follower 3 processed retry2");
    assert!(
        f3_retry2.3,
        "Bug 6(b): lagging follower 3 MUST mark retried (77, 2) as is_duplicate=true after wire InstallSnapshot!"
    );

    // Even after follower 3 crashes and restarts from its SuperblockStore, retrying `(77, 1)`
    // STILL marks `is_duplicate == true` on follower 3!
    {
        let (sb3_reopen, _) = SuperblockStore::open(nodes[2].sb.device().clone()).unwrap();
        let sb3_rec = sb3_reopen.current();
        let mut wal3_reopen = TwoRingWal::new(
            nodes[2].wal.prepares_device().clone(),
            nodes[2].wal.headers_device().clone(),
            sb3_rec.segment_gen,
        );
        let rep3 = wal3_reopen
            .recover(sb3_rec.snapshot_anchor, 4, clock.now().earliest)
            .unwrap();
        let persisted3 = PersistedState {
            term: sb3_rec.term,
            voted_for: sb3_rec.voted_for,
            log: rep3.log,
            fortified_lead: sb3_rec.fortified_lead,
            fortified_lead_epoch: sb3_rec.fortified_lead_epoch,
            dedup: sb3_rec.snapshot_anchor.dedup_ring,
        };
        nodes[2].sb = sb3_reopen;
        nodes[2].wal = wal3_reopen;
        nodes[2].replica = UnanimeReplica::open(
            make_cfg(3),
            persisted3,
            rep3.payloads,
            NoopLiveness,
            LaneLimits::default(),
            FailSlowConfig::default(),
            clock.now(),
        )
        .unwrap();
    }
    let retry3_idx = nodes[leader_idx]
        .replica
        .propose(77, 1, 1, b"debit-100".to_vec(), clock.now())
        .expect("retry3 admitted");
    pump_with_opts(&mut nodes, &mut apply_events, isolated_node, &clock, 12);
    let f3_retry3 = apply_events[2]
        .iter()
        .find(|&&(i, c, s, _)| i == retry3_idx && c == 77 && s == 1)
        .copied()
        .expect("restarted follower 3 processed retry3");
    assert!(
        f3_retry3.3,
        "Bug 6(b): restarted follower 3 MUST still deduplicate (77, 1) after snapshot+restart!"
    );
}

#[test]
fn p0_2_bug19_snapshot_and_truncation_prune_stale_pending_wal_writes_preventing_false_safe_halt() {
    use unanime_kernel::{DedupRing, EntryKind, EntryMeta, Membership, NetMsg, SnapshotAnchor};
    use unanime_net::{Lane, WireEnvelope, WirePayload};

    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let clock = ManualClock::new(ClockMode::BoundedUncertainty, 10, 1);

    let make_entry = |idx: u64, term: u64, parent_hash: u128, body: &[u8]| {
        let dig = unanime_storage::payload_digest_128(body);
        EntryMeta {
            index: idx,
            term,
            parent_hash,
            entry_hash: EntryMeta::compute_hash(idx, term, parent_hash, dig, clock.now(), 1, idx),
            payload_digest: dig,
            payload_bytes: body.len() as u32,
            ts: clock.now(),
            key_hint: 1,
            client_id: 1,
            seq_no: idx,
            kind: EntryKind::Data,
        }
    };

    // Reproduce exact `#44` P0-2 counterexample:
    // Follower starts at `persisted.term = 1`, receives `AppendReq(term=2, E1(idx=1))` (queues E1
    // in kernel `pending_wal_writes`), then receives same-term `InstallSnapshot(term=2, anchor=2)`.
    // `PersistAck(Snapshot)` completes first (`anchor=2, commit=applied=2`), host calls
    // `evict_committed_payloads(0)` (evicting E1's body), THEN `PersistAck(HardState { term: 2 })`
    // completes -> MUST drop compacted E1 cleanly with ZERO stale PersistWalEntry and ZERO SafeHalt!
    let mut pers = PersistedState::bootstrap(voters);
    pers.term = 1;
    let mut r = UnanimeReplica::open(
        make_cfg(2),
        pers,
        BTreeMap::new(),
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        clock.now(),
    )
    .unwrap();

    let b1 = b"p0-2-deferred-entry-1".to_vec();
    let e1 = make_entry(1, 2, 0, &b1);
    r.step_wire(
        WireEnvelope {
            from: 1,
            to: 2,
            lane: Lane::Data,
            payload: WirePayload::Consensus {
                msg: NetMsg::AppendReq {
                    term: 2,
                    prev_idx: 0,
                    prev_term: 0,
                    prev_hash: 0,
                    entry: Some(e1),
                    leader_commit: 0,
                },
                body: b1,
            },
        },
        clock.now(),
        10,
        200,
    );
    let w1 = r.take_ready();
    assert_eq!(w1.persist_hard_states.len(), 1);
    let (hs_pid, hs_term, hs_vote) = w1.persist_hard_states[0];
    assert_eq!(hs_term, 2);
    assert!(w1.persist_wal.is_empty());
    assert_eq!(r.deferred_wal_persist_count(), 1);

    // Same-term InstallSnapshot(term=2, anchor=2) arrives BEFORE HardState(term=2) completes!
    let b2 = b"p0-2-entry-2".to_vec();
    let e2 = make_entry(2, 2, e1.entry_hash, &b2);
    let anchor2 = SnapshotAnchor {
        index: 2,
        term: 2,
        entry_hash: e2.entry_hash,
        parent_hash: e2.parent_hash,
        state_checksum: 0xDEAD_BEEF,
        last_included_ts: e2.ts,
        max_compacted_ts_latest: e2.ts.latest,
        membership: Membership::simple(voters),
        dedup_ring: DedupRing::new(),
    };
    r.step_wire(
        WireEnvelope {
            from: 1,
            to: 2,
            lane: Lane::Data,
            payload: WirePayload::Consensus {
                msg: NetMsg::InstallSnapshot {
                    term: 2,
                    anchor: anchor2,
                },
                body: Vec::new(),
            },
        },
        clock.now(),
        11,
        200,
    );
    let w_snap = r.take_ready();
    assert_eq!(w_snap.persist_snapshots.len(), 1);
    let snap_pid = w_snap.persist_snapshots[0].0;

    // PersistAck(Snapshot) completes FIRST -> prunes compacted E1 from pending_wal_writes!
    r.step_persist_ack(
        snap_pid,
        PersistAckKind::Snapshot { anchor_index: 2 },
        clock.now(),
    );
    let _ = r.take_ready();
    assert_eq!(
        r.deferred_wal_persist_count(),
        0,
        "P0-2: PersistAck(Snapshot) MUST prune compacted entries from pending_wal_writes"
    );

    // Host evicts committed payloads (`E1`'s body is now gone from `hot_payloads`).
    let _ = r.evict_committed_payloads(0);
    assert_eq!(r.hot_payload_count(), 0);

    // Now PersistAck(HardState { term: 2 }) completes -> MUST NOT emit stale E1 or trigger SafeHalt!
    r.step_persist_ack(
        hs_pid,
        PersistAckKind::HardState {
            term: hs_term,
            voted_for: hs_vote,
        },
        clock.now(),
    );
    let w_hs = r.take_ready();
    assert!(
        w_hs.persist_wal.is_empty(),
        "P0-2: compacted E1 MUST NOT be emitted after PersistAck(HardState)"
    );
    assert!(
        w_hs.safe_halt.is_none(),
        "P0-2: healthy follower MUST NOT suffer false SafeHalt (got {:?})",
        w_hs.safe_halt
    );
    assert!(r.kernel_state().volatile.halted.is_none());
}

#[test]
fn mutants_driver_compaction_guard_branches() {
    use unanime_kernel::{ClockInterval, EntryKind, EntryMeta, SnapshotAnchor};

    let v1 = NodeSet::EMPTY.insert(1);
    let clock = ManualClock::new(ClockMode::BoundedUncertainty, 100, 1);

    // Helper: builds a 1-node compacted leader `{1}` (`anchor.index = 1`) that has committed &
    // applied `EnterJoint@2` + `LeaveJoint@3` adding learner `3` (so `kernel::compaction_needed_for_members`
    // returns `Some(3)` and `kernel::build_local_snapshot_anchor(3)` returns `Some(...)`).
    // If `with_missing_payload_at_4` is true, also stages a committed data entry at index 4 whose
    // payload is missing from `initial_payloads` so electing triggers `halted = Some(...)` right
    // after applying 2 & 3 (while `latch.is_removed() == false`)!
    let build_leader = |with_missing_payload_at_4: bool| {
        let j3 = Membership {
            voters_old: v1,
            voters_new: v1,
            learners: NodeSet::EMPTY.insert(3),
            outgoing_learners: NodeSet::EMPTY,
        };
        let c3 = Membership {
            voters_old: v1,
            voters_new: NodeSet::EMPTY,
            learners: NodeSet::EMPTY.insert(3),
            outgoing_learners: NodeSet::EMPTY,
        };
        let a1 = SnapshotAnchor {
            index: 1,
            term: 1,
            entry_hash: EntryMeta::compute_hash(1, 1, 0, 11, ClockInterval::exact(101), 0, 1),
            parent_hash: 0,
            state_checksum: 0x1001,
            last_included_ts: ClockInterval::exact(101),
            max_compacted_ts_latest: 101,
            membership: Membership::simple(v1),
            dedup_ring: DedupRing::new(),
        };
        let e2 = EntryMeta {
            index: 2,
            term: 1,
            parent_hash: a1.entry_hash,
            entry_hash: EntryMeta::compute_full_hash(
                2,
                1,
                a1.entry_hash,
                0,
                0,
                ClockInterval::exact(102),
                0,
                0,
                0,
                EntryKind::EnterJoint(j3),
            ),
            payload_digest: 0,
            payload_bytes: 0,
            ts: ClockInterval::exact(102),
            key_hint: 0,
            client_id: 0,
            seq_no: 0,
            kind: EntryKind::EnterJoint(j3),
        };
        let e3 = EntryMeta {
            index: 3,
            term: 1,
            parent_hash: e2.entry_hash,
            entry_hash: EntryMeta::compute_full_hash(
                3,
                1,
                e2.entry_hash,
                0,
                0,
                ClockInterval::exact(103),
                0,
                0,
                0,
                EntryKind::LeaveJoint(c3),
            ),
            payload_digest: 0,
            payload_bytes: 0,
            ts: ClockInterval::exact(103),
            key_hint: 0,
            client_id: 0,
            seq_no: 0,
            kind: EntryKind::LeaveJoint(c3),
        };
        let mut persisted = PersistedState::bootstrap(v1);
        persisted.term = 1;
        persisted.log.install_snapshot(a1, 101);
        persisted.log.push_new(e2, 102).unwrap();
        persisted.log.push_new(e3, 103).unwrap();
        if with_missing_payload_at_4 {
            let missing_digest = unanime_storage::payload_digest_128(b"missing-body");
            let e4 = EntryMeta {
                index: 4,
                term: 1,
                parent_hash: e3.entry_hash,
                entry_hash: EntryMeta::compute_hash(
                    4,
                    1,
                    e3.entry_hash,
                    missing_digest,
                    ClockInterval::exact(104),
                    1,
                    1,
                ),
                payload_digest: missing_digest,
                payload_bytes: b"missing-body".len() as u32,
                ts: ClockInterval::exact(104),
                key_hint: 1,
                client_id: 1,
                seq_no: 1,
                kind: EntryKind::Data,
            };
            persisted.log.push_new(e4, 104).unwrap();
        }
        let mut r = UnanimeReplica::open(
            make_cfg(1),
            persisted,
            BTreeMap::new(),
            NoopLiveness,
            LaneLimits::default(),
            FailSlowConfig::default(),
            clock.now(),
        )
        .unwrap();
        // Advance clock past detect_ticks + lease_delta so single-node voter 1 elects itself,
        // proposes one current-term entry to commit prior-term 2..=last_index, and applies!
        let mut proposed = false;
        for _ in 0..80 {
            let now_ms = clock.advance(2);
            let _ = r.tick(clock.now(), 0, now_ms);
            if r.role() == Role::Leader && !proposed {
                let _ = r.propose(9, 1, 0, b"cur-term-commit".to_vec(), clock.now());
                proposed = true;
            }
            for _ in 0..4 {
                let w = r.take_ready();
                if w.is_empty() {
                    break;
                }
                for (pid, term, voted_for) in w.persist_hard_states {
                    r.step_persist_ack(
                        pid,
                        PersistAckKind::HardState { term, voted_for },
                        clock.now(),
                    );
                }
                for (pid, entry, _, _) in w.persist_wal {
                    r.step_persist_ack(
                        pid,
                        PersistAckKind::Wal {
                            durable_index: entry.index,
                            durable_term: entry.term,
                        },
                        clock.now(),
                    );
                }
            }
            if with_missing_payload_at_4 {
                if r.kernel_state().volatile.halted.is_some() {
                    break;
                }
            } else if r.role() == Role::Leader && r.kernel_state().volatile.applied_index >= 3 {
                break;
            }
        }
        let _ = r.take_ready();
        r
    };

    // 1. Halted ONLY (`!latch.is_removed() && halted.is_some()`): kills `|| -> &&` at :308, :328, :347!
    let mut halted = build_leader(true);
    assert!(halted.kernel_state().volatile.halted.is_some());
    assert!(!halted.removal_latch().is_removed());
    assert!(
        unanime_kernel::compaction_needed_for_members(halted.kernel_state()).is_some(),
        "kernel precondition must be Some so only the driver halted guard suppresses it"
    );
    assert!(
        unanime_kernel::build_local_snapshot_anchor(halted.kernel_state(), 3).is_some(),
        "kernel anchor precondition must be Some so only the driver halted guard suppresses it"
    );
    assert_eq!(halted.compaction_needed_for_new_members(), None);
    assert!(halted.build_local_snapshot_anchor(3, 0xCAFE).is_none());
    halted.complete_local_compaction(3, 0xCAFE, clock.now());
    assert_eq!(halted.kernel_state().persisted.log.anchor.index, 1);

    // 2. Removed ONLY (`latch.is_removed() && halted.is_none()`):
    let mut removed = build_leader(false);
    assert!(removed.kernel_state().volatile.halted.is_none());
    assert!(removed.compaction_needed_for_new_members().is_some());
    assert!(removed.build_local_snapshot_anchor(3, 0xCAFE).is_some());
    removed.removal_latch().close();
    assert_eq!(removed.compaction_needed_for_new_members(), None);
    assert!(removed.build_local_snapshot_anchor(3, 0xCAFE).is_none());
    removed.complete_local_compaction(3, 0xCAFE, clock.now());
    assert_eq!(removed.kernel_state().persisted.log.anchor.index, 1);

    // 3. Healthy bounds on `complete_local_compaction` (`:348`, `:349`, `:354`):
    let mut live = build_leader(false);
    let applied = live.kernel_state().volatile.applied_index;
    assert!(applied >= 3);
    assert_eq!(live.compaction_needed_for_new_members(), Some(applied));
    // anchor_index <= current anchor (1 <= 1): MUST be a no-op!
    live.complete_local_compaction(1, 0x1111, clock.now());
    assert_eq!(
        live.kernel_state().persisted.log.anchor.state_checksum,
        0x1001
    );
    // anchor_index > applied_index: MUST be a no-op!
    live.complete_local_compaction(applied + 1, 0x2222, clock.now());
    assert_eq!(live.kernel_state().persisted.log.anchor.index, 1);
    assert_eq!(
        live.kernel_state().persisted.log.anchor.state_checksum,
        0x1001
    );
    // Valid anchor_index == applied: MUST compact and stamp state_checksum on BOTH logs!
    live.complete_local_compaction(applied, 0xCAFE_F00D, clock.now());
    assert_eq!(live.kernel_state().persisted.log.anchor.index, applied);
    assert_eq!(
        live.kernel_state().persisted.log.anchor.state_checksum,
        0xCAFE_F00D
    );
    assert_eq!(
        live.kernel_state().volatile.vol_log.anchor.state_checksum,
        0xCAFE_F00D
    );
}

#[test]
fn regression_damaged_readd_prepare_keeps_latch_open_for_snapshot_repair() {
    use unanime_kernel::{ClockInterval, EntryKind, EntryMeta, NetMsg};
    use unanime_net::{Lane, WireEnvelope, WirePayload};

    let voters = NodeSet::EMPTY.insert(1).insert(3);
    let mut persisted = PersistedState::bootstrap(voters);
    persisted.term = 2;
    let mut anchor = persisted.log.anchor;
    anchor.index = 1;
    anchor.term = 1;
    anchor.entry_hash = 1;
    let now = ClockInterval::exact(100);
    let restored_membership = Membership {
        voters_old: voters,
        voters_new: voters,
        learners: NodeSet::EMPTY.insert(2),
        outgoing_learners: NodeSet::EMPTY,
    };
    let kind = EntryKind::EnterJoint(restored_membership);
    let readd = EntryMeta {
        index: 2,
        term: 2,
        parent_hash: anchor.entry_hash,
        entry_hash: EntryMeta::compute_full_hash(2, 2, anchor.entry_hash, 0, 0, now, 0, 0, 0, kind),
        ts: now,
        kind,
        ..EntryMeta::ZERO
    };

    let mut wal = TwoRingWal::new(
        FaultyMemDevice::new(4096),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    let offset = wal.append_and_sync(readd, &[]).unwrap();
    wal.prepares_device_mut()
        .inject_bit_flip(offset as usize, 0x80);
    let recovery = wal.recover(anchor, 4, 99).unwrap();
    assert_eq!(recovery.faulty_indices, [2]);
    assert_eq!(recovery.log.get(2).unwrap().kind, EntryKind::Data);
    assert!(!recovery.log.anchor.membership.all_members().contains(2));
    assert!(!recovery.log.latest_membership().all_members().contains(2));

    persisted.log = recovery.log;
    let mut replica = UnanimeReplica::open(
        make_cfg(2),
        persisted,
        recovery.payloads,
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        now,
    )
    .unwrap();
    assert_eq!(replica.role(), Role::RecoveringHead);
    assert!(!replica.removal_latch().is_removed());

    let repaired_anchor = unanime_kernel::SnapshotAnchor {
        index: readd.index,
        term: readd.term,
        entry_hash: readd.entry_hash,
        parent_hash: readd.parent_hash,
        last_included_ts: now,
        max_compacted_ts_latest: now.latest,
        membership: restored_membership,
        ..anchor
    };
    replica.step_wire(
        WireEnvelope {
            from: 1,
            to: 2,
            lane: Lane::Data,
            payload: WirePayload::Consensus {
                msg: NetMsg::InstallSnapshot {
                    term: 2,
                    anchor: repaired_anchor,
                },
                body: Vec::new(),
            },
        },
        now,
        100,
        300,
    );
    let work = replica.take_ready();
    assert_eq!(work.persist_snapshots.len(), 1);
    let (persist_id, staged) = work.persist_snapshots[0];
    assert_eq!(staged, repaired_anchor);
    replica.step_persist_ack(
        persist_id,
        PersistAckKind::Snapshot { anchor_index: 2 },
        now,
    );
    let repaired_log = &replica.kernel_state().persisted.log;
    assert_eq!(repaired_log.anchor, repaired_anchor);
    assert_eq!(repaired_log.last_index(), repaired_anchor.index);
    assert!(!repaired_log.has_any_faulty());
    assert_eq!(replica.role(), Role::Follower);
    assert!(!replica.removal_latch().is_removed());
}

fn make_data_meta(
    index: u64,
    term: u64,
    parent_hash: u128,
    client_id: u64,
    seq_no: u64,
    body: &[u8],
    now: unanime_kernel::ClockInterval,
) -> unanime_kernel::EntryMeta {
    use unanime_kernel::{EntryKind, EntryMeta};
    use unanime_storage::payload_digest_128;

    let digest = payload_digest_128(body);
    let bytes = body.len() as u32;
    let kind = EntryKind::Data;
    EntryMeta {
        index,
        term,
        parent_hash,
        entry_hash: EntryMeta::compute_full_hash(
            index,
            term,
            parent_hash,
            digest,
            bytes,
            now,
            client_id,
            seq_no,
            0,
            kind,
        ),
        payload_digest: digest,
        payload_bytes: bytes,
        ts: now,
        client_id,
        seq_no,
        key_hint: 0,
        kind,
    }
}

#[test]
fn batched_higher_term_heartbeat_prunes_superseded_ready_persist_wal() {
    use unanime_kernel::{ClockInterval, NetMsg};
    use unanime_net::{Lane, WireEnvelope, WirePayload};

    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let now = ClockInterval::exact(100);
    let mut persisted = PersistedState::bootstrap(voters);
    persisted.term = 2;
    persisted.voted_for = 1;
    let body1 = b"original-1".to_vec();
    let body2 = b"original-2".to_vec();
    let e1 = make_data_meta(1, 1, 0, 1, 1, &body1, now);
    let e2 = make_data_meta(2, 1, e1.entry_hash, 1, 2, &body2, now);
    persisted.log.push_new(e1, now.earliest).unwrap();
    persisted.log.push_new(e2, now.earliest).unwrap();

    let mut payloads = BTreeMap::new();
    payloads.insert(1, body1);
    payloads.insert(2, body2);

    let mut replica = UnanimeReplica::open(
        make_cfg(2),
        persisted,
        payloads,
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        now,
    )
    .unwrap();
    let _ = replica.take_ready();

    // Frame 1 in batch: conflicting overwrite at index 2 in term 2 (term <= persisted.term,
    // so queued directly into `ready.persist_wal` with `truncate_suffix == true`).
    let bad_body = b"conflicting-2".to_vec();
    let e2_bad = make_data_meta(2, 2, e1.entry_hash, 9, 1, &bad_body, now);
    replica.step_wire(
        WireEnvelope {
            from: 1,
            to: 2,
            lane: Lane::Data,
            payload: WirePayload::Consensus {
                msg: NetMsg::AppendReq {
                    term: 2,
                    prev_idx: 1,
                    prev_term: 1,
                    prev_hash: e1.entry_hash,
                    entry: Some(e2_bad),
                    leader_commit: 0,
                },
                body: bad_body,
            },
        },
        now,
        100,
        300,
    );

    // Frame 2 in the SAME batch (before `take_ready()`): higher-term heartbeat from leader 3
    // matching the original durable suffix `1..=2` at term 1. `become_follower` restores
    // `vol_log = persisted.log`, so the superseded term-2 overwrite MUST be pruned!
    replica.step_wire(
        WireEnvelope {
            from: 3,
            to: 2,
            lane: Lane::Control,
            payload: WirePayload::Consensus {
                msg: NetMsg::AppendReq {
                    term: 3,
                    prev_idx: 2,
                    prev_term: 1,
                    prev_hash: e2.entry_hash,
                    entry: None,
                    leader_commit: 2,
                },
                body: Vec::new(),
            },
        },
        now,
        101,
        300,
    );

    let work = replica.take_ready();
    assert!(
        work.persist_wal.is_empty(),
        "superseded conflicting WAL write MUST be pruned once higher-term become_follower restores vol_log, got {:?}",
        work.persist_wal
    );
    assert_eq!(replica.kernel_state().volatile.vol_log.get(2), Some(e2));
    assert_eq!(replica.kernel_state().persisted.log.get(2), Some(e2));
}

#[test]
fn snapshot_incompatible_suffix_and_ctrl_nack_emit_truncate_wal_suffix_above() {
    use unanime_kernel::{ClockInterval, NetMsg, SnapshotAnchor};
    use unanime_net::{Lane, WireEnvelope, WirePayload};

    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let now = ClockInterval::exact(100);
    let body1 = b"entry-1".to_vec();
    let body2 = b"entry-2-old".to_vec();
    let e1 = make_data_meta(1, 1, 0, 1, 1, &body1, now);
    let e2_old = make_data_meta(2, 1, e1.entry_hash, 1, 2, &body2, now);
    let boot_anchor = PersistedState::bootstrap(voters).log.anchor;

    // Part A: CTRL NACK quorum truncation emits `truncate_wal_suffix_above = Some(1)` and
    // `TwoRingWal::truncate_suffix_above(1)` prevents rediscovery on reopen.
    let mut wal = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal.append_and_sync(e1, &body1).unwrap();
    let off2 = wal.append_and_sync(e2_old, &body2).unwrap();
    wal.prepares_device_mut()
        .inject_bit_flip(off2 as usize, 0x01);
    let rec = wal.recover(boot_anchor, 8, now.earliest).unwrap();
    assert_eq!(rec.faulty_indices, [2]);

    let mut persisted = PersistedState::bootstrap(voters);
    persisted.term = 1;
    persisted.log = rec.log;
    let mut replica = UnanimeReplica::open(
        make_cfg(3),
        persisted,
        rec.payloads,
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        now,
    )
    .unwrap();
    let _ = replica.take_ready();
    for from in [1u16, 2u16] {
        replica.step_wire(
            WireEnvelope {
                from,
                to: 3,
                lane: Lane::Control,
                payload: WirePayload::Consensus {
                    msg: NetMsg::CtrlRepairResp {
                        term: 2,
                        index: 2,
                        status: unanime_kernel::CtrlSlotStatus::Nack,
                    },
                    body: Vec::new(),
                },
            },
            now,
            101,
            300,
        );
    }
    let work_nack = replica.take_ready();
    assert_eq!(
        work_nack.truncate_wal_suffix_above,
        Some(1),
        "CTRL NACK quorum truncation MUST emit truncate_wal_suffix_above = Some(1)"
    );
    wal.truncate_suffix_above(1).unwrap();
    let rec_after_nack = wal.recover(boot_anchor, 8, now.earliest).unwrap();
    assert!(
        rec_after_nack.faulty_indices.is_empty(),
        "reopen after durable suffix truncation must not rediscover faulty tail"
    );
    assert_eq!(rec_after_nack.log.last_index(), 1);

    // Part B: InstallSnapshot discarding an incompatible suffix emits
    // `truncate_wal_suffix_above = Some(anchor.index)` together with the snapshot, so that no crash
    // can leave the suffix on disk behind the stored snapshot.
    let mut wal2 = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    wal2.append_and_sync(e1, &body1).unwrap();
    wal2.append_and_sync(e2_old, &body2).unwrap();
    let rec2 = wal2.recover(boot_anchor, 8, now.earliest).unwrap();
    let mut persisted2 = PersistedState::bootstrap(voters);
    persisted2.term = 1;
    persisted2.log = rec2.log;
    let mut replica2 = UnanimeReplica::open(
        make_cfg(3),
        persisted2,
        rec2.payloads,
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        now,
    )
    .unwrap();
    let _ = replica2.take_ready();

    let e1_alt = make_data_meta(1, 2, 0, 2, 1, b"alt-1", now);
    let snap_anchor = SnapshotAnchor {
        index: 1,
        term: 2,
        entry_hash: e1_alt.entry_hash,
        parent_hash: 0,
        state_checksum: 0,
        last_included_ts: now,
        max_compacted_ts_latest: now.latest,
        membership: Membership::simple(voters),
        dedup_ring: DedupRing::new(),
    };
    replica2.step_wire(
        WireEnvelope {
            from: 1,
            to: 3,
            lane: Lane::Data,
            payload: WirePayload::Consensus {
                msg: NetMsg::InstallSnapshot {
                    term: 2,
                    anchor: snap_anchor,
                },
                body: Vec::new(),
            },
        },
        now,
        102,
        300,
    );
    let w1 = replica2.take_ready();
    for (pid, term, vf) in w1.persist_hard_states {
        replica2.step_persist_ack(
            pid,
            PersistAckKind::HardState {
                term,
                voted_for: vf,
            },
            now,
        );
    }
    assert_eq!(w1.persist_snapshots.len(), 1);
    assert_eq!(
        w1.truncate_wal_suffix_above,
        Some(1),
        "InstallSnapshot discarding incompatible suffix MUST emit truncate_wal_suffix_above = Some(1)"
    );
    wal2.truncate_suffix_above(1).unwrap();
    let (snap_pid, _) = w1.persist_snapshots[0];
    replica2.step_persist_ack(snap_pid, PersistAckKind::Snapshot { anchor_index: 1 }, now);
    assert_eq!(replica2.take_ready().truncate_wal_suffix_above, None);
    wal2.recycle_upto(1).unwrap();
    let rec2_after = wal2.recover(snap_anchor, 8, now.earliest).unwrap();
    assert!(rec2_after.faulty_indices.is_empty());
    assert_eq!(rec2_after.log.last_index(), 1);
}

#[test]
fn consecutive_conflicting_replacements_in_one_batch_do_not_erase_second_entry() {
    use unanime_kernel::{ClockInterval, NetMsg};
    use unanime_net::{Lane, WireEnvelope, WirePayload};

    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let now = ClockInterval::exact(100);
    let boot_anchor = PersistedState::bootstrap(voters).log.anchor;
    let mut wal = TwoRingWal::new(
        FaultyMemDevice::new(64 * 1024),
        FaultyMemDevice::new(16 * HEADER_SLOT_SIZE),
        1,
    );
    let mut prev_hash = 0u128;
    let mut orig = Vec::new();
    for idx in 1..=5u64 {
        let body = format!("orig-{idx}").into_bytes();
        let e = make_data_meta(idx, 1, prev_hash, 1, idx, &body, now);
        wal.append_and_sync(e, &body).unwrap();
        prev_hash = e.entry_hash;
        orig.push((e, body));
    }
    let rec = wal.recover(boot_anchor, 16, now.earliest).unwrap();
    let mut persisted = PersistedState::bootstrap(voters);
    persisted.term = 2;
    persisted.voted_for = 1;
    persisted.log = rec.log;

    let mut replica = UnanimeReplica::open(
        make_cfg(2),
        persisted,
        rec.payloads,
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        now,
    )
    .unwrap();
    let _ = replica.take_ready();

    // Deliver two consecutive valid conflicting replacements (3' and 4' at term 2) in one batch.
    let e2 = orig[1].0;
    let body3p = b"repl-3".to_vec();
    let e3p = make_data_meta(3, 2, e2.entry_hash, 2, 1, &body3p, now);
    let body4p = b"repl-4".to_vec();
    let e4p = make_data_meta(4, 2, e3p.entry_hash, 2, 2, &body4p, now);

    replica.step_wire(
        WireEnvelope {
            from: 1,
            to: 2,
            lane: Lane::Data,
            payload: WirePayload::Consensus {
                msg: NetMsg::AppendReq {
                    term: 2,
                    prev_idx: 2,
                    prev_term: e2.term,
                    prev_hash: e2.entry_hash,
                    entry: Some(e3p),
                    leader_commit: 0,
                },
                body: body3p,
            },
        },
        now,
        100,
        300,
    );
    replica.step_wire(
        WireEnvelope {
            from: 1,
            to: 2,
            lane: Lane::Data,
            payload: WirePayload::Consensus {
                msg: NetMsg::AppendReq {
                    term: 2,
                    prev_idx: 3,
                    prev_term: e3p.term,
                    prev_hash: e3p.entry_hash,
                    entry: Some(e4p),
                    leader_commit: 0,
                },
                body: body4p,
            },
        },
        now,
        101,
        300,
    );

    let w1 = replica.take_ready();
    assert_eq!(w1.persist_wal.len(), 2);
    assert_eq!(w1.persist_wal[0].1, e3p);
    assert!(w1.persist_wal[0].3, "3' must carry truncate_suffix=true");
    assert_eq!(w1.persist_wal[1].1, e4p);
    for (pid, entry, body, truncate_suffix) in w1.persist_wal {
        wal.append_and_sync_with_truncate(entry, &body, truncate_suffix)
            .unwrap();
        replica.step_persist_ack(
            pid,
            PersistAckKind::Wal {
                durable_index: entry.index,
                durable_term: entry.term,
            },
            now,
        );
    }

    let w2 = replica.take_ready();
    assert_eq!(
        w2.truncate_wal_suffix_above, None,
        "PersistAckKind::Wal on conflicting 3' MUST NOT emit deferred truncate_wal_suffix_above that would erase 4'"
    );
    assert_eq!(replica.kernel_state().persisted.log.last_index(), 4);
    let rec_after = wal.recover(boot_anchor, 16, now.earliest).unwrap();
    assert_eq!(rec_after.log.last_index(), 4);
    assert_eq!(rec_after.log.get(3), Some(e3p));
    assert_eq!(rec_after.log.get(4), Some(e4p));
    assert!(rec_after.log.get(5).is_none());
}

#[test]
fn audit_core_driver_and_canary_hardening() {
    use unanime_core::{CANARY_BUCKETS, ConfigError, MAX_CANARY_BUCKET_SAMPLES};
    use unanime_kernel::{ClockInterval, EntryKind, EntryMeta, NetMsg, ProposeError};
    use unanime_net::{Lane, WireEnvelope, WirePayload};

    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let now = ClockInterval::exact(100);

    // 1. Config validation rejects impossible canary bucket counts & inverted cooldown bounds.
    let bad_buckets = FailSlowConfig {
        min_slow_buckets: CANARY_BUCKETS + 1,
        ..FailSlowConfig::default()
    };
    assert_eq!(
        UnanimeReplica::open(
            make_cfg(1),
            PersistedState::bootstrap(voters),
            BTreeMap::new(),
            NoopLiveness,
            LaneLimits::default(),
            bad_buckets,
            now,
        )
        .err(),
        Some(ConfigError::InvalidCanaryConfig)
    );
    let bad_cd = FailSlowConfig {
        initial_cooldown_ms: 5000,
        max_cooldown_ms: 1000,
        ..FailSlowConfig::default()
    };
    assert_eq!(
        UnanimeReplica::open(
            make_cfg(1),
            PersistedState::bootstrap(voters),
            BTreeMap::new(),
            NoopLiveness,
            LaneLimits::default(),
            bad_cd,
            now,
        )
        .err(),
        Some(ConfigError::InvalidCanaryConfig)
    );
    let zero_cd = FailSlowConfig {
        initial_cooldown_ms: 0,
        ..FailSlowConfig::default()
    };
    assert_eq!(
        UnanimeReplica::open(
            make_cfg(1),
            PersistedState::bootstrap(voters),
            BTreeMap::new(),
            NoopLiveness,
            LaneLimits::default(),
            zero_cd,
            now,
        )
        .err(),
        Some(ConfigError::InvalidCanaryConfig)
    );

    // 2. FailSlowCanary: bounded per-bucket samples, membership invalidation, and cooldown scaling > 2^4.
    let mut canary = FailSlowCanary::new(FailSlowConfig {
        min_slow_buckets: 2,
        min_severe_buckets: 1,
        initial_cooldown_ms: 100,
        max_cooldown_ms: 6400,
        max_peer_silence_ms: 1000,
        max_lag_entries: 4,
        ..FailSlowConfig::default()
    });
    // Saturate a single bucket far beyond MAX_CANARY_BUCKET_SAMPLES without unbounded growth.
    for i in 0..(MAX_CANARY_BUCKET_SAMPLES * 4) {
        canary.record_real_latency_us(100, 300_000 + (i as u64));
        canary.record_shadow_probe_ack(100, 100, 100, 100, 10);
    }
    assert!(matches!(
        canary.evaluate(100, 10, 10),
        CanaryDecision::RotateLeader(_)
    ));
    // Membership change invalidates cached peer ack so quorum guard suppresses until fresh ack.
    canary.on_membership_change();
    canary.record_real_latency_us(500, 300_000);
    assert_eq!(
        canary.evaluate(500, 10, 10),
        CanaryDecision::SuppressedQuorumGuard
    );
    // Exponential cooldown scales 100 -> 200 -> 400 -> 800 -> 1600 -> 3200 -> 6400 (not capped at 2^4=1600).
    let mut t_ms = 1_000u64;
    let mut expected_cd = 200u64; // already had 1 rotation above -> next cooldown is 100 * 2^1 = 200
    for step in 1..=6u32 {
        canary.record_shadow_probe_ack(t_ms, 100, 100, 100, 10);
        canary.record_real_latency_us(t_ms, 300_000);
        assert!(
            matches!(
                canary.evaluate(t_ms, 10, 10),
                CanaryDecision::RotateLeader(_)
            ),
            "rotation step {step} at t={t_ms}"
        );
        // Right before expected_cd expires, MUST still be in cooldown!
        let before_end = t_ms + expected_cd - 1;
        canary.record_shadow_probe_ack(before_end, 100, 100, 100, 10);
        canary.record_real_latency_us(before_end, 300_000);
        assert!(
            matches!(
                canary.evaluate(before_end, 10, 10),
                CanaryDecision::SuppressedCooldown { .. }
            ),
            "step {step} cooldown must hold until t={}",
            t_ms + expected_cd
        );
        t_ms += expected_cd;
        expected_cd = (expected_cd * 2).min(6400);
    }

    // 3. External RemovalLatch::close() blocks authorize_read, records ProposeError::Removed
    //    on propose_reconfig, and clears missing_payload_fetches in take_ready().
    let mut p = PersistedState::bootstrap(voters);
    p.term = 1;
    let body1 = b"existing-durable-payload".to_vec();
    let d1 = unanime_storage::payload_digest_128(&body1);
    let e1 = EntryMeta {
        index: 1,
        term: 1,
        parent_hash: 0,
        entry_hash: EntryMeta::compute_full_hash(
            1,
            1,
            0,
            d1,
            body1.len() as u32,
            now,
            1,
            1,
            1,
            EntryKind::Data,
        ),
        payload_digest: d1,
        payload_bytes: body1.len() as u32,
        ts: now,
        key_hint: 1,
        client_id: 1,
        seq_no: 1,
        kind: EntryKind::Data,
    };
    p.log.push_new(e1, 100).unwrap();
    let mut init_bodies = BTreeMap::new();
    init_bodies.insert(1, body1.clone());
    let mut r = UnanimeReplica::open(
        make_cfg(1),
        p,
        init_bodies,
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        now,
    )
    .expect("open replica");
    assert_eq!(r.hot_payload_count(), 1);

    // Rejected propose as follower MUST NOT evict an already-cached payload or leak a new one!
    assert_eq!(r.propose(9, 1, 1, b"rejected".to_vec(), now), None);
    assert_eq!(r.hot_payload_count(), 1);
    let _ = r.take_ready();

    // Stale lower-term AppendReq MUST NOT poison last_leader_commit (canary stays Healthy, not lagged).
    r.step_wire(
        WireEnvelope {
            from: 2,
            to: 1,
            lane: Lane::Data,
            payload: WirePayload::Consensus {
                msg: NetMsg::AppendReq {
                    term: 0,
                    prev_idx: 0,
                    prev_term: 0,
                    prev_hash: 0,
                    entry: None,
                    leader_commit: 999,
                },
                body: Vec::new(),
            },
        },
        now,
        105,
        100,
    );
    let _ = r.take_ready();

    // Reordered older ShadowProbeAck (probe_id < last_acked_probe_id) is ignored.
    let pid1 = r.send_shadow_probe(3, 200, 100).expect("probe 1");
    let pid2 = r.send_shadow_probe(3, 205, 100).expect("probe 2");
    let _ = r.take_ready();
    r.step_wire(
        WireEnvelope {
            from: 3,
            to: 1,
            lane: Lane::Control,
            payload: WirePayload::ShadowProbeAck {
                probe_id: pid2,
                sender_ts_us: 205_000,
                responder_scratch_fsync_us: 100,
                responder_commit_index: 10,
            },
        },
        now,
        210,
        100,
    );
    // Delayed ack for pid1 carrying higher stale/divergent commit 50 arrives at later wall time 215 -> ignored!
    r.step_wire(
        WireEnvelope {
            from: 3,
            to: 1,
            lane: Lane::Control,
            payload: WirePayload::ShadowProbeAck {
                probe_id: pid1,
                sender_ts_us: 200_000,
                responder_scratch_fsync_us: 100,
                responder_commit_index: 50,
            },
        },
        now,
        215,
        100,
    );
    assert_eq!(
        r.canary_mut().evaluate(220, 10, 10),
        CanaryDecision::Healthy,
        "reordered older probe ack must not overwrite fresher peer commit index"
    );

    // Closing RemovalLatch externally immediately gates authorize_read and propose_reconfig.
    r.removal_latch().close();
    assert_eq!(r.authorize_read(1, now), ReadAuth::NoLease);
    r.propose_reconfig(voters, NodeSet::EMPTY, now);
    let ready = r.take_ready();
    assert!(
        ready
            .rejected_proposals
            .contains(&(0, 0, ProposeError::Removed))
    );
    assert!(ready.missing_payload_fetches.is_empty());
}

#[test]
fn dst_snapshot_ack_prunes_superseded_pre_snapshot_applies() {
    use unanime_kernel::{ClockInterval, EntryKind, EntryMeta, NetMsg};
    use unanime_net::{Lane, WireEnvelope, WirePayload};
    use unanime_storage::payload_digest_128;

    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let now = ClockInterval::exact(100);
    let mut r = UnanimeReplica::open(
        make_cfg(2),
        PersistedState::bootstrap(voters),
        BTreeMap::new(),
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        now,
    )
    .unwrap();

    // Deliver entry 1 (already committed at leader_commit=1) so follower persists HardState + WAL.
    let body1 = b"entry-1-before-snap".to_vec();
    let d1 = payload_digest_128(&body1);
    let e1 = EntryMeta {
        index: 1,
        term: 1,
        entry_hash: EntryMeta::compute_hash(1, 1, 0, d1, now, 1, 1),
        parent_hash: 0,
        ts: now,
        key_hint: 1,
        payload_digest: d1,
        payload_bytes: body1.len() as u32,
        client_id: 1,
        seq_no: 1,
        kind: EntryKind::Data,
    };

    r.step_wire(
        WireEnvelope {
            from: 1,
            to: 2,
            lane: Lane::Data,
            payload: WirePayload::Consensus {
                msg: NetMsg::AppendReq {
                    term: 1,
                    prev_idx: 0,
                    prev_term: 0,
                    prev_hash: 0,
                    entry: Some(e1),
                    leader_commit: 1,
                },
                body: body1,
            },
        },
        now,
        100,
        100,
    );
    let w1 = r.take_ready();
    for (pid, term, voted_for) in w1.persist_hard_states {
        r.step_persist_ack(pid, PersistAckKind::HardState { term, voted_for }, now);
    }
    let w2 = r.take_ready();
    assert_eq!(w2.persist_wal.len(), 1);
    let (wal_pid, wal_e, _, _) = &w2.persist_wal[0];
    // Acknowledge WAL (which enqueues ApplyCommitted(index=1) into ready.applies),
    // then BEFORE draining ready.applies, receive InstallSnapshot(anchor=2) and ack it!
    r.step_persist_ack(
        *wal_pid,
        PersistAckKind::Wal {
            durable_index: wal_e.index,
            durable_term: wal_e.term,
        },
        now,
    );
    let mut anchor = PersistedState::bootstrap(voters).log.anchor;
    anchor.index = 2;
    anchor.term = 1;
    anchor.entry_hash = 0xDEAD_BEEF;
    anchor.parent_hash = e1.entry_hash;
    r.step_wire(
        WireEnvelope {
            from: 1,
            to: 2,
            lane: Lane::Data,
            payload: WirePayload::Consensus {
                msg: NetMsg::InstallSnapshot { term: 1, anchor },
                body: Vec::new(),
            },
        },
        now,
        105,
        100,
    );
    // Acknowledge InstallSnapshot BEFORE draining ready.applies -> driver MUST prune
    // superseded pre-snapshot entry 1 so it never double-applies after the snapshot!
    let w3 = r.take_ready();
    assert_eq!(w3.persist_snapshots.len(), 1);
    let (snap_pid, snap_anchor) = w3.persist_snapshots[0];
    assert_eq!(snap_anchor.index, 2);
    // Re-queue a fresh pre-snapshot apply scenario: verify direct ack pruning too.
    r.step_persist_ack(
        snap_pid,
        PersistAckKind::Snapshot {
            anchor_index: snap_anchor.index,
        },
        now,
    );
    let w4 = r.take_ready();
    assert!(
        w4.applies.iter().all(|(e, _, _)| e.index > 2),
        "superseded pre-snapshot applies must never leak after PersistAckKind::Snapshot"
    );
    assert_eq!(r.applied_index(), 2);
}

/// The first reading is 1, and later ones must not lose that millisecond again.
#[test]
fn monotonic_clock_does_not_stand_still_at_the_start() {
    use unanime_core::{ClockSource, MonotonicClock};
    let clock = MonotonicClock::new();
    let start = std::time::Instant::now();
    std::thread::sleep(std::time::Duration::from_millis(5));
    let passed = start.elapsed().as_millis() as u64;
    assert!(clock.now().earliest > passed);
}
