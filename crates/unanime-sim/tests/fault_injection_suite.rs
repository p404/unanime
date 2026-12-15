//! Protocol fault-injection campaigns + 9 reaching negative controls
//! (covering Holt `arXiv:2612.15270` and TLA+ bug classes).

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing,
    clippy::collapsible_if
)]

use unanime_kernel::{
    ClockMode, FaultMutants, Input, NodeId, NodeSet, ReadAuth, Role, SafeHaltReason,
};
use unanime_sim::{SafetyViolation, SimCluster, SimRng, SwarmConfig};

fn elect_leader(cluster: &mut SimCluster) -> NodeId {
    for _ in 0..20 {
        cluster.run_ticks(20).expect("safety during election");
        if let Some(l) = cluster.current_leader() {
            return l;
        }
    }
    panic!("cluster failed to elect a leader within 400 ticks");
}

#[test]
fn positive_3az_forward_before_sync_and_lease_reads() {
    let mut c = SimCluster::new(
        3,
        42,
        ClockMode::BoundedUncertainty,
        SwarmConfig::calm_3az(),
        FaultMutants::default(),
    );
    let leader = elect_leader(&mut c);

    // Slow down ONLY the leader's local disk so followers F1+F2 commit BEFORE leader WAL sync!
    c.nodes[(leader - 1) as usize].slow_disk_extra_delay = 25;

    for seq in 1..=6u64 {
        c.propose(leader, 100, seq, seq % 2 + 1, seq as u128 * 997, 64 * 1024)
            .expect("propose safe");
        c.run_ticks(8).expect("ticks safe");
    }

    assert!(
        c.stats.forward_before_sync_commits > 0,
        "non-vacuity: forward-before-leader-sync commit must fire"
    );
    assert!(c.stats.commits >= 6);

    // Verify 0-RTT LeaseGuard read succeeds while lease is fresh (within lease_delta=20)
    let auth = c.check_lease_read(leader, 1).expect("read linearizable");
    assert!(matches!(auth, ReadAuth::LocalImmediate { .. }));
    assert!(c.stats.lease_reads_immediate >= 1);

    // After 40 idle ticks (> lease_delta=20), lease expires cleanly to NoLease
    c.run_ticks(40).expect("drain safe");
    let expired = c.check_lease_read(leader, 1).expect("safe after expiry");
    assert_eq!(expired, ReadAuth::NoLease);
}

#[test]
fn positive_3az_mode_b_local_monotonic_forbids_inherited_reads() {
    let mut c = SimCluster::new(
        3,
        77,
        ClockMode::LocalMonotonic,
        SwarmConfig::calm_3az(),
        FaultMutants::default(),
    );
    let l1 = elect_leader(&mut c);
    c.propose(l1, 1, 1, 1, 111, 128).expect("propose");
    c.run_ticks(15).expect("commit");

    // Own-term 0-RTT read succeeds in Mode B
    let auth = c.check_lease_read(l1, 1).expect("own-term read");
    assert!(matches!(auth, ReadAuth::LocalImmediate { .. }));

    // Partition l1, elect l2 (has prior-term committed entry, NO own-term commit yet)
    c.isolate_node(l1, true);
    let mut l2 = l1;
    for _ in 0..20 {
        c.run_ticks(15).expect("election");
        if let Some(cand) = c.current_leader() {
            if cand != l1 {
                l2 = cand;
                break;
            }
        }
    }
    assert_ne!(l2, l1);
    // Inherited lease read MUST return NoLease in Mode B (LeaseGuard §5.3)!
    let inherited = c.check_lease_read(l2, 1).expect("safe");
    assert_eq!(inherited, ReadAuth::NoLease);
}

#[test]
fn positive_3az_ctrl_single_corrupt_disk_repairs_from_peer() {
    let mut c = SimCluster::new(
        3,
        99,
        ClockMode::BoundedUncertainty,
        SwarmConfig::calm_3az(),
        FaultMutants::default(),
    );
    let leader = elect_leader(&mut c);
    for seq in 1..=4u64 {
        c.propose(leader, 7, seq, 1, seq as u128 * 31, 4096)
            .expect("propose");
        c.run_ticks(10).expect("commit");
    }

    let follower = if leader == 1 { 2 } else { 1 };
    assert!(
        c.nodes[(follower - 1) as usize]
            .state
            .persisted
            .log
            .last_index()
            >= 2
    );

    // Inject silent disk corruption at committed slot 2 on follower (NOT proven torn tail)
    c.inject_disk_corruption(follower, 2, false)
        .expect("ctrl marks faulty without safety violation");
    assert!(
        c.nodes[(follower - 1) as usize]
            .state
            .persisted
            .log
            .is_faulty(2)
    );

    // Allow CtrlRepairReq/Resp round-trip
    c.run_ticks(20).expect("repair safe");

    assert!(
        !c.nodes[(follower - 1) as usize]
            .state
            .persisted
            .log
            .is_faulty(2),
        "corrupt slot 2 must self-repair from healthy peer"
    );
    assert!(c.stats.ctrl_repairs_completed >= 1);
}

#[test]
fn positive_3az_ctrl_double_corrupt_same_uncommitted_slot_safe_halts() {
    let mut c = SimCluster::new(
        3,
        101,
        ClockMode::BoundedUncertainty,
        SwarmConfig::calm_3az(),
        FaultMutants::default(),
    );
    c.allow_safe_halt = true;
    let leader = elect_leader(&mut c);
    // Isolate node 3 so slot 1 only reaches leader and one follower (uncommitted on node 3)
    let isolated = if leader == 3 { 2 } else { 3 };
    let other = (1..=3u16).find(|&x| x != leader && x != isolated).unwrap();
    c.isolate_node(isolated, true);

    c.propose(leader, 1, 1, 1, 555, 512).expect("propose");
    c.run_ticks(15).expect("persist on leader+other");

    // Heal network, crash leader so commit_index resets to 0, corrupt slot 1 on BOTH leader & other!
    c.heal_all();
    c.crash_and_restart(leader);
    c.crash_and_restart(other);
    c.inject_disk_corruption(other, 1, false)
        .expect("mark other faulty");
    c.inject_disk_corruption(leader, 1, false)
        .expect("mark leader faulty");
    c.run_ticks(25).expect("ctrl resolves");

    assert!(
        c.stats.safe_halts >= 1,
        "2-of-3 corrupt at same slot with 3rd nacking MUST trigger SafeHalt (CTRL .complete_invalid)"
    );
    let halted = c.nodes.iter().any(|n| {
        matches!(
            n.state.volatile.halted,
            Some(SafeHaltReason::CtrlUnrecoverableCorruption { index: 1 })
        )
    });
    assert!(halted);
}

#[test]
fn positive_3az_joint_consensus_replaces_voter_safely() {
    let mut c = SimCluster::new(
        4,
        202,
        ClockMode::BoundedUncertainty,
        SwarmConfig::calm_3az(),
        FaultMutants::default(),
    );
    // Start with 3 voters {1,2,3} + node 4 as non-voting learner
    let init_voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    for n in &mut c.nodes {
        n.state.persisted.log.anchor.membership.voters_old = init_voters;
        n.state.persisted.log.anchor.membership.learners = NodeSet::EMPTY.insert(4);
        n.state.volatile.vol_log.anchor.membership = n.state.persisted.log.anchor.membership;
        n.state.volatile.removal_latch = false;
    }

    let leader = elect_leader(&mut c);
    // Commit one current-term entry first (Ongaro R3 guard!)
    c.propose(leader, 1, 1, 1, 111, 256).expect("propose");
    c.run_ticks(20).expect("commit");

    // Replace voter 3 (or 2 if leader == 3) with learner 4 via Joint Consensus
    let out_voter = if leader == 3 { 2 } else { 3 };
    let target_voters = init_voters.remove(out_voter).insert(4);
    let target_learners = NodeSet::EMPTY.insert(out_voter); // demote to Learner first!
    c.propose_reconfig(leader, target_voters, target_learners)
        .expect("enter joint");
    c.run_ticks(60).expect("commit joint + AutoLeave");

    assert!(
        c.stats.reconfigs_committed >= 1,
        "Joint Consensus + AutoLeave must commit cleanly"
    );
    let final_m = c.nodes[(leader - 1) as usize]
        .state
        .volatile
        .vol_log
        .latest_membership();
    assert!(!final_m.is_joint());
    assert_eq!(final_m.voters_old, target_voters);
}

#[test]
fn positive_3az_client_retry_dedup_prevents_double_apply() {
    let mut c = SimCluster::new(
        3,
        303,
        ClockMode::BoundedUncertainty,
        SwarmConfig::calm_3az(),
        FaultMutants::default(),
    );
    let leader = elect_leader(&mut c);
    // Client 42 sends (42, seq=1), then retries the exact same (42, seq=1)
    c.propose(leader, 42, 1, 1, 0xAAAA, 128).expect("first");
    c.run_ticks(15).expect("commit first");
    c.propose(leader, 42, 1, 1, 0xAAAA, 128).expect("retry");
    c.run_ticks(20).expect("commit retry");

    assert!(
        c.stats.duplicates_deduped >= 1,
        "retry-invariant (client_id, seq_no) must deduplicate"
    );
}

#[test]
fn positive_3az_asymmetric_partition_check_quorum_recovers() {
    let mut c = SimCluster::new(
        3,
        404,
        ClockMode::BoundedUncertainty,
        SwarmConfig::calm_3az(),
        FaultMutants::default(),
    );
    let l1 = elect_leader(&mut c);
    c.propose(l1, 1, 1, 1, 10, 64).expect("initial commit");
    c.run_ticks(20).expect("commit");

    // Asymmetric partition (KAFKA-15489): l1 can still send heartbeats to f1,
    // but f1 -> l1 and l1 <-> f2 are dropped!
    let f1 = (1..=3u16).find(|&x| x != l1).unwrap();
    let f2 = (1..=3u16).find(|&x| x != l1 && x != f1).unwrap();
    c.set_link_blocked(f1, l1, true);
    c.set_link_blocked(l1, f2, true);
    c.set_link_blocked(f2, l1, true);

    c.run_ticks(120).expect("check_quorum steps down l1");
    assert!(c.stats.check_quorum_stepdowns >= 1);

    let new_leader = c.current_leader().expect("f1/f2 must elect new leader");
    assert_ne!(new_leader, l1);
    // New leader must commit after LeaseGuard prior-term deferral expires
    c.propose(new_leader, 1, 2, 1, 20, 64).expect("new propose");
    c.run_ticks(50).expect("commit on new leader");
    assert!(c.committed_truth.len() >= 2);
}

#[test]
fn positive_50_seed_swarm_two_phase_safety_and_liveness() {
    let mut total_elections = 0u64;
    let mut total_commits = 0u64;
    let mut total_reads = 0u64;
    let mut total_repairs = 0u64;

    for seed in 1..=50u64 {
        let mut meta_rng = SimRng::new(seed * 7919);
        let swarm = SwarmConfig::random_swarm(&mut meta_rng);
        let mode = if seed % 3 == 0 {
            ClockMode::LocalMonotonic
        } else {
            ClockMode::BoundedUncertainty
        };
        let mut c = SimCluster::new(3, seed, mode, swarm, FaultMutants::default());

        // Phase 1: Chaos (safety invariants checked on EVERY step!)
        let mut seq = 1u64;
        for round in 0..12 {
            c.run_ticks(15).unwrap_or_else(|e| {
                let mut dump = String::new();
                for n in &c.nodes {
                    dump.push_str(&format!(
                        "\n  node={} role={:?} p_term={} v_term={} c_idx={} a_idx={} p_last=({},{}) v_last=({},{})",
                        n.state.cfg.self_id,
                        n.state.volatile.role,
                        n.state.persisted.term,
                        n.state.volatile.staged_term,
                        n.state.volatile.commit_index,
                        n.state.volatile.applied_index,
                        n.state.persisted.log.last_index(),
                        n.state.persisted.log.last_term(),
                        n.state.volatile.vol_log.last_index(),
                        n.state.volatile.vol_log.last_term(),
                    ));
                }
                for t in c.trace_log.iter().rev().take(40).rev() {
                    dump.push_str(&format!("\n  trace: {t:?}"));
                }
                panic!("safety holds during chaos (seed={seed} round={round} mode={mode:?}): {e:?}{dump}");
            });

            if let Some(l) = c.current_leader() {
                let key = (round % 3 + 1) as u64;
                let _ = c.propose(l, 1, seq, key, (seed as u128) << 32 | (seq as u128), 2048);
                seq += 1;
                let _ = c.check_lease_read(l, key).expect("linearizable read");
            }

            if swarm.enable_partitions && round == 4 {
                let victim = (seed as NodeId % 3) + 1;
                c.isolate_node(victim, true);
            }
            if swarm.enable_partitions && round == 7 {
                c.heal_all();
            }
            if swarm.enable_slow_disk && round == 3 {
                c.nodes[0].slow_disk_extra_delay = 18;
            }
            if swarm.crash_pct > 0 && round == 6 {
                let victim = ((seed + 1) as NodeId % 3) + 1;
                c.crash_and_restart(victim);
            }
            if swarm.max_corruptions > 0 && c.stats.ctrl_corruptions_injected == 0 && round == 8 {
                let victim = ((seed + 2) as NodeId % 3) + 1;
                let last = c.nodes[(victim - 1) as usize]
                    .state
                    .persisted
                    .log
                    .last_index();
                if last >= 1 {
                    c.inject_disk_corruption(victim, last, false)
                        .expect("ctrl corruption safe");
                }
            }
        }

        // Phase 2: Heal core quorum & assert Liveness (fresh commit converges!)
        c.heal_all();
        let before_commits = c.stats.commits;
        let mut converged = false;
        for _ in 0..25 {
            c.run_ticks(20).expect("safety during liveness phase");
            if let Some(l) = c.current_leader() {
                let _ = c.propose(l, 99, seq, 1, 0xCAFE_0000 + seq as u128, 128);
                seq += 1;
                c.run_ticks(30).expect("commit after heal");
                if c.stats.commits > before_commits {
                    converged = true;
                    break;
                }
            }
        }
        assert!(
            converged,
            "seed {seed} failed Phase-2 liveness convergence after healing core quorum"
        );

        total_elections += c.stats.elections_won;
        total_commits += c.stats.commits;
        total_reads += c.stats.lease_reads_immediate;
        total_repairs += c.stats.ctrl_repairs_completed;
    }

    // Non-vacuity (`sometimes`) checks across the 50-seed Swarm batch
    assert!(total_elections >= 50);
    assert!(total_commits >= 150);
    assert!(total_reads >= 20);
    assert!(total_repairs >= 1);
}

// =============================================================================
// REACHING NEGATIVE CONTROLS (Holt `arXiv:2612.15270` + TLA+ Mutants)
// Every mutant below MUST reproduce and fail on the exact safety/liveness bug!
// =============================================================================

#[test]
fn nc1_unsynced_vote_etcd551_breaks_safety() {
    let m = FaultMutants {
        unsynced_vote: true,
        ..Default::default()
    };
    let mut c = SimCluster::new(
        3,
        1,
        ClockMode::BoundedUncertainty,
        SwarmConfig::calm_3az(),
        m,
    );
    // Isolate node 3 BEFORE node 1's first election so node 3 stays at term=0!
    // Delay node 1's superblock PersistHardState while VoteReq leaves immediately!
    c.isolate_node(3, true);
    c.nodes[0].slow_disk_extra_delay = 80;
    c.run_ticks(48)
        .expect("node 1 starts election & wins via node 2 before HardState sync");
    assert_eq!(c.nodes[0].state.volatile.role, Role::Leader);
    assert_eq!(
        c.nodes[0].state.persisted.term, 0,
        "HardState NOT yet persisted!"
    );

    // Node 1 proposes entry X (digest 0x1111) to node 2 (node 3 is still isolated at term=0)
    c.propose(1, 1, 1, 1, 0x1111, 64).expect("propose X");
    c.run_ticks(10).expect("node 2 persists X");

    // Node 1 crashes BEFORE HardState hits disk -> restarts at persisted.term = 0!
    c.heal_all();
    c.crash_and_restart(1);
    assert_eq!(c.nodes[0].state.persisted.term, 0);

    // Isolate node 2; keep node 3 passive so node 1 campaigns AGAIN for term 1 -> commits conflicting Y!
    c.isolate_node(2, true);
    c.nodes[0].slow_disk_extra_delay = 0;
    c.nodes[2].state.volatile.election_deadline_tick = c.now_tick + 500;
    for _ in 0..20 {
        c.run_ticks(5)
            .expect("node 1 campaigns for SAME term 1 via node 3");
        if c.nodes[0].state.volatile.role == Role::Leader {
            break;
        }
    }
    assert_eq!(c.nodes[0].state.volatile.role, Role::Leader);
    let res = c
        .propose(1, 2, 1, 1, 0x2222, 64)
        .and_then(|_| c.run_ticks(20));

    // Check: either oracle caught StateMachineSafety OR n1 & n2 hold conflicting entries at (idx=1, term=1)!
    let n2_e = c.nodes[1].state.persisted.log.get(1).expect("n2 has X");
    let n1_e = c.nodes[0].state.persisted.log.get(1).expect("n1 has Y");
    assert!(
        res.is_err() || (n1_e.term == n2_e.term && n1_e.entry_hash != n2_e.entry_hash),
        "NC1 must reproduce etcd#551 same-(index,term) log divergence!"
    );
}

#[test]
fn nc2_truncate_corrupt_tail_ctrl_loses_committed_data() {
    let m = FaultMutants {
        truncate_corrupt_tail: true,
        ..Default::default()
    };
    let mut c = SimCluster::new(
        3,
        2,
        ClockMode::BoundedUncertainty,
        SwarmConfig::calm_3az(),
        m,
    );
    let l1 = elect_leader(&mut c);
    let isolated = if l1 == 3 { 2 } else { 3 };
    let f1 = (1..=3u16).find(|&x| x != l1 && x != isolated).unwrap();
    c.isolate_node(isolated, true);

    c.propose(l1, 1, 1, 1, 0xBEEF, 128).expect("propose");
    c.run_ticks(15).expect("commit on {l1, f1}");
    assert!(c.committed_truth.contains_key(&1));

    // Isolate l1, heal isolated node, corrupt+truncate slot 1 on f1 -> {f1, isolated} elect & overwrite slot 1!
    c.isolate_node(l1, true);
    c.isolate_node(isolated, false);
    c.set_link_blocked(l1, isolated, true);
    c.set_link_blocked(isolated, l1, true);
    c.inject_disk_corruption(f1, 1, false)
        .expect("buggy truncate on f1");

    // {f1, isolated} now both have empty logs, elect a new leader and commit conflicting entry at idx=1!
    let mut violated = false;
    for _ in 0..10 {
        if c.run_ticks(20).is_err() {
            violated = true;
            break;
        }
        if let Some(new_l) = c.current_leader() {
            if new_l != l1 {
                if c.propose(new_l, 2, 1, 1, 0xDEAD, 128)
                    .and_then(|_| c.run_ticks(30))
                    .is_err()
                {
                    violated = true;
                    break;
                }
            }
        }
    }
    assert!(
        violated,
        "NC2 naive corrupt-tail truncation MUST violate StateMachineSafety!"
    );
}

#[test]
fn nc3_skip_lease_commit_deferral_breaks_linearizable_read() {
    let m = FaultMutants {
        skip_lease_commit_deferral: true,
        ..Default::default()
    };
    let mut c = SimCluster::new(
        3,
        3,
        ClockMode::BoundedUncertainty,
        SwarmConfig::calm_3az(),
        m,
    );
    // Aggressive failure detector on followers (detect=10) while l1's lease_delta (80) & detect (60) stay live
    for n in &mut c.nodes {
        n.state.cfg.lease_delta = 80;
        n.state.cfg.detect_ticks = 10;
    }
    let l1 = elect_leader(&mut c);
    c.nodes[(l1 - 1) as usize].state.cfg.detect_ticks = 60;
    c.propose(l1, 1, 1, 1, 0x1111, 64).expect("commit v1");
    c.run_ticks(10).expect("commit v1");

    // Partition l1 while its lease (Delta=40) & CheckQuorum (35) stay valid; {f1, f2} elect l2 in ~12 ticks!
    c.isolate_node(l1, true);
    let mut l2 = l1;
    for _ in 0..12 {
        c.run_ticks(2).expect("fast takeover");
        if let Some(cand) = c.current_leader() {
            if cand != l1 {
                l2 = cand;
                break;
            }
        }
    }
    assert_ne!(l2, l1);
    assert_eq!(c.nodes[(l1 - 1) as usize].state.volatile.role, Role::Leader);
    c.propose(l2, 2, 1, 1, 0x2222, 64).expect("l2 proposes v2");
    c.run_ticks(8)
        .expect("l2 commits v2 WITHOUT waiting LeaseDelta!");
    assert_eq!(c.committed_by_key.get(&1).map(|(i, _)| *i), Some(2));

    // Deposed l1 STILL has a valid lease and returns stale v1 -> LinearizableReadViolation!
    let err = c.check_lease_read(l1, 1).unwrap_err();
    assert!(matches!(
        err,
        SafetyViolation::LinearizableReadViolation { .. }
    ));
}

#[test]
fn nc4_ignore_limbo_region_breaks_linearizable_read() {
    let m = FaultMutants {
        ignore_limbo_region: true,
        ..Default::default()
    };
    let mut c = SimCluster::new(
        3,
        4,
        ClockMode::BoundedUncertainty,
        SwarmConfig::calm_3az(),
        m,
    );
    for n in &mut c.nodes {
        n.state.cfg.lease_delta = 50;
        n.state.cfg.detect_ticks = 15;
    }
    let l1 = elect_leader(&mut c);
    c.propose(l1, 1, 1, 1, 0x1111, 64).expect("commit v1");
    c.run_ticks(12).expect("all nodes learn commitIndex=1");

    // Propose v2 on key=1; isolate l1 the exact tick l1 commits v2 so followers hold v2
    // durably in limbo (commitIndex=1, lastPriorTermIndex=2) without seeing leaderCommit=2!
    c.propose(l1, 1, 2, 1, 0x2222, 64).expect("propose v2");
    for _ in 0..20 {
        c.run_ticks(1).expect("step");
        if c.committed_by_key.get(&1).map(|(i, _)| *i) == Some(2) {
            c.isolate_node(l1, true);
            break;
        }
    }
    assert_eq!(c.committed_by_key.get(&1).map(|(i, _)| *i), Some(2));

    // {f1, f2} elect l2 with commitIndex=1, lastPriorTermIndex=2!
    let mut l2 = l1;
    for _ in 0..15 {
        c.run_ticks(2).expect("fast takeover");
        if let Some(cand) = c.current_leader() {
            if cand != l1 {
                l2 = cand;
                break;
            }
        }
    }
    assert_ne!(l2, l1);
    assert_eq!(c.nodes[(l2 - 1) as usize].state.volatile.commit_index, 1);

    // With BugIgnoreLimbo, l2 reads key=1 at commitIndex=1 (stale!) despite v2 in limbo!
    let err = c.check_lease_read(l2, 1).unwrap_err();
    assert!(matches!(
        err,
        SafetyViolation::LinearizableReadViolation { .. }
    ));
}

#[test]
fn nc5_direct_voter_removal_reaches_violation() {
    let m = FaultMutants {
        allow_direct_voter_removal: true,
        ..Default::default()
    };
    let mut c = SimCluster::new(
        4,
        5,
        ClockMode::BoundedUncertainty,
        SwarmConfig::calm_3az(),
        m,
    );
    let init_voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    for n in &mut c.nodes {
        n.state.persisted.log.anchor.membership.voters_old = init_voters;
        n.state.volatile.vol_log.anchor.membership.voters_old = init_voters;
        n.state.volatile.removal_latch = false;
    }
    let l = elect_leader(&mut c);
    c.propose(l, 1, 1, 1, 1, 32).expect("current-term commit");
    c.run_ticks(15).expect("commit");

    let drop_voter = if l == 3 { 2 } else { 3 };
    let target_voters = init_voters.remove(drop_voter).insert(4);
    // Attempt direct Voter -> None (empty learners!)
    let res = c
        .propose_reconfig(l, target_voters, NodeSet::EMPTY)
        .and_then(|_| c.run_ticks(25));
    assert!(matches!(
        res,
        Err(SafetyViolation::DirectVoterRemovalAdmitted { .. })
    ));
}

#[test]
fn nc6_self_count_before_sync_etcd12257_loses_committed_entry() {
    let m = FaultMutants {
        self_count_before_sync: true,
        ..Default::default()
    };
    let mut c = SimCluster::new(
        3,
        6,
        ClockMode::BoundedUncertainty,
        SwarmConfig::calm_3az(),
        m,
    );
    let l1 = elect_leader(&mut c);
    let f1 = (1..=3u16).find(|&x| x != l1).unwrap();
    let f2 = (1..=3u16).find(|&x| x != l1 && x != f1).unwrap();

    // Delay l1's local WAL sync and isolate f2 -> l1 counts its OWN unsynced entry + f1 = 2/3 commit!
    c.nodes[(l1 - 1) as usize].slow_disk_extra_delay = 50;
    c.isolate_node(f2, true);
    c.propose(l1, 1, 1, 1, 0xCAFE, 128).expect("propose");
    c.run_ticks(8)
        .expect("f1 persists & l1 falsely commits before own WAL sync!");
    assert!(c.committed_truth.contains_key(&1));
    assert_eq!(
        c.nodes[(l1 - 1) as usize].state.persisted.log.last_index(),
        0
    );

    // Crash l1 before its WAL sync finishes -> only f1 has idx=1! Isolate f1, heal {l1, f2} -> overwrite idx=1!
    c.crash_and_restart(l1);
    c.heal_all();
    c.isolate_node(f1, true);

    let mut violated = false;
    for _ in 0..10 {
        if c.run_ticks(20).is_err() {
            violated = true;
            break;
        }
        if let Some(new_l) = c.current_leader() {
            if c.propose(new_l, 2, 1, 1, 0xBAD0, 128)
                .and_then(|_| c.run_ticks(25))
                .is_err()
            {
                violated = true;
                break;
            }
        }
    }
    assert!(
        violated,
        "NC6 self-count-before-sync MUST violate StateMachineSafety!"
    );
}

#[test]
fn nc7_stale_append_truncate_rule3_loses_committed_entry() {
    let m = FaultMutants {
        truncate_on_matching_append: true,
        ..Default::default()
    };
    let mut c = SimCluster::new(
        3,
        7,
        ClockMode::BoundedUncertainty,
        SwarmConfig::calm_3az(),
        m,
    );
    let l1 = elect_leader(&mut c);
    let f1 = (1..=3u16).find(|&x| x != l1).unwrap();
    let f2 = (1..=3u16).find(|&x| x != l1 && x != f1).unwrap();
    c.isolate_node(f2, true);

    // Commit idx=1 and idx=2 on {l1, f1}
    c.propose(l1, 1, 1, 1, 0x11, 64).expect("p1");
    c.run_ticks(12).expect("c1");
    c.propose(l1, 1, 2, 1, 0x22, 64).expect("p2");
    c.run_ticks(12).expect("c2");
    assert!(c.committed_truth.contains_key(&2));

    // Deliver a duplicate AppendReq for idx=1 to f1 -> buggy Rule 3 truncates idx=2 on f1!
    let e1 = c.nodes[(l1 - 1) as usize]
        .state
        .persisted
        .log
        .get(1)
        .unwrap();
    let dup = unanime_kernel::NetMsg::AppendReq {
        term: c.nodes[(l1 - 1) as usize].state.volatile.staged_term,
        prev_idx: 0,
        prev_term: 0,
        prev_hash: 0,
        entry: Some(e1),
        leader_commit: 2,
    };
    let now = c.node_clock(f1);
    c.drive_node(
        f1,
        Input::NetRecv {
            from: l1,
            msg: dup,
            now,
        },
    )
    .expect("dup received");
    c.run_ticks(10).expect("f1 truncated idx=2");

    // Now 1 corrupt disk on l1 at idx=2 leaves ZERO intact copies of committed idx=2!
    let err = c.inject_disk_corruption(l1, 2, false).unwrap_err();
    assert!(matches!(
        err,
        SafetyViolation::CommittedDataLost { index: 2, .. }
    ));
}

#[test]
fn nc8_disable_client_dedup_breaks_exactly_once() {
    let m = FaultMutants {
        disable_client_dedup: true,
        ..Default::default()
    };
    let mut c = SimCluster::new(
        3,
        8,
        ClockMode::BoundedUncertainty,
        SwarmConfig::calm_3az(),
        m,
    );
    let leader = elect_leader(&mut c);
    c.propose(leader, 42, 1, 1, 0xAAAA, 64).expect("first");
    c.run_ticks(15).expect("apply first");
    let res = c
        .propose(leader, 42, 1, 1, 0xAAAA, 64)
        .and_then(|_| c.run_ticks(20));
    assert!(matches!(
        res,
        Err(SafetyViolation::DuplicateExecution {
            client_id: 42,
            seq_no: 1,
            ..
        })
    ));
}

#[test]
fn nc9_disable_check_quorum_stalls_asymmetric_partition() {
    let m = FaultMutants {
        disable_check_quorum: true,
        ..Default::default()
    };
    let mut c = SimCluster::new(
        3,
        9,
        ClockMode::BoundedUncertainty,
        SwarmConfig::calm_3az(),
        m,
    );
    let l1 = elect_leader(&mut c);
    let f1 = (1..=3u16).find(|&x| x != l1).unwrap();
    let f2 = (1..=3u16).find(|&x| x != l1 && x != f1).unwrap();
    c.set_link_blocked(f1, l1, true);
    c.set_link_blocked(l1, f2, true);
    c.set_link_blocked(f2, l1, true);

    c.run_ticks(150).expect("safety holds");
    // Without CheckQuorum, l1 NEVER steps down and keeps pinning f1 via one-way heartbeats!
    assert_eq!(c.nodes[(l1 - 1) as usize].state.volatile.role, Role::Leader);
    assert_eq!(c.stats.check_quorum_stepdowns, 0);
}

#[test]
fn trace_export_produces_valid_ndjson() {
    let mut c = SimCluster::new(
        3,
        777,
        ClockMode::BoundedUncertainty,
        SwarmConfig::calm_3az(),
        FaultMutants::default(),
    );
    let leader = elect_leader(&mut c);
    c.propose(leader, 1, 1, 1, 0x1234, 64).expect("propose");
    c.run_ticks(25).expect("commit");
    let ndjson = c.export_trace_ndjson();
    assert!(!ndjson.is_empty());
    assert!(ndjson.contains("\"action\":\"StartElection\""));
    assert!(ndjson.contains("\"action\":\"PersistHardState\""));
    assert!(ndjson.contains("\"action\":\"ProposeAndForward\""));
}
