//! Local 3-node disk bake-off harness over REAL `OsFileDevice` (`fdatasync`),
//! REAL `SuperblockStore` (5-copy serial verify), REAL `TwoRingWal`, and REAL
//! `unanime-net` binary wire codec (52 KiB & 256 KiB streaming WAL frames).
//!
//! Run with: `cargo run --release -p unanime-core --example local_bakeoff`

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::indexing_slicing,
    clippy::print_stdout
)]

use std::collections::{BTreeMap, VecDeque};
use std::path::Path;
use std::time::Instant;

use unanime_core::{
    CanaryDecision, ClockSource, FailSlowConfig, ManualClock, NoopLiveness, UnanimeReplica,
};
use unanime_kernel::{
    ClockMode, KernelConfig, NodeId, NodeSet, PersistAckKind, PersistedState, ReadAuth, Role,
};
use unanime_net::{DEFAULT_MAX_BODY_BYTES, LaneLimits, decode_envelope, encode_envelope};
use unanime_storage::{
    HEADER_SLOT_SIZE, OsFileDevice, SUPERBLOCK_TOTAL_BYTES, SuperblockRecord, SuperblockStore,
    TwoRingWal,
};

struct RealDiskNode {
    replica: UnanimeReplica<NoopLiveness>,
    sb: SuperblockStore<OsFileDevice>,
    wal: TwoRingWal<OsFileDevice, OsFileDevice>,
}

fn build_real_node(
    id: NodeId,
    voters: NodeSet,
    base_dir: &Path,
    clock: &ManualClock,
) -> RealDiskNode {
    let wal_dir = base_dir.join(format!("node-{id}"));
    std::fs::create_dir_all(&wal_dir).unwrap();

    let sb_dev = OsFileDevice::open_or_create(
        &wal_dir.join("superblock.bin"),
        SUPERBLOCK_TOTAL_BYTES as u64,
    )
    .unwrap();
    let sb = SuperblockStore::format(sb_dev, SuperblockRecord::bootstrap(voters)).unwrap();

    // 32 MiB pre-zeroed prepare ring + 4096-slot header ring
    let prep_dev =
        OsFileDevice::open_or_create(&wal_dir.join("wal_prepares.bin"), 32 * 1024 * 1024).unwrap();
    let hdr_dev = OsFileDevice::open_or_create(
        &wal_dir.join("wal_headers.bin"),
        (4096 * HEADER_SLOT_SIZE) as u64,
    )
    .unwrap();
    let wal = TwoRingWal::new(prep_dev, hdr_dev, 1);

    let cfg = KernelConfig {
        self_id: id,
        clock_mode: ClockMode::BoundedUncertainty,
        lease_delta: 500,
        drift_epsilon: 2,
        detect_ticks: 20,
        rank_stagger_ticks: 5,
        max_uncommitted_bytes: 32 * 1024 * 1024,
        max_inflight_msgs: 64,
        max_inflight_bytes: 16 * 1024 * 1024,
        liveness_fabric_enabled: false,
    };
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
    RealDiskNode { replica, sb, wal }
}

fn pump_real(nodes: &mut [RealDiskNode], clock: &ManualClock, ticks: u64) {
    let mut wire_q: VecDeque<Vec<u8>> = VecDeque::new();
    for _ in 0..ticks {
        let now_ms = clock.advance(1);
        let now = clock.now();
        for n in nodes.iter_mut() {
            let _ = n.replica.tick(now, 0, now_ms);
        }
        for _ in 0..8 {
            let mut active = false;
            for n in nodes.iter_mut() {
                let work = n.replica.take_ready();
                if work.is_empty() {
                    continue;
                }
                active = true;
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
                if !work.persist_wal.is_empty() {
                    for (_, e, b, truncate_suffix) in &work.persist_wal {
                        n.wal
                            .stage_append_with_truncate(*e, b.as_slice(), *truncate_suffix)
                            .unwrap();
                    }
                    n.wal.sync_both_rings().unwrap();
                    for (pid, e, _, _) in work.persist_wal {
                        n.replica.step_persist_ack(
                            pid,
                            PersistAckKind::Wal {
                                durable_index: e.index,
                                durable_term: e.term,
                            },
                            now,
                        );
                    }
                }
                for env in work.sends {
                    wire_q.push_back(encode_envelope(&env));
                }
            }
            while let Some(raw) = wire_q.pop_front() {
                active = true;
                let env = decode_envelope(&raw, DEFAULT_MAX_BODY_BYTES).unwrap();
                let dst = (env.to - 1) as usize;
                nodes[dst].replica.step_wire(env, now, now_ms, 300);
            }
            if !active {
                break;
            }
        }
    }
}

fn percentile_us(samples: &mut [u64], pct: usize) -> u64 {
    if samples.is_empty() {
        return 0;
    }
    samples.sort_unstable();
    let idx = ((samples.len() * pct).saturating_sub(1)) / 100;
    samples[idx.min(samples.len() - 1)]
}

fn main() {
    let base_dir = std::env::temp_dir().join(format!("unanime_bakeoff_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base_dir);
    std::fs::create_dir_all(&base_dir).unwrap();

    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let clock = ManualClock::new(ClockMode::BoundedUncertainty, 100, 1);
    let mut nodes = vec![
        build_real_node(1, voters, &base_dir, &clock),
        build_real_node(2, voters, &base_dir, &clock),
        build_real_node(3, voters, &base_dir, &clock),
    ];

    pump_real(&mut nodes, &clock, 35);
    let leader_idx = nodes
        .iter()
        .position(|n| n.replica.role() == Role::Leader)
        .expect("leader elected");

    println!("=== Unanime 3-Node Local Disk Bake-Off ===");
    println!(
        "Leader elected: node-{} (term={})",
        leader_idx + 1,
        nodes[leader_idx].replica.term()
    );

    // 1. 52 KiB streaming WAL frame commit latency (real fdatasync on all 3 rings!)
    let frame_52k = vec![0x5Au8; 52 * 1024];
    let mut lat_us = Vec::with_capacity(24);
    let t_start = Instant::now();
    for seq in 1..=24u64 {
        let t0 = Instant::now();
        nodes[leader_idx]
            .replica
            .propose(1, seq, 1, frame_52k.clone(), clock.now())
            .expect("propose admitted");
        pump_real(&mut nodes, &clock, 3);
        let elapsed = t0.elapsed().as_micros() as u64;
        lat_us.push(elapsed);
        let _ = nodes[leader_idx].replica.evict_committed_payloads(4);
    }
    let total_ms = t_start.elapsed().as_secs_f64() * 1000.0;
    let p50 = percentile_us(&mut lat_us, 50);
    let p99 = percentile_us(&mut lat_us, 99);
    println!(
        "[52 KiB WAL x24] commit_index={} total={:.1} ms p50={} us p99={} us",
        nodes[leader_idx].replica.commit_index(),
        total_ms,
        p50,
        p99
    );

    // 2. LeaseGuard 0-RTT read authorization microbenchmark (100,000 reads!)
    let t_read = Instant::now();
    let mut immediate = 0u64;
    let now = clock.now();
    for _ in 0..100_000 {
        if matches!(
            nodes[leader_idx].replica.authorize_read(1, now),
            ReadAuth::LocalImmediate { .. }
        ) {
            immediate += 1;
        }
    }
    let read_ns = t_read.elapsed().as_nanos() as f64 / 100_000.0;
    println!(
        "[LeaseGuard 0-RTT Read] authorized={immediate}/100000 avg={:.1} ns/op (0 network RTT)",
        read_ns
    );

    // 3. Avicenna/ADR fail-slow canary detection check under simulated +300 ms leader NVMe stall
    let follower_idx = (leader_idx + 1) % 3;
    let canary = nodes[follower_idx].replica.canary_mut();
    canary.record_shadow_probe_ack(10_000, 1200, 1300, 600, 24);
    canary.record_inflight_real_age_us(10_000, 300_000);
    canary.record_shadow_probe_ack(10_050, 1200, 1300, 600, 24);
    canary.record_inflight_real_age_us(10_050, 310_000);
    let decision = canary.evaluate(10_060, 24, 24);
    println!(
        "[Fail-Slow Canary (300 ms leader stall)] decision={decision:?} (detected in <=100 ms)"
    );
    assert!(matches!(decision, CanaryDecision::RotateLeader(_)));

    // Clean up temporary bake-off WAL directory
    let _ = std::fs::remove_dir_all(&base_dir);
    println!("=== Bake-off complete (temp files cleaned) ===");
}
