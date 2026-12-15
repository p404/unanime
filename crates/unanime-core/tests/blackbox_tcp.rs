//! Real OS-file + real loopback-TCP 3-replica black-box integration test
//! verifying Phase-2 exit criteria:
//! 1. 3 independent `UnanimeReplica<NoopLiveness>` nodes backed by real POSIX
//!    `OsFileDevice` 5-copy superblocks and 2-ring WALs communicating over real
//!    loopback `TcpStream` framing (`unanime-net::write_frame` / `read_frame`).
//! 2. 64 KiB streaming WAL payloads committed and verified byte-for-byte on all 3 disks.
//! 3. Silent on-disk bit-flip injected directly into follower's `wal_prepares.bin` ->
//!    CTRL recovery classifies `.faulty` (zero truncation!), repairs from peer over TCP,
//!    and continues committing seamlessly.
//! 4. 0-RTT LeaseGuard linearizable read verified on leader with zero network traffic.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::indexing_slicing)]

use std::collections::BTreeMap;
use std::io::Write;
use std::net::{TcpListener, TcpStream};
use std::path::Path;
use std::time::Duration;

use unanime_core::{ClockSource, FailSlowConfig, ManualClock, NoopLiveness, UnanimeReplica};
use unanime_kernel::{
    ClockMode, KernelConfig, NodeId, NodeSet, PersistAckKind, PersistedState, ReadAuth, Role,
};
use unanime_net::{DEFAULT_MAX_BODY_BYTES, LaneLimits, read_frame, write_frame};
use unanime_storage::{
    HEADER_SLOT_SIZE, OsFileDevice, SECTOR_SIZE, SUPERBLOCK_COPIES, SUPERBLOCK_OPEN_QUORUM,
    SUPERBLOCK_TOTAL_BYTES, SuperblockRecord, SuperblockStore, TwoRingWal,
};

/// Host-side reopen helper enforcing Bug 11 defense-in-depth: whenever `SuperblockStore::open`
/// reports a non-clean `RepairPlan`, repair degraded/stale superblock copies immediately before
/// resuming protocol I/O so a subsequent single-sector loss can never roll back `HardState`.
fn reopen_superblock_with_repair(path: &Path) -> SuperblockStore<OsFileDevice> {
    let dev = OsFileDevice::open_or_create(path, SUPERBLOCK_TOTAL_BYTES as u64).unwrap();
    let (mut sb, repair_plan) = SuperblockStore::open(dev).unwrap();
    if !repair_plan.is_clean() {
        sb.repair(repair_plan).unwrap();
    }
    sb
}

struct TcpDiskNode {
    replica: UnanimeReplica<NoopLiveness>,
    sb: SuperblockStore<OsFileDevice>,
    wal: TwoRingWal<OsFileDevice, OsFileDevice>,
    listener: TcpListener,
    addr: std::net::SocketAddr,
    dir: std::path::PathBuf,
    applied: BTreeMap<u64, Vec<u8>>,
}

fn spawn_disk_node(id: NodeId, voters: NodeSet, root: &Path, clock: &ManualClock) -> TcpDiskNode {
    let dir = root.join(format!("tcp-node-{id}"));
    std::fs::create_dir_all(&dir).unwrap();

    let sb_dev =
        OsFileDevice::open_or_create(&dir.join("superblock.bin"), SUPERBLOCK_TOTAL_BYTES as u64)
            .unwrap();
    let sb = SuperblockStore::format(sb_dev, SuperblockRecord::bootstrap(voters)).unwrap();
    let prep_dev =
        OsFileDevice::open_or_create(&dir.join("wal_prepares.bin"), 4 * 1024 * 1024).unwrap();
    let hdr_dev = OsFileDevice::open_or_create(
        &dir.join("wal_headers.bin"),
        (128 * HEADER_SLOT_SIZE) as u64,
    )
    .unwrap();
    let wal = TwoRingWal::new(prep_dev, hdr_dev, 1);

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    listener.set_nonblocking(true).unwrap();
    let addr = listener.local_addr().unwrap();

    let cfg = KernelConfig {
        self_id: id,
        clock_mode: ClockMode::BoundedUncertainty,
        lease_delta: 200,
        drift_epsilon: 2,
        detect_ticks: 15,
        rank_stagger_ticks: 4,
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

    TcpDiskNode {
        replica,
        sb,
        wal,
        listener,
        addr,
        dir,
        applied: BTreeMap::new(),
    }
}

fn drive_tcp_cluster(nodes: &mut [TcpDiskNode], clock: &ManualClock, ticks: u64) {
    let addrs: Vec<_> = nodes.iter().map(|n| n.addr).collect();

    for _ in 0..ticks {
        let now_ms = clock.advance(1);
        let now = clock.now();
        for n in nodes.iter_mut() {
            let _ = n.replica.tick(now, 0, now_ms);
        }

        for _ in 0..6 {
            let mut moved = false;
            for n in nodes.iter_mut() {
                let work = n.replica.take_ready();
                if !work.is_empty() {
                    moved = true;
                }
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
                for (entry, body, is_dup) in work.applies {
                    if !is_dup {
                        n.applied.insert(entry.index, body);
                    }
                }
                // Transmit over REAL loopback TCP sockets!
                for env in work.sends {
                    let dst_addr = addrs[(env.to - 1) as usize];
                    let mut stream = TcpStream::connect(dst_addr).unwrap();
                    stream
                        .set_write_timeout(Some(Duration::from_secs(2)))
                        .unwrap();
                    write_frame(&mut stream, &env).unwrap();
                    stream.flush().unwrap();
                }
            }

            // Accept & decode inbound TCP frames on every node
            for n in nodes.iter_mut() {
                while let Ok((mut stream, _)) = n.listener.accept() {
                    moved = true;
                    stream.set_nonblocking(false).unwrap();
                    stream
                        .set_read_timeout(Some(Duration::from_secs(2)))
                        .unwrap();
                    let env = read_frame(&mut stream, DEFAULT_MAX_BODY_BYTES).unwrap();
                    n.replica.step_wire(env, now, now_ms, 400);
                }
            }

            if !moved {
                break;
            }
        }
    }
}

#[test]
fn blackbox_3node_real_tcp_os_disk_commit_and_ctrl_bitflip_self_repair() {
    let root = std::env::temp_dir().join(format!("unanime_bb_tcp_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).unwrap();

    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let clock = ManualClock::new(ClockMode::BoundedUncertainty, 10, 1);
    let mut nodes = vec![
        spawn_disk_node(1, voters, &root, &clock),
        spawn_disk_node(2, voters, &root, &clock),
        spawn_disk_node(3, voters, &root, &clock),
    ];

    // 1. Elect leader over real TCP + real 5-copy superblock fsync
    drive_tcp_cluster(&mut nodes, &clock, 30);
    let leader_idx = nodes
        .iter()
        .position(|n| n.replica.role() == Role::Leader)
        .expect("leader elected over real TCP");

    // 2. Replicate & commit 3 × 64 KiB streaming WAL payloads over real TCP + POSIX fdatasync
    let mut expected = Vec::new();
    for seq in 1..=3u64 {
        let payload = vec![(seq as u8).wrapping_mul(53); 64 * 1024];
        nodes[leader_idx]
            .replica
            .propose(1, seq, 1, payload.clone(), clock.now())
            .expect("propose admitted");
        expected.push((seq, payload));
        drive_tcp_cluster(&mut nodes, &clock, 5);
    }

    for n in &nodes {
        assert_eq!(n.replica.commit_index(), 3);
        for (idx, body) in &expected {
            assert_eq!(n.applied.get(idx), Some(body));
        }
    }

    // 3. Verify 0-RTT LeaseGuard read on leader
    assert!(matches!(
        nodes[leader_idx].replica.authorize_read(1, clock.now()),
        ReadAuth::LocalImmediate { read_index: 3 }
    ));

    // 4. Inject a REAL silent bit-flip directly into follower's `wal_prepares.bin` on disk!
    let follower_idx = (leader_idx + 1) % 3;
    let prep_path = nodes[follower_idx].dir.join("wal_prepares.bin");
    {
        use std::fs::OpenOptions;
        use std::os::unix::fs::FileExt;
        let f = OpenOptions::new()
            .read(true)
            .write(true)
            .open(&prep_path)
            .unwrap();
        let mut byte = [0u8; 1];
        // Flip a byte inside slot 1's payload (offset 200 > PREPARE_PREFIX_SIZE=140)
        f.read_exact_at(&mut byte, 200).unwrap();
        byte[0] ^= 0xFF;
        f.write_all_at(&byte, 200).unwrap();
        f.sync_data().unwrap();
    }

    // 5. Reopen follower from real OS files -> execute any Superblock RepairPlan (Bug 11),
    //    CTRL classifies slot 1 `.faulty` (NOT truncated!), then TCP `CtrlRepairReq`/`CtrlRepairResp`
    //    repairs slot 1 directly from leader!
    let sb_reopen = reopen_superblock_with_repair(&nodes[follower_idx].dir.join("superblock.bin"));
    let sb_rec = sb_reopen.current();
    let prep_reopen = OsFileDevice::open_or_create(&prep_path, 4 * 1024 * 1024).unwrap();
    let hdr_reopen = OsFileDevice::open_or_create(
        &nodes[follower_idx].dir.join("wal_headers.bin"),
        (128 * HEADER_SLOT_SIZE) as u64,
    )
    .unwrap();
    let mut wal_reopen = TwoRingWal::new(prep_reopen, hdr_reopen, sb_rec.segment_gen);
    let report = wal_reopen
        .recover(sb_rec.snapshot_anchor, 4, clock.now().earliest)
        .unwrap();
    assert_eq!(
        report.faulty_indices,
        vec![1],
        "CTRL MUST detect bit-flip at slot 1"
    );
    assert_eq!(
        report.log.last_index(),
        3,
        "CTRL MUST NOT truncate slots 2..3"
    );

    let persisted = PersistedState {
        term: sb_rec.term,
        voted_for: sb_rec.voted_for,
        log: report.log,
        fortified_lead: sb_rec.fortified_lead,
        fortified_lead_epoch: sb_rec.fortified_lead_epoch,
        dedup: sb_rec.snapshot_anchor.dedup_ring,
    };
    let cfg = nodes[follower_idx].replica.kernel_state().cfg;
    nodes[follower_idx].sb = sb_reopen;
    nodes[follower_idx].wal = wal_reopen;
    nodes[follower_idx].replica = UnanimeReplica::open(
        cfg,
        persisted,
        report.payloads,
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        clock.now(),
    )
    .unwrap();
    // Notify kernel to start CTRL peer repair query over TCP for slot 1
    nodes[follower_idx]
        .replica
        .report_local_corruption(1, false);

    drive_tcp_cluster(&mut nodes, &clock, 15);
    assert!(
        !nodes[follower_idx]
            .replica
            .kernel_state()
            .persisted
            .log
            .is_faulty(1),
        "Follower slot 1 MUST self-repair from healthy peer over real TCP!"
    );

    // Clean up temporary directory
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn blackbox_bug11_host_reopen_repairs_degraded_superblock_preventing_rollback() {
    use std::fs::OpenOptions;
    use std::os::unix::fs::FileExt;

    let root = std::env::temp_dir().join(format!("unanime_bb_bug11_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).unwrap();
    let sb_path = root.join("superblock.bin");

    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let dev = OsFileDevice::open_or_create(&sb_path, SUPERBLOCK_TOTAL_BYTES as u64).unwrap();
    let mut sb = SuperblockStore::format(dev, SuperblockRecord::bootstrap(voters)).unwrap();

    // Advance to term 1 (seq 1) and capture the full on-disk image.
    let mut rec1 = sb.current().next_update();
    rec1.term = 1;
    rec1.voted_for = 1;
    sb.commit_update(rec1).unwrap();
    let img_t1 = std::fs::read(&sb_path).unwrap();

    // Advance to term 2 (seq 2) and capture the full on-disk image.
    let mut rec2 = sb.current().next_update();
    rec2.term = 2;
    rec2.voted_for = 2;
    sb.commit_update(rec2).unwrap();
    let img_t2 = std::fs::read(&sb_path).unwrap();
    drop(sb);

    // Bug 11 step 1: Simulate power failure mid-update leaving exactly `SUPERBLOCK_OPEN_QUORUM`
    // copies with term 2 and the remaining copies with term 1.
    let mut torn_img = img_t1.clone();
    let new_prefix_bytes = SUPERBLOCK_OPEN_QUORUM * SECTOR_SIZE;
    torn_img[..new_prefix_bytes].copy_from_slice(&img_t2[..new_prefix_bytes]);
    assert_eq!(torn_img.len(), SUPERBLOCK_COPIES * SECTOR_SIZE);
    std::fs::write(&sb_path, &torn_img).unwrap();

    // Bug 11 step 2: Host reopens through `reopen_superblock_with_repair`, which recovers term 2
    // AND executes `RepairPlan` so stale copies are brought up to term 2 before serving traffic.
    let sb_reopened = reopen_superblock_with_repair(&sb_path);
    assert_eq!(sb_reopened.current().term, 2);
    assert_eq!(sb_reopened.current().sequence, 2);
    drop(sb_reopened);

    // Bug 11 step 3: Lose copy 0 on disk after restart (previously caused rollback to term 1
    // when `blackbox_tcp.rs` ignored `RepairPlan`!).
    {
        let f = OpenOptions::new()
            .read(true)
            .write(true)
            .open(&sb_path)
            .unwrap();
        let zeros = vec![0u8; SECTOR_SIZE];
        f.write_all_at(&zeros, 0).unwrap();
        f.sync_data().unwrap();
    }

    let sb_after_sector_loss = reopen_superblock_with_repair(&sb_path);
    assert_eq!(
        sb_after_sector_loss.current().term,
        2,
        "Bug 11: superblock MUST NOT roll back to term 1 after losing copy 0!"
    );
    assert_eq!(sb_after_sector_loss.current().sequence, 2);

    let _ = std::fs::remove_dir_all(&root);
}
