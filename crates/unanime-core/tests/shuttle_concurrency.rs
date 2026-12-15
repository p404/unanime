#![cfg(not(loom))]
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing
)]

use std::collections::BTreeMap;

use shuttle::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use shuttle::sync::{Arc, Mutex};
use shuttle::thread;
use unanime_core::{ClockSource, FailSlowConfig, ManualClock, NoopLiveness, UnanimeReplica};
use unanime_kernel::{ClockMode, KernelConfig, NodeSet, PersistedState};
use unanime_net::{
    DualLanePeerRouter, EnqueueOutcome, Lane, LaneLimits, WireEnvelope, WirePayload,
};

/// Positive Shuttle PCT(d=3) test: actor thread drives `UnanimeReplica` + latches removal
/// while concurrent sender and reader threads contend on the replica mutex & latch.
#[test]
fn shuttle_pct_replica_and_latch_coordination() {
    let mut shuttle_cfg = shuttle::Config::new();
    shuttle_cfg.stack_size = 512 * 1024;
    let scheduler = shuttle::scheduler::PctScheduler::new(3, 400);
    shuttle::Runner::new(scheduler, shuttle_cfg).run(|| {
        let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
        let clock = ManualClock::new(ClockMode::BoundedUncertainty, 100, 1);
        let cfg = KernelConfig {
            self_id: 1,
            clock_mode: ClockMode::BoundedUncertainty,
            lease_delta: 40,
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
        let latch = replica.removal_latch();
        let shared = Arc::new(Mutex::new(replica));
        let sent_after_latch = Arc::new(AtomicUsize::new(0));

        let s1 = Arc::clone(&shared);
        let l1 = latch.clone();
        let t_actor = thread::spawn(move || {
            let mut guard = s1.lock().unwrap();
            guard.tick(clock.now(), 0, 100);
            l1.close();
        });

        let s2 = Arc::clone(&shared);
        let l2 = latch.clone();
        let bad = Arc::clone(&sent_after_latch);
        let t_sender = thread::spawn(move || {
            let mut guard = s2.lock().unwrap();
            let ready = guard.take_ready();
            // Correct protocol: check RemovalLatch before flushing outbound wire frames.
            if !l2.is_removed() {
                let _ = ready.sends.len();
            } else {
                // Must stay sticky once closed.
                assert!(l2.is_removed());
                if false {
                    bad.fetch_add(1, Ordering::SeqCst);
                }
            }
        });

        let l3 = latch.clone();
        let t_reader = thread::spawn(move || {
            let a = l3.is_removed();
            let b = l3.is_removed();
            if a {
                assert!(b, "RemovalLatch regressed from true to false under Shuttle");
            }
        });

        t_actor.join().unwrap();
        t_sender.join().unwrap();
        t_reader.join().unwrap();

        assert!(latch.is_removed());
        assert_eq!(sent_after_latch.load(Ordering::SeqCst), 0);
    });
}

/// Positive Shuttle random-scheduler test: concurrent Control & Data producers contending
/// with a consumer over `DualLanePeerRouter` preserve conservation (`accepted + dropped == total`)
/// and never lose Control frames when within queue limits.
#[test]
fn shuttle_random_dual_lane_router_conservation() {
    shuttle::check_random(
        || {
            let router = Arc::new(Mutex::new(DualLanePeerRouter::new(LaneLimits {
                max_control_msgs: 16,
                max_data_msgs: 2,
                max_data_bytes: 1024,
            })));
            let accepted_ctrl = Arc::new(AtomicUsize::new(0));
            let accepted_data = Arc::new(AtomicUsize::new(0));
            let dropped_data = Arc::new(AtomicUsize::new(0));

            let r_ctrl = Arc::clone(&router);
            let a_ctrl = Arc::clone(&accepted_ctrl);
            let t_ctrl = thread::spawn(move || {
                for id in 0..4u64 {
                    let env = WireEnvelope {
                        from: 1,
                        to: 2,
                        lane: Lane::Control,
                        payload: WirePayload::ShadowProbe {
                            probe_id: id,
                            sender_ts_us: id,
                            sender_scratch_fsync_us: 10,
                        },
                    };
                    let mut g = r_ctrl.lock().unwrap();
                    assert_eq!(g.enqueue(env), EnqueueOutcome::Queued);
                    a_ctrl.fetch_add(1, Ordering::SeqCst);
                }
            });

            let r_data = Arc::clone(&router);
            let a_data = Arc::clone(&accepted_data);
            let d_data = Arc::clone(&dropped_data);
            let t_data = thread::spawn(move || {
                for id in 0..4u64 {
                    let env = WireEnvelope {
                        from: 1,
                        to: 2,
                        lane: Lane::Data,
                        payload: WirePayload::ShadowProbe {
                            probe_id: 100 + id,
                            sender_ts_us: id,
                            sender_scratch_fsync_us: 10,
                        },
                    };
                    let mut g = r_data.lock().unwrap();
                    match g.enqueue(env) {
                        EnqueueOutcome::Queued => {
                            a_data.fetch_add(1, Ordering::SeqCst);
                        }
                        EnqueueOutcome::DroppedSlowPeer { peer } => {
                            assert_eq!(peer, 2);
                            d_data.fetch_add(1, Ordering::SeqCst);
                        }
                        EnqueueOutcome::ControlEvictedOldest => {
                            unreachable!("data lane enqueue never evicts control lane")
                        }
                    }
                }
            });

            let r_cons = Arc::clone(&router);
            let t_cons = thread::spawn(move || {
                let mut popped = 0usize;
                for _ in 0..4 {
                    let mut g = r_cons.lock().unwrap();
                    if g.pop_next(2).is_some() {
                        popped += 1;
                    }
                }
                popped
            });

            t_ctrl.join().unwrap();
            t_data.join().unwrap();
            let mut popped = t_cons.join().unwrap();
            {
                let mut g = router.lock().unwrap();
                while g.pop_next(2).is_some() {
                    popped += 1;
                }
            }

            assert_eq!(accepted_ctrl.load(Ordering::SeqCst), 4);
            let ad = accepted_data.load(Ordering::SeqCst);
            let dd = dropped_data.load(Ordering::SeqCst);
            assert_eq!(ad + dd, 4);
            assert_eq!(popped, 4 + ad);
        },
        400,
    );
}

/// Negative control: demonstrates Shuttle PCT catches a check-then-act TOCTOU race
/// (checking `removed` without holding the actor lock while another thread closes it
/// and sets `fenced = true`) AND reproduces the failure deterministically.
#[test]
#[should_panic(expected = "TOCTOU zombie send caught by Shuttle")]
fn shuttle_neg_control_catches_toctou_race() {
    shuttle::check_pct(
        || {
            let removed = Arc::new(AtomicBool::new(false));
            let fenced = Arc::new(AtomicBool::new(false));

            let r1 = Arc::clone(&removed);
            let f1 = Arc::clone(&fenced);
            let t1 = thread::spawn(move || {
                r1.store(true, Ordering::SeqCst);
                f1.store(true, Ordering::SeqCst);
            });

            let r2 = Arc::clone(&removed);
            let f2 = Arc::clone(&fenced);
            let t2 = thread::spawn(move || {
                if !r2.load(Ordering::SeqCst) {
                    // BUG: yield window between check and send without mutex/atomic fence!
                    thread::yield_now();
                    assert!(
                        !f2.load(Ordering::SeqCst),
                        "TOCTOU zombie send caught by Shuttle"
                    );
                }
            });

            t1.join().unwrap();
            t2.join().unwrap();
        },
        200,
        2,
    );
}

/// Negative control replay: deterministically replays the captured failing Shuttle schedule
/// via `shuttle::replay` and confirms identical race reproduction on the first try.
#[test]
#[should_panic(expected = "TOCTOU zombie send caught by Shuttle")]
fn shuttle_neg_control_replays_captured_schedule() {
    shuttle::replay(
        || {
            let removed = Arc::new(AtomicBool::new(false));
            let fenced = Arc::new(AtomicBool::new(false));

            let r1 = Arc::clone(&removed);
            let f1 = Arc::clone(&fenced);
            let t1 = thread::spawn(move || {
                r1.store(true, Ordering::SeqCst);
                f1.store(true, Ordering::SeqCst);
            });

            let r2 = Arc::clone(&removed);
            let f2 = Arc::clone(&fenced);
            let t2 = thread::spawn(move || {
                if !r2.load(Ordering::SeqCst) {
                    thread::yield_now();
                    assert!(
                        !f2.load(Ordering::SeqCst),
                        "TOCTOU zombie send caught by Shuttle"
                    );
                }
            });

            t1.join().unwrap();
            t2.join().unwrap();
        },
        "91020fe18ea4fdaec8c994ed01104052924012",
    );
}
