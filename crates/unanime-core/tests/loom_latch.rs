#![cfg(loom)]
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing
)]

use loom::sync::Arc;
use loom::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use loom::thread;
use unanime_core::RemovalLatch;

/// Positive Loom check (C11 memory model): `RemovalLatch::close()` uses `Release`
/// and `is_removed()` uses `Acquire`, guaranteeing publication of prior state updates
/// (e.g., final fenced epoch) and sticky monotonicity across all interleavings.
#[test]
fn loom_removal_latch_release_acquire_publication() {
    loom::model(|| {
        let latch = RemovalLatch::new();
        let published_epoch = Arc::new(AtomicUsize::new(0));

        let l_writer = latch.clone();
        let e_writer = Arc::clone(&published_epoch);
        let t_writer = thread::spawn(move || {
            e_writer.store(42, Ordering::Relaxed);
            l_writer.close();
        });

        let l_reader = latch.clone();
        let e_reader = Arc::clone(&published_epoch);
        let t_reader = thread::spawn(move || {
            if l_reader.is_removed() {
                assert_eq!(
                    e_reader.load(Ordering::Relaxed),
                    42,
                    "Acquire load of RemovalLatch failed to observe prior Release publication"
                );
                // Sticky monotonicity: once removed, MUST stay removed forever!
                assert!(l_reader.is_removed());
            }
        });

        t_writer.join().unwrap();
        t_reader.join().unwrap();
        assert!(latch.is_removed());
        assert_eq!(published_epoch.load(Ordering::Relaxed), 42);
    });
}

/// Positive Loom check: concurrent `close()` calls and concurrent readers observe
/// strict monotonicity (never flips `true -> false`).
#[test]
fn loom_removal_latch_concurrent_close_monotonic() {
    loom::model(|| {
        let latch = RemovalLatch::new();
        let l1 = latch.clone();
        let l2 = latch.clone();
        let l3 = latch.clone();

        let t1 = thread::spawn(move || l1.close());
        let t2 = thread::spawn(move || l2.close());
        let t3 = thread::spawn(move || {
            let first = l3.is_removed();
            let second = l3.is_removed();
            if first {
                assert!(second, "RemovalLatch flipped from true back to false!");
            }
        });

        t1.join().unwrap();
        t2.join().unwrap();
        t3.join().unwrap();
        assert!(latch.is_removed());
    });
}

/// Negative control: weakening `Release`/`Acquire` to `Ordering::Relaxed` breaks
/// cross-variable publication under Loom's C11 weak-memory model.
#[test]
#[should_panic(expected = "weak-memory bug caught by Loom")]
fn loom_neg_control_relaxed_breaks_publication() {
    loom::model(|| {
        let flag = Arc::new(AtomicBool::new(false));
        let published_epoch = Arc::new(AtomicUsize::new(0));

        let f_w = Arc::clone(&flag);
        let e_w = Arc::clone(&published_epoch);
        let t_w = thread::spawn(move || {
            e_w.store(42, Ordering::Relaxed);
            f_w.store(true, Ordering::Relaxed);
        });

        let f_r = Arc::clone(&flag);
        let e_r = Arc::clone(&published_epoch);
        let t_r = thread::spawn(move || {
            if f_r.load(Ordering::Relaxed) {
                assert_eq!(
                    e_r.load(Ordering::Relaxed),
                    42,
                    "weak-memory bug caught by Loom"
                );
            }
        });

        t_w.join().unwrap();
        t_r.join().unwrap();
    });
}
