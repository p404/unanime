//! Pluggable `ClockSource` abstraction for LeaseGuard Mode A (`BoundedUncertainty`)
//! and Mode B (`LocalMonotonic`).

use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use unanime_kernel::{ClockInterval, ClockMode};

/// Clock provider feeding `unanime-kernel` timestamps.
pub trait ClockSource {
    /// Active LeaseGuard clock mode.
    fn mode(&self) -> ClockMode;

    /// Returns current timestamp interval (`[earliest, latest]`).
    fn now(&self) -> ClockInterval;
}

/// Mode B local monotonic clock backed by `std::time::Instant` (millisecond ticks).
pub struct MonotonicClock {
    origin: Instant,
}

impl MonotonicClock {
    /// Creates a monotonic clock anchored at the current instant.
    pub fn new() -> Self {
        Self {
            origin: Instant::now(),
        }
    }
}

impl Default for MonotonicClock {
    fn default() -> Self {
        Self::new()
    }
}

impl ClockSource for MonotonicClock {
    fn mode(&self) -> ClockMode {
        ClockMode::LocalMonotonic
    }

    fn now(&self) -> ClockInterval {
        let ms = self.origin.elapsed().as_millis() as u64;
        ClockInterval::exact(ms.max(1))
    }
}

/// Deterministic clock source for unit tests, simulations, and Mode A uncertainty testing.
pub struct ManualClock {
    mode: ClockMode,
    uncertainty: u64,
    now_val: AtomicU64,
}

impl ManualClock {
    /// Creates a manual clock starting at `initial_ts` with optional Mode A `uncertainty`.
    pub fn new(mode: ClockMode, initial_ts: u64, uncertainty: u64) -> Self {
        Self {
            mode,
            uncertainty,
            now_val: AtomicU64::new(initial_ts),
        }
    }

    /// Advances the clock by `delta`, saturating at `u64::MAX` without atomic wraparound.
    pub fn advance(&self, delta: u64) -> u64 {
        let mut cur = self.now_val.load(Ordering::SeqCst);
        loop {
            let next = cur.saturating_add(delta);
            match self
                .now_val
                .compare_exchange_weak(cur, next, Ordering::SeqCst, Ordering::SeqCst)
            {
                Ok(_) => return next,
                Err(observed) => cur = observed,
            }
        }
    }

    /// Sets the clock to an exact timestamp.
    pub fn set(&self, ts: u64) {
        self.now_val.store(ts, Ordering::SeqCst);
    }
}

impl ClockSource for ManualClock {
    fn mode(&self) -> ClockMode {
        self.mode
    }

    fn now(&self) -> ClockInterval {
        let cur = self.now_val.load(Ordering::SeqCst);
        match self.mode {
            ClockMode::BoundedUncertainty => ClockInterval::bounded(
                cur.saturating_sub(self.uncertainty),
                cur.saturating_add(self.uncertainty),
            ),
            ClockMode::LocalMonotonic => ClockInterval::exact(cur),
        }
    }
}
