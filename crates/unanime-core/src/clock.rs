//! Pluggable `ClockSource` abstraction for LeaseGuard Mode A (`BoundedUncertainty`)
//! and Mode B (`LocalMonotonic`).

use std::sync::Mutex;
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
        // Never 0. Every reading is shifted by the same amount: a clock that stands still in its
        // first millisecond would make a lease from that time last too long.
        let ms = self.origin.elapsed().as_millis() as u64;
        ClockInterval::exact(ms.saturating_add(1))
    }
}

/// Manual clock source for tests and bounded-uncertainty (`ClockMode::BoundedUncertainty`) scenarios.
pub struct ManualClock {
    mode: ClockMode,
    uncertainty: u64,
    now_val: Mutex<u64>,
}

impl ManualClock {
    /// Creates a manual clock starting at `initial_ts` with optional Mode A `uncertainty`.
    pub fn new(mode: ClockMode, initial_ts: u64, uncertainty: u64) -> Self {
        Self {
            mode,
            uncertainty,
            now_val: Mutex::new(initial_ts),
        }
    }

    /// Advances the clock by `delta`, saturating at `u64::MAX`.
    pub fn advance(&self, delta: u64) -> u64 {
        let mut guard = match self.now_val.lock() {
            Ok(g) => g,
            Err(poisoned) => poisoned.into_inner(),
        };
        let next = guard.saturating_add(delta);
        *guard = next;
        next
    }

    /// Sets the clock to an exact timestamp.
    pub fn set(&self, ts: u64) {
        let mut guard = match self.now_val.lock() {
            Ok(g) => g,
            Err(poisoned) => poisoned.into_inner(),
        };
        *guard = ts;
    }
}

impl ClockSource for ManualClock {
    fn mode(&self) -> ClockMode {
        self.mode
    }

    fn now(&self) -> ClockInterval {
        let cur = match self.now_val.lock() {
            Ok(g) => *g,
            Err(poisoned) => *poisoned.into_inner(),
        };
        match self.mode {
            ClockMode::BoundedUncertainty => ClockInterval::bounded(
                cur.saturating_sub(self.uncertainty),
                cur.saturating_add(self.uncertainty),
            ),
            ClockMode::LocalMonotonic => ClockInterval::exact(cur),
        }
    }
}
