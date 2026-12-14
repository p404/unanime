//! Clock readings for leader leases and election timeouts.
//!
//! Use [`MonotonicClock`] with `ClockMode::LocalMonotonic`. For
//! `ClockMode::BoundedUncertainty`, supply a clock that returns an interval
//! covering the current time on a shared time scale.

use std::time::Instant;

use unanime_kernel::{ClockInterval, ClockMode};

/// Supplies timestamps in the units used by the replica configuration.
pub trait ClockSource {
    /// Clock mode used to interpret timestamps.
    fn mode(&self) -> ClockMode;

    /// Returns current timestamp interval (`[earliest, latest]`).
    fn now(&self) -> ClockInterval;
}

/// Elapsed milliseconds since creation, with a minimum reading of one.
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
