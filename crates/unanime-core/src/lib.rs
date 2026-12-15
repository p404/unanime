//! `unanime-core` — Ergonomic sans-IO runtime combining `unanime-kernel`,
//! `unanime-storage`, `unanime-net`, Avicenna/ADR fail-slow canary,
//! zero-cost `LivenessProvider`, and `RemovalLatch`.

#![forbid(unsafe_code)]
#![warn(missing_docs)]

pub mod clock;
pub mod driver;
pub mod fail_slow;
pub mod liveness;

pub use clock::{ClockSource, ManualClock, MonotonicClock};
pub use driver::{ConfigError, ReadyWork, RemovalLatch, UnanimeReplica};
pub use fail_slow::{
    CANARY_BUCKET_MS, CANARY_BUCKETS, CanaryDecision, FailSlowCanary, FailSlowConfig,
    FailSlowReason, MAX_CANARY_BUCKET_SAMPLES,
};
pub use liveness::{LivenessProvider, NoopLiveness, StoreLivenessFabric};
