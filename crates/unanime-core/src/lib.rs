//! Drive a consensus replica from your application's event loop.
//!
//! Pass proposals, incoming messages, and clock ticks to [`UnanimeReplica`].
//! Call [`UnanimeReplica::take_ready`] to collect work for your storage,
//! network, and application layers. Follow the persistence order in
//! [`ReadyWork`] and acknowledge each completed write with
//! [`UnanimeReplica::step_persist_ack`]. An acknowledgement can release
//! more work, so keep draining batches until [`ReadyWork::is_empty`].

#![forbid(unsafe_code)]

pub mod clock;
pub mod driver;
pub mod fail_slow;
pub mod liveness;

pub use clock::{ClockSource, MonotonicClock};
pub use driver::{ConfigError, ReadyWork, RemovalLatch, UnanimeReplica};
pub use fail_slow::{
    CANARY_BUCKET_MS, CANARY_BUCKETS, CanaryDecision, FailSlowCanary, FailSlowConfig,
    FailSlowReason,
};
pub use liveness::{LivenessProvider, NoopLiveness, StoreLivenessFabric};
