//! `unanime-sim` — In-memory protocol test harness for `unanime-kernel`.

#![forbid(unsafe_code)]

pub mod cluster;
pub mod rng;

pub use cluster::{CoverageStats, SafetyViolation, SimCluster, SimNode};
pub use rng::{SimRng, SwarmConfig};
