//! Exports a real `unanime-sim` 3-AZ execution trace (including forward-before-leader-sync
//! commit!) as NDJSON for TLC validation against `specs/tla-trace/UnanimeTrace.tla`.

#![allow(clippy::expect_used, clippy::indexing_slicing, clippy::print_stdout)]

use unanime_kernel::{ClockMode, FaultMutants};
use unanime_sim::{SimCluster, SwarmConfig};

fn main() {
    let mut c = SimCluster::new(
        3,
        42,
        ClockMode::BoundedUncertainty,
        SwarmConfig::calm_3az(),
        FaultMutants::default(),
    );

    let mut leader = 0;
    for _ in 0..20 {
        c.run_ticks(15).expect("election safe");
        if let Some(l) = c.current_leader() {
            leader = l;
            break;
        }
    }
    assert!(leader > 0, "leader elected");

    // Slow down leader's local disk so followers commit entry 1 BEFORE leader WAL sync!
    c.nodes[(leader - 1) as usize].slow_disk_extra_delay = 20;
    c.propose(leader, 1, 1, 1, 0x1111, 128).expect("propose 1");
    c.run_ticks(30).expect("commit 1");

    c.propose(leader, 1, 2, 2, 0x2222, 128).expect("propose 2");
    c.run_ticks(30).expect("commit 2");

    print!("{}", c.export_trace_ndjson());
}
