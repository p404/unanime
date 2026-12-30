//! A replica that the cluster removed must find out, or it keeps running as if it were a member.
//!
//! The leader tells it by repeating the removal and its commit index. These tests delay or lose
//! messages at every moment around the removal and check that the replica always learns of it.

#![allow(clippy::unwrap_used, clippy::panic, clippy::indexing_slicing)]

use unanime_kernel::{ClockMode, FaultMutants, NodeId, NodeSet};
use unanime_sim::{SimCluster, SwarmConfig};

#[derive(Clone, Copy, Default)]
struct Fault {
    /// Extra ticks for each write on the removed replica.
    slow_disk: u64,
    /// Ticks without a link between the leader and the removed replica.
    outage: u64,
    /// Replace the leader that committed the removal.
    change_leader: bool,
}

fn node(cluster: &SimCluster, id: NodeId) -> &unanime_kernel::NodeState {
    &cluster.nodes[id as usize - 1].state
}

/// Removes one replica and injects `fault` `delay` ticks after the request.
///
/// Returns whether the replica learned of its removal, or `None` if this seed did not reach a
/// committed removal.
fn removed_replica_learns(seed: u64, delay: u64, fault: Fault) -> Option<bool> {
    let mut cluster = SimCluster::new(
        3,
        seed,
        ClockMode::BoundedUncertainty,
        SwarmConfig::calm_3az(),
        FaultMutants::default(),
    );
    for _ in 0..40 {
        cluster.run_ticks(20).unwrap();
        if cluster.current_leader().is_some() {
            break;
        }
    }
    let leader = cluster.current_leader()?;
    let removed = (1..=3).find(|&id| id != leader)?;
    let keep = (1..=3)
        .filter(|&id| id != removed)
        .fold(NodeSet::EMPTY, NodeSet::insert);
    for seq in 1..=5 {
        cluster
            .propose(leader, 7, seq, 1, 100 + u128::from(seq), 64)
            .ok()?;
        cluster.run_ticks(5).unwrap();
    }

    // A voter becomes a learner first; only a learner can leave.
    cluster
        .propose_reconfig(leader, keep, NodeSet::EMPTY.insert(removed))
        .ok()?;
    cluster.run_ticks(150).unwrap();
    let leader = cluster.current_leader()?;
    let demoted = node(&cluster, leader).volatile.vol_log.latest_membership();
    if demoted.is_joint() || demoted.voters_old != keep || !demoted.all_members().contains(removed)
    {
        return None;
    }

    cluster.nodes[removed as usize - 1].slow_disk_extra_delay = fault.slow_disk;
    cluster
        .propose_reconfig(leader, keep, NodeSet::EMPTY)
        .ok()?;
    cluster.run_ticks(delay).unwrap();
    if fault.outage > 0 {
        cluster.set_link_blocked(leader, removed, true);
        cluster.run_ticks(fault.outage).unwrap();
        cluster.set_link_blocked(leader, removed, false);
    }
    if fault.change_leader {
        cluster.isolate_node(leader, true);
        cluster.run_ticks(200).unwrap();
        cluster.isolate_node(leader, false);
    }
    cluster.nodes[removed as usize - 1].slow_disk_extra_delay = 0;
    cluster.run_ticks(600).unwrap();

    let state = node(&cluster, cluster.current_leader()?);
    let committed = state
        .volatile
        .vol_log
        .membership_at(state.volatile.commit_index);
    if committed.all_members().contains(removed) {
        return None;
    }
    Some(node(&cluster, removed).volatile.removal_latch)
}

fn check(fault: Fault) {
    let mut removals = 0;
    for seed in 0..8 {
        for delay in 0..25 {
            if let Some(learned) = removed_replica_learns(seed, delay, fault) {
                assert!(
                    learned,
                    "seed {seed}, delay {delay}: the replica never learned that it was removed"
                );
                removals += 1;
            }
        }
    }
    assert!(
        removals >= 50,
        "only {removals} of 200 cases removed a replica"
    );
}

#[test]
fn replica_with_a_slow_disk_learns_of_its_removal() {
    check(Fault {
        slow_disk: 15,
        ..Fault::default()
    });
}

#[test]
fn replica_that_missed_messages_learns_of_its_removal() {
    check(Fault {
        outage: 5,
        ..Fault::default()
    });
}

#[test]
fn slow_replica_that_missed_messages_learns_of_its_removal() {
    check(Fault {
        slow_disk: 15,
        outage: 20,
        ..Fault::default()
    });
}

#[test]
fn next_leader_tells_the_replica_of_its_removal() {
    check(Fault {
        change_leader: true,
        ..Fault::default()
    });
}

#[test]
fn next_leader_tells_a_slow_replica_of_its_removal() {
    check(Fault {
        slow_disk: 15,
        change_leader: true,
        ..Fault::default()
    });
}
