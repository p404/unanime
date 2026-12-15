//! Pluggable zero-cost `LivenessProvider` trait (`NoopLiveness` for single-group deployments;
//! CockroachDB SIGMOD '26 `StoreLivenessFabric` hook for multi-group deployments).

use std::collections::BTreeMap;

use unanime_kernel::{Membership, NodeId, NodeSet};

/// Pluggable liveness/fortification fabric (`const ENABLED: bool`).
///
/// When `ENABLED == false` (`NoopLiveness`), all liveness fabric code compiles
/// to 0 bytes and 0 cycles in single-group deployments!
pub trait LivenessProvider {
    /// Compile-time toggle (`false` for `NoopLiveness`, `true` for V2 `StoreLivenessFabric`).
    const ENABLED: bool;

    /// Current Leader Support Until (`LSU`) timestamp across the active voter quorum.
    fn current_lsu(&self, membership: Membership) -> u64;

    /// Records a peer store's fortification expiration timestamp (`support_until`).
    fn note_peer_support(&mut self, peer: NodeId, support_until: u64);

    /// Drops a peer store's fortification (e.g., detected disk stall on that store).
    fn drop_peer_support(&mut self, peer: NodeId);
}

/// Zero-sized, zero-cost liveness provider for single-group / low-group systems.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NoopLiveness;

impl LivenessProvider for NoopLiveness {
    const ENABLED: bool = false;

    #[inline]
    fn current_lsu(&self, _membership: Membership) -> u64 {
        0
    }

    #[inline]
    fn note_peer_support(&mut self, _peer: NodeId, _support_until: u64) {}

    #[inline]
    fn drop_peer_support(&mut self, _peer: NodeId) {}
}

/// Per-store liveness fabric foundation (CockroachDB SIGMOD '26 §3.3.5) for multi-group deployments:
/// computes `LSU = max_{quorum Q} min_{p in Q} support_until[p]`.
#[derive(Clone, Debug, Default)]
pub struct StoreLivenessFabric {
    support_until: BTreeMap<NodeId, u64>,
}

impl StoreLivenessFabric {
    /// Creates an empty store liveness table.
    pub fn new() -> Self {
        Self::default()
    }
}

impl LivenessProvider for StoreLivenessFabric {
    const ENABLED: bool = true;

    fn current_lsu(&self, membership: Membership) -> u64 {
        let old_lsu = quorum_min_max(&self.support_until, membership.voters_old);
        if membership.is_joint() {
            let new_lsu = quorum_min_max(&self.support_until, membership.voters_new);
            old_lsu.min(new_lsu)
        } else {
            old_lsu
        }
    }

    fn note_peer_support(&mut self, peer: NodeId, support_until: u64) {
        let entry = self.support_until.entry(peer).or_insert(0);
        if support_until > *entry {
            *entry = support_until;
        }
    }

    fn drop_peer_support(&mut self, peer: NodeId) {
        self.support_until.insert(peer, 0);
    }
}

/// Computes `max_{majority Q of voters} min_{p in Q} support[p]` = the `k`-th largest
/// support value where `k = voters.len() / 2 + 1`.
fn quorum_min_max(support: &BTreeMap<NodeId, u64>, voters: NodeSet) -> u64 {
    let n = voters.len();
    if n == 0 {
        return 0;
    }
    let mut vals = Vec::with_capacity(n);
    for id in 1..=16u16 {
        if voters.contains(id) {
            vals.push(support.get(&id).copied().unwrap_or(0));
        }
    }
    vals.sort_unstable_by(|a, b| b.cmp(a));
    let majority_idx = n / 2; // 0-indexed `(n / 2 + 1)`-th largest value
    vals.get(majority_idx).copied().unwrap_or(0)
}
