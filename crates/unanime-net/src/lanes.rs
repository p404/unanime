//! Dual-lane bounded per-peer queues (Layer 4 slow-follower isolation).
//!
//! - **Control lane** is strictly prioritized ahead of bulk **Data lane** frames
//!   so heartbeats, PreVote/Vote, `TakeoverHandoff`, `CtrlRepair`, and fail-slow
//!   `ShadowProbe` messages are never head-of-line blocked behind 2 MiB WAL payloads.
//! - When a slow follower's **Data lane** exceeds `max_data_msgs` or `max_data_bytes`,
//!   new data frames drop non-blockingly and return `EnqueueOutcome::DroppedSlowPeer`
//!   so the caller feeds `Input::PeerUnreachable { peer }` back into `unanime-kernel`
//!   without ever backpressuring the leader or healthy AZ.

use std::collections::{BTreeMap, VecDeque};

use unanime_kernel::NodeId;

use crate::codec::{Lane, WireEnvelope, WirePayload};

/// Capacity limits for each peer's dual-lane egress queues.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LaneLimits {
    /// Maximum queued priority control frames per peer.
    pub max_control_msgs: usize,
    /// Maximum queued bulk data frames per peer.
    pub max_data_msgs: usize,
    /// Maximum queued bulk data payload bytes per peer (soft floor allows 1 frame when empty).
    pub max_data_bytes: usize,
}

impl Default for LaneLimits {
    fn default() -> Self {
        Self {
            max_control_msgs: 256,
            max_data_msgs: 64,
            max_data_bytes: 16 * 1024 * 1024,
        }
    }
}

/// Result of attempting to enqueue a frame into a peer's bounded lane.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EnqueueOutcome {
    /// Frame queued cleanly.
    Queued,
    /// Peer's data queue is saturated: frame dropped non-blockingly; caller should
    /// feed `Input::PeerUnreachable { peer }` into `unanime-kernel`.
    DroppedSlowPeer {
        /// Peer whose data queue saturated.
        peer: NodeId,
    },
    /// Control queue overflowed (oldest stale control frame evicted to preserve liveness).
    ControlEvictedOldest,
}

#[derive(Default)]
struct PeerQueues {
    control: VecDeque<WireEnvelope>,
    data: VecDeque<(WireEnvelope, usize)>,
    data_bytes: usize,
    dropped_data_count: u64,
    evicted_control_count: u64,
}

/// Manages dual-lane bounded egress queues across all peers.
pub struct DualLanePeerRouter {
    limits: LaneLimits,
    peers: BTreeMap<NodeId, PeerQueues>,
}

impl DualLanePeerRouter {
    /// Creates an empty router with `limits`.
    pub fn new(limits: LaneLimits) -> Self {
        Self {
            limits,
            peers: BTreeMap::new(),
        }
    }

    /// Enqueues `env` into `env.to`'s Control or Data lane without ever blocking.
    pub fn enqueue(&mut self, env: WireEnvelope) -> EnqueueOutcome {
        let peer_id = env.to;
        let q = self.peers.entry(peer_id).or_default();
        match env.lane {
            Lane::Control => {
                if self.limits.max_control_msgs == 0 {
                    q.evicted_control_count = q.evicted_control_count.saturating_add(1);
                    return EnqueueOutcome::ControlEvictedOldest;
                }
                let evicted = if q.control.len() == self.limits.max_control_msgs {
                    let _ = q.control.pop_front();
                    q.evicted_control_count = q.evicted_control_count.saturating_add(1);
                    true
                } else {
                    false
                };
                q.control.push_back(env);
                if evicted {
                    EnqueueOutcome::ControlEvictedOldest
                } else {
                    EnqueueOutcome::Queued
                }
            }
            Lane::Data => {
                let body_len = envelope_body_len(&env);
                let count_ok = q.data.len() < self.limits.max_data_msgs;
                // Soft byte floor: allow 1 frame up to max_frame when queue is empty!
                let bytes_ok = q.data_bytes == 0
                    || q.data_bytes.saturating_add(body_len) <= self.limits.max_data_bytes;
                if !count_ok || !bytes_ok {
                    q.dropped_data_count = q.dropped_data_count.saturating_add(1);
                    return EnqueueOutcome::DroppedSlowPeer { peer: peer_id };
                }
                q.data_bytes = q.data_bytes.saturating_add(body_len);
                q.data.push_back((env, body_len));
                EnqueueOutcome::Queued
            }
        }
    }

    /// Pops the next priority Control frame for `peer` (if any).
    pub fn pop_control(&mut self, peer: NodeId) -> Option<WireEnvelope> {
        self.peers.get_mut(&peer)?.control.pop_front()
    }

    /// Pops the next bulk Data frame for `peer` (if any).
    pub fn pop_data(&mut self, peer: NodeId) -> Option<WireEnvelope> {
        let q = self.peers.get_mut(&peer)?;
        let (data, len) = q.data.pop_front()?;
        q.data_bytes = q.data_bytes.saturating_sub(len);
        Some(data)
    }

    /// Pops the next outbound frame for `peer`, strictly prioritizing Control over Data.
    pub fn pop_next(&mut self, peer: NodeId) -> Option<WireEnvelope> {
        if let Some(ctrl) = self.pop_control(peer) {
            return Some(ctrl);
        }
        self.pop_data(peer)
    }

    /// Returns all peer IDs that have ever been registered in the router.
    pub fn peer_ids(&self) -> Vec<NodeId> {
        self.peers.keys().copied().collect()
    }

    /// Clears ALL pending Control and Data queues across every peer (e.g. on RemovalLatch close).
    pub fn clear_all(&mut self) {
        self.peers.clear();
    }

    /// Returns `(control_len, data_len, data_bytes, dropped_data_count)` for `peer`.
    pub fn peer_stats(&self, peer: NodeId) -> (usize, usize, usize, u64) {
        self.peers.get(&peer).map_or((0, 0, 0, 0), |q| {
            (
                q.control.len(),
                q.data.len(),
                q.data_bytes,
                q.dropped_data_count,
            )
        })
    }

    /// Returns cumulative count of oldest control frames evicted for `peer`
    /// due to `LaneLimits::max_control_msgs` overflow.
    pub fn control_evicted_count(&self, peer: NodeId) -> u64 {
        self.peers.get(&peer).map_or(0, |q| q.evicted_control_count)
    }

    /// Clears a peer's bulk data queue (e.g., on disconnect/reconnect before Probe recovery).
    pub fn clear_peer_data(&mut self, peer: NodeId) {
        if let Some(q) = self.peers.get_mut(&peer) {
            q.data.clear();
            q.data_bytes = 0;
        }
    }
}

fn envelope_body_len(env: &WireEnvelope) -> usize {
    match &env.payload {
        WirePayload::Consensus { body, .. } => body.len(),
        WirePayload::ShadowProbe { .. } | WirePayload::ShadowProbeAck { .. } => 32,
    }
}
