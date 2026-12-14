//! Follower-side detection of a slow leader in a three-replica cluster.
//!
//! The host supplies write latency measurements and probes the other follower.
//! [`FailSlowCanary`] compares the 90th percentile of each sample set in ten
//! 50 ms buckets. A probe measures network round-trip time plus the slower
//! of the two followers' local disk syncs.
//!
//! A follower can recommend a leadership change only if its peer has replied
//! recently, its own commit index is close enough to the latest observed
//! commit, and the cooldown has expired. The kernel handles the election.

use unanime_kernel::LogIndex;

/// Number of trailing 50 ms time buckets (500 ms total window).
pub const CANARY_BUCKETS: usize = 10;

/// Duration of each time bucket in milliseconds.
pub const CANARY_BUCKET_MS: u64 = 50;

/// Thresholds for detecting a slow leader and limiting repeated elections.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FailSlowConfig {
    /// Minimum number of buckets above the relative latency threshold (default 6).
    pub min_slow_buckets: usize,
    /// Leader latency above which a stall can count as severe (default 250,000 µs).
    pub severe_real_us: u64,
    /// Probe latency must be below this limit for a severe stall (default 20,000 µs).
    pub healthy_shadow_max_us: u64,
    /// Minimum number of severe stalls in distinct buckets (default 2).
    pub min_severe_buckets: usize,
    /// Minimum margin above `1.5 * shadow_p90` (default 5,000 µs).
    pub base_margin_us: u64,
    /// Expected batch amortization time in microseconds (`margin = max(base, 2 * batch)`).
    pub batch_amortization_us: u64,
    /// Maximum age of the latest probe reply (default 100 ms).
    pub max_peer_silence_ms: u64,
    /// Maximum allowed lag behind the leader or the other follower (default 4 entries).
    pub max_lag_entries: u64,
    /// Initial rotation cooldown in milliseconds (default 10_000 ms = 10 s).
    pub initial_cooldown_ms: u64,
    /// Maximum exponential backoff cooldown in milliseconds (default 60_000 ms = 60 s).
    pub max_cooldown_ms: u64,
}

impl Default for FailSlowConfig {
    fn default() -> Self {
        Self {
            min_slow_buckets: 6,
            severe_real_us: 250_000,
            healthy_shadow_max_us: 20_000,
            min_severe_buckets: 2,
            base_margin_us: 5_000,
            batch_amortization_us: 2_000,
            max_peer_silence_ms: 100,
            max_lag_entries: 4,
            initial_cooldown_ms: 10_000,
            max_cooldown_ms: 60_000,
        }
    }
}

/// Reason a fail-slow rotation was recommended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FailSlowReason {
    /// Enough buckets exceeded the relative threshold of `1.5 * shadow_p90 + margin`.
    SustainedGradedSlowdown { slow_buckets: usize },
    /// Leader latency exceeded the severe threshold while probe latency stayed low.
    SevereLeaderStall { severe_buckets: usize },
}

/// Decision returned by `FailSlowCanary::evaluate`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CanaryDecision {
    /// Leader appears healthy (or evidence insufficient).
    Healthy,
    /// A recent peer reply is missing or this follower is too far behind.
    SuppressedQuorumGuard,
    /// The cooldown after a leader change or rotation request is still active.
    SuppressedCooldown { until_ms: u64 },
    /// Recommend that the kernel start a new election.
    RotateLeader(FailSlowReason),
}

#[derive(Clone, Debug, Default)]
struct TimeBucket {
    bucket_id: u64,
    real_us: Vec<u64>,
    shadow_us: Vec<u64>,
}

impl TimeBucket {
    fn reset_if_needed(&mut self, bucket_id: u64) {
        if self.bucket_id != bucket_id {
            self.bucket_id = bucket_id;
            self.real_us.clear();
            self.shadow_us.clear();
        }
    }

    fn p90(samples: &[u64]) -> Option<u64> {
        if samples.is_empty() {
            return None;
        }
        let mut sorted = samples.to_vec();
        sorted.sort_unstable();
        let idx = ((sorted.len() * 9).saturating_sub(1)) / 10;
        sorted.get(idx).copied()
    }
}

/// Compares leader write latency with independent probes between followers.
#[derive(Clone, Debug)]
pub struct FailSlowCanary {
    cfg: FailSlowConfig,
    buckets: Vec<TimeBucket>,
    last_peer_ack_ms: Option<u64>,
    last_peer_commit_index: LogIndex,
    cooldown_until_ms: u64,
    consecutive_rotations: u32,
    last_rotation_ms: u64,
}

impl FailSlowCanary {
    /// Creates a new fail-slow canary with `cfg`.
    pub fn new(cfg: FailSlowConfig) -> Self {
        Self {
            cfg,
            buckets: vec![TimeBucket::default(); CANARY_BUCKETS],
            last_peer_ack_ms: None,
            last_peer_commit_index: 0,
            cooldown_until_ms: 0,
            consecutive_rotations: 0,
            last_rotation_ms: 0,
        }
    }

    /// Records a real leader-path write/append latency observation (in microseconds).
    pub fn record_real_latency_us(&mut self, now_ms: u64, latency_us: u64) {
        let bid = now_ms / CANARY_BUCKET_MS;
        let slot = (bid as usize) % CANARY_BUCKETS;
        if let Some(b) = self.buckets.get_mut(slot) {
            b.reset_if_needed(bid);
            b.real_us.push(latency_us);
        }
    }

    /// Records the age of a pending write as a lower bound on its latency.
    pub fn record_inflight_real_age_us(&mut self, now_ms: u64, elapsed_us: u64) {
        self.record_real_latency_us(now_ms, elapsed_us);
    }

    /// Records a probe reply and the other follower's commit index.
    /// The baseline adds the round-trip time to the slower disk sync.
    pub fn record_shadow_probe_ack(
        &mut self,
        now_ms: u64,
        local_scratch_fsync_us: u64,
        peer_scratch_fsync_us: u64,
        probe_rtt_us: u64,
        peer_commit_index: LogIndex,
    ) {
        let bid = now_ms / CANARY_BUCKET_MS;
        let slot = (bid as usize) % CANARY_BUCKETS;
        let shadow_total = local_scratch_fsync_us
            .max(peer_scratch_fsync_us)
            .saturating_add(probe_rtt_us);
        if let Some(b) = self.buckets.get_mut(slot) {
            b.reset_if_needed(bid);
            b.shadow_us.push(shadow_total);
        }
        self.last_peer_ack_ms = Some(now_ms);
        self.last_peer_commit_index = peer_commit_index;
    }

    /// Discards observations from the previous term or leader and starts a cooldown.
    pub fn on_leader_change(&mut self, now_ms: u64) {
        for b in &mut self.buckets {
            *b = TimeBucket::default();
        }
        self.last_peer_ack_ms = None;
        self.last_peer_commit_index = 0;
        let cd_until = now_ms.saturating_add(self.cfg.initial_cooldown_ms);
        if cd_until > self.cooldown_until_ms {
            self.cooldown_until_ms = cd_until;
        }
    }

    /// Evaluates the current window and starts a cooldown if rotation is recommended.
    pub fn evaluate(
        &mut self,
        now_ms: u64,
        self_commit_index: LogIndex,
        leader_commit_index: LogIndex,
    ) -> CanaryDecision {
        // Reset the backoff after two full cooldown periods without rotation.
        if self.consecutive_rotations > 0
            && now_ms.saturating_sub(self.last_rotation_ms)
                >= self.cfg.max_cooldown_ms.saturating_mul(2)
        {
            self.consecutive_rotations = 0;
        }

        if now_ms < self.cooldown_until_ms {
            return CanaryDecision::SuppressedCooldown {
                until_ms: self.cooldown_until_ms,
            };
        }

        // Use the most advanced commit index reported by either peer.
        let peer_fresh = self
            .last_peer_ack_ms
            .and_then(|t| now_ms.checked_sub(t))
            .is_some_and(|age| age <= self.cfg.max_peer_silence_ms);
        let observed_commit = leader_commit_index.max(self.last_peer_commit_index);
        let lag_ok = observed_commit.saturating_sub(self_commit_index) <= self.cfg.max_lag_entries;
        if !peer_fresh || !lag_ok {
            return CanaryDecision::SuppressedQuorumGuard;
        }

        let cur_bid = now_ms / CANARY_BUCKET_MS;
        let min_bid = cur_bid.saturating_sub((CANARY_BUCKETS as u64).saturating_sub(1));
        let margin_us = self
            .cfg
            .base_margin_us
            .max(self.cfg.batch_amortization_us.saturating_mul(2));

        let mut slow_buckets = 0usize;
        let mut severe_buckets = 0usize;

        for b in &self.buckets {
            if b.bucket_id < min_bid || b.bucket_id > cur_bid {
                continue;
            }
            if let (Some(r_p90), Some(g_p90)) =
                (TimeBucket::p90(&b.real_us), TimeBucket::p90(&b.shadow_us))
            {
                // Compute 1.5 times the probe latency using integer arithmetic.
                let rel_thresh = g_p90
                    .saturating_mul(3)
                    .saturating_div(2)
                    .saturating_add(margin_us);
                if r_p90 > rel_thresh {
                    slow_buckets += 1;
                }
                if r_p90 > self.cfg.severe_real_us && g_p90 < self.cfg.healthy_shadow_max_us {
                    severe_buckets += 1;
                }
            }
        }

        let trigger = if severe_buckets >= self.cfg.min_severe_buckets {
            Some(FailSlowReason::SevereLeaderStall { severe_buckets })
        } else if slow_buckets >= self.cfg.min_slow_buckets {
            Some(FailSlowReason::SustainedGradedSlowdown { slow_buckets })
        } else {
            None
        };

        if let Some(reason) = trigger {
            let shift = self.consecutive_rotations.min(4);
            let cd = self
                .cfg
                .initial_cooldown_ms
                .saturating_mul(1u64 << shift)
                .min(self.cfg.max_cooldown_ms);
            self.cooldown_until_ms = now_ms.saturating_add(cd);
            self.consecutive_rotations = self.consecutive_rotations.saturating_add(1);
            self.last_rotation_ms = now_ms;
            CanaryDecision::RotateLeader(reason)
        } else {
            CanaryDecision::Healthy
        }
    }
}
