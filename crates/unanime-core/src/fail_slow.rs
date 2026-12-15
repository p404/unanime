//! Safety-orthogonal fail-slow canary synthesizing **Avicenna (EuroSys '26)**
//! and **ADR (NSDI '25)** for single-region 3-AZ ($n = 3$) clusters.
//!
//! Design invariants:
//! 1. Decoupled 20–40 Hz follower-pair (`R1 <-> R2`, excluding leader `R0`) 4 KiB
//!    scratch-WAL `fdatasync` + `ShadowProbe` RTT baseline.
//! 2. 10 × 50 ms trailing time-bucketed `Tail_90` detector + in-flight *at-least*
//!    early-report for stalled leader fsyncs.
//! 3. `$n = 3$` quorum-liveness guard: refuses to rotate if `R2` was silent `> 100 ms`
//!    or `R1` lags leader commit beyond `max_lag_entries`.
//! 4. 10 s exponential cooldown (`10s -> 20s -> 40s -> 60s`) preventing ping-pong.
//! 5. Strictly **safety-orthogonal**: false triggers can ONLY propose a safe
//!    `TakeoverHandoff` / `PreVote`, never violating any consensus invariant!

use unanime_kernel::LogIndex;

/// Number of trailing 50 ms time buckets (500 ms total window).
pub const CANARY_BUCKETS: usize = 10;

/// Duration of each time bucket in milliseconds.
pub const CANARY_BUCKET_MS: u64 = 50;

/// Maximum observations retained per 50 ms time bucket (bounded ring memory & O(1) p90 sort).
pub const MAX_CANARY_BUCKET_SAMPLES: usize = 256;

/// Tuning parameters for the Avicenna/ADR fail-slow canary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FailSlowConfig {
    /// Minimum buckets out of 10 exceeding relative threshold to declare graded fail-slow (default 6).
    pub min_slow_buckets: usize,
    /// Severe absolute stall threshold in microseconds (default 250_000 us = 250 ms).
    pub severe_real_us: u64,
    /// Healthy shadow ceiling for severe-stall shortcut (default 20_000 us = 20 ms).
    pub healthy_shadow_max_us: u64,
    /// Minimum severe-stall buckets required for fast rotation (default 2 = 100 ms).
    pub min_severe_buckets: usize,
    /// Base floor margin above `1.5 * shadow_p90` in microseconds (default 5_000 us = 5 ms).
    pub base_margin_us: u64,
    /// Expected batch amortization time in microseconds (`margin = max(base, 2 * batch)`).
    pub batch_amortization_us: u64,
    /// Maximum time since follower `R2` answered a `ShadowProbe` (`n=3` quorum-liveness guard, default 100 ms).
    pub max_peer_silence_ms: u64,
    /// Maximum follower commit lag behind leader allowed to take over (default 4 entries).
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
    /// Sustained graded slowdown (`>= 6/10` buckets exceeding `1.5 * g_b + margin`).
    SustainedGradedSlowdown {
        /// Count of trailing buckets exceeding the slowdown threshold.
        slow_buckets: usize,
    },
    /// Severe leader disk/network stall (`>= 2` buckets > 250 ms while shadow < 20 ms).
    SevereLeaderStall {
        /// Count of trailing buckets exceeding the severe stall threshold.
        severe_buckets: usize,
    },
}

/// Decision returned by `FailSlowCanary::evaluate`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CanaryDecision {
    /// Leader appears healthy (or evidence insufficient).
    Healthy,
    /// Rotation suppressed by `n = 3` quorum-liveness guard (peer silent or self lagging).
    SuppressedQuorumGuard,
    /// Rotation suppressed by exponential anti-ping-pong cooldown.
    SuppressedCooldown {
        /// Monotonic timestamp (ms) when cooldown expires.
        until_ms: u64,
    },
    /// Recommend triggering a pre-vote leader rotation via `Input::TriggerCanaryRotation`.
    RotateLeader(FailSlowReason),
}

#[derive(Clone, Debug, Default)]
struct TimeBucket {
    bucket_id: u64,
    real_us: Vec<u64>,
    real_cursor: usize,
    shadow_us: Vec<u64>,
    shadow_cursor: usize,
}

impl TimeBucket {
    fn reset_if_needed(&mut self, bucket_id: u64) {
        if self.bucket_id != bucket_id {
            self.bucket_id = bucket_id;
            self.real_us.clear();
            self.real_cursor = 0;
            self.shadow_us.clear();
            self.shadow_cursor = 0;
        }
    }

    fn push_bounded(buf: &mut Vec<u64>, cursor: &mut usize, sample: u64) {
        if buf.len() < MAX_CANARY_BUCKET_SAMPLES {
            buf.push(sample);
        } else if let Some(slot) = buf.get_mut(*cursor) {
            *slot = sample;
            *cursor = (*cursor + 1) % MAX_CANARY_BUCKET_SAMPLES;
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

/// Follower-side fail-slow detector comparing real leader commit path vs.
/// decoupled follower-pair scratch-WAL + `ShadowProbe` RTT baseline.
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
            TimeBucket::push_bounded(&mut b.real_us, &mut b.real_cursor, latency_us);
        }
    }

    /// ADR *at-least* early-report: feeds elapsed age of an in-flight stalled leader request
    /// into the current bucket BEFORE the stalled RPC even returns!
    pub fn record_inflight_real_age_us(&mut self, now_ms: u64, elapsed_us: u64) {
        self.record_real_latency_us(now_ms, elapsed_us);
    }

    /// Records a decoupled follower-pair (`R1 <-> R2`) `ShadowProbeAck` sample.
    /// `shadow_total_us = local_scratch_fsync_us.max(peer_scratch_fsync_us) + probe_rtt_us`.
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
            TimeBucket::push_bounded(&mut b.shadow_us, &mut b.shadow_cursor, shadow_total);
        }
        match self.last_peer_ack_ms {
            None => {
                self.last_peer_ack_ms = Some(now_ms);
                self.last_peer_commit_index = peer_commit_index;
            }
            Some(prev_ms) if now_ms > prev_ms => {
                self.last_peer_ack_ms = Some(now_ms);
                self.last_peer_commit_index = peer_commit_index;
            }
            Some(prev_ms) if now_ms == prev_ms => {
                self.last_peer_commit_index = self.last_peer_commit_index.max(peer_commit_index);
            }
            Some(_) => {}
        }
    }

    /// Clears stale latency buckets and starts an anti-ping-pong cooldown whenever the
    /// observed leader or term changes, so samples from an older leader cannot trigger
    /// rotation against a newly elected leader.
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

    /// Invalidates cached follower-pair quorum evidence when the voting membership changes,
    /// preventing a replaced peer's prior `ShadowProbeAck` from satisfying the quorum guard.
    pub fn on_membership_change(&mut self) {
        self.last_peer_ack_ms = None;
        self.last_peer_commit_index = 0;
    }

    /// Evaluates the trailing 10 × 50 ms buckets and enforces both the `$n = 3$`
    /// quorum-liveness guard and exponential rotation cooldown.
    pub fn evaluate(
        &mut self,
        now_ms: u64,
        self_commit_index: LogIndex,
        leader_commit_index: LogIndex,
    ) -> CanaryDecision {
        // Reset exponential backoff after a sustained calm period (2× max cooldown)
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

        // Guard 1: `$n = 3$` quorum-liveness guard (other follower R2 must be reachable
        // within `max_peer_silence_ms` under monotonic time AND self lag behind both leader
        // and peer R2 commit ceilings must stay within `max_lag_entries`!)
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
                // 1.5 * g_p90 + margin_us (exact integer math: `(3 * g_p90) / 2 + margin_us`)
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

        let trigger = if self.cfg.min_severe_buckets > 0
            && self.cfg.min_severe_buckets <= CANARY_BUCKETS
            && severe_buckets >= self.cfg.min_severe_buckets
        {
            Some(FailSlowReason::SevereLeaderStall { severe_buckets })
        } else if self.cfg.min_slow_buckets > 0
            && self.cfg.min_slow_buckets <= CANARY_BUCKETS
            && slow_buckets >= self.cfg.min_slow_buckets
        {
            Some(FailSlowReason::SustainedGradedSlowdown { slow_buckets })
        } else {
            None
        };

        if let Some(reason) = trigger {
            let shift = self.consecutive_rotations.min(63);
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
