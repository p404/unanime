//! Deterministic SplitMix64 PRNG and TigerBeetle-style Swarm configuration
//! for `unanime-sim`.

/// Deterministic 64-bit SplitMix64 PRNG (zero external dependencies, 100% seed-replayable).
#[derive(Clone, Copy, Debug)]
pub struct SimRng {
    state: u64,
}

impl SimRng {
    /// Creates a new PRNG seeded with `seed`.
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    /// Next pseudorandom `u64`.
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// Uniform random `u64` in `[0, upper)` (returns `0` if `upper == 0`).
    pub fn gen_range(&mut self, upper: u64) -> u64 {
        if upper == 0 {
            return 0;
        }
        self.next_u64() % upper
    }

    /// Returns `true` with probability `pct / 100`.
    pub fn chance_pct(&mut self, pct: u8) -> bool {
        if pct == 0 {
            return false;
        }
        if pct >= 100 {
            return true;
        }
        self.gen_range(100) < (pct as u64)
    }
}

/// Per-seed Swarm configuration toggling individual ConsenStress / disk / clock fault classes
/// independently ON or OFF so constant crashes don't mask deep multi-fault bugs.
#[derive(Clone, Copy, Debug)]
pub struct SwarmConfig {
    /// Probability (%) of dropping a network message.
    pub net_drop_pct: u8,
    /// Probability (%) of duplicating a network message (tests Raft Fig. 2 Rule 3!).
    pub net_dup_pct: u8,
    /// Maximum network delivery delay (ticks).
    pub max_net_delay: u64,
    /// Maximum async WAL/superblock `PersistAck` delay (ticks).
    pub max_disk_delay: u64,
    /// Probability (%) of injecting a node crash-restart on a tick.
    pub crash_pct: u8,
    /// Probability (%) of injecting a CTRL corrupt disk slot (bounded by `max_corruptions`).
    pub corrupt_disk_pct: u8,
    /// Total corrupt-disk fault budget for the run (keep `<= f` for liveness).
    pub max_corruptions: u32,
    /// Maximum bounded clock uncertainty half-width (Mode A).
    pub clock_uncertainty: u64,
    /// Whether to inject temporary network partitions during chaos phase.
    pub enable_partitions: bool,
    /// Whether to inject slow-disk stalls on a single replica.
    pub enable_slow_disk: bool,
}

impl SwarmConfig {
    /// Generates a deterministic Swarm fault profile from `rng`, explicitly turning
    /// subsets of faults completely OFF on many seeds.
    pub fn random_swarm(rng: &mut SimRng) -> Self {
        let net_drop_pct = if rng.chance_pct(35) {
            0
        } else {
            (1 + rng.gen_range(15)) as u8
        };
        let net_dup_pct = if rng.chance_pct(30) {
            0
        } else {
            (2 + rng.gen_range(18)) as u8
        };
        let crash_pct = if rng.chance_pct(40) {
            0
        } else {
            (1 + rng.gen_range(4)) as u8
        };
        let corrupt_disk_pct = if rng.chance_pct(40) { 0 } else { 2 };
        Self {
            net_drop_pct,
            net_dup_pct,
            max_net_delay: 1 + rng.gen_range(8),
            max_disk_delay: 1 + rng.gen_range(10),
            crash_pct,
            corrupt_disk_pct,
            max_corruptions: if corrupt_disk_pct > 0 { 1 } else { 0 },
            clock_uncertainty: rng.gen_range(3),
            enable_partitions: rng.chance_pct(50),
            enable_slow_disk: rng.chance_pct(50),
        }
    }

    /// Clean low-jitter 3-AZ profile (baseline smoke).
    pub const fn calm_3az() -> Self {
        Self {
            net_drop_pct: 0,
            net_dup_pct: 5,
            max_net_delay: 3,
            max_disk_delay: 4,
            crash_pct: 0,
            corrupt_disk_pct: 0,
            max_corruptions: 0,
            clock_uncertainty: 1,
            enable_partitions: false,
            enable_slow_disk: false,
        }
    }
}
