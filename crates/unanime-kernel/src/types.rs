//! Core fixed-size, zero-allocation value types for `unanime-kernel`.
//!
//! Designed strictly inside the Rust subset verified simultaneously by
//! Verus, Aeneas/Lean 4, Kani CBMC, and Stateright:
//! - `#![no_std]`, `#![forbid(unsafe_code)]`, zero heap allocation
//! - Plain integer/struct/enum types, deterministic ordering, no floats, no `HashMap`

/// Maximum replicas supported in a single consensus group (covers 3-AZ and 5/7-node configs,
/// including joint-consensus transition headroom).
pub const MAX_PEERS: usize = 7;

/// Fixed hot log window retained in the kernel (uncommitted + recent tail).
/// Committed entries older than this window live in durable WAL / snapshots.
pub const MAX_LOG_WINDOW: usize = 64;

/// Slots reserved at the top of [`MAX_LOG_WINDOW`] for control entries
/// (`LeaveJoint`, `EndLease`) and a new leader's first current-term entry
/// after a restart or election.
pub const LOG_WINDOW_CONTROL_HEADROOM: usize = 8;

const _: () =
    assert!(LOG_WINDOW_CONTROL_HEADROOM > 0 && LOG_WINDOW_CONTROL_HEADROOM < MAX_LOG_WINDOW);

/// Maximum distinct limbo keys tracked during LeaseGuard Mode A inherited-lease handover.
pub const MAX_LIMBO_KEYS: usize = 64;

/// Maximum dedup records retained in the kernel's deterministic client-session ring.
pub const MAX_DEDUP_ENTRIES: usize = 64;

/// Maximum outbound effects produced by a single `step()` call.
pub const MAX_STEP_EFFECTS: usize = 32;

/// Maximum outbound messages held waiting for a single `PersistAck` barrier.
pub const MAX_PENDING_SENDS: usize = 16;

/// Maximum WAL writes deferred while awaiting `PersistAck(HardState)` (`SPEC.md:89-90`, Bug 19).
pub const MAX_PENDING_WAL: usize = 16;

/// 1-based replica identifier (`0` is reserved for `None`).
pub type NodeId = u16;

/// Monotonic consensus term (`0` = uninitialized).
pub type Term = u64;

/// 1-based log index (`0` = empty / before slot 1).
pub type LogIndex = u64;

/// Monotonic persistence barrier identifier correlating `Effect::Persist*` with `Input::PersistAck`.
pub type PersistId = u64;

/// Logical key identifier for LeaseGuard limbo-region conflict checking.
pub type KeyId = u64;

/// Retry-invariant client session identifier (closes Bodega Bug #2 & Holt Q2).
pub type ClientId = u64;

/// Per-client monotonic command sequence number.
pub type SeqNo = u64;

/// 128-bit cryptographic/CRC hash anchor (entry digest & hash-chain parent link).
pub type Digest = u128;

/// Bounded-uncertainty timestamp interval (`[earliest, latest]` containing true time).
/// In Mode B (local monotonic timer), `earliest == latest == monotonic_ticks`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct ClockInterval {
    /// Lower bound on true time (ticks/microseconds).
    pub earliest: u64,
    /// Upper bound on true time (ticks/microseconds).
    pub latest: u64,
}

impl ClockInterval {
    /// Constructs a point monotonic timestamp (Mode B or exact virtual time).
    #[inline]
    pub const fn exact(t: u64) -> Self {
        Self {
            earliest: t,
            latest: t,
        }
    }

    /// Constructs a bounded-uncertainty interval, normalizing `latest >= earliest`.
    #[inline]
    pub const fn bounded(earliest: u64, latest: u64) -> Self {
        if latest < earliest {
            Self {
                earliest,
                latest: earliest,
            }
        } else {
            Self { earliest, latest }
        }
    }
}

/// Clock regime governing LeaseGuard read leases.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ClockMode {
    /// Mode A: bounded-uncertainty clocks (AWS TimeSync / ClockBound).
    /// Supports 0-RTT leader reads + inherited limbo-region reads across failover.
    BoundedUncertainty,
    /// Mode B: local monotonic timers only (drift bound `drift_epsilon` over `lease_delta`).
    /// Supports 0-RTT leader reads for own-term commits only; inherited reads forbidden.
    LocalMonotonic,
}

/// Replica consensus role.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Role {
    /// Passive follower replicating from current leader.
    Follower,
    /// Running non-disruptive Pre-Vote without mutating durable term.
    PreCandidate,
    /// Running full election with durable `PersistedState { term, voted_for }`.
    Candidate,
    /// Active leader in current term.
    Leader,
    /// Non-voting state entered under CTRL when `op_head` itself is uncertain/corrupt.
    RecoveringHead,
}

impl Role {
    /// Canonical string name matching `UnanimeBase.tla`.
    #[inline]
    pub const fn as_tla_str(self) -> &'static str {
        match self {
            Self::Follower => "Follower",
            Self::PreCandidate => "PreCandidate",
            Self::Candidate => "Candidate",
            Self::Leader => "Leader",
            Self::RecoveringHead => "RecoveringHead",
        }
    }
}

/// Compact fixed-size peer set (`NodeId` 1..=MAX_PEERS mapped to bit `id - 1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct NodeSet {
    bits: u16,
}

impl NodeSet {
    /// Empty node set.
    pub const EMPTY: Self = Self { bits: 0 };

    /// Raw bitmask representation.
    #[inline]
    pub const fn raw(self) -> u16 {
        self.bits
    }

    /// Constructs a node set from a raw bitmask (masked to `MAX_PEERS` valid bits).
    #[inline]
    pub const fn from_raw(bits: u16) -> Self {
        let mask: u16 = (1u16 << MAX_PEERS) - 1;
        Self { bits: bits & mask }
    }

    /// Returns true if `id` is a valid peer id (`1..=MAX_PEERS`).
    #[inline]
    pub const fn valid_id(id: NodeId) -> bool {
        id >= 1 && (id as usize) <= MAX_PEERS
    }

    /// Inserts `id` into the set (no-op if out of range).
    #[inline]
    pub const fn insert(self, id: NodeId) -> Self {
        if Self::valid_id(id) {
            Self {
                bits: self.bits | (1u16 << (id - 1)),
            }
        } else {
            self
        }
    }

    /// Removes `id` from the set.
    #[inline]
    pub const fn remove(self, id: NodeId) -> Self {
        if Self::valid_id(id) {
            Self {
                bits: self.bits & !(1u16 << (id - 1)),
            }
        } else {
            self
        }
    }

    /// Tests membership of `id`.
    #[inline]
    pub const fn contains(self, id: NodeId) -> bool {
        if Self::valid_id(id) {
            (self.bits & (1u16 << (id - 1))) != 0
        } else {
            false
        }
    }

    /// Number of members in the set (pure bitwise popcount; zero opaque axioms for Aeneas).
    #[inline]
    pub const fn len(self) -> usize {
        let mut x = self.bits;
        let mut c = 0usize;
        let mut bit = 0usize;
        while bit < 16 {
            if (x & 1) != 0 {
                c += 1;
            }
            x >>= 1;
            bit += 1;
        }
        c
    }

    /// Returns true if the set has zero members.
    #[inline]
    pub const fn is_empty(self) -> bool {
        self.bits == 0
    }

    /// Set intersection.
    #[inline]
    pub const fn intersect(self, other: Self) -> Self {
        Self {
            bits: self.bits & other.bits,
        }
    }

    /// Set union.
    #[inline]
    pub const fn union(self, other: Self) -> Self {
        Self {
            bits: self.bits | other.bits,
        }
    }

    /// Returns true if `self` holds a strict majority of `voters`.
    #[inline]
    pub const fn is_majority_of(self, voters: Self) -> bool {
        let total = voters.len();
        if total == 0 {
            return false;
        }
        let held = self.intersect(voters).len();
        held + held > total
    }
}

/// Active membership configuration supporting Joint Consensus (`C_old,new`) + Learners.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct Membership {
    /// Primary (or outgoing during joint transition) voting set `C_old`.
    pub voters_old: NodeSet,
    /// Incoming voting set `C_new` (`EMPTY` when in simple configuration).
    pub voters_new: NodeSet,
    /// Non-voting learner replicas catching up before promotion.
    pub learners: NodeSet,
    /// Subset of learners retained through the joint configuration until `LeaveJoint`.
    pub outgoing_learners: NodeSet,
}

impl Membership {
    /// Creates a simple (non-joint) voting configuration.
    #[inline]
    pub const fn simple(voters: NodeSet) -> Self {
        Self {
            voters_old: voters,
            voters_new: NodeSet::EMPTY,
            learners: NodeSet::EMPTY,
            outgoing_learners: NodeSet::EMPTY,
        }
    }

    /// The on-disk and wire learner field packs the two seven-bit masks.
    pub const fn learner_bits(self) -> u16 {
        self.learners.raw() | (self.outgoing_learners.raw() << MAX_PEERS)
    }

    /// Decodes a configuration without changing the layout or hash of older records.
    pub const fn from_bits(voters_old: u16, voters_new: u16, learners: u16) -> Self {
        let voters_new = NodeSet::from_raw(voters_new);
        let all_learners = NodeSet::from_raw(learners);
        let outgoing_learners = if voters_new.is_empty() {
            NodeSet::EMPTY
        } else {
            NodeSet::from_raw(learners >> MAX_PEERS).intersect(all_learners)
        };
        Self {
            voters_old: NodeSet::from_raw(voters_old),
            voters_new,
            learners: all_learners,
            outgoing_learners,
        }
    }

    /// Final configuration after the current joint transition commits.
    pub const fn leave_joint(self) -> Self {
        Self {
            voters_old: self.voters_new,
            voters_new: NodeSet::EMPTY,
            learners: NodeSet::from_raw(self.learners.raw() & !self.outgoing_learners.raw()),
            outgoing_learners: NodeSet::EMPTY,
        }
    }

    /// Returns true if currently in a Joint Consensus transition (`C_old,new`).
    #[inline]
    pub const fn is_joint(self) -> bool {
        !self.voters_new.is_empty()
    }

    /// All voting replicas (`C_old \cup C_new`).
    #[inline]
    pub const fn all_voters(self) -> NodeSet {
        self.voters_old.union(self.voters_new)
    }

    /// All known members (`voters \cup learners`).
    #[inline]
    pub const fn all_members(self) -> NodeSet {
        self.all_voters().union(self.learners)
    }

    /// Returns true iff `set` is a valid quorum of this configuration:
    /// majority of `C_old`, and if joint, ALSO majority of `C_new`.
    #[inline]
    pub const fn is_quorum(self, set: NodeSet) -> bool {
        if self.voters_new.is_empty() {
            set.is_majority_of(self.voters_old)
        } else {
            set.is_majority_of(self.voters_old) && set.is_majority_of(self.voters_new)
        }
    }

    /// CTRL uncommitted-corruption negative-ack quorum (`n - quorum_rep + 1`).
    /// For `n = 3`: `quorum_rep = 2`, `nack_quorum = 2`.
    #[inline]
    pub const fn nack_quorum_size(self) -> usize {
        let n = self.voters_old.len();
        if n == 0 {
            return 0;
        }
        let q_rep = (n / 2) + 1;
        n.saturating_sub(q_rep).saturating_add(1)
    }

    /// Returns true iff `nack_peers` contains a CTRL negative-ack quorum of
    /// `voters_old`, and if in Joint Consensus (`C_old,new`), ALSO of `voters_new`.
    /// Every peer counted is strictly intersected with its voting set (`P0-3`).
    #[allow(clippy::needless_bool)]
    #[inline]
    pub const fn is_nack_quorum(self, nack_peers: NodeSet) -> bool {
        let old_n = self.voters_old.len();
        if old_n == 0 {
            return false;
        }
        let old_req = old_n.saturating_sub((old_n / 2) + 1).saturating_add(1);
        if nack_peers.intersect(self.voters_old).len() < old_req {
            return false;
        }
        if self.voters_new.is_empty() {
            true
        } else {
            let new_n = self.voters_new.len();
            let new_req = new_n.saturating_sub((new_n / 2) + 1).saturating_add(1);
            if nack_peers.intersect(self.voters_new).len() >= new_req {
                true
            } else {
                false
            }
        }
    }
}

/// Entry kind carried in the consensus log.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EntryKind {
    /// Application data payload (identified externally by `payload_digest` & `key_hint`).
    Data,
    /// Leader initial no-op or idle LeaseGuard renewal.
    NoOp,
    /// Planned handover lease termination (`LeaseGuard` §5.1).
    EndLease,
    /// Joint Consensus entry (`C_old -> (C_old, C_new)`).
    EnterJoint(Membership),
    /// Leave Joint Consensus (`(C_old, C_new) -> C_new`, exempt from uncommitted drop).
    LeaveJoint(Membership),
}

/// Fixed-size log entry metadata tracked inside `unanime-kernel`.
/// Bulk payload bytes stay zero-copy in `unanime-core` / `unanime-storage`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct EntryMeta {
    /// 1-based log index.
    pub index: LogIndex,
    /// Term in which this entry was proposed.
    pub term: Term,
    /// Hash-chain link to predecessor (`entry[i-1].entry_hash` or `snapshot_anchor.entry_hash`).
    pub parent_hash: Digest,
    /// Entry hash covering `(index, term, parent_hash, payload_digest, ts, client_id, seq_no)`.
    pub entry_hash: Digest,
    /// External payload digest (bulk frame CRC/BLAKE3).
    pub payload_digest: Digest,
    /// Payload size in bytes (for Layer 1/2 flow-control accounting).
    pub payload_bytes: u32,
    /// LeaseGuard timestamp interval captured at proposal time.
    pub ts: ClockInterval,
    /// Optional key hint for LeaseGuard Mode A limbo-region conflict checking (`0` = none/all).
    pub key_hint: KeyId,
    /// Retry-invariant client session id (`0` = control entry).
    pub client_id: ClientId,
    /// Retry-invariant client sequence number.
    pub seq_no: SeqNo,
    /// Entry kind (data, no-op, end-lease, or membership change).
    pub kind: EntryKind,
}

impl EntryMeta {
    /// Empty placeholder entry used to initialize fixed arrays.
    pub const ZERO: Self = Self {
        index: 0,
        term: 0,
        parent_hash: 0,
        entry_hash: 0,
        payload_digest: 0,
        payload_bytes: 0,
        ts: ClockInterval::exact(0),
        key_hint: 0,
        client_id: 0,
        seq_no: 0,
        kind: EntryKind::NoOp,
    };

    /// Deterministic non-cryptographic mixing hash for kernel hash-chain integrity
    /// (`entry_hash = mix(index, term, parent_hash, payload_digest, ts, client_id, seq_no)`).
    /// Storage adapters additionally verify full CRC32C/BLAKE3 over payload bytes.
    pub const fn compute_hash(
        index: LogIndex,
        term: Term,
        parent_hash: Digest,
        payload_digest: Digest,
        ts: ClockInterval,
        client_id: ClientId,
        seq_no: SeqNo,
    ) -> Digest {
        let mut h: u128 = 0x6c62_272e_07bb_0142_62b8_2175_6295_c58d;
        h = mix128(h ^ (index as u128));
        h = mix128(h ^ (term as u128));
        h = mix128(h ^ parent_hash);
        h = mix128(h ^ payload_digest);
        h = mix128(h ^ (ts.earliest as u128));
        h = mix128(h ^ (ts.latest as u128));
        h = mix128(h ^ (client_id as u128));
        h = mix128(h ^ (seq_no as u128));
        h
    }

    /// Full metadata hash covering `compute_hash` PLUS `payload_bytes`, `key_hint`, and `kind`
    /// (`D-40`: distinguishes `NoOp`, `EndLease`, `EnterJoint`, `LeaveJoint`, and `Data` entries).
    #[allow(clippy::too_many_arguments)]
    pub const fn compute_full_hash(
        index: LogIndex,
        term: Term,
        parent_hash: Digest,
        payload_digest: Digest,
        payload_bytes: u32,
        ts: ClockInterval,
        key_hint: KeyId,
        client_id: ClientId,
        seq_no: SeqNo,
        kind: EntryKind,
    ) -> Digest {
        let mut h = Self::compute_hash(
            index,
            term,
            parent_hash,
            payload_digest,
            ts,
            client_id,
            seq_no,
        );
        h = mix128(h ^ (payload_bytes as u128));
        h = mix128(h ^ (key_hint as u128));
        let (kind_tag, old_bits, new_bits, lrn_bits) = match kind {
            EntryKind::Data => (1u128, 0u16, 0u16, 0u16),
            EntryKind::NoOp => (2u128, 0u16, 0u16, 0u16),
            EntryKind::EndLease => (3u128, 0u16, 0u16, 0u16),
            EntryKind::EnterJoint(m) => (
                4u128,
                m.voters_old.raw(),
                m.voters_new.raw(),
                m.learner_bits(),
            ),
            EntryKind::LeaveJoint(m) => (
                5u128,
                m.voters_old.raw(),
                m.voters_new.raw(),
                m.learner_bits(),
            ),
        };
        h = mix128(h ^ kind_tag);
        let cfg_bits = ((old_bits as u128) << 32) | ((new_bits as u128) << 16) | (lrn_bits as u128);
        mix128(h ^ cfg_bits)
    }
}

#[inline]
const fn mix128(mut x: u128) -> u128 {
    x ^= x >> 61;
    x = x.wrapping_mul(0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c835);
    x ^= x >> 57;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9_94d0_49bb_1331_11eb);
    x ^ (x >> 63)
}

/// Single entry in the deterministic client-session deduplication ring.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DedupEntry {
    /// Client session identifier (`0` = empty).
    pub client_id: ClientId,
    /// Monotonic client sequence number.
    pub seq_no: SeqNo,
    /// Log index where this command was first applied.
    pub applied_index: LogIndex,
}

impl DedupEntry {
    /// Empty slot sentinel.
    pub const ZERO: Self = Self {
        client_id: 0,
        seq_no: 0,
        applied_index: 0,
    };
}

/// Deterministic fixed-size client-session deduplication ring (closes Bodega Bug #2, Holt Q2, Bug 6).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DedupRing {
    entries: [DedupEntry; MAX_DEDUP_ENTRIES],
    len: usize,
    cursor: usize,
}

impl DedupRing {
    /// Empty dedup table.
    pub const fn new() -> Self {
        Self {
            entries: [DedupEntry::ZERO; MAX_DEDUP_ENTRIES],
            len: 0,
            cursor: 0,
        }
    }

    /// Number of active entries currently stored (`0..=MAX_DEDUP_ENTRIES`).
    #[inline]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns true if the dedup ring holds zero entries.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Next write cursor (`0..MAX_DEDUP_ENTRIES`).
    #[inline]
    pub const fn cursor(&self) -> usize {
        self.cursor
    }

    /// Full backing entry array (active entries live in `0..self.len()`).
    #[inline]
    pub const fn entries(&self) -> &[DedupEntry; MAX_DEDUP_ENTRIES] {
        &self.entries
    }

    /// Indexed access into active entries (`0..self.len()`).
    #[inline]
    pub const fn get(&self, idx: usize) -> Option<DedupEntry> {
        if idx < self.len {
            Some(self.entries[idx])
        } else {
            None
        }
    }

    /// Reconstructs a canonical `DedupRing` from wire/storage fields, rejecting invalid bounds
    /// (`len > MAX_DEDUP_ENTRIES`, `cursor >= MAX_DEDUP_ENTRIES`, or `len < MAX_DEDUP_ENTRIES && cursor != len`).
    pub const fn from_parts(
        mut entries: [DedupEntry; MAX_DEDUP_ENTRIES],
        len: usize,
        cursor: usize,
    ) -> Option<Self> {
        if len > MAX_DEDUP_ENTRIES || cursor >= MAX_DEDUP_ENTRIES {
            return None;
        }
        if len < MAX_DEDUP_ENTRIES && cursor != len {
            return None;
        }
        let mut i = len;
        while i < MAX_DEDUP_ENTRIES {
            entries[i] = DedupEntry::ZERO;
            i += 1;
        }
        Some(Self {
            entries,
            len,
            cursor,
        })
    }

    /// Returns `Some(applied_index)` if `(client_id, seq_no)` was already applied.
    pub fn lookup(&self, client_id: ClientId, seq_no: SeqNo) -> Option<LogIndex> {
        if client_id == 0 {
            return None;
        }
        let mut i = 0;
        while i < self.len {
            let e = self.entries[i];
            if e.client_id == client_id && e.seq_no == seq_no {
                return Some(e.applied_index);
            }
            i += 1;
        }
        None
    }

    /// Records `(client_id, seq_no) -> applied_index` deterministically.
    pub fn record(&mut self, client_id: ClientId, seq_no: SeqNo, applied_index: LogIndex) {
        if client_id == 0 {
            return;
        }
        if self.lookup(client_id, seq_no).is_some() {
            return;
        }
        self.entries[self.cursor] = DedupEntry {
            client_id,
            seq_no,
            applied_index,
        };
        self.cursor = (self.cursor + 1) % MAX_DEDUP_ENTRIES;
        if self.len < MAX_DEDUP_ENTRIES {
            self.len += 1;
        }
    }

    /// Builds a chronological snapshot of all entries with `applied_index <= upto_index`.
    pub fn snapshot_upto(&self, upto_index: LogIndex) -> Self {
        let mut out = Self::new();
        let start = if self.len == MAX_DEDUP_ENTRIES {
            self.cursor
        } else {
            0
        };
        let mut i = 0;
        while i < self.len {
            let idx = (start + i) % MAX_DEDUP_ENTRIES;
            let e = self.entries[idx];
            if e.client_id != 0 && e.applied_index <= upto_index {
                out.record(e.client_id, e.seq_no, e.applied_index);
            }
            i += 1;
        }
        out
    }
}

impl Default for DedupRing {
    fn default() -> Self {
        Self::new()
    }
}

/// Durable snapshot & hash-chain anchor (TigerBeetle PR #1951 + LeaseGuard §3.2 + Bug 6 dedup).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct SnapshotAnchor {
    /// Highest log index included in the snapshot (`0` if none).
    pub index: LogIndex,
    /// Term of the entry at `index`.
    pub term: Term,
    /// Committed entry hash at `index` (must equal `entry[index + 1].parent_hash`!).
    pub entry_hash: Digest,
    /// Parent hash of the entry at `index`.
    pub parent_hash: Digest,
    /// Deterministic state-machine checksum at `index`.
    pub state_checksum: Digest,
    /// Timestamp interval of the entry at `index`.
    pub last_included_ts: ClockInterval,
    /// Maximum `ts.latest` over ALL entries compacted up through `index`.
    pub max_compacted_ts_latest: u64,
    /// Membership active at `index`.
    pub membership: Membership,
    /// Deterministic client-session dedup ring at `index` (Bug 6).
    pub dedup_ring: DedupRing,
}

/// Result of authorizing a 0-RTT linearizable read (`LeaseGuard`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReadAuth {
    /// Authorized for immediate 0-RTT local read at `read_index`.
    LocalImmediate {
        /// Exact committed index to serve the read against.
        read_index: LogIndex,
    },
    /// Mode A inherited lease is active, but `key` was modified in the limbo region
    /// `(commit_index, last_prior_term_index]`; caller must wait or fall back to ReadIndex.
    LimboBlocked {
        /// Current leader term waiting for its first own-term commit.
        wait_term: Term,
    },
    /// No active read lease; caller should fall back to 1-RTT quorum ReadIndex.
    NoLease,
}

/// Static protocol configuration for a single `unanime-kernel` replica.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct KernelConfig {
    /// Local replica ID (`1..=MAX_PEERS`).
    pub self_id: NodeId,
    /// Clock regime (Mode A bounded-uncertainty vs Mode B local monotonic).
    pub clock_mode: ClockMode,
    /// Leader lease duration `Delta` (in clock ticks).
    pub lease_delta: u64,
    /// Maximum clock drift `epsilon` over `lease_delta` (used in Mode B).
    pub drift_epsilon: u64,
    /// Base failure-detection silence window `T_detect` (in clock ticks).
    pub detect_ticks: u64,
    /// Deterministic rank stagger `Delta_rank` (2-3x RTT, << `detect_ticks`).
    pub rank_stagger_ticks: u64,
    /// Maximum uncommitted payload bytes admitted on leader (2-of-3 quorum-paced).
    pub max_uncommitted_bytes: u64,
    /// Maximum in-flight entries per follower (Layer 1 count bound).
    pub max_inflight_msgs: u16,
    /// Maximum in-flight payload bytes per follower (Layer 1 soft byte bound).
    pub max_inflight_bytes: u64,
    /// Whether CockroachDB-style `LivenessProvider` fortification is active (V2).
    pub liveness_fabric_enabled: bool,
}

/// Reaching negative-control mutant switches (ONLY compiled under `--features fault-injection`).
#[cfg(feature = "fault-injection")]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct FaultMutants {
    /// Holt #1 / `etcd#551`: emit `RequestVote` before `PersistHardState` completes.
    pub unsynced_vote: bool,
    /// Holt #2 / `etcd#22442`: truncate WAL at `idx > snap.index` instead of `idx <= snap.index`.
    pub stale_snapshot_keep_tail: bool,
    /// Holt #3 / `etcd#12359`: allow direct `Voter -> None` removal bypassing Joint Consensus.
    pub allow_direct_voter_removal: bool,
    /// Holt #4 / `etcd#533`: allow singleton 0-RTT read before committing a current-term entry.
    pub singleton_read_before_commit: bool,
    /// LeaseGuard NC3: skip prior-term commit deferral `Delta`.
    pub skip_lease_commit_deferral: bool,
    /// LeaseGuard NC4: ignore limbo region during inherited lease reads.
    pub ignore_limbo_region: bool,
    /// CTRL NC2: naively truncate corrupt uncommitted tail instead of marking `.faulty`.
    pub truncate_corrupt_tail: bool,
    /// Forward-before-sync NC6 (`etcd#12257`): leader counts unsynced entry toward quorum.
    pub self_count_before_sync: bool,
    /// Raft Fig. 2 Rule 3 (caught by our own Phase-0 TLC!): truncate suffix on matching duplicate Append.
    pub truncate_on_matching_append: bool,
    /// Holt #5 / Bodega Bug #2: disable client `(client_id, seq_no)` deduplication.
    pub disable_client_dedup: bool,
    /// Holt #6 / `KAFKA-15489`: disable leader `CheckQuorum` step-down.
    pub disable_check_quorum: bool,
}
