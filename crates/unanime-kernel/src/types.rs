//! Core fixed-size, zero-allocation value types for `unanime-kernel`.
//!
//! Designed strictly inside the Rust subset verified simultaneously by
//! Verus, Aeneas/Lean 4, Kani CBMC, and Stateright:
//! - `#![no_std]`, `#![forbid(unsafe_code)]`, zero heap allocation
//! - Plain integer/struct/enum types, deterministic ordering, no floats, no `HashMap`

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Maximum replicas supported in a single consensus group (covers 3-AZ and 5/7-node configs,
/// including joint-consensus transition headroom).
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub const MAX_PEERS: usize = 7;

/// Fixed hot log window retained in the kernel (uncommitted + recent tail).
/// Committed entries older than this window live in durable WAL / snapshots.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub const MAX_LOG_WINDOW: usize = 64;

/// Slots reserved at the top of [`MAX_LOG_WINDOW`] for control entries
/// (`LeaveJoint`, `EndLease`) and a new leader's first current-term entry
/// after a restart or election.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub const LOG_WINDOW_CONTROL_HEADROOM: usize = 8;

const _: () =
    assert!(LOG_WINDOW_CONTROL_HEADROOM > 0 && LOG_WINDOW_CONTROL_HEADROOM < MAX_LOG_WINDOW);

/// Maximum distinct limbo keys tracked during LeaseGuard Mode A inherited-lease handover.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub const MAX_LIMBO_KEYS: usize = 64;

/// Maximum dedup records retained in the kernel's deterministic client-session ring.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub const MAX_DEDUP_ENTRIES: usize = 64;

/// Maximum outbound effects produced by a single `step()` call.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub const MAX_STEP_EFFECTS: usize = 32;

/// Maximum outbound messages held waiting for a single `PersistAck` barrier.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub const MAX_PENDING_SENDS: usize = 16;

/// Maximum WAL writes deferred while awaiting `PersistAck(HardState)`.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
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

/// 128-bit integrity digest (entry hash-chain link and payload digest).
pub type Digest = u128;

/// Bounded-uncertainty timestamp interval (`[earliest, latest]` containing true time).
/// In Mode B (local monotonic timer), `earliest == latest == monotonic_ticks`.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
#[cfg_attr(not(verus_keep_ghost), derive(PartialOrd, Ord))]
pub struct ClockInterval {
    /// Lower bound on true time (ticks/microseconds).
    pub earliest: u64,
    /// Upper bound on true time (ticks/microseconds).
    pub latest: u64,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl ClockInterval {
    /// Constructs a point monotonic timestamp (Mode B or exact virtual time).
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures r.earliest == t && r.latest == t
    ))]
    pub const fn exact(t: u64) -> Self {
        Self {
            earliest: t,
            latest: t,
        }
    }

    /// Constructs a bounded-uncertainty interval, normalizing `latest >= earliest`.
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures r.earliest == earliest && r.latest == if latest < earliest { earliest } else { latest }
    ))]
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
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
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
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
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
    /// Returns the role name as a static string.
    #[inline]
    pub const fn as_str(self) -> &'static str {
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
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct NodeSet {
    bits: u16,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl NodeSet {
    /// Empty node set.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        ensures
            Self::EMPTY.spec_bits() == 0u16,
            Self::EMPTY == Self::spec_empty(),
    ))]
    pub const EMPTY: Self = Self { bits: 0 };

    /// Raw bitmask representation.
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures r == self.spec_bits()
    ))]
    pub const fn raw(self) -> u16 {
        self.bits
    }

    /// Constructs a node set from a raw bitmask (masked to `MAX_PEERS` valid bits).
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures r.spec_bits() == (bits & 0x7fu16)
    ))]
    pub const fn from_raw(bits: u16) -> Self {
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            assert((1u16 << 7usize) == 128u16) by (bit_vector);
        }
        let mask: u16 = (1u16 << MAX_PEERS) - 1;
        Self { bits: bits & mask }
    }

    /// Returns true if `id` is a valid peer id (`1..=MAX_PEERS`).
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures r == (1 <= id && id <= 7)
    ))]
    pub const fn valid_id(id: NodeId) -> bool {
        id >= 1 && (id as usize) <= MAX_PEERS
    }

    /// Inserts `id` into the set (no-op if out of range).
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures
            r.spec_bits() == if 1 <= id && id <= 7 { self.spec_bits() | (1u16 << ((id - 1) as u16)) } else { self.spec_bits() },
            r == self.spec_insert(id),
    ))]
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
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures r.spec_bits() == if 1 <= id && id <= 7 { self.spec_bits() & !(1u16 << ((id - 1) as u16)) } else { self.spec_bits() }
    ))]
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
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures r == self.spec_contains(id)
    ))]
    pub const fn contains(self, id: NodeId) -> bool {
        if Self::valid_id(id) {
            (self.bits & (1u16 << (id - 1))) != 0
        } else {
            false
        }
    }

    /// Number of members in the set (pure bitwise popcount; zero opaque axioms for Aeneas).
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures r as nat == self.spec_len(), r <= 16
    ))]
    pub const fn len(self) -> usize {
        let mut x = self.bits;
        let mut c = 0usize;
        let mut bit = 0usize;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                bit <= 16,
                c <= bit,
                c as nat + Self::spec_popcount_from(x, (16 - bit) as nat) == self.spec_len(),
            decreases 16 - bit,
        ))]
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
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures r == (self.spec_bits() == 0u16)
    ))]
    pub const fn is_empty(self) -> bool {
        self.bits == 0
    }

    /// Set intersection.
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures r.spec_bits() == (self.spec_bits() & other.spec_bits())
    ))]
    pub const fn intersect(self, other: Self) -> Self {
        Self {
            bits: self.bits & other.bits,
        }
    }

    /// Set union.
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures r.spec_bits() == (self.spec_bits() | other.spec_bits())
    ))]
    pub const fn union(self, other: Self) -> Self {
        Self {
            bits: self.bits | other.bits,
        }
    }

    /// Returns true if `self` holds a strict majority of `voters`.
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures r == self.spec_is_majority_of(voters)
    ))]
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
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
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

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl Membership {
    /// Creates a simple (non-joint) voting configuration.
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures
            r.voters_old == voters,
            r.voters_new.spec_bits() == 0u16,
            r.learners.spec_bits() == 0u16,
            r.outgoing_learners.spec_bits() == 0u16,
    ))]
    pub const fn simple(voters: NodeSet) -> Self {
        Self {
            voters_old: voters,
            voters_new: NodeSet::EMPTY,
            learners: NodeSet::EMPTY,
            outgoing_learners: NodeSet::EMPTY,
        }
    }

    /// The on-disk and wire learner field packs the two seven-bit masks.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures r == (self.learners.spec_bits() | (self.outgoing_learners.spec_bits() << 7u16))
    ))]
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
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures r == (self.voters_new.spec_bits() != 0u16)
    ))]
    pub const fn is_joint(self) -> bool {
        !self.voters_new.is_empty()
    }

    /// All voting replicas (`C_old \cup C_new`).
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures
            r.spec_bits() == (self.voters_old.spec_bits() | self.voters_new.spec_bits()),
            r == self.spec_all_voters(),
    ))]
    pub const fn all_voters(self) -> NodeSet {
        self.voters_old.union(self.voters_new)
    }

    /// All known members (`voters \cup learners`).
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures
            r.spec_bits() == ((self.voters_old.spec_bits() | self.voters_new.spec_bits()) | self.learners.spec_bits()),
            r == self.spec_all_members(),
    ))]
    pub const fn all_members(self) -> NodeSet {
        self.all_voters().union(self.learners)
    }

    /// Returns true iff `set` is a valid quorum of this configuration:
    /// majority of `C_old`, and if joint, ALSO majority of `C_new`.
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures r == self.spec_is_quorum(set)
    ))]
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
    /// Every peer counted is strictly intersected with its voting set.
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
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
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
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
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
    /// External payload digest (128-bit integrity digest computed by the host or storage layer).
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

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl EntryMeta {
    /// Empty placeholder entry used to initialize fixed arrays.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        ensures Self::ZERO.index == 0 && Self::ZERO.term == 0 && Self::ZERO.entry_hash == 0 && Self::ZERO.parent_hash == 0
    ))]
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
    /// Storage adapters additionally verify CRC32C and 128-bit digests over payload bytes.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec)]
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
    /// (Distinguishes `NoOp`, `EndLease`, `EnterJoint`, `LeaveJoint`, and `Data` entries.)
    #[allow(clippy::too_many_arguments)]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec)]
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
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec)]
pub(crate) const fn mix128(mut x: u128) -> u128 {
    x ^= x >> 61;
    x = x.wrapping_mul(0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c835);
    x ^= x >> 57;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9_94d0_49bb_1331_11eb);
    x ^ (x >> 63)
}

/// Single entry in the deterministic client-session deduplication ring.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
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
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
    pub const ZERO: Self = Self {
        client_id: 0,
        seq_no: 0,
        applied_index: 0,
    };
}

/// Deterministic fixed-size client-session deduplication ring (`MAX_DEDUP_ENTRIES = 64`).
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DedupRing {
    entries: [DedupEntry; MAX_DEDUP_ENTRIES],
    len: usize,
    cursor: usize,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl DedupRing {
    /// Empty dedup table.
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures r.spec_wf(), r.spec_len() == 0, r.spec_cursor() == 0
    ))]
    pub const fn new() -> Self {
        Self {
            entries: [DedupEntry::ZERO; MAX_DEDUP_ENTRIES],
            len: 0,
            cursor: 0,
        }
    }

    /// Number of active entries currently stored (`0..=MAX_DEDUP_ENTRIES`).
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures r as int == self.spec_len()
    ))]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns true if the dedup ring holds zero entries.
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures r == (self.spec_len() == 0)
    ))]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Next write cursor (`0..MAX_DEDUP_ENTRIES`).
    #[inline]
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r => ensures r as int == self.spec_cursor()
    ))]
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
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires self.spec_wf(),
    ))]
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
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                len <= i <= MAX_DEDUP_ENTRIES,
                cursor < MAX_DEDUP_ENTRIES,
            decreases MAX_DEDUP_ENTRIES - i,
        ))]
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
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires self.spec_wf(),
    ))]
    pub fn lookup(&self, client_id: ClientId, seq_no: SeqNo) -> Option<LogIndex> {
        if client_id == 0 {
            return None;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                i <= self.len,
            decreases self.len - i,
        ))]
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
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        requires old(self).spec_wf(),
        ensures final(self).spec_wf(),
    ))]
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
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
        r =>
        requires self.spec_wf(),
        ensures r.spec_wf(),
    ))]
    pub fn snapshot_upto(&self, upto_index: LogIndex) -> Self {
        let mut out = Self::new();
        let start = if self.len == MAX_DEDUP_ENTRIES {
            self.cursor
        } else {
            0
        };
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(
            invariant
                self.spec_wf(),
                out.spec_wf(),
                start < MAX_DEDUP_ENTRIES,
                i <= self.len,
            decreases self.len - i,
        ))]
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

/// Durable snapshot, hash-chain, lease, and deduplication anchor.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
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
    /// Deterministic client-session dedup ring as of `index`.
    pub dedup_ring: DedupRing,
}

/// Result of authorizing a 0-RTT linearizable read (`LeaseGuard`).
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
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
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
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
    /// Whether CockroachDB-style `LivenessProvider` fortification is active.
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

#[cfg(verus_keep_ghost)]
verus! {
    impl NodeSet {
        pub closed spec fn spec_bits(self) -> u16 {
            self.bits
        }

        pub closed spec fn spec_from_bits(bits: u16) -> NodeSet {
            NodeSet { bits }
        }

        pub closed spec fn spec_empty() -> NodeSet {
            NodeSet { bits: 0u16 }
        }

        pub broadcast proof fn lemma_spec_from_bits(bits: u16)
            ensures (#[trigger] Self::spec_from_bits(bits)).spec_bits() == bits,
        {
        }

        pub broadcast proof fn lemma_spec_empty()
            ensures (#[trigger] Self::spec_empty()).spec_bits() == 0u16,
        {
        }

        pub open spec fn spec_valid_id(id: NodeId) -> bool {
            1 <= id && id <= MAX_PEERS as u16
        }

        pub open spec fn spec_insert(self, id: NodeId) -> NodeSet {
            Self::spec_from_bits(if Self::spec_valid_id(id) {
                self.spec_bits() | (1u16 << ((id - 1) as u16))
            } else {
                self.spec_bits()
            })
        }

        pub open spec fn spec_contains(self, id: NodeId) -> bool {
            1 <= id && id <= 7 && (self.spec_bits() & (1u16 << ((id - 1) as u16))) != 0u16
        }

        pub open spec fn spec_popcount_from(x: u16, rem: nat) -> nat
            decreases rem,
        {
            if rem == 0 {
                0nat
            } else {
                (if (x & 1u16) != 0u16 { 1nat } else { 0nat })
                    + Self::spec_popcount_from(x >> 1u16, (rem - 1) as nat)
            }
        }

        pub open spec fn spec_len(self) -> nat {
            Self::spec_popcount_from(self.spec_bits(), 16)
        }

        pub open spec fn spec_is_majority_of(self, voters: NodeSet) -> bool {
            let total = voters.spec_len();
            let held = Self::spec_popcount_from(self.spec_bits() & voters.spec_bits(), 16);
            total > 0 && held + held > total
        }

        /// Abstract 0-based server set in `0..n` corresponding to 1-based `NodeId` bits `1..=n`.
        pub open spec fn spec_set(self, n: int) -> Set<int> {
            self.spec_prefix_set(n)
        }

        /// Canonical static voter bitmask for `1..=n` (`(1 << n) - 1`).
        pub open spec fn spec_static_voters_bits(n: int) -> u16 {
            if n <= 0 {
                0u16
            } else if n == 1 {
                0x01u16
            } else if n == 2 {
                0x03u16
            } else if n == 3 {
                0x07u16
            } else if n == 4 {
                0x0fu16
            } else if n == 5 {
                0x1fu16
            } else if n == 6 {
                0x3fu16
            } else {
                0x7fu16
            }
        }

        pub proof fn lemma_bits_ext(a: NodeSet, b: NodeSet)
            requires a.spec_bits() == b.spec_bits(),
            ensures a == b,
        {}

        pub proof fn lemma_popcount_bit_sum(x: u16)
            requires x <= 0x7fu16,
            ensures
                Self::spec_popcount_from(x, 16)
                    == (if (x & 1u16) != 0u16 { 1nat } else { 0nat })
                    + (if (x & 2u16) != 0u16 { 1nat } else { 0nat })
                    + (if (x & 4u16) != 0u16 { 1nat } else { 0nat })
                    + (if (x & 8u16) != 0u16 { 1nat } else { 0nat })
                    + (if (x & 16u16) != 0u16 { 1nat } else { 0nat })
                    + (if (x & 32u16) != 0u16 { 1nat } else { 0nat })
                    + (if (x & 64u16) != 0u16 { 1nat } else { 0nat }),
        {
            let x1 = x >> 1u16;
            let x2 = x1 >> 1u16;
            let x3 = x2 >> 1u16;
            let x4 = x3 >> 1u16;
            let x5 = x4 >> 1u16;
            let x6 = x5 >> 1u16;
            let x7 = x6 >> 1u16;
            assert(
                x7 == 0u16
                && (((x & 1u16) != 0u16) == ((x & 1u16) != 0u16))
                && (((x & 2u16) != 0u16) == ((x1 & 1u16) != 0u16))
                && (((x & 4u16) != 0u16) == ((x2 & 1u16) != 0u16))
                && (((x & 8u16) != 0u16) == ((x3 & 1u16) != 0u16))
                && (((x & 16u16) != 0u16) == ((x4 & 1u16) != 0u16))
                && (((x & 32u16) != 0u16) == ((x5 & 1u16) != 0u16))
                && (((x & 64u16) != 0u16) == ((x6 & 1u16) != 0u16))
            ) by (bit_vector)
                requires
                    x <= 0x7fu16,
                    x1 == x >> 1u16,
                    x2 == x1 >> 1u16,
                    x3 == x2 >> 1u16,
                    x4 == x3 >> 1u16,
                    x5 == x4 >> 1u16,
                    x6 == x5 >> 1u16,
                    x7 == x6 >> 1u16;
            assert(Self::spec_popcount_from(0u16, 9) == 0nat) by {
                assert((0u16 >> 1u16) == 0u16 && (0u16 & 1u16) == 0u16) by (bit_vector);
                reveal_with_fuel(NodeSet::spec_popcount_from, 10);
            }
            reveal_with_fuel(NodeSet::spec_popcount_from, 8);
        }

        pub open spec fn spec_prefix_set(self, k: int) -> Set<int>
            decreases k,
        {
            if k <= 0 {
                Set::empty()
            } else if self.spec_contains(k as u16) {
                self.spec_prefix_set(k - 1).insert(k - 1)
            } else {
                self.spec_prefix_set(k - 1)
            }
        }

        pub proof fn lemma_prefix_set_contains(self, k: int, i: int)
            requires k >= 0,
            ensures self.spec_prefix_set(k).contains(i) <==> (0 <= i < k && self.spec_contains((i + 1) as u16)),
            decreases k,
        {
            if k > 0 {
                self.lemma_prefix_set_contains(k - 1, i);
            }
        }

        pub open spec fn spec_prefix_count(x: u16, k: int) -> nat
            decreases k,
        {
            if k <= 0 {
                0nat
            } else {
                Self::spec_prefix_count(x, k - 1)
                    + (if (x & (1u16 << ((k - 1) as u16))) != 0u16 { 1nat } else { 0nat })
            }
        }

        pub proof fn lemma_prefix_set_len(self, k: int)
            requires 0 <= k <= 7,
            ensures
                self.spec_prefix_set(k).len() == Self::spec_prefix_count(self.spec_bits(), k),
            decreases k,
        {
            if k == 0 {
                assert(self.spec_prefix_set(0) =~= Set::<int>::empty());
            } else {
                self.lemma_prefix_set_len(k - 1);
                self.lemma_prefix_set_contains(k - 1, k - 1);
                assert(!self.spec_prefix_set(k - 1).contains(k - 1));
            }
        }

        pub proof fn lemma_masked_len_eq_set_len(self, n: int)
            requires
                1 <= n <= 7,
                (self.spec_bits() & !Self::spec_static_voters_bits(n)) == 0u16,
            ensures
                self.spec_len() == self.spec_set(n).len(),
        {
            let x = self.spec_bits();
            let mask = Self::spec_static_voters_bits(n);
            assert(mask <= 0x7fu16 && x <= 0x7fu16) by (bit_vector)
                requires (x & !mask) == 0u16, mask <= 0x7fu16;
            Self::lemma_popcount_bit_sum(x);
            self.lemma_prefix_set_len(n);
            assert(self.spec_set(n) =~= self.spec_prefix_set(n));
            let nu: u16 = n as u16;
            assert(Self::spec_prefix_count(x, n) == Self::spec_popcount_from(x, 16)) by {
                assert(
                    (1u16 << 0u16) == 1u16
                    && (1u16 << 1u16) == 2u16
                    && (1u16 << 2u16) == 4u16
                    && (1u16 << 3u16) == 8u16
                    && (1u16 << 4u16) == 16u16
                    && (1u16 << 5u16) == 32u16
                    && (1u16 << 6u16) == 64u16
                ) by (bit_vector);
                assert(
                    (nu <= 1u16 ==> (x & 2u16) == 0u16 && (x & 4u16) == 0u16 && (x & 8u16) == 0u16 && (x & 16u16) == 0u16 && (x & 32u16) == 0u16 && (x & 64u16) == 0u16)
                    && (nu <= 2u16 ==> (x & 4u16) == 0u16 && (x & 8u16) == 0u16 && (x & 16u16) == 0u16 && (x & 32u16) == 0u16 && (x & 64u16) == 0u16)
                    && (nu <= 3u16 ==> (x & 8u16) == 0u16 && (x & 16u16) == 0u16 && (x & 32u16) == 0u16 && (x & 64u16) == 0u16)
                    && (nu <= 4u16 ==> (x & 16u16) == 0u16 && (x & 32u16) == 0u16 && (x & 64u16) == 0u16)
                    && (nu <= 5u16 ==> (x & 32u16) == 0u16 && (x & 64u16) == 0u16)
                    && (nu <= 6u16 ==> (x & 64u16) == 0u16)
                ) by (bit_vector)
                    requires
                        1u16 <= nu <= 7u16,
                        (x & !mask) == 0u16,
                        (nu == 1u16 ==> mask == 0x01u16)
                        && (nu == 2u16 ==> mask == 0x03u16)
                        && (nu == 3u16 ==> mask == 0x07u16)
                        && (nu == 4u16 ==> mask == 0x0fu16)
                        && (nu == 5u16 ==> mask == 0x1fu16)
                        && (nu == 6u16 ==> mask == 0x3fu16)
                        && (nu == 7u16 ==> mask == 0x7fu16);
                reveal_with_fuel(NodeSet::spec_prefix_count, 8);
            }
        }

        pub proof fn lemma_static_quorum_iff(self, voters: NodeSet, n: int)
            requires
                1 <= n <= 7,
                voters.spec_bits() == Self::spec_static_voters_bits(n),
            ensures
                self.spec_is_majority_of(voters)
                    <==> crate::reflex_spec::is_quorum(self.spec_set(n), n),
        {
            let nu: u16 = n as u16;
            let mask = Self::spec_static_voters_bits(n);
            let sb: u16 = self.spec_bits();
            let inter = NodeSet { bits: sb & mask };
            assert((mask & !mask) == 0u16 && ((sb & mask) & !mask) == 0u16) by (bit_vector);
            voters.lemma_masked_len_eq_set_len(n);
            inter.lemma_masked_len_eq_set_len(n);
            assert(voters.spec_set(n) =~= crate::reflex_spec::servers(n)) by {
                assert forall|i: int| voters.spec_set(n).contains(i) <==> crate::reflex_spec::servers(n).contains(i) by {
                    voters.lemma_prefix_set_contains(n, i);
                    crate::reflex_spec::lemma_servers_props(n);
                    if 0 <= i < n {
                        let sh = i as u16;
                        assert((mask & (1u16 << sh)) != 0u16) by (bit_vector)
                            requires
                                1u16 <= nu <= 7u16,
                                sh < 7u16,
                                (nu == 1u16 ==> mask == 0x01u16 && sh < 1u16)
                                && (nu == 2u16 ==> mask == 0x03u16 && sh < 2u16)
                                && (nu == 3u16 ==> mask == 0x07u16 && sh < 3u16)
                                && (nu == 4u16 ==> mask == 0x0fu16 && sh < 4u16)
                                && (nu == 5u16 ==> mask == 0x1fu16 && sh < 5u16)
                                && (nu == 6u16 ==> mask == 0x3fu16 && sh < 6u16)
                                && (nu == 7u16 ==> mask == 0x7fu16 && sh < 7u16);
                    }
                }
            }
            crate::reflex_spec::lemma_servers_props(n);
            assert(voters.spec_len() == n as nat);
            assert(inter.spec_set(n) =~= self.spec_set(n)) by {
                assert forall|i: int| inter.spec_set(n).contains(i) <==> self.spec_set(n).contains(i) by {
                    inter.lemma_prefix_set_contains(n, i);
                    self.lemma_prefix_set_contains(n, i);
                    if 0 <= i < n {
                        let sh = i as u16;
                        let b = self.spec_bits();
                        assert((((b & mask) & (1u16 << sh)) != 0u16) == ((b & (1u16 << sh)) != 0u16)) by (bit_vector)
                            requires
                                1u16 <= nu <= 7u16,
                                sh < 7u16,
                                (nu == 1u16 ==> mask == 0x01u16 && sh < 1u16)
                                && (nu == 2u16 ==> mask == 0x03u16 && sh < 2u16)
                                && (nu == 3u16 ==> mask == 0x07u16 && sh < 3u16)
                                && (nu == 4u16 ==> mask == 0x0fu16 && sh < 4u16)
                                && (nu == 5u16 ==> mask == 0x1fu16 && sh < 5u16)
                                && (nu == 6u16 ==> mask == 0x3fu16 && sh < 6u16)
                                && (nu == 7u16 ==> mask == 0x7fu16 && sh < 7u16);
                    }
                }
            }
            assert(self.spec_set(n).subset_of(crate::reflex_spec::servers(n))) by {
                assert forall|i: int| self.spec_set(n).contains(i) implies crate::reflex_spec::servers(n).contains(i) by {
                    self.lemma_prefix_set_contains(n, i);
                }
            }
        }

        pub proof fn lemma_empty_set(n: int)
            requires 0 <= n <= 7,
            ensures Self::spec_empty().spec_set(n) == Set::<int>::empty(),
        {
            assert(Self::spec_empty().spec_set(n) =~= Set::<int>::empty()) by {
                assert forall|i: int| !Self::spec_empty().spec_set(n).contains(i) by {
                    Self::spec_empty().lemma_prefix_set_contains(n, i);
                    if 0 <= i < n {
                        let sh = i as u16;
                        assert((0u16 & (1u16 << sh)) == 0u16) by (bit_vector)
                            requires sh < 7u16;
                    }
                }
            }
        }

        pub proof fn lemma_eq_by_bits(a: NodeSet, b: NodeSet)
            requires a.spec_bits() == b.spec_bits(),
            ensures a == b,
        {
        }

        pub proof fn lemma_from_bits_bits(x: u16)
            requires x <= 0x7fu16,
            ensures Self::spec_from_bits(x).spec_bits() == x,
        {
            assert((x & 0x7fu16) == x) by (bit_vector) requires x <= 0x7fu16;
        }

        pub proof fn lemma_empty_bits()
            ensures Self::spec_empty().spec_bits() == 0u16,
        {
        }

        pub proof fn lemma_empty_contains(id: NodeId)
            ensures !Self::spec_empty().spec_contains(id),
        {
            if Self::spec_valid_id(id) {
                let sh = (id - 1) as u16;
                assert((0u16 & (1u16 << sh)) == 0u16) by (bit_vector)
                    requires sh < 7u16;
            }
        }

        pub proof fn lemma_insert_contains(self, id: NodeId, nid: NodeId)
            requires Self::spec_valid_id(id),
            ensures self.spec_insert(id).spec_contains(nid) <==> (nid == id || self.spec_contains(nid)),
        {
            if Self::spec_valid_id(nid) {
                let b = self.spec_bits();
                let s1 = (id - 1) as u16;
                let s2 = (nid - 1) as u16;
                assert((((b | (1u16 << s1)) & (1u16 << s2)) != 0u16)
                    <==> (s1 == s2 || ((b & (1u16 << s2)) != 0u16))) by (bit_vector)
                    requires s1 < 7u16, s2 < 7u16;
            }
        }

        pub proof fn lemma_insert_set(self, id: NodeId, n: int)
            requires 1 <= n <= 7, 1 <= id <= n,
            ensures self.spec_insert(id).spec_set(n) == self.spec_set(n).insert((id - 1) as int),
        {
            let inserted = self.spec_insert(id);
            assert(inserted.spec_set(n) =~= self.spec_set(n).insert((id - 1) as int)) by {
                assert forall|i: int|
                    inserted.spec_set(n).contains(i) <==> self.spec_set(n).insert((id - 1) as int).contains(i)
                by {
                    inserted.lemma_prefix_set_contains(n, i);
                    self.lemma_prefix_set_contains(n, i);
                    if 0 <= i < n {
                        let b = self.spec_bits();
                        let s1 = (id - 1) as u16;
                        let s2 = i as u16;
                        assert((((b | (1u16 << s1)) & (1u16 << s2)) != 0u16)
                            <==> (s1 == s2 || ((b & (1u16 << s2)) != 0u16))) by (bit_vector)
                            requires s1 < 7u16, s2 < 7u16;
                    }
                }
            }
        }
    }

    impl Membership {
        pub open spec fn spec_all_voters(self) -> NodeSet {
            NodeSet::spec_from_bits(self.voters_old.spec_bits() | self.voters_new.spec_bits())
        }

        pub open spec fn spec_all_members(self) -> NodeSet {
            NodeSet::spec_from_bits((self.voters_old.spec_bits() | self.voters_new.spec_bits()) | self.learners.spec_bits())
        }

        pub open spec fn spec_is_quorum(self, set: NodeSet) -> bool {
            if self.voters_new.spec_bits() == 0u16 {
                set.spec_is_majority_of(self.voters_old)
            } else {
                set.spec_is_majority_of(self.voters_old) && set.spec_is_majority_of(self.voters_new)
            }
        }
    }

    impl DedupRing {
        pub closed spec fn spec_len(&self) -> int { self.len as int }
        pub closed spec fn spec_cursor(&self) -> int { self.cursor as int }
        pub open spec fn spec_wf(&self) -> bool {
            0 <= self.spec_len() <= MAX_DEDUP_ENTRIES as int
            && 0 <= self.spec_cursor() < MAX_DEDUP_ENTRIES as int
        }
    }
}
