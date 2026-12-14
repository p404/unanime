//! A deterministic consensus state machine with no heap allocation or I/O.
//!
//! Pass one [`Input`] to [`step`] and carry out the returned [`Effect`]s in the host.
//! Report a durable write with [`Input::PersistAck`] so the replica can release
//! messages that depend on it.

#![no_std]
#![forbid(unsafe_code)]

pub mod log_window;
pub mod machine;
pub mod messages;
pub mod types;

pub use log_window::{AppendOutcome, LogWindow};
pub use machine::{
    CtrlQueryState, NodeState, PeerProgress, PendingSend, PendingWalWrite, PersistedState,
    VolatileState, authorize_read, build_local_snapshot_anchor, compaction_needed_for_members,
    crash_recover, failover_rank, log_at_least_as_up_to_date, next_owned_term,
    start_pre_vote_canary, step,
};
#[cfg(feature = "trace")]
pub use messages::TraceRecord;
pub use messages::{
    CtrlSlotStatus, Effect, Input, NetMsg, PersistAckKind, ProposeError, SafeHaltReason,
    StepEffects,
};
pub use types::{
    ClientId, ClockInterval, ClockMode, DedupEntry, DedupRing, Digest, EntryKind, EntryMeta,
    KernelConfig, KeyId, LogIndex, MAX_DEDUP_ENTRIES, MAX_LIMBO_KEYS, MAX_LOG_WINDOW, MAX_PEERS,
    MAX_PENDING_SENDS, MAX_PENDING_WAL, MAX_STEP_EFFECTS, Membership, NodeId, NodeSet, PersistId,
    ReadAuth, Role, SeqNo, SnapshotAnchor, Term,
};
