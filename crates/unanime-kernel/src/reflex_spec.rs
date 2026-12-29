//! Phase 2 abstract distributed specification, inductive safety proofs, and ReFlex
//! composition bridge (`LogProtocol`, `LocalInv`, `ComposeProtocol`, `RunProtocol`,
//! `ExecBridge`) for `unanime-kernel`.
//!
//! Co-designed 1-to-1 with `specs/tla/UnanimeBase.tla` and `crates/unanime-kernel/src/machine.rs`
//! (Wave 1 scope: disjoint-term election, `PersistAck(HardState|Wal)` barriers,
//! forward-before-leader-sync `Propose`, `AppendReq`/`AppendResp`, quorum commit advancement,
//! `CrashAndRestart`, and LeaseGuard Mode A/B read authorization).

#![cfg(verus_keep_ghost)]

use reflex_ghost_log::ghost_log_compose::{
    ComposeProtocol, behavior_of, count, ds_at, lemma_boundaries_adjacent, lemma_seg_facts,
    node_cert_from, nsegs, seg_hi, seg_label, seg_lo, seg_post_from, seg_pre_from, seg_sent,
    seg_trig,
};
use reflex_ghost_log::ghost_log_core::{
    Entry, LogProtocol, boundaries, close_label, is_close, is_mark, last_boundary,
    lemma_boundaries_basic, replay_from, sends_between,
};
use reflex_ghost_log::ghost_log_exec::{
    ExecBridge, lemma_opener_pos, lemma_seg_containing, trig_pos,
};
use reflex_ghost_log::ghost_log_local::{LocalInv, routed, wf};
use reflex_ghost_log::ghost_log_run::RunProtocol;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Abstract protocol data types (UnanimeBase)
// ---------------------------------------------------------------------------

/// Abstract log entry matching `UnanimeBase.tla` `[term, key, val, ts]`.
pub struct AbsEntry {
    pub term: nat,
    pub key: nat,
    pub val: nat,
    pub ts: nat,
}

/// Abstract consensus role (Wave 1: Follower, Candidate, Leader).
pub enum AbsRole {
    Follower,
    Candidate,
    Leader,
}

/// Abstract protocol wire messages matching `UnanimeBase.tla` and `messages::NetMsg`.
pub enum AbsMsg {
    VoteReq {
        from: int,
        term: nat,
        last_log_term: nat,
        last_log_idx: nat,
    },
    VoteResp {
        from: int,
        to: int,
        term: nat,
        granted: bool,
    },
    AppendReq {
        from: int,
        term: nat,
        prev_idx: nat,
        prev_term: nat,
        idx: nat,
        entry: AbsEntry,
        leader_commit: nat,
    },
    /// Empty `NetMsg::AppendReq { entry: None, .. }` heartbeat / commit propagation.
    Heartbeat {
        from: int,
        term: nat,
        prev_idx: nat,
        prev_term: nat,
        leader_commit: nat,
    },
    /// Positive `NetMsg::AppendResp { success: true, match_idx >= 1, .. }`.
    AppendResp {
        from: int,
        to: int,
        term: nat,
        match_idx: nat,
    },
    /// Negative `NetMsg::AppendResp { success: false, .. }` or zero-index heartbeat ack.
    AppendReject {
        from: int,
        to: int,
        term: nat,
    },
}

/// Directed network packet carrying `(src, dst, msg)`.
pub struct AbsPkt {
    pub src: int,
    pub dst: int,
    pub msg: AbsMsg,
}

/// Cluster-wide configuration (Wave 1: static voter set `0..n`, `1 <= n <= 7`).
pub struct UnanimeCfg {
    pub n: int,
    pub lease_delta: nat,
}

/// Per-node constants bound into `GLog<UnanimeProto>`.
pub struct UnanimeConsts {
    pub id: int,
    pub n: int,
    pub lease_delta: nat,
}

/// Abstract node state separating durable (`pers_*`) from volatile (`vol_*`) state,
/// plus the explicit `PendingSend` / `PersistHardState` barriers matching `machine.rs`.
pub struct AbsNodeState {
    // --- Durable (survives CrashAndRestart) ---
    pub pers_term: nat,
    pub pers_voted_for: int, // -1 = None, else 0..n
    pub pers_log: Seq<AbsEntry>,

    // --- Volatile (reset on CrashAndRestart) ---
    pub vol_term: nat,
    pub vol_voted_for: int,
    pub vol_log: Seq<AbsEntry>,
    pub role: AbsRole,
    pub commit_index: nat,
    /// Pending follower `leader_commit` ceiling staged for `PersistFollowerWal` (`machine.rs:175`).
    pub staged_leader_commit: nat,
    pub match_index: Map<int, nat>,
    pub votes_granted: Set<int>,
    /// In-flight `Effect::PersistHardState { term, voted_for }` requests issued to superblock.
    pub pending_hs_reqs: Set<(nat, int)>,
    /// Held `VoteReq` / `VoteResp` messages awaiting `PersistHardState` (Rule P1).
    pub pending_hs_sends: Set<AbsMsg>,
    /// Held `AppendResp` messages awaiting `PersistFollowerWal` + `pers_term >= term`.
    pub pending_wal_sends: Set<AbsMsg>,
    pub clock: nat,
}

/// Per-field write keys for `LogProtocol::apply`.
pub enum UnanimeField {
    PersTerm,
    PersVotedFor,
    PersLog,
    VolTerm,
    VolVotedFor,
    VolLog,
    Role,
    CommitIndex,
    StagedLeaderCommit,
    MatchIndex,
    VotesGranted,
    PendingHsReqs,
    PendingHsSends,
    PendingWalSends,
    Clock,
}

/// Field values for `LogProtocol::apply`.
pub enum UnanimeValue {
    Nat(nat),
    OptNode(int),
    Log(Seq<AbsEntry>),
    Role(AbsRole),
    MatchMap(Map<int, nat>),
    NodeSet(Set<int>),
    HsReqSet(Set<(nat, int)>),
    MsgSet(Set<AbsMsg>),
}

/// Host-boundary persistence marks (Expose = persist request, Confirm = PersistAck).
pub enum UnanimeMark {
    ExposeHardState(nat, int),
    ConfirmHardState(nat, int),
    ExposeWal(nat),
    ConfirmWal(nat),
}

/// Abstract protocol action labels (1-to-1 with `UnanimeBase.tla` and `machine.rs` Wave 1).
pub enum UnanimeLabel {
    /// Stage disjoint owned term & self-vote; queue `VoteReq` behind `PersistHardState` (Rule P1).
    StartElection { next_term: nat },
    /// Complete superblock `PersistAck(HardState)`, releasing held sends and promoting if quorum met.
    PersistHardState { term: nat, voted_for: int },
    /// Receive `VoteReq`; reject early (stale term / active leader) or stage vote behind `PersistHardState`.
    RecvVoteReq {
        from: int,
        term: nat,
        last_log_term: nat,
        last_log_idx: nat,
        grant: bool,
        rejected_early: bool,
    },
    /// Receive `VoteResp`; step down on higher term, or tally vote & become Leader when quorum + durable term.
    RecvVoteResp {
        from: int,
        term: nat,
        granted: bool,
    },
    /// Leader appends to `vol_log` and forwards `AppendReq` BEFORE local WAL sync (Rule P2; match_index unchanged!).
    ProposeAndForward { entry: AbsEntry },
    /// Leader retransmits an existing `vol_log` entry `idx >= 1` (or Heartbeat when `idx == 0`) to peer `dst`.
    ReplicateExisting { idx: nat, dst: int },
    /// Leader fails CheckQuorum in `handle_tick` and steps down to Follower (discarding uncommitted volatile suffix).
    CheckQuorumStepDown,
    /// Leader local WAL `PersistAck`: advances `pers_log` along `vol_log` and `match_index[id] = durable_index`.
    PersistLeaderWal { durable_index: nat },
    /// Follower receives `AppendReq(Some(e))`, stages `vol_log` (Rule 3 duplicate-safe), and queues/emits `AppendResp`.
    RecvAppendReq {
        from: int,
        term: nat,
        prev_idx: nat,
        prev_term: nat,
        entry: AbsEntry,
        leader_commit: nat,
        fast_durable: bool,
        window_full: bool,
    },
    /// Follower receives `AppendReq(None)` heartbeat, optionally advances commit, and queues/emits reply.
    RecvHeartbeat {
        from: int,
        term: nat,
        prev_idx: nat,
        prev_term: nat,
        leader_commit: nat,
    },
    /// Follower local WAL `PersistAck`: advances `pers_log`, updates `commit_index`, releases/promotes held `AppendResp`.
    PersistFollowerWal { durable_index: nat, new_commit: nat },
    /// Stale WAL `PersistAck`: drops held `pending_wal_sends` bound to an obsolete WAL write (P1-4, zero wire sends).
    DropStaleWal,
    /// The host takes a WAL write that replaces `pers_log[keep]`: the disk may lose that entry and
    /// all after it from now on, so `pers_log` stops listing them before the `PersistAck`.
    BeginFollowerWal { keep: nat },
    /// Leader receives positive `AppendResp(match_idx >= 1)` and monotonically advances `match_index[from]`.
    RecvAppendResp {
        from: int,
        term: nat,
        match_idx: nat,
    },
    /// Replica receives negative `AppendResp` (or `match_idx == 0`), stepping down on higher term.
    RecvAppendReject {
        from: int,
        term: nat,
    },
    /// Leader advances `commit_index` on durable quorum + current-term entry + LeaseGuard deferral at `now`.
    AdvanceCommit { new_commit: nat, quorum: Set<int>, now: nat },
    /// Leader authorizes a local linearizable read under LeaseGuard Mode A or Mode B.
    LeaseGuardRead { key: nat, now: nat, mode_b: bool },
    /// Crash and restart: reload from durable `(pers_term, pers_voted_for, pers_log)` and reset all volatile state.
    CrashAndRestart,
}

// ---------------------------------------------------------------------------
// Basic helpers: servers, quorums, logs, LeaseGuard
// ---------------------------------------------------------------------------

pub open spec fn servers(n: int) -> Set<int>
    decreases n,
{
    if n <= 0 {
        Set::empty()
    } else {
        servers(n - 1).insert(n - 1)
    }
}

pub open spec fn is_quorum(q: Set<int>, n: int) -> bool {
    &&& n >= 1
    &&& q.subset_of(servers(n))
    &&& 2 * q.len() > n
}

pub proof fn lemma_servers_props(n: int)
    requires n >= 0,
    ensures
        servers(n).len() == n,
        forall|i: int| servers(n).contains(i) <==> (0 <= i < n),
    decreases n,
{
    if n > 0 {
        lemma_servers_props(n - 1);
        assert(!servers(n - 1).contains(n - 1));
    }
}

/// Quorum intersection: any two majorities of `0..n` share a server `v in 0..n`.
pub proof fn lemma_quorum_intersect(q1: Set<int>, q2: Set<int>, n: int) -> (v: int)
    requires
        is_quorum(q1, n),
        is_quorum(q2, n),
    ensures
        0 <= v < n,
        q1.contains(v),
        q2.contains(v),
{
    lemma_servers_props(n);
    let u = q1.union(q2);
    let inter = q1.intersect(q2);
    assert(u.subset_of(servers(n)));
    vstd::set_lib::lemma_len_subset(u, servers(n));
    vstd::set_lib::lemma_set_intersect_union_lens(q1, q2);
    assert(inter.len() > 0);
    let v = inter.choose();
    assert(inter.contains(v));
    assert(servers(n).contains(v));
    v
}

pub open spec fn log_last_idx(lg: Seq<AbsEntry>) -> nat {
    lg.len()
}

pub open spec fn log_last_term(lg: Seq<AbsEntry>) -> nat {
    if lg.len() == 0 { 0nat } else { lg[lg.len() - 1].term }
}

pub open spec fn log_at_least_as_up_to_date(t1: nat, i1: nat, t2: nat, i2: nat) -> bool {
    t1 > t2 || (t1 == t2 && i1 >= i2)
}

pub open spec fn log_terms_mono(lg: Seq<AbsEntry>) -> bool {
    forall|a: int, b: int| 0 <= a <= b < lg.len() ==> lg[a].term <= lg[b].term
}

pub open spec fn is_prefix(a: Seq<AbsEntry>, b: Seq<AbsEntry>) -> bool {
    a.len() <= b.len() && b.take(a.len() as int) =~= a
}

pub open spec fn msg_term(m: AbsMsg) -> nat {
    match m {
        AbsMsg::VoteReq { term, .. } => term,
        AbsMsg::VoteResp { term, .. } => term,
        AbsMsg::AppendReq { term, .. } => term,
        AbsMsg::Heartbeat { term, .. } => term,
        AbsMsg::AppendResp { term, .. } => term,
        AbsMsg::AppendReject { term, .. } => term,
    }
}

pub open spec fn msg_src(m: AbsMsg) -> int {
    match m {
        AbsMsg::VoteReq { from, .. } => from,
        AbsMsg::VoteResp { from, .. } => from,
        AbsMsg::AppendReq { from, .. } => from,
        AbsMsg::Heartbeat { from, .. } => from,
        AbsMsg::AppendResp { from, .. } => from,
        AbsMsg::AppendReject { from, .. } => from,
    }
}

pub open spec fn min_nat(a: nat, b: nat) -> nat {
    if a <= b { a } else { b }
}

pub open spec fn max_nat(a: nat, b: nat) -> nat {
    if a >= b { a } else { b }
}

/// True when `log` contains no entry from a strictly prior term `< cur_term` whose
/// timestamp plus `lease_delta` has not yet elapsed before `clock` (LeaseGuard §3.2).
pub open spec fn prior_term_deferral_met(
    lg: Seq<AbsEntry>,
    cur_term: nat,
    lease_delta: nat,
    clock: nat,
) -> bool {
    forall|j: int| 0 <= j < lg.len() && lg[j].term < cur_term ==>
        lg[j].ts + lease_delta < clock
}

/// True when `key` appears in a prior-term entry strictly above `commit_index` (limbo region).
pub open spec fn key_in_limbo(lg: Seq<AbsEntry>, commit_index: nat, cur_term: nat, key: nat) -> bool {
    exists|j: int| (commit_index as int) <= j < lg.len() && lg[j].term < cur_term && lg[j].key == key
}

/// LeaseGuard authorization predicate (Mode A or Mode B).
pub open spec fn lease_read_allowed(
    s: AbsNodeState,
    lease_delta: nat,
    key: nat,
    now: nat,
    mode_b: bool,
) -> bool {
    &&& s.role == AbsRole::Leader
    &&& s.pers_term == s.vol_term
    &&& s.commit_index > 0
    &&& s.commit_index <= s.vol_log.len()
    &&& s.vol_log[(s.commit_index - 1) as int].ts + lease_delta >= now
    &&& if mode_b {
        s.vol_log[(s.commit_index - 1) as int].term == s.vol_term
    } else {
        s.vol_log[(s.commit_index - 1) as int].term == s.vol_term
            || !key_in_limbo(s.vol_log, s.commit_index, s.vol_term, key)
    }
}

pub open spec fn match_of(m: Map<int, nat>, p: int) -> nat {
    if m.contains_key(p) { m[p] } else { 0nat }
}

pub open spec fn init_node_state() -> AbsNodeState {
    AbsNodeState {
        pers_term: 0,
        pers_voted_for: -1,
        pers_log: Seq::empty(),
        vol_term: 0,
        vol_voted_for: -1,
        vol_log: Seq::empty(),
        role: AbsRole::Follower,
        commit_index: 0,
        staged_leader_commit: 0,
        match_index: Map::empty(),
        votes_granted: Set::empty(),
        pending_hs_reqs: Set::empty(),
        pending_hs_sends: Set::empty(),
        pending_wal_sends: Set::empty(),
        clock: 0,
    }
}

pub open spec fn apply_field(s: AbsNodeState, f: UnanimeField, v: UnanimeValue) -> AbsNodeState {
    match (f, v) {
        (UnanimeField::PersTerm, UnanimeValue::Nat(x)) => AbsNodeState { pers_term: x, ..s },
        (UnanimeField::PersVotedFor, UnanimeValue::OptNode(x)) => AbsNodeState { pers_voted_for: x, ..s },
        (UnanimeField::PersLog, UnanimeValue::Log(x)) => AbsNodeState { pers_log: x, ..s },
        (UnanimeField::VolTerm, UnanimeValue::Nat(x)) => AbsNodeState { vol_term: x, ..s },
        (UnanimeField::VolVotedFor, UnanimeValue::OptNode(x)) => AbsNodeState { vol_voted_for: x, ..s },
        (UnanimeField::VolLog, UnanimeValue::Log(x)) => AbsNodeState { vol_log: x, ..s },
        (UnanimeField::Role, UnanimeValue::Role(x)) => AbsNodeState { role: x, ..s },
        (UnanimeField::CommitIndex, UnanimeValue::Nat(x)) => AbsNodeState { commit_index: x, ..s },
        (UnanimeField::StagedLeaderCommit, UnanimeValue::Nat(x)) => AbsNodeState { staged_leader_commit: x, ..s },
        (UnanimeField::MatchIndex, UnanimeValue::MatchMap(x)) => AbsNodeState { match_index: x, ..s },
        (UnanimeField::VotesGranted, UnanimeValue::NodeSet(x)) => AbsNodeState { votes_granted: x, ..s },
        (UnanimeField::PendingHsReqs, UnanimeValue::HsReqSet(x)) => AbsNodeState { pending_hs_reqs: x, ..s },
        (UnanimeField::PendingHsSends, UnanimeValue::MsgSet(x)) => AbsNodeState { pending_hs_sends: x, ..s },
        (UnanimeField::PendingWalSends, UnanimeValue::MsgSet(x)) => AbsNodeState { pending_wal_sends: x, ..s },
        (UnanimeField::Clock, UnanimeValue::Nat(x)) => AbsNodeState { clock: x, ..s },
        _ => s,
    }
}

/// True when `a` and `b` agree on every index `< k` within both logs.
pub open spec fn logs_agree_upto(a: Seq<AbsEntry>, b: Seq<AbsEntry>, k: nat) -> bool {
    forall|j: int| 0 <= j < k && j < a.len() && j < b.len() ==> a[j].term == b[j].term
}

/// First 0-based index `start <= j < limit` where `a[j].term != b[j].term`, or `limit` if none.
pub open spec fn first_term_diff_from(
    a: Seq<AbsEntry>,
    b: Seq<AbsEntry>,
    start: nat,
    limit: nat,
) -> nat
    decreases limit - start,
{
    if start >= limit || start >= a.len() || start >= b.len() {
        limit
    } else if a[start as int].term != b[start as int].term {
        start
    } else {
        first_term_diff_from(a, b, start + 1, limit)
    }
}

/// Exact follower WAL persistence matching `machine.rs:3606-3679` unconditionally:
/// truncates past `vol_log.len()` if `durable_index >= vol_log.len()`, truncates at
/// the first term divergence within `0..min(p1.len(), target)`, and appends `vol_log`
/// entries up to `target = min(durable_index, vol_log.len())`.
pub open spec fn follower_wal_pers_log(
    pers_log: Seq<AbsEntry>,
    vol_log: Seq<AbsEntry>,
    durable_index: nat,
) -> Seq<AbsEntry> {
    let p1 = if vol_log.len() < pers_log.len() && durable_index >= vol_log.len() {
        pers_log.take(vol_log.len() as int)
    } else {
        pers_log
    };
    let target = min_nat(durable_index, vol_log.len());
    let scan_limit = min_nat(p1.len(), target);
    let d = first_term_diff_from(p1, vol_log, 0, scan_limit);
    let p2 = if d < scan_limit { p1.take(d as int) } else { p1 };
    if p2.len() < target {
        p2 + vol_log.subrange(p2.len() as int, target as int)
    } else {
        p2
    }
}

pub proof fn lemma_first_term_diff_props(
    a: Seq<AbsEntry>,
    b: Seq<AbsEntry>,
    start: nat,
    limit: nat,
)
    requires
        start <= limit,
        limit <= a.len(),
        limit <= b.len(),
    ensures
        start <= first_term_diff_from(a, b, start, limit) <= limit,
        forall|j: int| start <= j < first_term_diff_from(a, b, start, limit) ==> a[j].term == b[j].term,
        first_term_diff_from(a, b, start, limit) < limit ==>
            a[first_term_diff_from(a, b, start, limit) as int].term
                != b[first_term_diff_from(a, b, start, limit) as int].term,
    decreases limit - start,
{
    if start < limit && a[start as int].term == b[start as int].term {
        lemma_first_term_diff_props(a, b, start + 1, limit);
    }
}

/// Unconditional properties of `follower_wal_pers_log` (no distributed `term_log` needed):
/// always has length `>= min(durable_index, vol_log.len())` and agrees in `.term` with `vol_log`
/// on `0..min(durable_index, vol_log.len())`. Also, when `pers_log` is a prefix of `vol_log`,
/// it equals `vol_log.take(durable_index)` if `durable_index > pers_log.len()` and `pers_log` otherwise.
#[verifier::spinoff_prover]
pub proof fn lemma_follower_wal_pers_log_basic(
    pers_log: Seq<AbsEntry>,
    vol_log: Seq<AbsEntry>,
    durable_index: nat,
)
    requires
        durable_index <= vol_log.len(),
    ensures
        ({
            let res = follower_wal_pers_log(pers_log, vol_log, durable_index);
            &&& res.len() >= durable_index
            &&& logs_agree_upto(res, vol_log, durable_index)
            &&& (pers_log.len() <= vol_log.len()
                && vol_log.take(pers_log.len() as int) =~= pers_log ==> (
                    if durable_index > pers_log.len() {
                        res =~= vol_log.take(durable_index as int)
                    } else {
                        res =~= pers_log
                    }
                ))
        }),
{
    let p1 = if vol_log.len() < pers_log.len() && durable_index >= vol_log.len() {
        pers_log.take(vol_log.len() as int)
    } else {
        pers_log
    };
    let target = min_nat(durable_index, vol_log.len());
    assert(target == durable_index);
    let scan_limit = min_nat(p1.len(), target);
    lemma_first_term_diff_props(p1, vol_log, 0, scan_limit);
    let d = first_term_diff_from(p1, vol_log, 0, scan_limit);
    let p2 = if d < scan_limit { p1.take(d as int) } else { p1 };
    let res = follower_wal_pers_log(pers_log, vol_log, durable_index);
    assert(res.len() >= durable_index);
    assert forall|j: int| 0 <= j < durable_index && j < res.len() && j < vol_log.len() implies
        res[j].term == vol_log[j].term by {
        if j < p2.len() {
            assert(res[j] == p2[j]);
            assert(p2[j] == p1[j]);
            assert(j < d);
            assert(p1[j].term == vol_log[j].term);
        } else {
            assert(p2.len() < target);
            assert(res[j] == vol_log[j]);
        }
    }
    if pers_log.len() <= vol_log.len() && vol_log.take(pers_log.len() as int) =~= pers_log {
        assert(p1 == pers_log);
        if d < scan_limit {
            assert(p1[d as int] == vol_log.take(pers_log.len() as int)[d as int]);
            assert(p1[d as int] == vol_log[d as int]);
            assert(false);
        }
        assert(d == scan_limit);
        assert(p2 == pers_log);
        if durable_index > pers_log.len() {
            assert(res =~= pers_log + vol_log.subrange(pers_log.len() as int, durable_index as int));
            assert(res =~= vol_log.take(durable_index as int));
        } else {
            assert(res =~= pers_log);
        }
    }
}

/// Under `log_refines_term_logs`, matching terms imply matching entries, so the exact
/// `follower_wal_pers_log` equals either unchanged `pers_log` (when non-conflicting and longer)
/// or `vol_log.take(durable_index)`.
pub proof fn lemma_follower_wal_pers_log_refines(
    pers_log: Seq<AbsEntry>,
    vol_log: Seq<AbsEntry>,
    durable_index: nat,
    term_log: Map<nat, Seq<AbsEntry>>,
)
    requires
        durable_index <= vol_log.len(),
        log_refines_term_logs(pers_log, term_log),
        log_refines_term_logs(vol_log, term_log),
    ensures
        ({
            let res = follower_wal_pers_log(pers_log, vol_log, durable_index);
            let kept_longer = pers_log.len() > durable_index
                && !(vol_log.len() < pers_log.len() && durable_index >= vol_log.len())
                && logs_agree_upto(pers_log, vol_log, durable_index);
            &&& (kept_longer ==> res =~= pers_log)
            &&& (!kept_longer ==> res =~= vol_log.take(durable_index as int))
            &&& (res.len() >= durable_index)
            &&& (res.take(durable_index as int) =~= vol_log.take(durable_index as int))
        }),
{
    let p1 = if vol_log.len() < pers_log.len() && durable_index >= vol_log.len() {
        pers_log.take(vol_log.len() as int)
    } else {
        pers_log
    };
    let target = min_nat(durable_index, vol_log.len());
    assert(target == durable_index);
    let scan_limit = min_nat(p1.len(), target);
    lemma_first_term_diff_props(p1, vol_log, 0, scan_limit);
    let d = first_term_diff_from(p1, vol_log, 0, scan_limit);
    let p2 = if d < scan_limit { p1.take(d as int) } else { p1 };
    let res = follower_wal_pers_log(pers_log, vol_log, durable_index);

    assert forall|j: int| 0 <= j < d implies p1[j] == vol_log[j] by {
        assert(p1[j] == pers_log[j]);
        assert(p1[j].term == vol_log[j].term);
        let et = pers_log[j].term;
        assert(pers_log.take(j + 1) =~= term_log[et].take(j + 1));
        assert(vol_log.take(j + 1) =~= term_log[et].take(j + 1));
        assert(pers_log.take(j + 1)[j] == term_log[et].take(j + 1)[j]);
        assert(vol_log.take(j + 1)[j] == term_log[et].take(j + 1)[j]);
    }
    let kept_longer = pers_log.len() > durable_index
        && !(vol_log.len() < pers_log.len() && durable_index >= vol_log.len())
        && logs_agree_upto(pers_log, vol_log, durable_index);
    if kept_longer {
        assert(p1 == pers_log);
        assert(scan_limit == durable_index);
        if d < scan_limit {
            assert(p1[d as int].term != vol_log[d as int].term);
            assert(false);
        }
        assert(d == durable_index);
        assert(p2 == pers_log);
        assert(res =~= pers_log);
        assert(res.take(durable_index as int) =~= vol_log.take(durable_index as int));
    } else {
        if d < scan_limit {
            assert(p2 =~= vol_log.take(d as int));
            assert(p2.len() == d < target);
            assert(res =~= p2 + vol_log.subrange(d as int, target as int));
            assert(res =~= vol_log.take(durable_index as int));
        } else {
            assert(d == scan_limit);
            assert(p2 == p1);
            if p1.len() > durable_index {
                assert(!(vol_log.len() < pers_log.len() && durable_index >= vol_log.len()));
                assert(p1 == pers_log);
                assert(scan_limit == durable_index);
                assert(logs_agree_upto(pers_log, vol_log, durable_index));
                assert(kept_longer);
            }
            assert(p1.len() <= durable_index);
            assert(d == p1.len());
            assert(p2 =~= vol_log.take(p2.len() as int));
            assert(res =~= vol_log.take(durable_index as int));
        }
    }
}

/// Under `log_refines_term_logs`, term agreement on `0..k` implies exact prefix equality.
pub proof fn lemma_logs_agree_upto_eq(
    a: Seq<AbsEntry>,
    b: Seq<AbsEntry>,
    k: nat,
    term_log: Map<nat, Seq<AbsEntry>>,
)
    requires
        k <= a.len(),
        k <= b.len(),
        logs_agree_upto(a, b, k),
        log_refines_term_logs(a, term_log),
        log_refines_term_logs(b, term_log),
    ensures
        a.take(k as int) =~= b.take(k as int),
{
    assert forall|j: int| 0 <= j < k implies a[j] == b[j] by {
        assert(a[j].term == b[j].term);
        let et = a[j].term;
        assert(a.take(j + 1) =~= term_log[et].take(j + 1));
        assert(b.take(j + 1) =~= term_log[et].take(j + 1));
        assert(a.take(j + 1)[j] == term_log[et].take(j + 1)[j]);
        assert(b.take(j + 1)[j] == term_log[et].take(j + 1)[j]);
    }
}

/// Every message emitted during `PersistHardState` is either a held message in `pending_hs_sends`
/// whose term is now durable (`s_after.pers_term >= msg_term(m)`) or (when promoting to Leader)
/// an initial `Heartbeat` from `become_leader`.
#[verifier::opaque]
pub open spec fn hs_flush_valid(
    id: int,
    pending_before: Set<AbsMsg>,
    s_before: AbsNodeState,
    s_after: AbsNodeState,
    promote: bool,
    sent: Seq<AbsMsg>,
) -> bool {
    forall|k: int| 0 <= k < sent.len() ==> {
        let m = #[trigger] sent[k];
        if promote && m is Heartbeat {
            m == AbsMsg::Heartbeat {
                from: id,
                term: s_after.vol_term,
                prev_idx: s_before.pers_log.len(),
                prev_term: log_last_term(s_before.pers_log),
                leader_commit: s_before.commit_index,
            }
        } else {
            &&& pending_before.contains(m)
            &&& msg_src(m) == id
            &&& s_after.pers_term >= msg_term(m)
            &&& match m {
                AbsMsg::VoteReq { from, term, .. } =>
                    from == id
                    && (s_after.pers_term > term || s_after.pers_voted_for == id),
                AbsMsg::VoteResp { from, to, term, granted } =>
                    from == id
                    && (granted ==> (s_after.pers_term > term || s_after.pers_voted_for == to)),
                AbsMsg::AppendResp { from, .. } => from == id,
                AbsMsg::AppendReject { from, .. } => from == id,
                _ => false,
            }
        }
    }
}

/// A WAL-bound `AppendResp` whose `match_idx` is now durably present in `s_after.pers_log`.
#[verifier::opaque]
pub open spec fn wal_msg_durable(id: int, s_after: AbsNodeState, m: AbsMsg) -> bool {
    match m {
        AbsMsg::AppendResp { from, to: _, term, match_idx } =>
            from == id
            && term == s_after.vol_term
            && 1 <= match_idx <= s_after.pers_log.len()
            && match_idx <= s_after.vol_log.len()
            && logs_agree_upto(s_after.pers_log, s_after.vol_log, match_idx),
        _ => false,
    }
}

/// Every message emitted during `PersistFollowerWal` was held in `pending_wal_sends`,
/// has `s_after.pers_term >= term`, and is durably present in `s_after.pers_log`.
#[verifier::opaque]
pub open spec fn wal_flush_valid(
    id: int,
    pending_before: Set<AbsMsg>,
    s_after: AbsNodeState,
    sent: Seq<AbsMsg>,
) -> bool {
    forall|k: int| 0 <= k < sent.len() ==> {
        let m = #[trigger] sent[k];
        &&& pending_before.contains(m)
        &&& wal_msg_durable(id, s_after, m)
        &&& s_after.pers_term >= msg_term(m)
    }
}

// ---------------------------------------------------------------------------
// Per-node labelled action relation (`LogProtocol::action_holds`)
// ---------------------------------------------------------------------------

pub open spec fn unanime_action_holds(
    label: UnanimeLabel,
    s: AbsNodeState,
    s_: AbsNodeState,
    c: UnanimeConsts,
    sent: Seq<AbsMsg>,
) -> bool {
    match label {
        // 1. StartElection (Rule P1: zero wire sends until PersistHardState!)
        UnanimeLabel::StartElection { next_term } => {
            let vreq = AbsMsg::VoteReq {
                from: c.id,
                term: next_term,
                last_log_term: log_last_term(s.pers_log),
                last_log_idx: log_last_idx(s.pers_log),
            };
            &&& next_term > s.vol_term
            &&& ((next_term - 1) as int) % 7 == c.id
            &&& sent == Seq::<AbsMsg>::empty()
            &&& s_.pers_term == s.pers_term
            &&& s_.pers_voted_for == s.pers_voted_for
            &&& s_.pers_log == s.pers_log
            &&& s_.vol_term == next_term
            &&& s_.vol_voted_for == c.id
            &&& s_.vol_log == s.pers_log
            &&& s_.role == AbsRole::Candidate
            &&& s_.commit_index == s.commit_index
            &&& s_.staged_leader_commit == s.commit_index
            &&& s_.match_index == s.match_index
            &&& s_.votes_granted == Set::empty().insert(c.id)
            &&& s_.pending_hs_reqs == s.pending_hs_reqs.insert((next_term, c.id))
            &&& s_.pending_hs_sends.subset_of(Set::empty().insert(vreq))
            &&& s_.pending_wal_sends == Set::empty()
            &&& s_.clock >= s.clock
        }

        // 2. PersistHardState (Monotonic HardState lattice + Rule P1 flush + optional become_leader)
        UnanimeLabel::PersistHardState { term, voted_for } => {
            let new_pers_term = if term > s.pers_term { term } else { s.pers_term };
            let new_pers_vote = if term > s.pers_term {
                voted_for
            } else if term == s.pers_term && s.pers_voted_for == -1 && voted_for != -1 {
                voted_for
            } else {
                s.pers_voted_for
            };
            let promote = s.role == AbsRole::Candidate
                && new_pers_term == s.vol_term
                && is_quorum(s.votes_granted, c.n);
            let new_role = if promote { AbsRole::Leader } else { s.role };
            let new_match = if promote {
                if s.pers_log.len() > 0 {
                    Map::<int, nat>::empty().insert(c.id, s.pers_log.len())
                } else {
                    Map::<int, nat>::empty()
                }
            } else {
                s.match_index
            };
            let new_vol_log = if promote { s.pers_log } else { s.vol_log };
            let new_staged_commit = if promote { s.commit_index } else { s.staged_leader_commit };
            &&& s.pending_hs_reqs.contains((term, voted_for))
            &&& hs_flush_valid(c.id, s.pending_hs_sends, s, s_, promote, sent)
            &&& s_.pers_term == new_pers_term
            &&& s_.pers_voted_for == new_pers_vote
            &&& s_.pers_log == s.pers_log
            &&& s_.vol_term == s.vol_term
            &&& s_.vol_voted_for == s.vol_voted_for
            &&& s_.vol_log == new_vol_log
            &&& s_.role == new_role
            &&& s_.commit_index == s.commit_index
            &&& s_.staged_leader_commit == new_staged_commit
            &&& s_.match_index == new_match
            &&& s_.votes_granted == s.votes_granted
            &&& s_.pending_hs_reqs == s.pending_hs_reqs
            &&& s_.pending_hs_sends.subset_of(s.pending_hs_sends)
            &&& s_.pending_wal_sends.subset_of(if promote { Set::empty() } else { s.pending_wal_sends })
            &&& s_.clock >= s.clock
        }

        // 3. RecvVoteReq (Early reject on stale term / active leader, or stage vote behind PersistHardState)
        UnanimeLabel::RecvVoteReq { from, term, last_log_term, last_log_idx, grant, rejected_early } => {
            &&& 0 <= from < c.n
            &&& from != c.id
            &&& (term < s.vol_term ==> rejected_early)
            &&& if rejected_early {
                &&& !grant
                &&& s_ == AbsNodeState { clock: s_.clock, ..s }
                &&& s_.clock >= s.clock
                &&& (sent == Seq::<AbsMsg>::empty()
                    || (s.pers_term >= term && sent == seq![AbsMsg::VoteResp {
                        from: c.id,
                        to: from,
                        term: s.pers_term,
                        granted: false,
                    }]))
            } else {
                let stepped_down = term > s.vol_term;
                let cur_vote = if stepped_down { -1int } else { s.vol_voted_for };
                let can_vote = cur_vote == -1 || cur_vote == from;
                let up_to_date = log_at_least_as_up_to_date(
                    last_log_term,
                    last_log_idx,
                    log_last_term(s.pers_log),
                    log_last_idx(s.pers_log),
                );
                let new_vote = if grant { from } else { cur_vote };
                let resp = AbsMsg::VoteResp {
                    from: c.id,
                    to: from,
                    term,
                    granted: grant,
                };
                let new_vol_log = if stepped_down { s.pers_log } else { s.vol_log };
                let new_staged_commit = if stepped_down { s.commit_index } else { s.staged_leader_commit };
                let base_hs = if stepped_down { Set::empty() } else { s.pending_hs_sends };
                &&& grant == (can_vote && up_to_date)
                &&& sent == Seq::<AbsMsg>::empty()
                &&& s_.pers_term == s.pers_term
                &&& s_.pers_voted_for == s.pers_voted_for
                &&& s_.pers_log == s.pers_log
                &&& s_.vol_term == term
                &&& s_.vol_voted_for == new_vote
                &&& s_.vol_log == new_vol_log
                &&& s_.role == if stepped_down { AbsRole::Follower } else { s.role }
                &&& s_.commit_index == s.commit_index
                &&& s_.staged_leader_commit == new_staged_commit
                &&& s_.match_index == s.match_index
                &&& s_.votes_granted == if stepped_down { Set::empty() } else { s.votes_granted }
                &&& s_.pending_hs_reqs == s.pending_hs_reqs.insert((term, new_vote))
                &&& s_.pending_hs_sends.subset_of(base_hs.insert(resp))
                &&& s_.pending_wal_sends == if stepped_down { Set::empty() } else { s.pending_wal_sends }
                &&& s_.clock >= s.clock
            }
        }

        // 4. RecvVoteResp
        UnanimeLabel::RecvVoteResp { from, term, granted } => {
            &&& 0 <= from < c.n
            &&& s_.clock >= s.clock
            &&& if term > s.vol_term {
                &&& sent == Seq::<AbsMsg>::empty()
                &&& s_ == AbsNodeState {
                    vol_term: term,
                    vol_voted_for: -1,
                    vol_log: s.pers_log,
                    role: AbsRole::Follower,
                    commit_index: s.commit_index,
                    staged_leader_commit: s.commit_index,
                    votes_granted: Set::empty(),
                    pending_hs_reqs: s.pending_hs_reqs.insert((term, -1int)),
                    pending_hs_sends: Set::empty(),
                    pending_wal_sends: Set::empty(),
                    clock: s_.clock,
                    ..s
                }
            } else if s.role == AbsRole::Candidate && term == s.vol_term && granted {
                let new_votes = s.votes_granted.insert(from);
                let promote = is_quorum(new_votes, c.n) && s.pers_term == s.vol_term;
                let new_vol_log = if promote { s.pers_log } else { s.vol_log };
                let hb = AbsMsg::Heartbeat {
                    from: c.id,
                    term: s.vol_term,
                    prev_idx: s.pers_log.len(),
                    prev_term: log_last_term(s.pers_log),
                    leader_commit: s.commit_index,
                };
                &&& (if promote {
                    forall|k: int| 0 <= k < sent.len() ==> #[trigger] sent[k] == hb
                } else {
                    sent == Seq::<AbsMsg>::empty()
                })
                &&& s_.pers_term == s.pers_term
                &&& s_.pers_voted_for == s.pers_voted_for
                &&& s_.pers_log == s.pers_log
                &&& s_.vol_term == s.vol_term
                &&& s_.vol_voted_for == s.vol_voted_for
                &&& s_.vol_log == new_vol_log
                &&& s_.role == if promote { AbsRole::Leader } else { AbsRole::Candidate }
                &&& s_.commit_index == s.commit_index
                &&& s_.staged_leader_commit == if promote { s.commit_index } else { s.staged_leader_commit }
                &&& s_.match_index == if promote {
                    if s.pers_log.len() > 0 {
                        Map::<int, nat>::empty().insert(c.id, s.pers_log.len())
                    } else {
                        Map::<int, nat>::empty()
                    }
                } else {
                    s.match_index
                }
                &&& s_.votes_granted == new_votes
                &&& s_.pending_hs_reqs == s.pending_hs_reqs
                &&& s_.pending_hs_sends == s.pending_hs_sends
                &&& s_.pending_wal_sends.subset_of(if promote { Set::empty() } else { s.pending_wal_sends })
            } else {
                &&& sent == Seq::<AbsMsg>::empty()
                &&& s_ == AbsNodeState { clock: s_.clock, ..s }
            }
        }

        // 5. ProposeAndForward (Rule P2: forward AppendReq BEFORE local WAL sync; match_index UNCHANGED!)
        UnanimeLabel::ProposeAndForward { entry } => {
            let prev_idx = s.vol_log.len();
            let prev_term = log_last_term(s.vol_log);
            let new_idx = prev_idx + 1;
            let req = AbsMsg::AppendReq {
                from: c.id,
                term: s.vol_term,
                prev_idx,
                prev_term,
                idx: new_idx,
                entry,
                leader_commit: s.commit_index,
            };
            &&& s.role == AbsRole::Leader
            &&& s.pers_term == s.vol_term
            &&& entry.term == s.vol_term
            &&& forall|k: int| 0 <= k < sent.len() ==> #[trigger] sent[k] == req
            &&& s_.clock >= s.clock
            &&& s_ == AbsNodeState {
                vol_log: s.vol_log.push(entry),
                clock: s_.clock,
                ..s
            }
        }

        // 6. ReplicateExisting (idx >= 1 => AppendReq; idx == 0 => periodic Heartbeat)
        UnanimeLabel::ReplicateExisting { idx, dst } => {
            &&& s.role == AbsRole::Leader
            &&& s.pers_term == s.vol_term
            &&& 0 <= dst < c.n
            &&& dst != c.id
            &&& idx <= s.vol_log.len()
            &&& if idx == 0 {
                sent == seq![AbsMsg::Heartbeat {
                    from: c.id,
                    term: s.vol_term,
                    prev_idx: s.vol_log.len(),
                    prev_term: log_last_term(s.vol_log),
                    leader_commit: s.commit_index,
                }]
            } else {
                let prev_idx = (idx - 1) as nat;
                let prev_term = if prev_idx == 0 { 0nat } else { s.vol_log[(prev_idx - 1) as int].term };
                sent == seq![AbsMsg::AppendReq {
                    from: c.id,
                    term: s.vol_term,
                    prev_idx,
                    prev_term,
                    idx,
                    entry: s.vol_log[(idx - 1) as int],
                    leader_commit: s.commit_index,
                }]
            }
            &&& s_.clock >= s.clock
            &&& s_ == AbsNodeState { clock: s_.clock, ..s }
        }

        // 6b. CheckQuorumStepDown (Leader loses CheckQuorum in `handle_tick` and steps down to Follower)
        UnanimeLabel::CheckQuorumStepDown => {
            &&& s.role == AbsRole::Leader
            &&& sent == Seq::<AbsMsg>::empty()
            &&& s_.pers_term == s.pers_term
            &&& s_.pers_voted_for == s.pers_voted_for
            &&& s_.pers_log == s.pers_log
            &&& s_.vol_term == s.vol_term
            &&& s_.vol_voted_for == s.vol_voted_for
            &&& s_.vol_log == s.pers_log
            &&& s_.role == AbsRole::Follower
            &&& s_.commit_index == s.commit_index
            &&& s_.staged_leader_commit == s.commit_index
            &&& s_.match_index == s.match_index
            &&& s_.votes_granted == Set::empty()
            &&& s_.pending_hs_reqs == s.pending_hs_reqs
            &&& s_.pending_hs_sends.subset_of(s.pending_hs_sends)
            &&& s_.pending_wal_sends == Set::empty()
            &&& s_.clock >= s.clock
        }

        // 7. PersistLeaderWal (Leader local WAL PersistAck advances pers_log and match_index[id])
        UnanimeLabel::PersistLeaderWal { durable_index } => {
            &&& s.role == AbsRole::Leader
            &&& s.pers_term == s.vol_term
            &&& s.pers_log.len() < durable_index <= s.vol_log.len()
            &&& sent == Seq::<AbsMsg>::empty()
            &&& s_.clock >= s.clock
            &&& s_ == AbsNodeState {
                pers_log: s.vol_log.take(durable_index as int),
                match_index: s.match_index.insert(c.id, durable_index),
                clock: s_.clock,
                ..s
            }
        }

        // 8. RecvAppendReq (Follower stages vol_log preserving matching duplicates; holds AppendResp behind WAL or HS!)
        UnanimeLabel::RecvAppendReq { from, term, prev_idx, prev_term, entry, leader_commit, fast_durable, window_full } => {
            &&& 0 <= from < c.n
            &&& from != c.id
            &&& s_.clock >= s.clock
            &&& if term < s.vol_term {
                &&& s_ == AbsNodeState { clock: s_.clock, ..s }
                &&& (sent == Seq::<AbsMsg>::empty()
                    || (s.pers_term >= term && sent == seq![AbsMsg::AppendReject {
                        from: c.id,
                        to: from,
                        term: s.pers_term,
                    }]))
            } else {
                let term_changed = term > s.vol_term;
                let became_f = term_changed || s.role != AbsRole::Follower;
                let base_log = if became_f { s.pers_log } else { s.vol_log };
                let base_vote = if term_changed { -1int } else { s.vol_voted_for };
                let base_votes = if became_f { Set::empty() } else { s.votes_granted };
                let base_staged = if became_f { s.commit_index } else { s.staged_leader_commit };
                let base_hs = if term_changed { Set::empty() } else { s.pending_hs_sends };
                let base_wal = if term_changed { Set::empty() } else { s.pending_wal_sends };
                let hs_needed = term_changed || s.pers_term < term;
                let base_hs_reqs = if hs_needed {
                    s.pending_hs_reqs.insert((term, base_vote))
                } else {
                    s.pending_hs_reqs
                };
                let prev_ok = prev_idx == 0
                    || (prev_idx <= base_log.len() && base_log[(prev_idx - 1) as int].term == prev_term);
                let prev_durable = prev_idx <= s.pers_log.len()
                    && (prev_idx == 0 || s.pers_log[(prev_idx - 1) as int].term == prev_term);
                let idx = prev_idx + 1;
                let already_matches = idx <= base_log.len() && base_log[(idx - 1) as int].term == entry.term;
                if prev_ok && !window_full && fast_durable {
                    let ack = AbsMsg::AppendResp {
                        from: c.id,
                        to: from,
                        term,
                        match_idx: idx,
                    };
                    let new_commit = if leader_commit > s.commit_index {
                        max_nat(s.commit_index, min_nat(leader_commit, idx))
                    } else {
                        s.commit_index
                    };
                    &&& already_matches
                    &&& idx <= s.pers_log.len()
                    &&& s.pers_log[(idx - 1) as int].term == entry.term
                    &&& s_.pers_term == s.pers_term
                    &&& s_.pers_voted_for == s.pers_voted_for
                    &&& s_.pers_log == s.pers_log
                    &&& s_.vol_term == term
                    &&& s_.vol_voted_for == base_vote
                    &&& s_.vol_log == base_log
                    &&& s_.role == AbsRole::Follower
                    &&& s_.commit_index == new_commit
                    &&& s_.staged_leader_commit == base_staged
                    &&& s_.match_index == s.match_index
                    &&& s_.votes_granted == base_votes
                    &&& s_.pending_hs_reqs == base_hs_reqs
                    &&& s_.pending_wal_sends.subset_of(base_wal)
                    &&& if hs_needed {
                        sent == Seq::<AbsMsg>::empty()
                        && s_.pending_hs_sends.subset_of(base_hs.insert(ack))
                    } else {
                        (sent == Seq::<AbsMsg>::empty() || sent == seq![ack])
                        && s_.pending_hs_sends == base_hs
                    }
                } else if prev_ok && !window_full {
                    let new_log = if already_matches {
                        base_log
                    } else {
                        base_log.take(prev_idx as int).push(entry)
                    };
                    let new_commit = if leader_commit > s.commit_index && prev_durable {
                        max_nat(s.commit_index, min_nat(leader_commit, prev_idx))
                    } else {
                        s.commit_index
                    };
                    let new_staged = if leader_commit > s.commit_index {
                        max_nat(base_staged, min_nat(leader_commit, idx))
                    } else {
                        base_staged
                    };
                    let ack = AbsMsg::AppendResp {
                        from: c.id,
                        to: from,
                        term,
                        match_idx: idx,
                    };
                    &&& sent == Seq::<AbsMsg>::empty()
                    &&& s_.pers_term == s.pers_term
                    &&& s_.pers_voted_for == s.pers_voted_for
                    &&& s_.pers_log == s.pers_log
                    &&& s_.vol_term == term
                    &&& s_.vol_voted_for == base_vote
                    &&& s_.vol_log == new_log
                    &&& s_.role == AbsRole::Follower
                    &&& s_.commit_index == new_commit
                    &&& s_.staged_leader_commit == new_staged
                    &&& s_.match_index == s.match_index
                    &&& s_.votes_granted == base_votes
                    &&& s_.pending_hs_reqs == base_hs_reqs
                    &&& s_.pending_hs_sends == base_hs
                    &&& s_.pending_wal_sends.subset_of(base_wal.insert(ack))
                } else {
                    let rej = AbsMsg::AppendReject {
                        from: c.id,
                        to: from,
                        term,
                    };
                    &&& s_.pers_term == s.pers_term
                    &&& s_.pers_voted_for == s.pers_voted_for
                    &&& s_.pers_log == s.pers_log
                    &&& s_.vol_term == term
                    &&& s_.vol_voted_for == base_vote
                    &&& s_.vol_log == base_log
                    &&& s_.role == AbsRole::Follower
                    &&& (s_.commit_index == s.commit_index
                        || (window_full && leader_commit > s.commit_index && prev_durable
                            && s_.commit_index == max_nat(s.commit_index, min_nat(leader_commit, prev_idx))))
                    &&& s_.staged_leader_commit == base_staged
                    &&& s_.match_index == s.match_index
                    &&& s_.votes_granted == base_votes
                    &&& s_.pending_hs_reqs == base_hs_reqs
                    &&& s_.pending_wal_sends.subset_of(base_wal)
                    &&& if hs_needed {
                        sent == Seq::<AbsMsg>::empty()
                        && s_.pending_hs_sends.subset_of(base_hs.insert(rej))
                    } else {
                        (sent == Seq::<AbsMsg>::empty() || sent == seq![rej])
                        && s_.pending_hs_sends == base_hs
                    }
                }
            }
        }

        // 9. RecvHeartbeat (Empty AppendReq { entry: None })
        UnanimeLabel::RecvHeartbeat { from, term, prev_idx, prev_term, leader_commit } => {
            &&& 0 <= from < c.n
            &&& from != c.id
            &&& s_.clock >= s.clock
            &&& if term < s.vol_term {
                &&& s_ == AbsNodeState { clock: s_.clock, ..s }
                &&& (sent == Seq::<AbsMsg>::empty()
                    || (s.pers_term >= term && sent == seq![AbsMsg::AppendReject {
                        from: c.id,
                        to: from,
                        term: s.pers_term,
                    }]))
            } else {
                let term_changed = term > s.vol_term;
                let became_f = term_changed || s.role != AbsRole::Follower;
                let base_log = if became_f { s.pers_log } else { s.vol_log };
                let base_vote = if term_changed { -1int } else { s.vol_voted_for };
                let base_votes = if became_f { Set::empty() } else { s.votes_granted };
                let base_staged = if became_f { s.commit_index } else { s.staged_leader_commit };
                let base_hs = if term_changed { Set::empty() } else { s.pending_hs_sends };
                let base_wal = if term_changed { Set::empty() } else { s.pending_wal_sends };
                let hs_needed = term_changed || s.pers_term < term;
                let base_hs_reqs = if hs_needed {
                    s.pending_hs_reqs.insert((term, base_vote))
                } else {
                    s.pending_hs_reqs
                };
                let prev_ok = prev_idx <= s.pers_log.len()
                    && (prev_idx == 0 || s.pers_log[(prev_idx - 1) as int].term == prev_term);
                let accept_commit = if leader_commit > s.commit_index {
                    max_nat(s.commit_index, min_nat(leader_commit, prev_idx))
                } else {
                    s.commit_index
                };
                let accept_resp = if prev_idx >= 1 {
                    AbsMsg::AppendResp {
                        from: c.id,
                        to: from,
                        term,
                        match_idx: prev_idx,
                    }
                } else {
                    AbsMsg::AppendReject {
                        from: c.id,
                        to: from,
                        term,
                    }
                };
                let reject_resp = AbsMsg::AppendReject {
                    from: c.id,
                    to: from,
                    term,
                };
                &&& s_.pers_term == s.pers_term
                &&& s_.pers_voted_for == s.pers_voted_for
                &&& s_.pers_log == s.pers_log
                &&& s_.vol_term == term
                &&& s_.vol_voted_for == base_vote
                &&& s_.vol_log == base_log
                &&& s_.role == AbsRole::Follower
                &&& s_.staged_leader_commit == base_staged
                &&& s_.match_index == s.match_index
                &&& s_.votes_granted == base_votes
                &&& s_.pending_hs_reqs == base_hs_reqs
                &&& s_.pending_wal_sends.subset_of(base_wal)
                &&& (
                    (prev_ok
                        && s_.commit_index == accept_commit
                        && if hs_needed {
                            sent == Seq::<AbsMsg>::empty()
                            && s_.pending_hs_sends.subset_of(base_hs.insert(accept_resp))
                        } else {
                            (sent == Seq::<AbsMsg>::empty() || sent == seq![accept_resp])
                            && s_.pending_hs_sends == base_hs
                        })
                    || (s_.commit_index == s.commit_index
                        && if hs_needed {
                            sent == Seq::<AbsMsg>::empty()
                            && s_.pending_hs_sends.subset_of(base_hs.insert(reject_resp))
                        } else {
                            (sent == Seq::<AbsMsg>::empty() || sent == seq![reject_resp])
                            && s_.pending_hs_sends == base_hs
                        })
                )
            }
        }

        // 10. PersistFollowerWal (Follower WAL PersistAck advances pers_log and releases/promotes held AppendResp)
        UnanimeLabel::PersistFollowerWal { durable_index, new_commit } => {
            let new_pers_log = follower_wal_pers_log(s.pers_log, s.vol_log, durable_index);
            let commit_cap = min_nat(s.staged_leader_commit, min_nat(durable_index, new_pers_log.len()));
            &&& s.role != AbsRole::Leader
            &&& 1 <= durable_index <= s.vol_log.len()
            &&& s.vol_log[(durable_index - 1) as int].term <= s.pers_term
            &&& (new_commit == s.commit_index || (s.commit_index < new_commit <= commit_cap))
            &&& wal_flush_valid(c.id, s.pending_wal_sends, s_, sent)
            &&& s_.pers_term == s.pers_term
            &&& s_.pers_voted_for == s.pers_voted_for
            &&& s_.pers_log == new_pers_log
            &&& s_.vol_term == s.vol_term
            &&& s_.vol_voted_for == s.vol_voted_for
            &&& s_.vol_log == s.vol_log
            &&& s_.role == s.role
            &&& s_.commit_index == new_commit
            &&& s_.staged_leader_commit == s.staged_leader_commit
            &&& s_.match_index == s.match_index
            &&& s_.votes_granted == s.votes_granted
            &&& s_.pending_hs_reqs == s.pending_hs_reqs
            &&& (forall|m: AbsMsg| #[trigger] s_.pending_hs_sends.contains(m) ==>
                s.pending_hs_sends.contains(m)
                || (s.pending_wal_sends.contains(m) && wal_msg_durable(c.id, s_, m)))
            &&& s_.pending_wal_sends.subset_of(s.pending_wal_sends)
            &&& s_.clock >= s.clock
        }

        // 10b. DropStaleWal (P1-4: stale WAL PersistAck drops obsolete pending_wal_sends, zero wire sends)
        UnanimeLabel::DropStaleWal => {
            &&& sent == Seq::<AbsMsg>::empty()
            &&& s_.pending_wal_sends.subset_of(s.pending_wal_sends)
            &&& s_.clock >= s.clock
            &&& s_ == AbsNodeState {
                pending_wal_sends: s_.pending_wal_sends,
                clock: s_.clock,
                ..s
            }
        }

        // 10c. BeginFollowerWal (host takes a write that replaces pers_log[keep..], zero wire sends)
        UnanimeLabel::BeginFollowerWal { keep } => {
            &&& sent == Seq::<AbsMsg>::empty()
            &&& s.role != AbsRole::Leader
            &&& keep < s.pers_log.len()
            &&& keep < s.vol_log.len()
            &&& s.pers_log[keep as int].term != s.vol_log[keep as int].term
            &&& s_ == AbsNodeState { pers_log: s.pers_log.take(keep as int), ..s }
        }

        // 11. RecvAppendResp
        UnanimeLabel::RecvAppendResp { from, term, match_idx } => {
            &&& 0 <= from < c.n
            &&& sent == Seq::<AbsMsg>::empty()
            &&& s_.clock >= s.clock
            &&& if term > s.vol_term {
                s_ == AbsNodeState {
                    vol_term: term,
                    vol_voted_for: -1,
                    vol_log: s.pers_log,
                    role: AbsRole::Follower,
                    commit_index: s.commit_index,
                    staged_leader_commit: s.commit_index,
                    votes_granted: Set::empty(),
                    pending_hs_reqs: s.pending_hs_reqs.insert((term, -1int)),
                    pending_hs_sends: Set::empty(),
                    pending_wal_sends: Set::empty(),
                    clock: s_.clock,
                    ..s
                }
            } else if s.role == AbsRole::Leader && term == s.vol_term && from != c.id && match_idx > match_of(s.match_index, from) {
                s_ == AbsNodeState {
                    match_index: s.match_index.insert(from, match_idx),
                    clock: s_.clock,
                    ..s
                }
            } else {
                s_ == AbsNodeState { clock: s_.clock, ..s }
            }
        }

        // 12. RecvAppendReject
        UnanimeLabel::RecvAppendReject { from, term } => {
            &&& 0 <= from < c.n
            &&& sent == Seq::<AbsMsg>::empty()
            &&& s_.clock >= s.clock
            &&& if term > s.vol_term {
                s_ == AbsNodeState {
                    vol_term: term,
                    vol_voted_for: -1,
                    vol_log: s.pers_log,
                    role: AbsRole::Follower,
                    commit_index: s.commit_index,
                    staged_leader_commit: s.commit_index,
                    votes_granted: Set::empty(),
                    pending_hs_reqs: s.pending_hs_reqs.insert((term, -1int)),
                    pending_hs_sends: Set::empty(),
                    pending_wal_sends: Set::empty(),
                    clock: s_.clock,
                    ..s
                }
            } else {
                s_ == AbsNodeState { clock: s_.clock, ..s }
            }
        }

        // 13. AdvanceCommit (Quorum durable match_index + current-term entry + LeaseGuard deferral at `now`)
        UnanimeLabel::AdvanceCommit { new_commit, quorum, now } => {
            &&& s.role == AbsRole::Leader
            &&& s.pers_term == s.vol_term
            &&& new_commit > s.commit_index
            &&& new_commit <= s.vol_log.len()
            &&& s.vol_log[(new_commit - 1) as int].term == s.vol_term
            &&& is_quorum(quorum, c.n)
            &&& forall|p: int| quorum.contains(p) ==> match_of(s.match_index, p) >= new_commit
            &&& prior_term_deferral_met(s.vol_log, s.vol_term, c.lease_delta, now)
            &&& sent == Seq::<AbsMsg>::empty()
            &&& s_.clock >= s.clock
            &&& s_ == AbsNodeState {
                commit_index: new_commit,
                clock: s_.clock,
                ..s
            }
        }

        // 14. LeaseGuardRead (Read-only authorization check)
        UnanimeLabel::LeaseGuardRead { key, now, mode_b } => {
            &&& lease_read_allowed(s, c.lease_delta, key, now, mode_b)
            &&& sent == Seq::<AbsMsg>::empty()
            &&& s_ == s
        }

        // 15. CrashAndRestart (Reset all volatile state from durable PersistedState)
        UnanimeLabel::CrashAndRestart => {
            &&& sent == Seq::<AbsMsg>::empty()
            &&& s_ == AbsNodeState {
                pers_term: s.pers_term,
                pers_voted_for: s.pers_voted_for,
                pers_log: s.pers_log,
                vol_term: s.pers_term,
                vol_voted_for: s.pers_voted_for,
                vol_log: s.pers_log,
                role: AbsRole::Follower,
                commit_index: 0,
                staged_leader_commit: 0,
                match_index: Map::empty(),
                votes_granted: Set::empty(),
                pending_hs_reqs: Set::empty(),
                pending_hs_sends: Set::empty(),
                pending_wal_sends: Set::empty(),
                clock: s_.clock,
            }
        }
    }
}

// ---------------------------------------------------------------------------
// LogProtocol & LocalInv instantiation
// ---------------------------------------------------------------------------

pub struct UnanimeProto;

impl LogProtocol for UnanimeProto {
    type State = AbsNodeState;
    type Field = UnanimeField;
    type Value = UnanimeValue;
    type Label = UnanimeLabel;
    type Msg = AbsMsg;
    type Consts = UnanimeConsts;
    type Mark = UnanimeMark;

    open spec fn mark_expose(m: Self::Mark) -> bool {
        match m {
            UnanimeMark::ExposeHardState(_, _) | UnanimeMark::ExposeWal(_) => true,
            UnanimeMark::ConfirmHardState(_, _) | UnanimeMark::ConfirmWal(_) => false,
        }
    }

    open spec fn init() -> Self::State {
        init_node_state()
    }

    open spec fn apply(s: Self::State, f: Self::Field, v: Self::Value) -> Self::State {
        apply_field(s, f, v)
    }

    open spec fn enabled(_s: Self::State, _e: Entry<Self>) -> bool {
        true
    }

    open spec fn action_holds(
        label: Self::Label,
        s: Self::State,
        s_: Self::State,
        c: Self::Consts,
        sent: Seq<Self::Msg>,
    ) -> bool {
        unanime_action_holds(label, s, s_, c, sent)
    }

    open spec fn init_ok(s: Self::State, _c: Self::Consts) -> bool {
        s == init_node_state()
    }

    open spec fn next(s: Self::State, s_: Self::State, c: Self::Consts) -> bool {
        exists|label: UnanimeLabel, sent: Seq<AbsMsg>|
            unanime_action_holds(label, s, s_, c, sent)
    }

    proof fn lemma_init_ok(_c: Self::Consts) {}

    proof fn lemma_action_next(
        label: Self::Label,
        s: Self::State,
        s_: Self::State,
        c: Self::Consts,
        sent: Seq<Self::Msg>,
    ) {
        assert(unanime_action_holds(label, s, s_, c, sent));
    }
}

impl LocalInv for UnanimeProto {
    open spec fn label_compatible(label: Self::Label, trigger: Option<Entry<Self>>) -> bool {
        match label {
            UnanimeLabel::RecvVoteReq { from, term, last_log_term, last_log_idx, .. } =>
                trigger == Some(Entry::<Self>::Recv(
                    from,
                    AbsMsg::VoteReq { from, term, last_log_term, last_log_idx },
                )),
            UnanimeLabel::RecvVoteResp { from, term, granted } => match trigger {
                Some(Entry::<Self>::Recv(
                    src,
                    AbsMsg::VoteResp { from: f, term: t, granted: g, .. },
                )) => src == from && f == from && t == term && g == granted,
                _ => false,
            },
            UnanimeLabel::RecvAppendReq { from, term, prev_idx, prev_term, entry, leader_commit, .. } =>
                trigger == Some(Entry::<Self>::Recv(
                    from,
                    AbsMsg::AppendReq {
                        from,
                        term,
                        prev_idx,
                        prev_term,
                        idx: prev_idx + 1,
                        entry,
                        leader_commit,
                    },
                )),
            UnanimeLabel::RecvHeartbeat { from, term, prev_idx, prev_term, leader_commit } =>
                trigger == Some(Entry::<Self>::Recv(
                    from,
                    AbsMsg::Heartbeat {
                        from,
                        term,
                        prev_idx,
                        prev_term,
                        leader_commit,
                    },
                )),
            UnanimeLabel::RecvAppendResp { from, term, match_idx } => match trigger {
                Some(Entry::<Self>::Recv(
                    src,
                    AbsMsg::AppendResp { from: f, term: t, match_idx: m, .. },
                )) => src == from && f == from && t == term && m == match_idx,
                _ => false,
            },
            UnanimeLabel::RecvAppendReject { from, term } => match trigger {
                Some(Entry::<Self>::Recv(
                    src,
                    AbsMsg::AppendReject { from: f, term: t, .. },
                )) => src == from && f == from && t == term,
                _ => false,
            },
            _ => trigger == Some(Entry::<Self>::Tick),
        }
    }

    open spec fn dst_ok(label: Self::Label, _trigger: Option<Entry<Self>>, dst: int) -> bool {
        match label {
            UnanimeLabel::ReplicateExisting { dst: d, .. } => dst == d,
            UnanimeLabel::RecvVoteReq { from, .. } => dst == from,
            UnanimeLabel::RecvAppendReq { from, .. } => dst == from,
            UnanimeLabel::RecvHeartbeat { from, .. } => dst == from,
            _ => true,
        }
    }
}

/// Local routing invariant enforced on every `Entry::Send(dst, msg)` (carried in `node_scope`/`admits`):
/// response messages always address the peer named in their `to` field.
pub open spec fn msg_dst_matches(dst: int, msg: AbsMsg) -> bool {
    match msg {
        AbsMsg::VoteResp { to, .. } => dst == to,
        AbsMsg::AppendResp { to, .. } => dst == to,
        AbsMsg::AppendReject { to, .. } => dst == to,
        AbsMsg::VoteReq { .. } | AbsMsg::AppendReq { .. } | AbsMsg::Heartbeat { .. } => true,
    }
}

// ---------------------------------------------------------------------------
// Distributed Model (`UnanimeDState`) & Phase 2 Safety Properties
// ---------------------------------------------------------------------------

/// Distributed state composed across `cfg.n` replicas plus network and ghost witnesses.
pub struct UnanimeDState {
    pub nodes: Seq<AbsNodeState>,
    pub net: Set<AbsPkt>,
    /// All `(1-based idx, entry)` pairs ever committed by any leader.
    pub committed: Set<(nat, AbsEntry)>,
    /// Unique leader elected in term `t` (ghost history).
    pub term_leader: Map<nat, int>,
    /// Vote quorum that elected `term_leader[t]` (ghost history).
    pub term_quorum: Map<nat, Set<int>>,
    /// Monotonically growing log of the unique leader of term `t` (ghost history).
    pub term_log: Map<nat, Seq<AbsEntry>>,
    /// Highest durable `pers_log` length reached by the leader of term `t` while leading `t`.
    pub leader_durable_max: Map<nat, nat>,
    /// Durable vote history: `(voter, term) -> candidate` once voter persisted vote in `term`.
    pub voted_hist: Map<(int, nat), int>,
    /// Candidate's durable log `(last_log_term, last_log_idx)` checked when `voter` granted vote in `term`.
    pub vote_cand_log: Map<(int, nat), (nat, nat)>,
    /// Candidate's full durable log snapshot when `candidate` staged term `t`.
    pub cand_req_log: Map<(int, nat), Seq<AbsEntry>>,
    /// Commit witnesses `(term, idx) -> quorum` recorded on every `AdvanceCommit`.
    pub commit_quorums: Map<(nat, nat), Set<int>>,
    /// Chronological election epoch assigned to each elected term `t` (strictly increasing).
    pub term_epoch: Map<nat, nat>,
    /// Next unused election epoch counter.
    pub next_epoch: nat,
}

/// Top-level safety property 1: At most one Leader per term.
pub open spec fn election_safety(cfg: UnanimeCfg, ds: UnanimeDState) -> bool {
    forall|s1: int, s2: int|
        0 <= s1 < cfg.n && 0 <= s2 < cfg.n
        && ds.nodes[s1].role == AbsRole::Leader
        && ds.nodes[s2].role == AbsRole::Leader
        && ds.nodes[s1].vol_term == ds.nodes[s2].vol_term
        ==> s1 == s2
}

/// Top-level safety property 2: Log Matching across all durable and volatile logs.
pub open spec fn log_matching(cfg: UnanimeCfg, ds: UnanimeDState) -> bool {
    &&& forall|s1: int, s2: int, idx: nat|
        0 <= s1 < cfg.n && 0 <= s2 < cfg.n
        && 1 <= idx <= ds.nodes[s1].pers_log.len()
        && 1 <= idx <= ds.nodes[s2].pers_log.len()
        && ds.nodes[s1].pers_log[(idx - 1) as int].term == ds.nodes[s2].pers_log[(idx - 1) as int].term
        ==> ds.nodes[s1].pers_log.take(idx as int) =~= ds.nodes[s2].pers_log.take(idx as int)
    &&& forall|s1: int, s2: int, idx: nat|
        0 <= s1 < cfg.n && 0 <= s2 < cfg.n
        && 1 <= idx <= ds.nodes[s1].vol_log.len()
        && 1 <= idx <= ds.nodes[s2].vol_log.len()
        && ds.nodes[s1].vol_log[(idx - 1) as int].term == ds.nodes[s2].vol_log[(idx - 1) as int].term
        ==> ds.nodes[s1].vol_log.take(idx as int) =~= ds.nodes[s2].vol_log.take(idx as int)
}

/// Top-level safety property 3: State Machine Safety (no two committed entries at same index differ).
pub open spec fn state_machine_safety(ds: UnanimeDState) -> bool {
    forall|idx: nat, e1: AbsEntry, e2: AbsEntry|
        ds.committed.contains((idx, e1)) && ds.committed.contains((idx, e2)) ==> e1 == e2
}

/// Top-level safety property 4: Leader Completeness (Raft Fig. 3):
/// Any prefix committed in term `t_c` is present in the log of every leader of term `t >= t_c`.
pub open spec fn leader_completeness(cfg: UnanimeCfg, ds: UnanimeDState) -> bool {
    forall|s: int, t_c: nat, c_idx: nat|
        #![trigger ds.nodes[s], ds.commit_quorums.contains_key((t_c, c_idx))]
        0 <= s < cfg.n
        && ds.nodes[s].role == AbsRole::Leader
        && ds.commit_quorums.contains_key((t_c, c_idx))
        && ds.nodes[s].vol_term >= t_c
        ==> c_idx <= ds.nodes[s].vol_log.len()
            && ds.nodes[s].vol_log.take(c_idx as int) =~= ds.term_log[t_c].take(c_idx as int)
}

/// Top-level safety property 5: Deferred-Persistence Safety (Unanime Rules P1 & P2 / NC1 & NC6).
pub open spec fn deferred_persistence_safety(cfg: UnanimeCfg, ds: UnanimeDState) -> bool {
    // Rule P1 (NC1): No VoteReq or granted VoteResp on the wire without durable pers_term >= term.
    &&& forall|p: AbsPkt| ds.net.contains(p) ==> match p.msg {
        AbsMsg::VoteReq { from, term, .. } =>
            0 <= from < cfg.n
            && ds.nodes[from].pers_term >= term
            && (ds.nodes[from].pers_term == term ==> ds.nodes[from].pers_voted_for == from),
        AbsMsg::VoteResp { from, to, term, granted } =>
            0 <= from < cfg.n
            && ds.nodes[from].pers_term >= term
            && (granted && ds.nodes[from].pers_term == term ==> ds.nodes[from].pers_voted_for == to),
        AbsMsg::AppendResp { from, term, match_idx, .. } =>
            0 <= from < cfg.n
            && ds.nodes[from].pers_term >= term
            && match_idx >= 1,
        AbsMsg::AppendReject { from, term, .. } =>
            0 <= from < cfg.n
            && ds.nodes[from].pers_term >= term,
        AbsMsg::AppendReq { .. } | AbsMsg::Heartbeat { .. } => true,
    }
    // Rule P2 (NC6): No leader counts its own unsynced entry toward quorum (`match_index[s] <= pers_log.len()`).
    &&& forall|s: int| 0 <= s < cfg.n && ds.nodes[s].role == AbsRole::Leader ==>
        match_of(ds.nodes[s].match_index, s) <= ds.nodes[s].pers_log.len()
        && ds.nodes[s].pers_term == ds.nodes[s].vol_term
}

/// Top-level safety property 6: LeaseGuard Read Safety (no non-leader, unsynced, or stale-term Mode B read).
pub open spec fn leaseguard_read_safety(cfg: UnanimeCfg, ds: UnanimeDState) -> bool {
    forall|s: int, key: nat, now: nat, mode_b: bool|
        0 <= s < cfg.n && lease_read_allowed(ds.nodes[s], cfg.lease_delta, key, now, mode_b) ==> {
            &&& ds.nodes[s].role == AbsRole::Leader
            &&& ds.nodes[s].pers_term == ds.nodes[s].vol_term
            &&& 1 <= ds.nodes[s].commit_index <= ds.nodes[s].vol_log.len()
            &&& (mode_b ==> ds.nodes[s].vol_log[(ds.nodes[s].commit_index - 1) as int].term == ds.nodes[s].vol_term)
            &&& ds.committed.contains((ds.nodes[s].commit_index, ds.nodes[s].vol_log[(ds.nodes[s].commit_index - 1) as int]))
        }
}

/// Combined Phase 2 safety bundle.
pub open spec fn unanime_safety(cfg: UnanimeCfg, ds: UnanimeDState) -> bool {
    &&& election_safety(cfg, ds)
    &&& log_matching(cfg, ds)
    &&& state_machine_safety(ds)
    &&& leader_completeness(cfg, ds)
    &&& deferred_persistence_safety(cfg, ds)
    &&& leaseguard_read_safety(cfg, ds)
}

// ---------------------------------------------------------------------------
// Inductive Invariant (`unanime_dinv`) with opaque decomposition
// ---------------------------------------------------------------------------

#[verifier::opaque]
pub open spec fn durably_acked(
    net: Set<AbsPkt>,
    term_leader: Map<nat, int>,
    term_log: Map<nat, Seq<AbsEntry>>,
    leader_durable_max: Map<nat, nat>,
    t_c: nat,
    idx: nat,
    p: int,
) -> bool {
    &&& term_log.contains_key(t_c)
    &&& term_leader.contains_key(t_c)
    &&& 1 <= idx <= term_log[t_c].len()
    &&& term_log[t_c][(idx - 1) as int].term == t_c
    &&& (
        (term_leader[t_c] == p
            && leader_durable_max.contains_key(t_c)
            && leader_durable_max[t_c] >= idx)
        || exists|m: nat| m >= idx && net.contains(AbsPkt {
            src: p,
            dst: term_leader[t_c],
            msg: AbsMsg::AppendResp {
                from: p,
                to: term_leader[t_c],
                term: t_c,
                match_idx: m,
            },
        })
    )
}

pub open spec fn node_durably_acked(ds: UnanimeDState, t_c: nat, idx: nat, p: int) -> bool {
    durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p)
}

#[verifier::opaque]
pub open spec fn committed_at_or_before(
    commit_quorums: Map<(nat, nat), Set<int>>,
    term_log: Map<nat, Seq<AbsEntry>>,
    t_bound: nat,
    idx: nat,
    e: AbsEntry,
) -> bool {
    exists|t_c: nat, c_idx: nat|
        commit_quorums.contains_key((t_c, c_idx))
        && t_c <= t_bound
        && term_log.contains_key(t_c)
        && 1 <= idx <= c_idx <= term_log[t_c].len()
        && term_log[t_c][(c_idx - 1) as int].term == t_c
        && term_log[t_c][(idx - 1) as int] == e
}

proof fn lemma_committed_at_or_before_mono(
    cq: Map<(nat, nat), Set<int>>,
    cq_: Map<(nat, nat), Set<int>>,
    tl: Map<nat, Seq<AbsEntry>>,
    tl_: Map<nat, Seq<AbsEntry>>,
    t1: nat,
    t2: nat,
    idx: nat,
    e: AbsEntry,
)
    requires
        t1 <= t2,
        forall|k: (nat, nat)| cq.contains_key(k) ==> cq_.contains_key(k),
        forall|t: nat| tl.contains_key(t) ==> tl_.contains_key(t) && is_prefix(tl[t], tl_[t]),
        committed_at_or_before(cq, tl, t1, idx, e),
    ensures
        committed_at_or_before(cq_, tl_, t2, idx, e),
{
    reveal(committed_at_or_before);
    let (t_c, c_idx) = choose|t_c: nat, c_idx: nat|
        cq.contains_key((t_c, c_idx))
        && t_c <= t1
        && tl.contains_key(t_c)
        && 1 <= idx <= c_idx <= tl[t_c].len()
        && tl[t_c][(c_idx - 1) as int].term == t_c
        && tl[t_c][(idx - 1) as int] == e;
    assert(tl_[t_c].take(tl[t_c].len() as int) =~= tl[t_c]);
    assert(tl_[t_c][(c_idx - 1) as int] == tl[t_c][(c_idx - 1) as int]);
    assert(tl_[t_c][(idx - 1) as int] == tl[t_c][(idx - 1) as int]);
    assert(cq_.contains_key((t_c, c_idx)) && t_c <= t2 && tl_.contains_key(t_c)
        && 1 <= idx <= c_idx <= tl_[t_c].len()
        && tl_[t_c][(c_idx - 1) as int].term == t_c
        && tl_[t_c][(idx - 1) as int] == e);
}

proof fn lemma_committed_at_or_before_intro(
    cq: Map<(nat, nat), Set<int>>,
    tl: Map<nat, Seq<AbsEntry>>,
    t_c: nat,
    c_idx: nat,
    t_bound: nat,
    idx: nat,
    e: AbsEntry,
)
    requires
        cq.contains_key((t_c, c_idx)),
        t_c <= t_bound,
        tl.contains_key(t_c),
        1 <= idx <= c_idx <= tl[t_c].len(),
        tl[t_c][(c_idx - 1) as int].term == t_c,
        tl[t_c][(idx - 1) as int] == e,
    ensures
        committed_at_or_before(cq, tl, t_bound, idx, e),
{
    reveal(committed_at_or_before);
}

proof fn lemma_committed_at_or_before_matches_term_log(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    t_bound: nat,
    term: nat,
    idx: nat,
    e: AbsEntry,
)
    requires
        inv_committed(cfg, ds),
        committed_at_or_before(ds.commit_quorums, ds.term_log, t_bound, idx, e),
        t_bound <= term,
        ds.term_log.contains_key(term),
    ensures
        1 <= idx <= ds.term_log[term].len(),
        ds.term_log[term][(idx - 1) as int] == e,
{
    reveal(committed_at_or_before);
    reveal(inv_committed);
    let (t_c, c_idx) = choose|t_c: nat, c_idx: nat|
        ds.commit_quorums.contains_key((t_c, c_idx))
        && t_c <= t_bound
        && ds.term_log.contains_key(t_c)
        && 1 <= idx <= c_idx <= ds.term_log[t_c].len()
        && ds.term_log[t_c][(c_idx - 1) as int].term == t_c
        && ds.term_log[t_c][(idx - 1) as int] == e;
    if term > t_c {
        assert(term_contains_prefix(ds.term_log, term, t_c, c_idx));
        assert(ds.term_log[term].take(c_idx as int)[(idx - 1) as int]
            == ds.term_log[t_c].take(c_idx as int)[(idx - 1) as int]);
    }
}

pub open spec fn term_contains_prefix(term_log: Map<nat, Seq<AbsEntry>>, t_hi: nat, t_c: nat, idx: nat) -> bool {
    &&& term_log.contains_key(t_hi)
    &&& term_log.contains_key(t_c)
    &&& idx <= term_log[t_hi].len()
    &&& idx <= term_log[t_c].len()
    &&& term_log[t_hi].take(idx as int) =~= term_log[t_c].take(idx as int)
}

pub open spec fn log_refines_term_logs(lg: Seq<AbsEntry>, term_log: Map<nat, Seq<AbsEntry>>) -> bool {
    &&& log_terms_mono(lg)
    &&& forall|j: int| 0 <= j < lg.len() ==> {
        let e = #[trigger] lg[j];
        &&& e.term >= 1
        &&& term_log.contains_key(e.term)
        &&& j < term_log[e.term].len()
        &&& lg.take(j + 1) =~= term_log[e.term].take(j + 1)
    }
}

#[verifier::opaque]
pub open spec fn committed_idx_at_or_before(
    commit_quorums: Map<(nat, nat), Set<int>>,
    term_log: Map<nat, Seq<AbsEntry>>,
    t_bound: nat,
    idx: nat,
) -> bool {
    exists|t_c: nat, c_idx: nat|
        commit_quorums.contains_key((t_c, c_idx))
        && t_c <= t_bound
        && term_log.contains_key(t_c)
        && 1 <= idx <= c_idx <= term_log[t_c].len()
        && term_log[t_c][(c_idx - 1) as int].term == t_c
}

proof fn lemma_committed_idx_mono(
    cq: Map<(nat, nat), Set<int>>,
    cq_: Map<(nat, nat), Set<int>>,
    tl: Map<nat, Seq<AbsEntry>>,
    tl_: Map<nat, Seq<AbsEntry>>,
    t1: nat,
    t2: nat,
    idx: nat,
)
    requires
        t1 <= t2,
        forall|k: (nat, nat)| cq.contains_key(k) ==> cq_.contains_key(k),
        forall|t: nat| tl.contains_key(t) ==> tl_.contains_key(t) && is_prefix(tl[t], tl_[t]),
        committed_idx_at_or_before(cq, tl, t1, idx),
    ensures
        committed_idx_at_or_before(cq_, tl_, t2, idx),
{
    reveal(committed_idx_at_or_before);
    let (t_c, c_idx) = choose|t_c: nat, c_idx: nat|
        cq.contains_key((t_c, c_idx))
        && t_c <= t1
        && tl.contains_key(t_c)
        && 1 <= idx <= c_idx <= tl[t_c].len()
        && tl[t_c][(c_idx - 1) as int].term == t_c;
    assert(tl_[t_c].take(tl[t_c].len() as int) =~= tl[t_c]);
    assert(tl_[t_c][(c_idx - 1) as int] == tl[t_c][(c_idx - 1) as int]);
    assert(cq_.contains_key((t_c, c_idx)) && t_c <= t2 && tl_.contains_key(t_c)
        && 1 <= idx <= c_idx <= tl_[t_c].len()
        && tl_[t_c][(c_idx - 1) as int].term == t_c);
}

proof fn lemma_committed_idx_le(
    cq: Map<(nat, nat), Set<int>>,
    tl: Map<nat, Seq<AbsEntry>>,
    t_bound: nat,
    idx1: nat,
    idx2: nat,
)
    requires
        1 <= idx2 <= idx1,
        committed_idx_at_or_before(cq, tl, t_bound, idx1),
    ensures
        committed_idx_at_or_before(cq, tl, t_bound, idx2),
{
    reveal(committed_idx_at_or_before);
}

proof fn lemma_committed_idx_intro(
    cq: Map<(nat, nat), Set<int>>,
    tl: Map<nat, Seq<AbsEntry>>,
    t_c: nat,
    c_idx: nat,
    t_bound: nat,
    idx: nat,
)
    requires
        cq.contains_key((t_c, c_idx)),
        t_c <= t_bound,
        tl.contains_key(t_c),
        1 <= idx <= c_idx <= tl[t_c].len(),
        tl[t_c][(c_idx - 1) as int].term == t_c,
    ensures
        committed_idx_at_or_before(cq, tl, t_bound, idx),
{
    reveal(committed_idx_at_or_before);
}

proof fn lemma_committed_idx_from_entry(
    cq: Map<(nat, nat), Set<int>>,
    tl: Map<nat, Seq<AbsEntry>>,
    t_bound: nat,
    idx: nat,
    e: AbsEntry,
)
    requires
        committed_at_or_before(cq, tl, t_bound, idx, e),
    ensures
        committed_idx_at_or_before(cq, tl, t_bound, idx),
{
    reveal(committed_at_or_before);
    reveal(committed_idx_at_or_before);
}

#[verifier::opaque]
pub open spec fn commit_quorum_prefix_in_committed(
    committed: Set<(nat, AbsEntry)>,
    tlog: Seq<AbsEntry>,
    c_idx: nat,
) -> bool {
    forall|k: int| 0 <= k < c_idx ==>
        committed.contains(((k + 1) as nat, #[trigger] tlog[k]))
}

proof fn lemma_commit_quorum_prefix_mem(
    committed: Set<(nat, AbsEntry)>,
    tlog: Seq<AbsEntry>,
    c_idx: nat,
    idx: nat,
)
    requires
        commit_quorum_prefix_in_committed(committed, tlog, c_idx),
        1 <= idx <= c_idx,
    ensures
        committed.contains((idx, tlog[(idx - 1) as int])),
{
    reveal(commit_quorum_prefix_in_committed);
    let k = (idx - 1) as int;
    assert(committed.contains(((k + 1) as nat, tlog[k])));
}

proof fn lemma_commit_quorum_prefix_extend(
    committed: Set<(nat, AbsEntry)>,
    committed_: Set<(nat, AbsEntry)>,
    old_tlog: Seq<AbsEntry>,
    new_tlog: Seq<AbsEntry>,
    c_idx: nat,
)
    requires
        commit_quorum_prefix_in_committed(committed, old_tlog, c_idx),
        committed.subset_of(committed_),
        is_prefix(old_tlog, new_tlog),
        c_idx <= old_tlog.len(),
    ensures
        commit_quorum_prefix_in_committed(committed_, new_tlog, c_idx),
{
    reveal(commit_quorum_prefix_in_committed);
    assert forall|k: int| 0 <= k < c_idx
    implies committed_.contains(((k + 1) as nat, #[trigger] new_tlog[k])) by {
        assert(new_tlog[k] == old_tlog[k]);
        assert(committed.contains(((k + 1) as nat, old_tlog[k])));
    }
}

proof fn lemma_commit_quorum_prefix_intro(
    committed: Set<(nat, AbsEntry)>,
    tlog: Seq<AbsEntry>,
    c_idx: nat,
)
    requires
        c_idx <= tlog.len(),
        committed_prefix(tlog, c_idx).subset_of(committed),
    ensures
        commit_quorum_prefix_in_committed(committed, tlog, c_idx),
{
    reveal(commit_quorum_prefix_in_committed);
    assert forall|k: int| 0 <= k < c_idx
    implies committed.contains(((k + 1) as nat, #[trigger] tlog[k])) by {
        lemma_committed_prefix_mem(tlog, c_idx, ((k + 1) as nat, tlog[k]));
    }
}

#[verifier::opaque]
pub open spec fn pers_matches_vol_in_term(
    pers_log: Seq<AbsEntry>,
    vol_log: Seq<AbsEntry>,
    tlog: Seq<AbsEntry>,
) -> bool {
    forall|k: nat| 1 <= k <= pers_log.len() && k <= tlog.len()
        && (#[trigger] pers_log.take(k as int)) =~= tlog.take(k as int)
        ==> k <= vol_log.len() && vol_log.take(k as int) =~= tlog.take(k as int)
}

proof fn lemma_pers_matches_vol_refl(lg: Seq<AbsEntry>, tlog: Seq<AbsEntry>)
    ensures
        pers_matches_vol_in_term(lg, lg, tlog),
{
    reveal(pers_matches_vol_in_term);
}

proof fn lemma_pers_matches_vol_eq_tlog(pers: Seq<AbsEntry>, tlog: Seq<AbsEntry>)
    ensures
        pers_matches_vol_in_term(pers, tlog, tlog),
{
    reveal(pers_matches_vol_in_term);
}

proof fn lemma_pers_matches_vol_use(
    pers: Seq<AbsEntry>,
    vol: Seq<AbsEntry>,
    tlog: Seq<AbsEntry>,
    k: nat,
)
    requires
        pers_matches_vol_in_term(pers, vol, tlog),
        1 <= k <= pers.len(),
        k <= tlog.len(),
        pers.take(k as int) =~= tlog.take(k as int),
    ensures
        k <= vol.len(),
        vol.take(k as int) =~= tlog.take(k as int),
{
    reveal(pers_matches_vol_in_term);
}

proof fn lemma_pers_matches_vol_extend_tlog(
    pers: Seq<AbsEntry>,
    vol: Seq<AbsEntry>,
    old_tlog: Seq<AbsEntry>,
    entry: AbsEntry,
    term_log: Map<nat, Seq<AbsEntry>>,
    t: nat,
)
    requires
        pers_matches_vol_in_term(pers, vol, old_tlog),
        term_log.contains_key(t),
        term_log[t] == old_tlog,
        entry.term == t,
        log_refines_term_logs(pers, term_log),
    ensures
        pers_matches_vol_in_term(pers, vol, old_tlog.push(entry)),
{
    reveal(pers_matches_vol_in_term);
    let new_tlog = old_tlog.push(entry);
    assert forall|k: nat| 1 <= k <= pers.len() && k <= new_tlog.len()
        && (#[trigger] pers.take(k as int)) =~= new_tlog.take(k as int)
    implies k <= vol.len() && vol.take(k as int) =~= new_tlog.take(k as int) by {
        if k == new_tlog.len() {
            assert(pers.take(k as int)[(k - 1) as int] == new_tlog.take(k as int)[(k - 1) as int]);
            assert(pers[(k - 1) as int] == entry);
            assert(pers[(k - 1) as int].term == t);
            assert(k <= term_log[t].len());
            assert(false);
        }
        assert(k <= old_tlog.len());
        assert(new_tlog.take(k as int) =~= old_tlog.take(k as int));
        assert(pers.take(k as int) =~= old_tlog.take(k as int));
        assert(vol.take(k as int) =~= old_tlog.take(k as int));
    }
}

proof fn lemma_committed_idx_matches_term_log(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    t_bound: nat,
    term: nat,
    idx: nat,
)
    requires
        inv_committed(cfg, ds),
        committed_idx_at_or_before(ds.commit_quorums, ds.term_log, t_bound, idx),
        t_bound <= term,
        ds.term_log.contains_key(term),
    ensures
        1 <= idx <= ds.term_log[term].len(),
        ds.committed.contains((idx, ds.term_log[term][(idx - 1) as int])),
        committed_at_or_before(ds.commit_quorums, ds.term_log, term, idx, ds.term_log[term][(idx - 1) as int]),
{
    reveal(committed_idx_at_or_before);
    reveal(committed_at_or_before);
    reveal(inv_committed);
    let (t_c, c_idx) = choose|t_c: nat, c_idx: nat|
        ds.commit_quorums.contains_key((t_c, c_idx))
        && t_c <= t_bound
        && ds.term_log.contains_key(t_c)
        && 1 <= idx <= c_idx <= ds.term_log[t_c].len()
        && ds.term_log[t_c][(c_idx - 1) as int].term == t_c;
    if term > t_c {
        assert(term_contains_prefix(ds.term_log, term, t_c, c_idx));
        assert(ds.term_log[term].take(c_idx as int)[(idx - 1) as int]
            == ds.term_log[t_c].take(c_idx as int)[(idx - 1) as int]);
        assert(ds.term_log[term][(idx - 1) as int] == ds.term_log[t_c][(idx - 1) as int]);
    }
    assert(commit_quorum_prefix_in_committed(ds.committed, ds.term_log[t_c], c_idx));
    lemma_commit_quorum_prefix_mem(ds.committed, ds.term_log[t_c], c_idx, idx);
    assert(ds.committed.contains((idx, ds.term_log[t_c][(idx - 1) as int])));
}

/// Freshness obligation carried by a staged vote `(term, voted_for)` in `pending_hs_reqs`
/// so out-of-order `PersistHardState` acks transfer the exact proof into `vote_cand_log`.
#[verifier::opaque]
pub open spec fn staged_vote_fresh_raw(
    net: Set<AbsPkt>,
    term_leader: Map<nat, int>,
    term_quorum: Map<nat, Set<int>>,
    term_log: Map<nat, Seq<AbsEntry>>,
    term_epoch: Map<nat, nat>,
    leader_durable_max: Map<nat, nat>,
    cand_req_log: Map<(int, nat), Seq<AbsEntry>>,
    i: int,
    t_hi: nat,
    cand: int,
) -> bool {
    &&& t_hi >= 1
    &&& cand_req_log.contains_key((cand, t_hi))
    &&& ((!term_log.contains_key(t_hi) || term_quorum[t_hi].contains(i)) ==>
        forall|t_c: nat, idx: nat|
            #![trigger durably_acked(net, term_leader, term_log, leader_durable_max, t_c, idx, i)]
            t_c < t_hi
            && durably_acked(net, term_leader, term_log, leader_durable_max, t_c, idx, i)
            && (forall|t_m: nat| t_c < t_m && #[trigger] term_log.contains_key(t_m)
                && (!term_epoch.contains_key(t_hi) || term_epoch[t_m] < term_epoch[t_hi]) ==>
                    term_contains_prefix(term_log, t_m, t_c, idx))
            ==> log_at_least_as_up_to_date(
                log_last_term(cand_req_log[(cand, t_hi)]),
                log_last_idx(cand_req_log[(cand, t_hi)]),
                t_c,
                idx,
            ))
}

pub open spec fn staged_vote_fresh(ds: UnanimeDState, i: int, t_hi: nat, cand: int) -> bool {
    staged_vote_fresh_raw(
        ds.net,
        ds.term_leader,
        ds.term_quorum,
        ds.term_log,
        ds.term_epoch,
        ds.leader_durable_max,
        ds.cand_req_log,
        i,
        t_hi,
        cand,
    )
}

proof fn lemma_staged_vote_fresh_same_acks(
    ds: UnanimeDState,
    ds_: UnanimeDState,
    j: int,
    t0: nat,
    v: int,
)
    requires
        staged_vote_fresh(ds, j, t0, v),
        ds_.term_leader == ds.term_leader,
        ds_.term_quorum == ds.term_quorum,
        ds_.term_log == ds.term_log,
        ds_.term_epoch == ds.term_epoch,
        ds.cand_req_log.contains_key((v, t0)) ==>
            ds_.cand_req_log.contains_key((v, t0)) && ds_.cand_req_log[(v, t0)] == ds.cand_req_log[(v, t0)],
        forall|t_c: nat, idx: nat|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)]
            t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)
            ==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, j),
    ensures
        staged_vote_fresh(ds_, j, t0, v),
{
    reveal(staged_vote_fresh_raw);
}

#[verifier::opaque]
pub open spec fn inv_node_basic(cfg: UnanimeCfg, ds: UnanimeDState, i: int) -> bool {
    let s = ds.nodes[i];
    &&& s.pers_term <= s.vol_term
    &&& (s.pers_voted_for == -1 || (0 <= s.pers_voted_for < cfg.n))
    &&& (s.vol_voted_for == -1 || (0 <= s.vol_voted_for < cfg.n))
    &&& (s.pers_term == s.vol_term && s.pers_voted_for != -1 ==> s.vol_voted_for == s.pers_voted_for)
    &&& (s.pers_voted_for != -1 ==> s.pers_term >= 1
        && ds.voted_hist.contains_key((i, s.pers_term))
        && ds.voted_hist[(i, s.pers_term)] == s.pers_voted_for)
    &&& (s.vol_voted_for != -1 && (s.vol_term > s.pers_term || s.pers_voted_for == -1) ==>
        s.pending_hs_reqs.contains((s.vol_term, s.vol_voted_for)))
    &&& log_refines_term_logs(s.pers_log, ds.term_log)
    &&& log_refines_term_logs(s.vol_log, ds.term_log)
    &&& log_last_term(s.pers_log) <= s.pers_term
    &&& log_last_term(s.vol_log) <= s.vol_term
    &&& (!ds.term_log.contains_key(s.vol_term) ==> s.vol_log == s.pers_log)
    &&& (ds.term_log.contains_key(s.vol_term) ==>
        pers_matches_vol_in_term(s.pers_log, s.vol_log, ds.term_log[s.vol_term]))
    &&& (s.commit_index > 0 ==>
        committed_idx_at_or_before(ds.commit_quorums, ds.term_log, s.vol_term, s.commit_index))
    &&& (forall|j: int| 0 <= j < s.commit_index && j < s.vol_log.len() ==>
        ds.committed.contains(((j + 1) as nat, s.vol_log[j]))
        && committed_at_or_before(ds.commit_quorums, ds.term_log, s.vol_term, (j + 1) as nat, s.vol_log[j]))
    &&& (forall|j: int| 0 <= j < s.commit_index && j < s.pers_log.len() ==>
        ds.committed.contains(((j + 1) as nat, s.pers_log[j]))
        && committed_at_or_before(ds.commit_quorums, ds.term_log, s.vol_term, (j + 1) as nat, s.pers_log[j]))
    &&& (s.staged_leader_commit > 0 ==>
        committed_idx_at_or_before(ds.commit_quorums, ds.term_log, s.vol_term, s.staged_leader_commit))
    &&& (forall|j: int| 0 <= j < s.staged_leader_commit && j < s.vol_log.len() ==>
        ds.committed.contains(((j + 1) as nat, s.vol_log[j]))
        && committed_at_or_before(ds.commit_quorums, ds.term_log, s.vol_term, (j + 1) as nat, s.vol_log[j]))
    &&& (forall|t: nat, v: int| #[trigger] s.pending_hs_reqs.contains((t, v)) ==> {
        &&& t <= s.vol_term
        &&& (v == -1 || (0 <= v < cfg.n))
        &&& (t == s.vol_term && v != -1 ==> s.vol_voted_for == v)
        &&& (v != -1 && (t > s.pers_term || (t == s.pers_term && s.pers_voted_for == -1)) ==>
            staged_vote_fresh(ds, i, t, v)
            && (v != i ==> ds.nodes[v].pers_term >= t)
            && (ds.voted_hist.contains_key((i, t)) ==> ds.voted_hist[(i, t)] == v)
            && (forall|v2: int| s.pending_hs_reqs.contains((t, v2)) && v2 != -1 ==> v2 == v))
    })
    &&& (s.role == AbsRole::Candidate ==> {
        &&& s.vol_term >= 1
        &&& ((s.vol_term - 1) as int) % 7 == i
        &&& !ds.term_leader.contains_key(s.vol_term)
        &&& s.vol_voted_for == i
        &&& (s.pers_term == s.vol_term ==> s.pers_voted_for == i)
        &&& !s.pending_hs_reqs.contains((s.vol_term, -1int))
        &&& s.vol_log == s.pers_log
        &&& s.votes_granted.subset_of(servers(cfg.n))
        &&& (forall|v: int| #[trigger] s.votes_granted.contains(v) ==>
            v == i || ds.net.contains(AbsPkt {
                src: v,
                dst: i,
                msg: AbsMsg::VoteResp { from: v, to: i, term: s.vol_term, granted: true },
            }))
        &&& ds.cand_req_log.contains_key((i, s.vol_term))
        &&& ds.cand_req_log[(i, s.vol_term)] == s.pers_log
        &&& log_last_term(s.pers_log) < s.vol_term
        &&& staged_vote_fresh(ds, i, s.vol_term, i)
    })
    &&& (s.role == AbsRole::Leader ==> {
        &&& s.vol_term >= 1
        &&& s.pers_term == s.vol_term
        &&& s.pers_voted_for == i
        &&& ds.term_leader.contains_key(s.vol_term)
        &&& ds.term_leader[s.vol_term] == i
        &&& ds.term_log.contains_key(s.vol_term)
        &&& ds.term_log[s.vol_term] == s.vol_log
        &&& s.commit_index <= s.vol_log.len()
        &&& is_prefix(s.pers_log, s.vol_log)
        &&& match_of(s.match_index, i) <= s.pers_log.len()
        &&& ds.leader_durable_max.contains_key(s.vol_term)
        &&& ds.leader_durable_max[s.vol_term] >= s.pers_log.len()
        &&& (forall|p: int| 0 <= p < cfg.n && p != i && #[trigger] s.match_index.contains_key(p) && s.match_index[p] > 0 ==>
            ds.net.contains(AbsPkt {
                src: p,
                dst: i,
                msg: AbsMsg::AppendResp {
                    from: p,
                    to: i,
                    term: s.vol_term,
                    match_idx: s.match_index[p],
                },
            }))
    })
    // Pending HardState sends: VoteReq, VoteResp, durable AppendResp, or AppendReject in `vol_term`.
    &&& (forall|m: AbsMsg| #[trigger] s.pending_hs_sends.contains(m) ==> match m {
        AbsMsg::VoteReq { from, term, last_log_term, last_log_idx } =>
            from == i && term == s.vol_term && term >= 1 && s.vol_voted_for == i
            && ds.cand_req_log.contains_key((i, term))
            && last_log_term == log_last_term(ds.cand_req_log[(i, term)])
            && last_log_idx == log_last_idx(ds.cand_req_log[(i, term)]),
        AbsMsg::VoteResp { from, to, term, granted } =>
            from == i && 0 <= to < cfg.n && term == s.vol_term
            && (granted ==> s.vol_voted_for == to && term >= 1
                && ds.nodes[to].pers_term >= term
                && ds.cand_req_log.contains_key((to, term))),
        AbsMsg::AppendResp { from, to, term, match_idx } =>
            from == i && term == s.vol_term && term >= 1
            && ds.term_leader.contains_key(term) && ds.term_leader[term] == to
            && ds.term_log.contains_key(term)
            && 1 <= match_idx <= s.pers_log.len()
            && match_idx <= s.vol_log.len()
            && match_idx <= ds.term_log[term].len()
            && s.pers_log.take(match_idx as int) =~= ds.term_log[term].take(match_idx as int)
            && s.vol_log.take(match_idx as int) =~= ds.term_log[term].take(match_idx as int),
        AbsMsg::AppendReject { from, to, term } =>
            from == i && 0 <= to < cfg.n && term == s.vol_term,
        _ => false,
    })
    // Pending WAL sends: every held AppendResp belongs to `vol_term` and matches `vol_log`.
    &&& (forall|m: AbsMsg| #[trigger] s.pending_wal_sends.contains(m) ==> match m {
        AbsMsg::AppendResp { from, to, term, match_idx } =>
            from == i && term == s.vol_term && term >= 1
            && ds.term_leader.contains_key(term) && ds.term_leader[term] == to
            && ds.term_log.contains_key(term)
            && 1 <= match_idx <= s.vol_log.len()
            && match_idx <= ds.term_log[term].len()
            && s.vol_log.take(match_idx as int) =~= ds.term_log[term].take(match_idx as int),
        _ => false,
    })
}

#[verifier::opaque]
pub open spec fn inv_voted_hist(cfg: UnanimeCfg, ds: UnanimeDState) -> bool {
    &&& (forall|i: int, t: nat| #[trigger] ds.voted_hist.contains_key((i, t)) ==>
        0 <= i < cfg.n && t >= 1 && ds.nodes[i].pers_term >= t
        && 0 <= ds.voted_hist[(i, t)] < cfg.n
        && ds.nodes[ds.voted_hist[(i, t)]].pers_term >= t
        && (ds.nodes[i].pers_term == t ==> ds.nodes[i].pers_voted_for == ds.voted_hist[(i, t)])
        && ds.vote_cand_log.contains_key((i, t))
        && ds.cand_req_log.contains_key((ds.voted_hist[(i, t)], t))
        && ds.vote_cand_log[(i, t)] == (
            log_last_term(ds.cand_req_log[(ds.voted_hist[(i, t)], t)]),
            log_last_idx(ds.cand_req_log[(ds.voted_hist[(i, t)], t)]),
        ))
    &&& (forall|v: int, t: nat| #[trigger] ds.vote_cand_log.contains_key((v, t)) ==>
        0 <= v < cfg.n && t >= 1 && ds.nodes[v].pers_term >= t
        && ds.voted_hist.contains_key((v, t)))
}

#[verifier::opaque]
pub open spec fn inv_term_logs(cfg: UnanimeCfg, ds: UnanimeDState) -> bool {
    &&& (forall|t: nat| ds.term_leader.contains_key(t) <==> ds.term_log.contains_key(t))
    &&& (forall|t: nat| ds.term_epoch.contains_key(t) <==> ds.term_log.contains_key(t))
    &&& (forall|t: nat| ds.leader_durable_max.contains_key(t) ==> ds.term_log.contains_key(t))
    &&& (forall|t: nat| #[trigger] ds.term_log.contains_key(t) ==> {
        &&& t >= 1
        &&& ds.term_leader.contains_key(t)
        &&& 0 <= ds.term_leader[t] < cfg.n
        &&& ((t - 1) as int) % 7 == ds.term_leader[t]
        &&& ds.nodes[ds.term_leader[t]].pers_term >= t
        &&& ds.term_quorum.contains_key(t)
        &&& is_quorum(ds.term_quorum[t], cfg.n)
        &&& ds.term_epoch.contains_key(t)
        &&& ds.term_epoch[t] < ds.next_epoch
        &&& (forall|v: int| #[trigger] ds.term_quorum[t].contains(v) ==>
            ds.voted_hist.contains_key((v, t))
            && ds.voted_hist[(v, t)] == ds.term_leader[t]
            && ds.vote_cand_log.contains_key((v, t))
            && ds.cand_req_log.contains_key((ds.term_leader[t], t))
            && ds.vote_cand_log[(v, t)] == (
                log_last_term(ds.cand_req_log[(ds.term_leader[t], t)]),
                log_last_idx(ds.cand_req_log[(ds.term_leader[t], t)]),
            ))
        &&& ds.cand_req_log.contains_key((ds.term_leader[t], t))
        &&& is_prefix(ds.cand_req_log[(ds.term_leader[t], t)], ds.term_log[t])
        &&& (forall|j: int| 0 <= j < ds.cand_req_log[(ds.term_leader[t], t)].len() ==>
            ds.term_epoch.contains_key(ds.cand_req_log[(ds.term_leader[t], t)][j].term)
            && ds.term_epoch[ds.cand_req_log[(ds.term_leader[t], t)][j].term] < ds.term_epoch[t])
        &&& ds.leader_durable_max.contains_key(t)
        &&& ds.leader_durable_max[t] <= ds.term_log[t].len()
        &&& log_refines_term_logs(ds.term_log[t], ds.term_log)
        &&& log_last_term(ds.term_log[t]) <= t
    })
}

#[verifier::opaque]
pub open spec fn inv_net_pkts(cfg: UnanimeCfg, ds: UnanimeDState) -> bool {
    forall|p: AbsPkt| #[trigger] ds.net.contains(p) ==> {
        &&& 0 <= p.src < cfg.n
        &&& 0 <= p.dst < cfg.n
        &&& match p.msg {
            AbsMsg::VoteReq { from, term, last_log_term, last_log_idx } =>
                from == p.src && term >= 1
                && ds.nodes[from].pers_term >= term
                && ds.voted_hist.contains_key((from, term))
                && ds.voted_hist[(from, term)] == from
                && ds.cand_req_log.contains_key((from, term))
                && last_log_term == log_last_term(ds.cand_req_log[(from, term)])
                && last_log_idx == log_last_idx(ds.cand_req_log[(from, term)]),
            AbsMsg::VoteResp { from, to, term, granted } =>
                from == p.src && to == p.dst
                && ds.nodes[from].pers_term >= term
                && (granted ==> term >= 1
                    && ds.voted_hist.contains_key((from, term))
                    && ds.voted_hist[(from, term)] == to
                    && ds.vote_cand_log.contains_key((from, term))
                    && ds.cand_req_log.contains_key((to, term))
                    && ds.vote_cand_log[(from, term)] == (
                        log_last_term(ds.cand_req_log[(to, term)]),
                        log_last_idx(ds.cand_req_log[(to, term)]),
                    )),
            AbsMsg::AppendReq { from, term, prev_idx, prev_term, idx, entry, leader_commit } =>
                from == p.src && term >= 1
                && ds.term_leader.contains_key(term) && ds.term_leader[term] == from
                && ds.term_log.contains_key(term)
                && idx == prev_idx + 1
                && 1 <= idx <= ds.term_log[term].len()
                && ds.term_log[term][(idx - 1) as int] == entry
                && (prev_idx == 0 || ds.term_log[term][(prev_idx - 1) as int].term == prev_term)
                && leader_commit <= ds.term_log[term].len()
                && (forall|j: int| 0 <= j < leader_commit && j < ds.term_log[term].len() ==>
                    ds.committed.contains(((j + 1) as nat, ds.term_log[term][j]))
                    && committed_at_or_before(ds.commit_quorums, ds.term_log, term, (j + 1) as nat, ds.term_log[term][j])),
            AbsMsg::Heartbeat { from, term, prev_idx, prev_term, leader_commit } =>
                from == p.src && term >= 1
                && ds.term_leader.contains_key(term) && ds.term_leader[term] == from
                && ds.term_log.contains_key(term)
                && prev_idx <= ds.term_log[term].len()
                && (prev_idx == 0 || ds.term_log[term][(prev_idx - 1) as int].term == prev_term)
                && leader_commit <= ds.term_log[term].len()
                && (forall|j: int| 0 <= j < leader_commit && j < ds.term_log[term].len() ==>
                    ds.committed.contains(((j + 1) as nat, ds.term_log[term][j]))
                    && committed_at_or_before(ds.commit_quorums, ds.term_log, term, (j + 1) as nat, ds.term_log[term][j])),
            AbsMsg::AppendResp { from, to, term, match_idx } =>
                from == p.src && to == p.dst && term >= 1
                && ds.nodes[from].pers_term >= term
                && ds.term_leader.contains_key(term) && ds.term_leader[term] == to
                && ds.term_log.contains_key(term)
                && 1 <= match_idx <= ds.term_log[term].len(),
            AbsMsg::AppendReject { from, to, term } =>
                from == p.src && to == p.dst
                && ds.nodes[from].pers_term >= term,
        }
    }
}

#[verifier::opaque]
pub open spec fn inv_cand_req_logs(cfg: UnanimeCfg, ds: UnanimeDState) -> bool {
    forall|c: int, t: nat| #[trigger] ds.cand_req_log.contains_key((c, t)) ==> {
        let lg = ds.cand_req_log[(c, t)];
        &&& 0 <= c < cfg.n
        &&& t >= 1
        &&& ((t - 1) as int) % 7 == c
        &&& log_refines_term_logs(lg, ds.term_log)
        &&& log_last_term(lg) < t
    }
}

#[verifier::opaque]
pub open spec fn inv_acked_persistence(cfg: UnanimeCfg, ds: UnanimeDState) -> bool {
    forall|t_c: nat, idx: nat, p: int|
        #![trigger durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p)]
        0 <= p < cfg.n && durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p) ==> {
            (forall|t_m: nat| t_c < t_m && #[trigger] ds.term_log.contains_key(t_m) ==>
                term_contains_prefix(ds.term_log, t_m, t_c, idx))
            ==> (idx <= ds.nodes[p].pers_log.len()
                && ds.nodes[p].pers_log.take(idx as int) =~= ds.term_log[t_c].take(idx as int)
                && idx <= ds.nodes[p].vol_log.len()
                && ds.nodes[p].vol_log.take(idx as int) =~= ds.term_log[t_c].take(idx as int))
        }
}

#[verifier::opaque]
pub open spec fn inv_vote_preserves_acked(cfg: UnanimeCfg, ds: UnanimeDState) -> bool {
    forall|v: int, t_hi: nat, t_c: nat, idx: nat|
        #![trigger ds.vote_cand_log.contains_key((v, t_hi)), durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, v)]
        0 <= v < cfg.n && t_c < t_hi
        && ds.vote_cand_log.contains_key((v, t_hi))
        && (!ds.term_log.contains_key(t_hi) || ds.term_quorum[t_hi].contains(v))
        && durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, v)
        && (forall|t_m: nat| t_c < t_m && #[trigger] ds.term_log.contains_key(t_m)
            && (!ds.term_epoch.contains_key(t_hi) || ds.term_epoch[t_m] < ds.term_epoch[t_hi]) ==>
                term_contains_prefix(ds.term_log, t_m, t_c, idx))
        ==> log_at_least_as_up_to_date(
            ds.vote_cand_log[(v, t_hi)].0,
            ds.vote_cand_log[(v, t_hi)].1,
            t_c,
            idx,
        )
}

#[verifier::opaque]
pub open spec fn inv_committed(cfg: UnanimeCfg, ds: UnanimeDState) -> bool {
    &&& (forall|idx: nat, e: AbsEntry| #[trigger] ds.committed.contains((idx, e)) ==>
        exists|t_c: nat, c_idx: nat|
            ds.commit_quorums.contains_key((t_c, c_idx))
            && is_quorum(ds.commit_quorums[(t_c, c_idx)], cfg.n)
            && ds.term_log.contains_key(t_c)
            && 1 <= idx <= c_idx <= ds.term_log[t_c].len()
            && ds.term_log[t_c][(c_idx - 1) as int].term == t_c
            && ds.term_log[t_c][(idx - 1) as int] == e)
    &&& (forall|t_c: nat, c_idx: nat| #[trigger] ds.commit_quorums.contains_key((t_c, c_idx)) ==> {
        let q = ds.commit_quorums[(t_c, c_idx)];
        &&& is_quorum(q, cfg.n)
        &&& ds.term_log.contains_key(t_c)
        &&& 1 <= c_idx <= ds.term_log[t_c].len()
        &&& ds.term_log[t_c][(c_idx - 1) as int].term == t_c
        &&& commit_quorum_prefix_in_committed(ds.committed, ds.term_log[t_c], c_idx)
        &&& (forall|p: int| #[trigger] q.contains(p) ==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, c_idx, p))
        &&& (forall|t_hi: nat| t_hi > t_c && #[trigger] ds.term_log.contains_key(t_hi) ==>
            term_contains_prefix(ds.term_log, t_hi, t_c, c_idx))
    })
}

pub open spec fn inv_net_and_history(cfg: UnanimeCfg, ds: UnanimeDState) -> bool {
    &&& inv_voted_hist(cfg, ds)
    &&& inv_term_logs(cfg, ds)
    &&& inv_net_pkts(cfg, ds)
    &&& inv_cand_req_logs(cfg, ds)
    &&& inv_acked_persistence(cfg, ds)
    &&& inv_vote_preserves_acked(cfg, ds)
    &&& inv_committed(cfg, ds)
}

pub open spec fn unanime_dinv(cfg: UnanimeCfg, ds: UnanimeDState) -> bool {
    &&& 1 <= cfg.n <= 7
    &&& ds.nodes.len() == cfg.n
    &&& (forall|i: int| 0 <= i < cfg.n ==> #[trigger] inv_node_basic(cfg, ds, i))
    &&& inv_net_and_history(cfg, ds)
}

// ---------------------------------------------------------------------------
// Key Raft Leader Completeness Strong-Induction Lemma
// ---------------------------------------------------------------------------

pub proof fn lemma_up_to_date_log_contains_prefix(
    ds: UnanimeDState,
    lg: Seq<AbsEntry>,
    t_hi: nat,
    t_c: nat,
    c_idx: nat,
)
    requires
        t_c >= 1,
        t_c < t_hi,
        ds.term_log.contains_key(t_c),
        1 <= c_idx <= ds.term_log[t_c].len(),
        log_last_term(ds.term_log[t_c]) <= t_c,
        log_terms_mono(ds.term_log[t_c]),
        log_refines_term_logs(lg, ds.term_log),
        log_last_term(lg) < t_hi,
        log_at_least_as_up_to_date(log_last_term(lg), lg.len(), t_c, c_idx),
        forall|j: int| 0 <= j < lg.len() ==>
            !ds.term_epoch.contains_key(t_hi)
            || (ds.term_epoch.contains_key(lg[j].term) && ds.term_epoch[lg[j].term] < ds.term_epoch[t_hi]),
        forall|t_m: nat| t_c < t_m && #[trigger] ds.term_log.contains_key(t_m)
            && (!ds.term_epoch.contains_key(t_hi) || ds.term_epoch[t_m] < ds.term_epoch[t_hi]) ==>
                term_contains_prefix(ds.term_log, t_m, t_c, c_idx),
    ensures
        c_idx <= lg.len(),
        lg.take(c_idx as int) =~= ds.term_log[t_c].take(c_idx as int),
{
    let lt = log_last_term(lg);
    let li = lg.len();
    assert(lt >= t_c >= 1);
    assert(li >= 1);
    let last_e = lg[(li - 1) as int];
    assert(last_e.term == lt);
    assert(ds.term_log.contains_key(lt));
    assert(lg.take(li as int) =~= ds.term_log[lt].take(li as int));
    assert(lg =~= ds.term_log[lt].take(li as int));

    if lt == t_c {
        assert(li >= c_idx);
        assert(lg.take(c_idx as int) =~= ds.term_log[t_c].take(c_idx as int));
    } else {
        assert(t_c < lt < t_hi);
        assert(!ds.term_epoch.contains_key(t_hi) || ds.term_epoch[lt] < ds.term_epoch[t_hi]);
        assert(term_contains_prefix(ds.term_log, lt, t_c, c_idx));
        if li <= c_idx {
            assert(lg[(li - 1) as int] == ds.term_log[lt][(li - 1) as int]);
            assert(ds.term_log[lt].take(c_idx as int)[(li - 1) as int] == ds.term_log[t_c].take(c_idx as int)[(li - 1) as int]);
            assert(ds.term_log[lt][(li - 1) as int] == ds.term_log[t_c][(li - 1) as int]);
            assert(ds.term_log[t_c][(li - 1) as int].term <= ds.term_log[t_c][(ds.term_log[t_c].len() - 1) as int].term);
            assert(lt <= t_c);
            assert(false);
        }
        assert(li > c_idx);
        assert(lg.take(c_idx as int) =~= ds.term_log[lt].take(c_idx as int));
        assert(lg.take(c_idx as int) =~= ds.term_log[t_c].take(c_idx as int));
    }
}

/// Strong induction on `ds.term_epoch[t_hi]`: any quorum-acked `(t_c, c_idx)` is present in EVERY
/// `ds.term_log[t_hi]` with `t_hi > t_c`.
#[verifier::spinoff_prover]
pub proof fn lemma_quorum_acked_in_higher_term(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    t_c: nat,
    c_idx: nat,
    q: Set<int>,
    t_hi: nat,
)
    requires
        unanime_dinv(cfg, ds),
        is_quorum(q, cfg.n),
        ds.term_log.contains_key(t_c),
        1 <= c_idx <= ds.term_log[t_c].len(),
        ds.term_log[t_c][(c_idx - 1) as int].term == t_c,
        forall|p: int| #[trigger] q.contains(p) ==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, c_idx, p),
        t_hi > t_c,
        ds.term_log.contains_key(t_hi),
    ensures
        term_contains_prefix(ds.term_log, t_hi, t_c, c_idx),
    decreases (if ds.term_epoch.contains_key(t_hi) { ds.term_epoch[t_hi] } else { 0nat }),
{
    assert(ds.term_epoch.contains_key(t_hi)) by { reveal(inv_term_logs); }
    assert forall|t_m: nat| t_c < t_m && #[trigger] ds.term_log.contains_key(t_m)
        && (!ds.term_epoch.contains_key(t_hi) || ds.term_epoch[t_m] < ds.term_epoch[t_hi])
    implies term_contains_prefix(ds.term_log, t_m, t_c, c_idx) by {
        assert(ds.term_epoch.contains_key(t_m)) by { reveal(inv_term_logs); }
        lemma_quorum_acked_in_higher_term(cfg, ds, t_c, c_idx, q, t_m);
    }
    let qe = ds.term_quorum[t_hi];
    let l_hi = ds.term_leader[t_hi];
    assert(ds.term_quorum.contains_key(t_hi) && is_quorum(qe, cfg.n)
        && ds.term_leader.contains_key(t_hi) && 0 <= l_hi < cfg.n
        && ds.cand_req_log.contains_key((l_hi, t_hi))
        && is_prefix(ds.cand_req_log[(l_hi, t_hi)], ds.term_log[t_hi])) by {
        reveal(inv_term_logs);
    }
    let v = lemma_quorum_intersect(q, qe, cfg.n);
    assert(0 <= v < cfg.n && qe.contains(v));
    assert(durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, c_idx, v));
    let cand_lg = ds.cand_req_log[(l_hi, t_hi)];
    assert(ds.vote_cand_log.contains_key((v, t_hi))
        && ds.vote_cand_log[(v, t_hi)] == (log_last_term(cand_lg), log_last_idx(cand_lg))) by {
        reveal(inv_term_logs);
    }
    assert(log_at_least_as_up_to_date(log_last_term(cand_lg), log_last_idx(cand_lg), t_c, c_idx)) by {
        reveal(inv_vote_preserves_acked);
    }
    assert(t_c >= 1
        && log_last_term(ds.term_log[t_c]) <= t_c
        && log_terms_mono(ds.term_log[t_c])
        && (forall|j: int| 0 <= j < cand_lg.len() ==>
            ds.term_epoch.contains_key(cand_lg[j].term)
            && ds.term_epoch[cand_lg[j].term] < ds.term_epoch[t_hi])) by {
        reveal(inv_term_logs);
    }
    assert(log_refines_term_logs(cand_lg, ds.term_log) && log_last_term(cand_lg) < t_hi) by {
        reveal(inv_cand_req_logs);
    }
    lemma_up_to_date_log_contains_prefix(ds, cand_lg, t_hi, t_c, c_idx);
    assert(ds.term_log[t_hi].take(c_idx as int) =~= cand_lg.take(c_idx as int));
}

// ---------------------------------------------------------------------------
// Phase 2 Safety Theorem: `unanime_dinv ==> unanime_safety`
// ---------------------------------------------------------------------------

pub proof fn lemma_dinv_implies_safety(cfg: UnanimeCfg, ds: UnanimeDState)
    requires unanime_dinv(cfg, ds),
    ensures unanime_safety(cfg, ds),
{
    // 1. Election safety
    assert(election_safety(cfg, ds)) by {
        assert forall|s1: int, s2: int|
            0 <= s1 < cfg.n && 0 <= s2 < cfg.n
            && ds.nodes[s1].role == AbsRole::Leader
            && ds.nodes[s2].role == AbsRole::Leader
            && ds.nodes[s1].vol_term == ds.nodes[s2].vol_term
        implies s1 == s2 by {
            assert(inv_node_basic(cfg, ds, s1));
            assert(inv_node_basic(cfg, ds, s2));
            reveal(inv_node_basic);
            let t = ds.nodes[s1].vol_term;
            assert(ds.term_leader[t] == s1);
            assert(ds.term_leader[t] == s2);
        }
    }

    // 2. Log matching
    assert(log_matching(cfg, ds)) by {
        assert forall|s1: int, s2: int, idx: nat|
            0 <= s1 < cfg.n && 0 <= s2 < cfg.n
            && 1 <= idx <= ds.nodes[s1].pers_log.len()
            && 1 <= idx <= ds.nodes[s2].pers_log.len()
            && ds.nodes[s1].pers_log[(idx - 1) as int].term == ds.nodes[s2].pers_log[(idx - 1) as int].term
        implies ds.nodes[s1].pers_log.take(idx as int) =~= ds.nodes[s2].pers_log.take(idx as int) by {
            assert(inv_node_basic(cfg, ds, s1));
            assert(inv_node_basic(cfg, ds, s2));
            reveal(inv_node_basic);
            let j = (idx - 1) as int;
            let e1 = ds.nodes[s1].pers_log[j];
            let e2 = ds.nodes[s2].pers_log[j];
            assert(ds.nodes[s1].pers_log.take(j + 1) =~= ds.term_log[e1.term].take(j + 1));
            assert(ds.nodes[s2].pers_log.take(j + 1) =~= ds.term_log[e2.term].take(j + 1));
        }
        assert forall|s1: int, s2: int, idx: nat|
            0 <= s1 < cfg.n && 0 <= s2 < cfg.n
            && 1 <= idx <= ds.nodes[s1].vol_log.len()
            && 1 <= idx <= ds.nodes[s2].vol_log.len()
            && ds.nodes[s1].vol_log[(idx - 1) as int].term == ds.nodes[s2].vol_log[(idx - 1) as int].term
        implies ds.nodes[s1].vol_log.take(idx as int) =~= ds.nodes[s2].vol_log.take(idx as int) by {
            assert(inv_node_basic(cfg, ds, s1));
            assert(inv_node_basic(cfg, ds, s2));
            reveal(inv_node_basic);
            let j = (idx - 1) as int;
            let e1 = ds.nodes[s1].vol_log[j];
            let e2 = ds.nodes[s2].vol_log[j];
            assert(ds.nodes[s1].vol_log.take(j + 1) =~= ds.term_log[e1.term].take(j + 1));
            assert(ds.nodes[s2].vol_log.take(j + 1) =~= ds.term_log[e2.term].take(j + 1));
        }
    }

    // 3. State machine safety
    assert(state_machine_safety(ds)) by {
        reveal(inv_committed);
        assert forall|idx: nat, e1: AbsEntry, e2: AbsEntry|
            ds.committed.contains((idx, e1)) && ds.committed.contains((idx, e2))
        implies e1 == e2 by {
            let (t1, c1) = choose|t1: nat, c1: nat|
                ds.commit_quorums.contains_key((t1, c1))
                && is_quorum(ds.commit_quorums[(t1, c1)], cfg.n)
                && ds.term_log.contains_key(t1)
                && 1 <= idx <= c1 <= ds.term_log[t1].len()
                && ds.term_log[t1][(c1 - 1) as int].term == t1
                && ds.term_log[t1][(idx - 1) as int] == e1;
            let (t2, c2) = choose|t2: nat, c2: nat|
                ds.commit_quorums.contains_key((t2, c2))
                && is_quorum(ds.commit_quorums[(t2, c2)], cfg.n)
                && ds.term_log.contains_key(t2)
                && 1 <= idx <= c2 <= ds.term_log[t2].len()
                && ds.term_log[t2][(c2 - 1) as int].term == t2
                && ds.term_log[t2][(idx - 1) as int] == e2;
            if t1 == t2 {
                assert(e1 == ds.term_log[t1][(idx - 1) as int]);
                assert(e2 == ds.term_log[t2][(idx - 1) as int]);
            } else if t1 < t2 {
                assert(ds.commit_quorums.contains_key((t1, c1)));
                assert(term_contains_prefix(ds.term_log, t2, t1, c1));
                assert(ds.term_log[t2].take(c1 as int)[(idx - 1) as int] == ds.term_log[t1].take(c1 as int)[(idx - 1) as int]);
                assert(ds.term_log[t2][(idx - 1) as int] == ds.term_log[t1][(idx - 1) as int]);
            } else {
                assert(ds.commit_quorums.contains_key((t2, c2)));
                assert(term_contains_prefix(ds.term_log, t1, t2, c2));
                assert(ds.term_log[t1].take(c2 as int)[(idx - 1) as int] == ds.term_log[t2].take(c2 as int)[(idx - 1) as int]);
                assert(ds.term_log[t1][(idx - 1) as int] == ds.term_log[t2][(idx - 1) as int]);
            }
        }
    }

    // 4. Leader completeness (Raft Fig. 3)
    assert(leader_completeness(cfg, ds)) by {
        assert forall|s: int, t_c: nat, c_idx: nat|
            #![trigger ds.nodes[s], ds.commit_quorums.contains_key((t_c, c_idx))]
            0 <= s < cfg.n
            && ds.nodes[s].role == AbsRole::Leader
            && ds.commit_quorums.contains_key((t_c, c_idx))
            && ds.nodes[s].vol_term >= t_c
        implies c_idx <= ds.nodes[s].vol_log.len()
            && ds.nodes[s].vol_log.take(c_idx as int) =~= ds.term_log[t_c].take(c_idx as int) by {
            assert(inv_node_basic(cfg, ds, s));
            reveal(inv_node_basic);
            reveal(inv_committed);
            let t = ds.nodes[s].vol_term;
            if t == t_c {
                assert(ds.nodes[s].vol_log == ds.term_log[t_c]);
            } else {
                assert(t > t_c);
                assert(term_contains_prefix(ds.term_log, t, t_c, c_idx));
                assert(ds.nodes[s].vol_log == ds.term_log[t]);
            }
        }
    }

    // 5. Deferred-persistence safety (Rules P1 & P2 / NC1 & NC6)
    assert(deferred_persistence_safety(cfg, ds)) by {
        reveal(inv_net_pkts);
        reveal(inv_voted_hist);
        assert forall|p: AbsPkt| ds.net.contains(p) implies match p.msg {
            AbsMsg::VoteReq { from, term, .. } =>
                0 <= from < cfg.n
                && ds.nodes[from].pers_term >= term
                && (ds.nodes[from].pers_term == term ==> ds.nodes[from].pers_voted_for == from),
            AbsMsg::VoteResp { from, to, term, granted } =>
                0 <= from < cfg.n
                && ds.nodes[from].pers_term >= term
                && (granted && ds.nodes[from].pers_term == term ==> ds.nodes[from].pers_voted_for == to),
            AbsMsg::AppendResp { from, term, match_idx, .. } =>
                0 <= from < cfg.n
                && ds.nodes[from].pers_term >= term
                && match_idx >= 1,
            AbsMsg::AppendReject { from, term, .. } =>
                0 <= from < cfg.n
                && ds.nodes[from].pers_term >= term,
            AbsMsg::AppendReq { .. } | AbsMsg::Heartbeat { .. } => true,
        } by {
            match p.msg {
                AbsMsg::VoteReq { from, term, .. } => {
                    assert(ds.voted_hist.contains_key((from, term)));
                    assert(ds.voted_hist[(from, term)] == from);
                }
                AbsMsg::VoteResp { from, to, term, granted } => {
                    if granted {
                        assert(ds.voted_hist.contains_key((from, term)));
                        assert(ds.voted_hist[(from, term)] == to);
                    }
                }
                AbsMsg::AppendResp { .. }
                | AbsMsg::AppendReject { .. }
                | AbsMsg::AppendReq { .. }
                | AbsMsg::Heartbeat { .. } => {}
            }
        }
        assert forall|s: int| 0 <= s < cfg.n && ds.nodes[s].role == AbsRole::Leader implies
            match_of(ds.nodes[s].match_index, s) <= ds.nodes[s].pers_log.len()
            && ds.nodes[s].pers_term == ds.nodes[s].vol_term by {
            assert(inv_node_basic(cfg, ds, s));
            reveal(inv_node_basic);
        }
    }

    // 6. LeaseGuard read safety
    assert(leaseguard_read_safety(cfg, ds)) by {
        assert forall|s: int, key: nat, now: nat, mode_b: bool|
            0 <= s < cfg.n && lease_read_allowed(ds.nodes[s], cfg.lease_delta, key, now, mode_b)
        implies {
            &&& ds.nodes[s].role == AbsRole::Leader
            &&& ds.nodes[s].pers_term == ds.nodes[s].vol_term
            &&& 1 <= ds.nodes[s].commit_index <= ds.nodes[s].vol_log.len()
            &&& (mode_b ==> ds.nodes[s].vol_log[(ds.nodes[s].commit_index - 1) as int].term == ds.nodes[s].vol_term)
            &&& ds.committed.contains((ds.nodes[s].commit_index, ds.nodes[s].vol_log[(ds.nodes[s].commit_index - 1) as int]))
        } by {
            assert(inv_node_basic(cfg, ds, s));
            reveal(inv_node_basic);
            let ci = ds.nodes[s].commit_index;
            assert(0 <= (ci - 1) as int && ((ci - 1) as int) < ci);
            assert(ds.committed.contains((ci, ds.nodes[s].vol_log[(ci - 1) as int])));
        }
    }
}

// ---------------------------------------------------------------------------
// Distributed Initial State & Step Relation (`dinit`, `dstep_raw`, `dnext`)
// ---------------------------------------------------------------------------

pub open spec fn unanime_dinit(cfg: UnanimeCfg) -> UnanimeDState {
    UnanimeDState {
        nodes: Seq::new(cfg.n as nat, |_i: int| init_node_state()),
        net: Set::empty(),
        committed: Set::empty(),
        term_leader: Map::empty(),
        term_quorum: Map::empty(),
        term_log: Map::empty(),
        leader_durable_max: Map::empty(),
        voted_hist: Map::empty(),
        vote_cand_log: Map::empty(),
        cand_req_log: Map::empty(),
        commit_quorums: Map::empty(),
        term_epoch: Map::empty(),
        next_epoch: 0,
    }
}

pub open spec fn pkts_from_log_segment(
    i: int,
    log: Seq<Entry<UnanimeProto>>,
    lo: int,
    hi: int,
) -> Set<AbsPkt>
    decreases hi - lo,
{
    if hi <= lo {
        Set::empty()
    } else {
        let prev = pkts_from_log_segment(i, log, lo, hi - 1);
        match log[hi - 1] {
            Entry::Send(dst, msg) => prev.insert(AbsPkt { src: i, dst, msg }),
            _ => prev,
        }
    }
}

pub proof fn lemma_pkts_from_log_segment_mem(
    i: int,
    log: Seq<Entry<UnanimeProto>>,
    lo: int,
    hi: int,
    p: AbsPkt,
)
    requires 0 <= lo <= hi <= log.len(),
    ensures
        pkts_from_log_segment(i, log, lo, hi).contains(p) <==>
            (p.src == i && exists|t: int| lo <= t < hi && log[t] == Entry::<UnanimeProto>::Send(p.dst, p.msg)),
    decreases hi - lo,
{
    if hi > lo {
        lemma_pkts_from_log_segment_mem(i, log, lo, hi - 1, p);
        match log[hi - 1] {
            Entry::Send(dst, msg) => {
                if p == (AbsPkt { src: i, dst, msg }) {
                    assert(lo <= hi - 1 < hi && log[hi - 1] == Entry::<UnanimeProto>::Send(p.dst, p.msg));
                }
            }
            _ => {}
        }
    }
}

pub proof fn lemma_send_in_sends_between(
    log: Seq<Entry<UnanimeProto>>,
    lo: int,
    hi: int,
    t: int,
    dst: int,
    msg: AbsMsg,
)
    requires
        0 <= lo <= t < hi <= log.len(),
        log[t] == Entry::<UnanimeProto>::Send(dst, msg),
    ensures
        exists|idx: int| 0 <= idx < sends_between::<UnanimeProto>(log, lo, hi).len()
            && sends_between::<UnanimeProto>(log, lo, hi)[idx] == msg,
    decreases hi - lo,
{
    if t == hi - 1 {
        let sb = sends_between::<UnanimeProto>(log, lo, hi);
        let prev = sends_between::<UnanimeProto>(log, lo, hi - 1);
        assert(sb == prev.push(msg));
        assert(sb[prev.len() as int] == msg);
    } else {
        lemma_send_in_sends_between(log, lo, hi - 1, t, dst, msg);
        let prev = sends_between::<UnanimeProto>(log, lo, hi - 1);
        let idx = choose|idx: int| 0 <= idx < prev.len() && prev[idx] == msg;
        let sb = sends_between::<UnanimeProto>(log, lo, hi);
        match log[hi - 1] {
            Entry::Send(_, m2) => {
                assert(sb == prev.push(m2));
                assert(sb[idx] == msg);
            }
            _ => {
                assert(sb == prev);
                assert(sb[idx] == msg);
            }
        }
    }
}

#[verifier::opaque]
pub open spec fn committed_prefix(lg: Seq<AbsEntry>, upto: nat) -> Set<(nat, AbsEntry)>
    decreases upto,
{
    if upto == 0 {
        Set::empty()
    } else if upto <= lg.len() {
        committed_prefix(lg, (upto - 1) as nat).insert((upto, lg[(upto - 1) as int]))
    } else {
        committed_prefix(lg, (upto - 1) as nat)
    }
}

pub proof fn lemma_committed_prefix_mem(lg: Seq<AbsEntry>, upto: nat, pair: (nat, AbsEntry))
    ensures
        committed_prefix(lg, upto).contains(pair) <==>
            (1 <= pair.0 <= upto && pair.0 <= lg.len() && pair.1 == lg[(pair.0 - 1) as int]),
    decreases upto,
{
    reveal(committed_prefix);
    if upto > 0 {
        lemma_committed_prefix_mem(lg, (upto - 1) as nat, pair);
    }
}

pub open spec fn unanime_dstep_raw(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    label: UnanimeLabel,
    new_pkts: Set<AbsPkt>,
) -> UnanimeDState {
    let s = ds.nodes[i];
    let nodes_ = ds.nodes.update(i, s_);
    let net_ = ds.net.union(new_pkts);
    let cand_req_log_ = match label {
        UnanimeLabel::StartElection { next_term } => ds.cand_req_log.insert((i, next_term), s.pers_log),
        _ => ds.cand_req_log,
    };
    let voted_hist_ = match label {
        UnanimeLabel::PersistHardState { .. } =>
            if s_.pers_voted_for != -1 && s_.pers_term >= 1 && !ds.voted_hist.contains_key((i, s_.pers_term)) {
                ds.voted_hist.insert((i, s_.pers_term), s_.pers_voted_for)
            } else {
                ds.voted_hist
            },
        _ => ds.voted_hist,
    };
    let vote_cand_log_ = match label {
        UnanimeLabel::PersistHardState { .. } =>
            if s_.pers_voted_for != -1 && s_.pers_term >= 1
                && !ds.vote_cand_log.contains_key((i, s_.pers_term))
                && cand_req_log_.contains_key((s_.pers_voted_for, s_.pers_term))
            {
                let clg = cand_req_log_[(s_.pers_voted_for, s_.pers_term)];
                ds.vote_cand_log.insert((i, s_.pers_term), (log_last_term(clg), log_last_idx(clg)))
            } else {
                ds.vote_cand_log
            },
        _ => ds.vote_cand_log,
    };
    let became_leader = s.role != AbsRole::Leader && s_.role == AbsRole::Leader;
    let term_leader_ = if became_leader {
        ds.term_leader.insert(s_.vol_term, i)
    } else {
        ds.term_leader
    };
    let term_quorum_ = if became_leader {
        ds.term_quorum.insert(s_.vol_term, s_.votes_granted)
    } else {
        ds.term_quorum
    };
    let term_log_ = if became_leader {
        ds.term_log.insert(s_.vol_term, s_.vol_log)
    } else {
        match label {
            UnanimeLabel::ProposeAndForward { entry } => ds.term_log.insert(s.vol_term, s.vol_log.push(entry)),
            _ => ds.term_log,
        }
    };
    let leader_durable_max_ = if became_leader {
        ds.leader_durable_max.insert(s_.vol_term, s_.pers_log.len())
    } else {
        match label {
            UnanimeLabel::PersistLeaderWal { durable_index } =>
                if ds.leader_durable_max.contains_key(s.vol_term) && durable_index > ds.leader_durable_max[s.vol_term] {
                    ds.leader_durable_max.insert(s.vol_term, durable_index)
                } else {
                    ds.leader_durable_max
                },
            _ => ds.leader_durable_max,
        }
    };
    let committed_ = match label {
        UnanimeLabel::AdvanceCommit { new_commit, .. } =>
            ds.committed.union(committed_prefix(s.vol_log, new_commit)),
        _ => ds.committed,
    };
    let commit_quorums_ = match label {
        UnanimeLabel::AdvanceCommit { new_commit, quorum, .. } =>
            ds.commit_quorums.insert((s.vol_term, new_commit), quorum),
        _ => ds.commit_quorums,
    };
    let term_epoch_ = if became_leader {
        ds.term_epoch.insert(s_.vol_term, ds.next_epoch)
    } else {
        ds.term_epoch
    };
    let next_epoch_ = if became_leader {
        ds.next_epoch + 1
    } else {
        ds.next_epoch
    };
    UnanimeDState {
        nodes: nodes_,
        net: net_,
        committed: committed_,
        term_leader: term_leader_,
        term_quorum: term_quorum_,
        term_log: term_log_,
        leader_durable_max: leader_durable_max_,
        voted_hist: voted_hist_,
        vote_cand_log: vote_cand_log_,
        cand_req_log: cand_req_log_,
        commit_quorums: commit_quorums_,
        term_epoch: term_epoch_,
        next_epoch: next_epoch_,
    }
}

pub open spec fn segment_consumed(
    i: int,
    log: Seq<Entry<UnanimeProto>>,
    k: int,
) -> Option<AbsPkt> {
    match seg_trig::<UnanimeProto>(log, k) {
        Some(Entry::Recv(from, msg)) => Some(AbsPkt { src: from, dst: i, msg }),
        _ => None,
    }
}

/// Raw distributed next-state relation over `UnanimeDState`:
/// some node `0 <= i < cfg.n` executes one certified segment `k` admitted by `ds.net`.
pub open spec fn unanime_dnext(cfg: UnanimeCfg, ds: UnanimeDState, ds_: UnanimeDState) -> bool {
    exists|i: int, log: Seq<Entry<UnanimeProto>>, k: int|
        0 <= i < cfg.n
        && node_cert_from::<UnanimeProto>(init_node_state(), log, UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta })
        && 0 <= k < nsegs::<UnanimeProto>(log)
        && ds.nodes[i] == seg_pre_from::<UnanimeProto>(init_node_state(), log, k)
        && (segment_consumed(i, log, k) matches Some(p) ==> ds.net.contains(p))
        && (forall|t: int| seg_lo::<UnanimeProto>(log, k) <= t < seg_hi::<UnanimeProto>(log, k) - 1
            && (#[trigger] log[t]) is Send ==>
                0 <= log[t]->Send_0 < cfg.n && msg_dst_matches(log[t]->Send_0, log[t]->Send_1))
        && ds_ == unanime_dstep_raw(
            cfg,
            ds,
            i,
            seg_post_from::<UnanimeProto>(init_node_state(), log, k),
            seg_label::<UnanimeProto>(log, k),
            pkts_from_log_segment(i, log, seg_lo::<UnanimeProto>(log, k), seg_hi::<UnanimeProto>(log, k) - 1),
        )
}

pub proof fn lemma_dinit_ok(cfg: UnanimeCfg)
    requires 1 <= cfg.n <= 7,
    ensures
        unanime_dinv(cfg, unanime_dinit(cfg)),
        unanime_safety(cfg, unanime_dinit(cfg)),
{
    let ds = unanime_dinit(cfg);
    assert(ds.nodes.len() == cfg.n);
    reveal(inv_node_basic);
    reveal(inv_voted_hist);
    reveal(inv_term_logs);
    reveal(inv_net_pkts);
    reveal(inv_cand_req_logs);
    reveal(inv_acked_persistence);
    reveal(inv_vote_preserves_acked);
    reveal(inv_committed);
    reveal(durably_acked);
    assert forall|i: int| 0 <= i < cfg.n implies inv_node_basic(cfg, ds, i) by {
        assert(ds.nodes[i] == init_node_state());
    }
    assert(inv_net_and_history(cfg, ds));
    lemma_dinv_implies_safety(cfg, ds);
}

// ---------------------------------------------------------------------------
// Helper lemmas for `lemma_dstep_ok`
// ---------------------------------------------------------------------------

proof fn lemma_node_durably_acked_mono_unchanged(
    ds: UnanimeDState,
    ds_: UnanimeDState,
    t_c: nat,
    idx: nat,
    p: int,
)
    requires
        ds.net.subset_of(ds_.net),
        forall|t: nat| ds.term_log.contains_key(t) ==>
            ds_.term_log.contains_key(t) && is_prefix(ds.term_log[t], ds_.term_log[t]),
        forall|t: nat| ds.term_leader.contains_key(t) ==>
            ds_.term_leader.contains_key(t) && ds_.term_leader[t] == ds.term_leader[t],
        forall|t: nat| ds.leader_durable_max.contains_key(t) ==>
            ds_.leader_durable_max.contains_key(t) && ds_.leader_durable_max[t] >= ds.leader_durable_max[t],
        durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p),
    ensures
        durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p),
{
    reveal(durably_acked);
    assert(ds_.term_log[t_c].take(ds.term_log[t_c].len() as int) =~= ds.term_log[t_c]);
    assert(ds_.term_log[t_c][(idx - 1) as int] == ds.term_log[t_c][(idx - 1) as int]);
    if ds.term_leader[t_c] == p && ds.leader_durable_max.contains_key(t_c) && ds.leader_durable_max[t_c] >= idx {
        assert(ds_.leader_durable_max[t_c] >= idx);
    } else {
        let m = choose|m: nat| m >= idx && ds.net.contains(AbsPkt {
            src: p,
            dst: ds.term_leader[t_c],
            msg: AbsMsg::AppendResp { from: p, to: ds.term_leader[t_c], term: t_c, match_idx: m },
        });
        assert(ds_.net.contains(AbsPkt {
            src: p,
            dst: ds_.term_leader[t_c],
            msg: AbsMsg::AppendResp { from: p, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
        }));
    }
}

/// Reusable fast frame lemma when ONLY `ds_.nodes[i]` changed (preserving `pers_term` &
/// `pers_voted_for`), while `net` and all ghost history maps are identical.
proof fn lemma_frame_node_only(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        ds_.nodes == ds.nodes.update(i, ds_.nodes[i]),
        ds_.nodes[i].pers_term == ds.nodes[i].pers_term,
        ds_.nodes[i].pers_voted_for == ds.nodes[i].pers_voted_for,
        ds_.net =~= ds.net,
        ds_.committed == ds.committed,
        ds_.term_leader == ds.term_leader,
        ds_.term_quorum == ds.term_quorum,
        ds_.term_log == ds.term_log,
        ds_.leader_durable_max == ds.leader_durable_max,
        ds_.voted_hist == ds.voted_hist,
        ds_.vote_cand_log == ds.vote_cand_log,
        ds_.cand_req_log == ds.cand_req_log,
        ds_.commit_quorums == ds.commit_quorums,
        ds_.term_epoch == ds.term_epoch,
        ds_.next_epoch == ds.next_epoch,
    ensures
        inv_voted_hist(cfg, ds_),
        inv_term_logs(cfg, ds_),
        inv_net_pkts(cfg, ds_),
        inv_cand_req_logs(cfg, ds_),
        inv_vote_preserves_acked(cfg, ds_),
        inv_committed(cfg, ds_),
        forall|j: int| 0 <= j < cfg.n && j != i ==> #[trigger] inv_node_basic(cfg, ds_, j),
        forall|t_c: nat, idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)]
            durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p) <==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p),
{
    assert(ds_.net == ds.net);
    assert(ds_.term_log == ds.term_log);
    assert(ds_.term_leader == ds.term_leader);
    assert(ds_.term_quorum == ds.term_quorum);
    assert(ds_.leader_durable_max == ds.leader_durable_max);
    assert(ds_.voted_hist == ds.voted_hist);
    assert(ds_.vote_cand_log == ds.vote_cand_log);
    assert(ds_.cand_req_log == ds.cand_req_log);
    assert(ds_.term_epoch == ds.term_epoch);
    assert(ds_.next_epoch == ds.next_epoch);
    assert(inv_voted_hist(cfg, ds_)) by { reveal(inv_voted_hist); }
    assert(inv_term_logs(cfg, ds_)) by { reveal(inv_term_logs); }
    assert(inv_net_pkts(cfg, ds_)) by {
        reveal(inv_net_pkts);
        assert forall|p: AbsPkt| #[trigger] ds_.net.contains(p) implies ({
            &&& 0 <= p.src < cfg.n
            &&& 0 <= p.dst < cfg.n
            &&& match p.msg {
                AbsMsg::VoteReq { from, term: mt, last_log_term, last_log_idx } =>
                    from == p.src && mt >= 1
                    && ds_.nodes[from].pers_term >= mt
                    && ds_.voted_hist.contains_key((from, mt))
                    && ds_.voted_hist[(from, mt)] == from
                    && ds_.cand_req_log.contains_key((from, mt))
                    && last_log_term == log_last_term(ds_.cand_req_log[(from, mt)])
                    && last_log_idx == log_last_idx(ds_.cand_req_log[(from, mt)]),
                AbsMsg::VoteResp { from, to, term: mt, granted } =>
                    from == p.src && to == p.dst
                    && ds_.nodes[from].pers_term >= mt
                    && (granted ==> mt >= 1
                        && ds_.voted_hist.contains_key((from, mt))
                        && ds_.voted_hist[(from, mt)] == to
                        && ds_.vote_cand_log.contains_key((from, mt))
                        && ds_.cand_req_log.contains_key((to, mt))
                        && ds_.vote_cand_log[(from, mt)] == (
                            log_last_term(ds_.cand_req_log[(to, mt)]),
                            log_last_idx(ds_.cand_req_log[(to, mt)]),
                        )),
                AbsMsg::AppendReq { from, term: mt, prev_idx, prev_term, idx, entry, leader_commit } =>
                    from == p.src && mt >= 1
                    && ds_.term_leader.contains_key(mt) && ds_.term_leader[mt] == from
                    && ds_.term_log.contains_key(mt)
                    && idx == prev_idx + 1
                    && 1 <= idx <= ds_.term_log[mt].len()
                    && ds_.term_log[mt][(idx - 1) as int] == entry
                    && (prev_idx == 0 || ds_.term_log[mt][(prev_idx - 1) as int].term == prev_term)
                    && leader_commit <= ds_.term_log[mt].len()
                    && (forall|j: int| 0 <= j < leader_commit && j < ds_.term_log[mt].len() ==>
                        ds_.committed.contains(((j + 1) as nat, ds_.term_log[mt][j]))
                        && committed_at_or_before(ds_.commit_quorums, ds_.term_log, mt, (j + 1) as nat, ds_.term_log[mt][j])),
                AbsMsg::Heartbeat { from, term: mt, prev_idx, prev_term, leader_commit } =>
                    from == p.src && mt >= 1
                    && ds_.term_leader.contains_key(mt) && ds_.term_leader[mt] == from
                    && ds_.term_log.contains_key(mt)
                    && prev_idx <= ds_.term_log[mt].len()
                    && (prev_idx == 0 || ds_.term_log[mt][(prev_idx - 1) as int].term == prev_term)
                    && leader_commit <= ds_.term_log[mt].len()
                    && (forall|j: int| 0 <= j < leader_commit && j < ds_.term_log[mt].len() ==>
                        ds_.committed.contains(((j + 1) as nat, ds_.term_log[mt][j]))
                        && committed_at_or_before(ds_.commit_quorums, ds_.term_log, mt, (j + 1) as nat, ds_.term_log[mt][j])),
                AbsMsg::AppendResp { from, to, term: mt, match_idx } =>
                    from == p.src && to == p.dst && mt >= 1
                    && ds_.nodes[from].pers_term >= mt
                    && ds_.term_leader.contains_key(mt) && ds_.term_leader[mt] == to
                    && ds_.term_log.contains_key(mt)
                    && 1 <= match_idx <= ds_.term_log[mt].len(),
                AbsMsg::AppendReject { from, to, term: mt } =>
                    from == p.src && to == p.dst
                    && ds_.nodes[from].pers_term >= mt,
            }
        }) by {
            assert(ds_.nodes[p.src].pers_term == ds.nodes[p.src].pers_term);
            assert(ds_.nodes[p.dst].pers_term == ds.nodes[p.dst].pers_term);
            match p.msg {
                AbsMsg::AppendReq { term: mt, leader_commit, .. }
                | AbsMsg::Heartbeat { term: mt, leader_commit, .. } => {
                    assert forall|j: int| 0 <= j < leader_commit && j < ds_.term_log[mt].len()
                    implies ds_.committed.contains(((j + 1) as nat, ds_.term_log[mt][j]))
                        && committed_at_or_before(ds_.commit_quorums, ds_.term_log, mt, (j + 1) as nat, ds_.term_log[mt][j]) by {
                        lemma_committed_at_or_before_mono(
                            ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                            mt, mt, (j + 1) as nat, ds.term_log[mt][j],
                        );
                    }
                }
                _ => {}
            }
        }
    }
    assert(inv_cand_req_logs(cfg, ds_)) by { reveal(inv_cand_req_logs); }
    assert(inv_vote_preserves_acked(cfg, ds_)) by { reveal(inv_vote_preserves_acked); }
    assert(inv_committed(cfg, ds_)) by { reveal(inv_committed); }
    assert forall|j: int| 0 <= j < cfg.n && j != i implies #[trigger] inv_node_basic(cfg, ds_, j) by {
        assert(inv_node_basic(cfg, ds, j));
        reveal(inv_node_basic);
        assert(ds_.nodes[j] == ds.nodes[j]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_step_drop_stale_wal(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        unanime_action_holds(
            UnanimeLabel::DropStaleWal,
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg,
        ds_ == unanime_dstep_raw(cfg, ds, i, s_, UnanimeLabel::DropStaleWal, new_pkts),
    ensures
        unanime_dinv(cfg, ds_),
{
    lemma_empty_pkts_from_empty_sent(i, new_pkts, sent);
    assert(ds_.net =~= ds.net);
    assert(ds_.net == ds.net);
    lemma_frame_node_only(cfg, ds, ds_, i);
    assert(inv_acked_persistence(cfg, ds_)) by { reveal(inv_acked_persistence); }
    assert(inv_node_basic(cfg, ds_, i)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        assert forall|m: AbsMsg| #[trigger] s_.pending_wal_sends.contains(m) implies
            ds.nodes[i].pending_wal_sends.contains(m) by {}
    }
}

/// Entries that a WAL write replaces can leave `pers_log` before the write is acknowledged.
/// Everything that node `i` acknowledged agrees with both `pers_log` and `vol_log`, so it lies
/// below `keep`, the first slot that the write replaces.
#[verifier::spinoff_prover]
proof fn lemma_step_begin_follower_wal(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    keep: nat,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        unanime_action_holds(
            UnanimeLabel::BeginFollowerWal { keep },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg,
        ds_ == unanime_dstep_raw(cfg, ds, i, s_, UnanimeLabel::BeginFollowerWal { keep }, new_pkts),
    ensures
        unanime_dinv(cfg, ds_),
{
    let s = ds.nodes[i];
    lemma_empty_pkts_from_empty_sent(i, new_pkts, sent);
    assert(ds_.net =~= ds.net);
    assert(ds_.net == ds.net);
    lemma_frame_node_only(cfg, ds, ds_, i);
    assert(inv_acked_persistence(cfg, ds_)) by {
        reveal(inv_acked_persistence);
        assert forall|t_c: nat, idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)]
            0 <= p < cfg.n
            && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)
            && (forall|t_m: nat| t_c < t_m && #[trigger] ds_.term_log.contains_key(t_m) ==>
                term_contains_prefix(ds_.term_log, t_m, t_c, idx))
        implies idx <= ds_.nodes[p].pers_log.len()
            && ds_.nodes[p].pers_log.take(idx as int) =~= ds_.term_log[t_c].take(idx as int)
            && idx <= ds_.nodes[p].vol_log.len()
            && ds_.nodes[p].vol_log.take(idx as int) =~= ds_.term_log[t_c].take(idx as int) by {
            assert(durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p));
            if p == i {
                assert(s.pers_log.take(idx as int) =~= ds.term_log[t_c].take(idx as int));
                assert(s.vol_log.take(idx as int) =~= ds.term_log[t_c].take(idx as int));
                if idx > keep {
                    assert(s.pers_log.take(idx as int)[keep as int] == s.vol_log.take(idx as int)[keep as int]);
                    assert(false);
                }
                assert(s_.pers_log.take(idx as int) =~= s.pers_log.take(idx as int));
            }
        }
    }
    assert(inv_node_basic(cfg, ds_, i)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        lemma_log_refines_take(s.pers_log, keep as int, ds.term_log);
        assert(ds.term_log.contains_key(s.vol_term));
        let tlog = ds.term_log[s.vol_term];
        assert(pers_matches_vol_in_term(s_.pers_log, s_.vol_log, tlog)) by {
            reveal(pers_matches_vol_in_term);
            assert forall|k: nat| 1 <= k <= s_.pers_log.len() && k <= tlog.len()
                && (#[trigger] s_.pers_log.take(k as int)) =~= tlog.take(k as int)
            implies k <= s_.vol_log.len() && s_.vol_log.take(k as int) =~= tlog.take(k as int) by {
                assert(s_.pers_log.take(k as int) =~= s.pers_log.take(k as int));
            }
        }
        assert forall|j: int| 0 <= j < s_.commit_index && j < s_.pers_log.len()
        implies ds_.committed.contains(((j + 1) as nat, s_.pers_log[j]))
            && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (j + 1) as nat, s_.pers_log[j]) by {
            assert(s_.pers_log[j] == s.pers_log[j]);
        }
        assert forall|m: AbsMsg| #[trigger] s_.pending_hs_sends.contains(m) implies match m {
            AbsMsg::AppendResp { match_idx, .. } =>
                match_idx <= keep && s_.pers_log.take(match_idx as int) =~= s.pers_log.take(match_idx as int),
            _ => true,
        } by {
            assert(s.pending_hs_sends.contains(m));
            if let AbsMsg::AppendResp { term, match_idx, .. } = m {
                assert(s.pers_log.take(match_idx as int) =~= ds.term_log[term].take(match_idx as int));
                assert(s.vol_log.take(match_idx as int) =~= ds.term_log[term].take(match_idx as int));
                if match_idx > keep {
                    assert(s.pers_log.take(match_idx as int)[keep as int]
                        == s.vol_log.take(match_idx as int)[keep as int]);
                    assert(false);
                }
            }
        }
        assert forall|t0: nat, v: int| #[trigger] s_.pending_hs_reqs.contains((t0, v))
            && v != -1 && (t0 > s_.pers_term || (t0 == s_.pers_term && s_.pers_voted_for == -1))
        implies staged_vote_fresh(ds_, i, t0, v) by {
            lemma_staged_vote_fresh_same_acks(ds, ds_, i, t0, v);
        }
    }
}

/// Reusable fast frame lemma when ONLY `ds_.net` grew by non-`AppendResp` packets
/// while `nodes` and all ghost history maps are identical.
proof fn lemma_frame_net_no_append_resp(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        ds_.nodes =~= ds.nodes,
        ds_.net == ds.net.union(new_pkts),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==> !(p.msg is AppendResp),
        ds_.committed == ds.committed,
        ds_.term_leader == ds.term_leader,
        ds_.term_quorum == ds.term_quorum,
        ds_.term_log == ds.term_log,
        ds_.leader_durable_max == ds.leader_durable_max,
        ds_.voted_hist == ds.voted_hist,
        ds_.vote_cand_log == ds.vote_cand_log,
        ds_.cand_req_log == ds.cand_req_log,
        ds_.commit_quorums == ds.commit_quorums,
        ds_.term_epoch == ds.term_epoch,
        ds_.next_epoch == ds.next_epoch,
    ensures
        inv_voted_hist(cfg, ds_),
        inv_term_logs(cfg, ds_),
        inv_cand_req_logs(cfg, ds_),
        inv_acked_persistence(cfg, ds_),
        inv_vote_preserves_acked(cfg, ds_),
        inv_committed(cfg, ds_),
        forall|j: int| 0 <= j < cfg.n ==> #[trigger] inv_node_basic(cfg, ds_, j),
{
    assert(ds_.nodes == ds.nodes);
    assert(ds.net.subset_of(ds_.net));
    assert forall|t_c: nat, c_idx: nat, p: int|
        #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, c_idx, p)]
        durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, c_idx, p) <==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, c_idx, p) by {
        if durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, c_idx, p) {
            lemma_node_durably_acked_mono_unchanged(ds, ds_, t_c, c_idx, p);
        }
        if durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, c_idx, p) {
            reveal(durably_acked);
            if !(ds_.term_leader[t_c] == p && ds_.leader_durable_max[t_c] >= c_idx) {
                let m = choose|m: nat| m >= c_idx && ds_.net.contains(AbsPkt {
                    src: p,
                    dst: ds_.term_leader[t_c],
                    msg: AbsMsg::AppendResp { from: p, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
                });
                let ap = AbsPkt {
                    src: p,
                    dst: ds_.term_leader[t_c],
                    msg: AbsMsg::AppendResp { from: p, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
                };
                assert(!new_pkts.contains(ap));
                assert(ds.net.contains(ap));
            }
        }
    }
    assert(ds_.committed == ds.committed);
    assert(ds_.commit_quorums == ds.commit_quorums);
    assert(ds_.term_leader == ds.term_leader);
    assert(ds_.term_quorum == ds.term_quorum);
    assert(ds_.term_log == ds.term_log);
    assert(ds_.leader_durable_max == ds.leader_durable_max);
    assert(ds_.voted_hist == ds.voted_hist);
    assert(ds_.vote_cand_log == ds.vote_cand_log);
    assert(ds_.cand_req_log == ds.cand_req_log);
    assert(ds_.term_epoch == ds.term_epoch);
    assert(ds_.next_epoch == ds.next_epoch);
    assert(inv_voted_hist(cfg, ds_)) by { reveal(inv_voted_hist); }
    assert(inv_term_logs(cfg, ds_)) by { reveal(inv_term_logs); }
    assert(inv_cand_req_logs(cfg, ds_)) by { reveal(inv_cand_req_logs); }
    assert(inv_acked_persistence(cfg, ds_)) by { reveal(inv_acked_persistence); }
    assert(inv_vote_preserves_acked(cfg, ds_)) by { reveal(inv_vote_preserves_acked); }
    assert(inv_committed(cfg, ds_)) by { reveal(inv_committed); }
    assert forall|j: int| 0 <= j < cfg.n implies #[trigger] inv_node_basic(cfg, ds_, j) by {
        assert(inv_node_basic(cfg, ds, j));
        reveal(inv_node_basic);
        assert forall|t0: nat, v: int| #[trigger] ds_.nodes[j].pending_hs_reqs.contains((t0, v))
            && v != -1 && (t0 > ds_.nodes[j].pers_term || (t0 == ds_.nodes[j].pers_term && ds_.nodes[j].pers_voted_for == -1))
        implies staged_vote_fresh(ds_, j, t0, v) by {
            lemma_staged_vote_fresh_same_acks(ds, ds_, j, t0, v);
        }
        if ds_.nodes[j].role == AbsRole::Candidate {
            lemma_staged_vote_fresh_same_acks(ds, ds_, j, ds_.nodes[j].vol_term, j);
        }
    }
}

proof fn lemma_log_refines_prefix_preserved(
    lg: Seq<AbsEntry>,
    tl: Map<nat, Seq<AbsEntry>>,
    tl_: Map<nat, Seq<AbsEntry>>,
)
    requires
        log_refines_term_logs(lg, tl),
        forall|t: nat| tl.contains_key(t) ==>
            tl_.contains_key(t) && is_prefix(tl[t], tl_[t]),
    ensures
        log_refines_term_logs(lg, tl_),
{
    assert forall|j: int| 0 <= j < lg.len() implies {
        let e = #[trigger] lg[j];
        &&& e.term >= 1
        &&& tl_.contains_key(e.term)
        &&& j < tl_[e.term].len()
        &&& lg.take(j + 1) =~= tl_[e.term].take(j + 1)
    } by {
        let e = lg[j];
        assert(tl.contains_key(e.term));
        assert(is_prefix(tl[e.term], tl_[e.term]));
        assert(tl_[e.term].take(j + 1) =~= tl[e.term].take(j + 1));
    }
}

proof fn lemma_log_refines_take(lg: Seq<AbsEntry>, k: int, tl: Map<nat, Seq<AbsEntry>>)
    requires
        log_refines_term_logs(lg, tl),
        0 <= k <= lg.len(),
    ensures
        log_refines_term_logs(lg.take(k), tl),
        log_last_term(lg.take(k)) <= log_last_term(lg),
{
    let sub = lg.take(k);
    assert forall|j: int| 0 <= j < sub.len() implies {
        let e = #[trigger] sub[j];
        &&& e.term >= 1
        &&& tl.contains_key(e.term)
        &&& j < tl[e.term].len()
        &&& sub.take(j + 1) =~= tl[e.term].take(j + 1)
    } by {
        assert(sub[j] == lg[j]);
        assert(sub.take(j + 1) =~= lg.take(j + 1));
    }
    if k > 0 {
        assert(sub[k - 1] == lg[k - 1]);
        assert(lg[k - 1].term <= lg[lg.len() - 1].term);
    }
}

/// Helper: prove `staged_vote_fresh` when node `i` stages a vote for `cand` in `t_hi`,
/// given `up_to_date(cand_lg, s.pers_log)` and `s.pers_term <= t_hi`.
proof fn lemma_establish_staged_vote_fresh(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    i: int,
    t_hi: nat,
    cand: int,
    cand_lg: Seq<AbsEntry>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        t_hi >= 1,
        ds.nodes[i].pers_term <= t_hi,
        ds.cand_req_log.contains_key((cand, t_hi)),
        ds.cand_req_log[(cand, t_hi)] == cand_lg,
        log_at_least_as_up_to_date(
            log_last_term(cand_lg),
            log_last_idx(cand_lg),
            log_last_term(ds.nodes[i].pers_log),
            log_last_idx(ds.nodes[i].pers_log),
        ),
    ensures
        staged_vote_fresh(ds, i, t_hi, cand),
{
    reveal(staged_vote_fresh_raw);
    let s = ds.nodes[i];
    assert(log_terms_mono(s.pers_log)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
    }
    if !ds.term_log.contains_key(t_hi) || ds.term_quorum[t_hi].contains(i) {
        assert forall|t_c: nat, idx: nat|
            #![trigger durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, i)]
            t_c < t_hi
            && durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, i)
            && (forall|t_m: nat| t_c < t_m && #[trigger] ds.term_log.contains_key(t_m)
                && (!ds.term_epoch.contains_key(t_hi) || ds.term_epoch[t_m] < ds.term_epoch[t_hi]) ==>
                    term_contains_prefix(ds.term_log, t_m, t_c, idx))
        implies log_at_least_as_up_to_date(
            log_last_term(cand_lg),
            log_last_idx(cand_lg),
            t_c,
            idx,
        ) by {
            if ds.term_log.contains_key(t_hi) {
                reveal(inv_term_logs);
                reveal(inv_voted_hist);
                reveal(inv_vote_preserves_acked);
                reveal(inv_cand_req_logs);
                assert(ds.term_quorum[t_hi].contains(i));
                assert(ds.voted_hist.contains_key((i, t_hi)));
                assert(ds.vote_cand_log.contains_key((i, t_hi)));
                assert(((t_hi - 1) as int) % 7 == ds.term_leader[t_hi]);
                assert(((t_hi - 1) as int) % 7 == cand);
                assert(ds.term_leader[t_hi] == cand);
                assert(ds.vote_cand_log[(i, t_hi)] == (log_last_term(cand_lg), log_last_idx(cand_lg)));
            } else {
                reveal(inv_term_logs);
                reveal(inv_acked_persistence);
                reveal(durably_acked);
                assert(!ds.term_epoch.contains_key(t_hi));
                assert(idx <= s.pers_log.len() && s.pers_log.take(idx as int) =~= ds.term_log[t_c].take(idx as int));
                let plt = log_last_term(s.pers_log);
                let pli = log_last_idx(s.pers_log);
                assert(s.pers_log.take(idx as int)[(idx - 1) as int] == ds.term_log[t_c].take(idx as int)[(idx - 1) as int]);
                assert(s.pers_log[(idx - 1) as int] == ds.term_log[t_c][(idx - 1) as int]);
                assert(s.pers_log[(idx - 1) as int].term == t_c);
                assert(s.pers_log[(idx - 1) as int].term <= s.pers_log[(pli - 1) as int].term);
                assert(plt >= t_c);
                assert(pli >= idx);
                assert(log_at_least_as_up_to_date(plt, pli, t_c, idx));
            }
        }
    }
}

/// Core helper for becoming Leader in term `t` (shared by `PersistHardState` and `RecvVoteResp`).
#[verifier::spinoff_prover]
proof fn lemma_leader_election_preserves_dinv(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    t: nat,
    q: Set<int>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        t >= 1,
        ((t - 1) as int) % 7 == i,
        !ds.term_leader.contains_key(t),
        !ds.term_log.contains_key(t),
        is_quorum(q, cfg.n),
        ds.cand_req_log.contains_key((i, t)),
        ds_.nodes == ds.nodes.update(i, ds_.nodes[i]),
        ds.nodes[i].pers_term <= t,
        ds_.nodes[i].pers_term == t,
        ds_.nodes[i].pers_voted_for == i,
        ds_.nodes[i].pers_log == ds.nodes[i].pers_log,
        ds_.nodes[i].vol_log == ds.nodes[i].pers_log,
        ds_.nodes[i].vol_term == t,
        ds_.nodes[i].role == AbsRole::Leader,
        ds_.nodes[i].votes_granted == q,
        ds_.cand_req_log == ds.cand_req_log,
        ds.cand_req_log[(i, t)] == ds.nodes[i].pers_log,
        ds_.term_leader == ds.term_leader.insert(t, i),
        ds_.term_quorum == ds.term_quorum.insert(t, q),
        ds_.term_log == ds.term_log.insert(t, ds.nodes[i].pers_log),
        ds_.leader_durable_max == ds.leader_durable_max.insert(t, ds.nodes[i].pers_log.len()),
        ds_.committed == ds.committed,
        ds_.commit_quorums == ds.commit_quorums,
        ds_.term_epoch == ds.term_epoch.insert(t, ds.next_epoch),
        ds_.next_epoch == ds.next_epoch + 1,
        ds.net.subset_of(ds_.net),
        forall|v: int, t0: nat| #[trigger] ds.voted_hist.contains_key((v, t0)) ==>
            ds_.voted_hist.contains_key((v, t0)) && ds_.voted_hist[(v, t0)] == ds.voted_hist[(v, t0)],
        forall|v: int, t0: nat| #[trigger] ds.vote_cand_log.contains_key((v, t0)) ==>
            ds_.vote_cand_log.contains_key((v, t0)) && ds_.vote_cand_log[(v, t0)] == ds.vote_cand_log[(v, t0)],
        // Every `v in q` has already persisted vote `(v, t) -> i` in `ds_` with fresh `vote_cand_log`:
        forall|v: int| #[trigger] q.contains(v) ==>
            ds_.voted_hist.contains_key((v, t))
            && ds_.voted_hist[(v, t)] == i
            && ds_.vote_cand_log.contains_key((v, t))
            && ds_.vote_cand_log[(v, t)] == (
                log_last_term(ds.nodes[i].pers_log),
                log_last_idx(ds.nodes[i].pers_log),
            ),
        // All vote_cand_log entries in `ds_` satisfy `inv_vote_preserves_acked` relative to `ds`:
        forall|v: int, t_c: nat, idx: nat|
            #![trigger q.contains(v), durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, v)]
            q.contains(v) && t_c < t && durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, v)
            && (forall|t_m: nat| t_c < t_m && #[trigger] ds.term_log.contains_key(t_m) ==>
                term_contains_prefix(ds.term_log, t_m, t_c, idx))
            ==> log_at_least_as_up_to_date(
                log_last_term(ds.nodes[i].pers_log),
                log_last_idx(ds.nodes[i].pers_log),
                t_c,
                idx,
            ),
    ensures
        inv_term_logs(cfg, ds_),
        inv_cand_req_logs(cfg, ds_),
        inv_committed(cfg, ds_),
{
    let lg = ds.nodes[i].pers_log;
    assert(log_refines_term_logs(lg, ds.term_log) && log_last_term(lg) < t) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(inv_cand_req_logs);
    }
    assert(forall|t0: nat| ds.term_log.contains_key(t0) ==>
        ds_.term_log.contains_key(t0) && is_prefix(ds.term_log[t0], ds_.term_log[t0]));
    lemma_log_refines_prefix_preserved(lg, ds.term_log, ds_.term_log);

    assert(inv_term_logs(cfg, ds_)) by {
        reveal(inv_term_logs);
        assert forall|t0: nat| #[trigger] ds_.term_log.contains_key(t0) implies {
            &&& t0 >= 1
            &&& ds_.term_leader.contains_key(t0)
            &&& 0 <= ds_.term_leader[t0] < cfg.n
            &&& ((t0 - 1) as int) % 7 == ds_.term_leader[t0]
            &&& ds_.nodes[ds_.term_leader[t0]].pers_term >= t0
            &&& ds_.term_quorum.contains_key(t0)
            &&& is_quorum(ds_.term_quorum[t0], cfg.n)
            &&& ds_.term_epoch.contains_key(t0)
            &&& ds_.term_epoch[t0] < ds_.next_epoch
            &&& (forall|v: int| #[trigger] ds_.term_quorum[t0].contains(v) ==>
                ds_.voted_hist.contains_key((v, t0))
                && ds_.voted_hist[(v, t0)] == ds_.term_leader[t0]
                && ds_.vote_cand_log.contains_key((v, t0))
                && ds_.cand_req_log.contains_key((ds_.term_leader[t0], t0))
                && ds_.vote_cand_log[(v, t0)] == (
                    log_last_term(ds_.cand_req_log[(ds_.term_leader[t0], t0)]),
                    log_last_idx(ds_.cand_req_log[(ds_.term_leader[t0], t0)]),
                ))
            &&& ds_.cand_req_log.contains_key((ds_.term_leader[t0], t0))
            &&& is_prefix(ds_.cand_req_log[(ds_.term_leader[t0], t0)], ds_.term_log[t0])
            &&& (forall|j: int| 0 <= j < ds_.cand_req_log[(ds_.term_leader[t0], t0)].len() ==>
                ds_.term_epoch.contains_key(ds_.cand_req_log[(ds_.term_leader[t0], t0)][j].term)
                && ds_.term_epoch[ds_.cand_req_log[(ds_.term_leader[t0], t0)][j].term] < ds_.term_epoch[t0])
            &&& ds_.leader_durable_max.contains_key(t0)
            &&& ds_.leader_durable_max[t0] <= ds_.term_log[t0].len()
            &&& log_refines_term_logs(ds_.term_log[t0], ds_.term_log)
            &&& log_last_term(ds_.term_log[t0]) <= t0
        } by {
            if t0 == t {
                assert(is_prefix(lg, lg));
                assert(log_last_term(lg) < t);
                assert forall|j: int| 0 <= j < lg.len() implies
                    ds_.term_epoch.contains_key(lg[j].term)
                    && ds_.term_epoch[lg[j].term] < ds_.term_epoch[t] by {
                    let et = lg[j].term;
                    assert(ds.term_log.contains_key(et));
                    assert(et != t);
                    assert(ds.term_epoch.contains_key(et));
                    assert(ds.term_epoch[et] < ds.next_epoch);
                    assert(ds_.term_epoch[et] == ds.term_epoch[et]);
                    assert(ds_.term_epoch[t] == ds.next_epoch);
                }
            } else {
                assert(ds.term_log.contains_key(t0));
                lemma_log_refines_prefix_preserved(ds.term_log[t0], ds.term_log, ds_.term_log);
                assert(ds_.nodes[ds.term_leader[t0]].pers_term >= t0) by {
                    if ds.term_leader[t0] == i {
                        assert(inv_node_basic(cfg, ds, i));
                        reveal(inv_node_basic);
                        assert(ds_.nodes[i].pers_term >= ds.nodes[i].pers_term);
                    }
                }
                assert forall|j: int| 0 <= j < ds_.cand_req_log[(ds_.term_leader[t0], t0)].len() implies
                    ds_.term_epoch.contains_key(ds_.cand_req_log[(ds_.term_leader[t0], t0)][j].term)
                    && ds_.term_epoch[ds_.cand_req_log[(ds_.term_leader[t0], t0)][j].term] < ds_.term_epoch[t0] by {
                    let et = ds.cand_req_log[(ds.term_leader[t0], t0)][j].term;
                    assert(ds.term_epoch.contains_key(et));
                    assert(ds.term_epoch[et] < ds.term_epoch[t0]);
                    assert(et != t);
                    assert(ds_.term_epoch[et] == ds.term_epoch[et]);
                }
                assert forall|v: int| #[trigger] ds_.term_quorum[t0].contains(v) implies
                    ds_.voted_hist.contains_key((v, t0))
                    && ds_.voted_hist[(v, t0)] == ds_.term_leader[t0]
                    && ds_.vote_cand_log.contains_key((v, t0))
                    && ds_.cand_req_log.contains_key((ds_.term_leader[t0], t0))
                    && ds_.vote_cand_log[(v, t0)] == (
                        log_last_term(ds_.cand_req_log[(ds_.term_leader[t0], t0)]),
                        log_last_idx(ds_.cand_req_log[(ds_.term_leader[t0], t0)]),
                    ) by {
                    assert(ds.term_quorum[t0].contains(v));
                }
            }
        }
    }

    assert(inv_cand_req_logs(cfg, ds_)) by {
        reveal(inv_cand_req_logs);
        assert forall|c: int, t0: nat| #[trigger] ds_.cand_req_log.contains_key((c, t0)) implies {
            let clg = ds_.cand_req_log[(c, t0)];
            &&& 0 <= c < cfg.n
            &&& t0 >= 1
            &&& ((t0 - 1) as int) % 7 == c
            &&& log_refines_term_logs(clg, ds_.term_log)
            &&& log_last_term(clg) < t0
        } by {
            lemma_log_refines_prefix_preserved(ds.cand_req_log[(c, t0)], ds.term_log, ds_.term_log);
        }
    }

    assert(inv_committed(cfg, ds_)) by {
        reveal(inv_committed);
        assert forall|t_c: nat, c_idx: nat| #[trigger] ds_.commit_quorums.contains_key((t_c, c_idx)) implies {
            let cq = ds_.commit_quorums[(t_c, c_idx)];
            &&& is_quorum(cq, cfg.n)
            &&& ds_.term_log.contains_key(t_c)
            &&& 1 <= c_idx <= ds_.term_log[t_c].len()
            &&& ds_.term_log[t_c][(c_idx - 1) as int].term == t_c
            &&& commit_quorum_prefix_in_committed(ds_.committed, ds_.term_log[t_c], c_idx)
            &&& (forall|p: int| #[trigger] cq.contains(p) ==> durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, c_idx, p))
            &&& (forall|t_hi: nat| t_hi > t_c && #[trigger] ds_.term_log.contains_key(t_hi) ==>
                term_contains_prefix(ds_.term_log, t_hi, t_c, c_idx))
        } by {
            let cq = ds.commit_quorums[(t_c, c_idx)];
            assert(forall|t0: nat| ds.leader_durable_max.contains_key(t0) ==>
                ds_.leader_durable_max.contains_key(t0) && ds_.leader_durable_max[t0] >= ds.leader_durable_max[t0]) by {
                reveal(inv_term_logs);
            }
            assert forall|p: int| #[trigger] cq.contains(p) implies durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, c_idx, p) by {
                lemma_node_durably_acked_mono_unchanged(ds, ds_, t_c, c_idx, p);
            }
            assert forall|t_hi: nat| t_hi > t_c && #[trigger] ds_.term_log.contains_key(t_hi)
            implies term_contains_prefix(ds_.term_log, t_hi, t_c, c_idx) by {
                if t_hi == t {
                    let v = lemma_quorum_intersect(cq, q, cfg.n);
                    assert(durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, c_idx, v));
                    assert(forall|t_m: nat| t_c < t_m && #[trigger] ds.term_log.contains_key(t_m) ==>
                        term_contains_prefix(ds.term_log, t_m, t_c, c_idx));
                    assert(log_at_least_as_up_to_date(log_last_term(lg), log_last_idx(lg), t_c, c_idx));
                    assert(t_c >= 1 && log_last_term(ds.term_log[t_c]) <= t_c && log_terms_mono(ds.term_log[t_c]) && !ds.term_epoch.contains_key(t)) by {
                        reveal(inv_term_logs);
                    }
                    lemma_up_to_date_log_contains_prefix(ds, lg, t, t_c, c_idx);
                    assert(term_contains_prefix(ds_.term_log, t, t_c, c_idx));
                } else {
                    assert(ds.term_log.contains_key(t_hi));
                    assert(term_contains_prefix(ds.term_log, t_hi, t_c, c_idx));
                }
            }
        }
    }
}

/// Every step of a certified node segment admitted by `ds.net` preserves `unanime_dinv`.
pub proof fn lemma_dstep_ok(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    i: int,
    log: Seq<Entry<UnanimeProto>>,
    k: int,
)
    requires
        1 <= cfg.n <= 7,
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        node_cert_from::<UnanimeProto>(
            init_node_state(),
            log,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
        ),
        0 <= k < nsegs::<UnanimeProto>(log),
        ds.nodes[i] == seg_pre_from::<UnanimeProto>(init_node_state(), log, k),
        segment_consumed(i, log, k) matches Some(p) ==> ds.net.contains(p),
        forall|t: int| seg_lo::<UnanimeProto>(log, k) <= t < seg_hi::<UnanimeProto>(log, k) - 1
            && (#[trigger] log[t]) is Send ==>
                0 <= log[t]->Send_0 < cfg.n && msg_dst_matches(log[t]->Send_0, log[t]->Send_1),
    ensures
        unanime_dinv(
            cfg,
            unanime_dstep_raw(
                cfg,
                ds,
                i,
                seg_post_from::<UnanimeProto>(init_node_state(), log, k),
                seg_label::<UnanimeProto>(log, k),
                pkts_from_log_segment(i, log, seg_lo::<UnanimeProto>(log, k), seg_hi::<UnanimeProto>(log, k) - 1),
            ),
        ),
{
    let c = UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta };
    lemma_seg_facts::<UnanimeProto>(init_node_state(), log, c, k);
    let lo = seg_lo::<UnanimeProto>(log, k);
    let hi = seg_hi::<UnanimeProto>(log, k);
    let s = ds.nodes[i];
    let s_ = seg_post_from::<UnanimeProto>(init_node_state(), log, k);
    let label = seg_label::<UnanimeProto>(log, k);
    let sent = seg_sent::<UnanimeProto>(log, k);
    let trig = seg_trig::<UnanimeProto>(log, k);
    let new_pkts = pkts_from_log_segment(i, log, lo, hi - 1);
    let ds_ = unanime_dstep_raw(cfg, ds, i, s_, label, new_pkts);

    // Every packet `p` in `new_pkts` came from an `Entry::Send(p.dst, p.msg)` in `[lo, hi - 1)`,
    // hence `p.src == i`, `0 <= p.dst < cfg.n`, `p.msg` is in `sent`, and `dst_ok(label, trig, p.dst)`.
    assert forall|p: AbsPkt| #[trigger] new_pkts.contains(p) implies
        p.src == i && 0 <= p.dst < cfg.n && msg_dst_matches(p.dst, p.msg)
        && (exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg)
        && UnanimeProto::dst_ok(label, trig, p.dst) by {
        lemma_pkts_from_log_segment_mem(i, log, lo, hi - 1, p);
        let t = choose|t: int| lo <= t < hi - 1 && log[t] == Entry::<UnanimeProto>::Send(p.dst, p.msg);
        assert(log[t] is Send);
        assert(log[t]->Send_0 == p.dst);
        assert(0 <= p.dst < cfg.n);
        assert(UnanimeProto::dst_ok(label, trig, p.dst));
        // `sends_between(log, lo, hi)` equals `sends_between(log, lo, hi - 1)` since `log[hi - 1]` is `Close`.
        assert(is_close(log[hi - 1]));
        assert(sent == sends_between::<UnanimeProto>(log, lo, hi - 1));
        lemma_send_in_sends_between(log, lo, hi - 1, t, p.dst, p.msg);
    }

    // Dispatch on the 15 protocol actions.
    match label {
        UnanimeLabel::StartElection { next_term } => {
            lemma_step_start_election(cfg, ds, ds_, i, s_, next_term, sent, new_pkts);
        }
        UnanimeLabel::PersistHardState { term, voted_for } => {
            lemma_step_persist_hardstate(cfg, ds, ds_, i, s_, term, voted_for, sent, new_pkts);
        }
        UnanimeLabel::RecvVoteReq { from, term, last_log_term, last_log_idx, grant, rejected_early } => {
            assert(trig == Some(Entry::<UnanimeProto>::Recv(
                from,
                AbsMsg::VoteReq { from, term, last_log_term, last_log_idx },
            )));
            let rpkt = AbsPkt {
                src: from,
                dst: i,
                msg: AbsMsg::VoteReq { from, term, last_log_term, last_log_idx },
            };
            assert(segment_consumed(i, log, k) == Some(rpkt));
            assert(ds.net.contains(rpkt));
            lemma_step_recv_vote_req(cfg, ds, ds_, i, s_, from, term, last_log_term, last_log_idx, grant, rejected_early, sent, new_pkts, rpkt);
        }
        UnanimeLabel::RecvVoteResp { from, term, granted } => {
            let to = match trig {
                Some(Entry::<UnanimeProto>::Recv(_, AbsMsg::VoteResp { to, .. })) => to,
                _ => 0int,
            };
            let rpkt = AbsPkt {
                src: from,
                dst: i,
                msg: AbsMsg::VoteResp { from, to, term, granted },
            };
            assert(segment_consumed(i, log, k) == Some(rpkt));
            assert(ds.net.contains(rpkt));
            lemma_step_recv_vote_resp(cfg, ds, ds_, i, s_, from, to, term, granted, sent, new_pkts, rpkt);
        }
        UnanimeLabel::ProposeAndForward { entry } => {
            lemma_step_propose_and_forward(cfg, ds, ds_, i, s_, entry, sent, new_pkts);
        }
        UnanimeLabel::ReplicateExisting { idx, dst } => {
            lemma_step_replicate_existing(cfg, ds, ds_, i, s_, idx, dst, sent, new_pkts);
        }
        UnanimeLabel::CheckQuorumStepDown => {
            lemma_step_check_quorum_step_down(cfg, ds, ds_, i, s_, sent, new_pkts);
        }
        UnanimeLabel::DropStaleWal => {
            lemma_step_drop_stale_wal(cfg, ds, ds_, i, s_, sent, new_pkts);
        }
        UnanimeLabel::BeginFollowerWal { keep } => {
            lemma_step_begin_follower_wal(cfg, ds, ds_, i, s_, keep, sent, new_pkts);
        }
        UnanimeLabel::PersistLeaderWal { durable_index } => {
            lemma_step_persist_leader_wal(cfg, ds, ds_, i, s_, durable_index, sent, new_pkts);
        }
        UnanimeLabel::RecvAppendReq { from, term, prev_idx, prev_term, entry, leader_commit, fast_durable, window_full } => {
            let rpkt = AbsPkt {
                src: from,
                dst: i,
                msg: AbsMsg::AppendReq {
                    from,
                    term,
                    prev_idx,
                    prev_term,
                    idx: prev_idx + 1,
                    entry,
                    leader_commit,
                },
            };
            assert(segment_consumed(i, log, k) == Some(rpkt));
            assert(ds.net.contains(rpkt));
            lemma_step_recv_append_req(cfg, ds, ds_, i, s_, from, term, prev_idx, prev_term, entry, leader_commit, fast_durable, window_full, sent, new_pkts, rpkt);
        }
        UnanimeLabel::RecvHeartbeat { from, term, prev_idx, prev_term, leader_commit } => {
            let rpkt = AbsPkt {
                src: from,
                dst: i,
                msg: AbsMsg::Heartbeat {
                    from,
                    term,
                    prev_idx,
                    prev_term,
                    leader_commit,
                },
            };
            assert(segment_consumed(i, log, k) == Some(rpkt));
            assert(ds.net.contains(rpkt));
            lemma_step_recv_heartbeat(cfg, ds, ds_, i, s_, from, term, prev_idx, prev_term, leader_commit, sent, new_pkts, rpkt);
        }
        UnanimeLabel::PersistFollowerWal { durable_index, new_commit } => {
            lemma_step_persist_follower_wal(cfg, ds, ds_, i, s_, durable_index, new_commit, sent, new_pkts);
        }
        UnanimeLabel::RecvAppendResp { from, term, match_idx } => {
            let to = match trig {
                Some(Entry::<UnanimeProto>::Recv(_, AbsMsg::AppendResp { to, .. })) => to,
                _ => 0int,
            };
            let rpkt = AbsPkt {
                src: from,
                dst: i,
                msg: AbsMsg::AppendResp { from, to, term, match_idx },
            };
            assert(segment_consumed(i, log, k) == Some(rpkt));
            assert(ds.net.contains(rpkt));
            lemma_step_recv_append_resp(cfg, ds, ds_, i, s_, from, to, term, match_idx, sent, new_pkts, rpkt);
        }
        UnanimeLabel::RecvAppendReject { from, term } => {
            let to = match trig {
                Some(Entry::<UnanimeProto>::Recv(_, AbsMsg::AppendReject { to, .. })) => to,
                _ => 0int,
            };
            let rpkt = AbsPkt {
                src: from,
                dst: i,
                msg: AbsMsg::AppendReject { from, to, term },
            };
            assert(segment_consumed(i, log, k) == Some(rpkt));
            assert(ds.net.contains(rpkt));
            lemma_step_recv_append_reject(cfg, ds, ds_, i, s_, from, to, term, sent, new_pkts, rpkt);
        }
        UnanimeLabel::AdvanceCommit { new_commit, quorum, now } => {
            lemma_step_advance_commit(cfg, ds, ds_, i, s_, new_commit, quorum, now, sent, new_pkts);
        }
        UnanimeLabel::LeaseGuardRead { key, now, mode_b } => {
            lemma_step_lease_guard_read(cfg, ds, ds_, i, s_, key, now, mode_b, sent, new_pkts);
        }
        UnanimeLabel::CrashAndRestart => {
            lemma_step_crash_and_restart(cfg, ds, ds_, i, s_, sent, new_pkts);
        }
    }
}

// ---------------------------------------------------------------------------
// Per-action inductive preservation lemmas (13 compact proofs)
// ---------------------------------------------------------------------------

proof fn lemma_empty_pkts_from_empty_sent(i: int, new_pkts: Set<AbsPkt>, sent: Seq<AbsMsg>)
    requires
        sent == Seq::<AbsMsg>::empty(),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg,
    ensures
        new_pkts =~= Set::empty(),
{
    assert forall|p: AbsPkt| !new_pkts.contains(p) by {
        if new_pkts.contains(p) {
            let idx = choose|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg;
            assert(false);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_start_election_inv_node(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    next_term: nat,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        unanime_action_holds(
            UnanimeLabel::StartElection { next_term },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        ds_ == unanime_dstep_raw(cfg, ds, i, s_, UnanimeLabel::StartElection { next_term }, new_pkts),
        ds_.net == ds.net,
        !ds.term_leader.contains_key(next_term),
        inv_voted_hist(cfg, ds_),
        inv_term_logs(cfg, ds_),
        staged_vote_fresh(ds_, i, next_term, i),
    ensures
        forall|j: int| 0 <= j < cfg.n ==> #[trigger] inv_node_basic(cfg, ds_, j),
{
    let s = ds.nodes[i];
    lemma_servers_props(cfg.n);
    assert(s.pers_term <= s.vol_term < next_term) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
    }
    assert forall|j: int| 0 <= j < cfg.n implies #[trigger] inv_node_basic(cfg, ds_, j) by {
        assert(inv_node_basic(cfg, ds, j));
        reveal(inv_node_basic);
        if j != i {
            assert forall|t: nat, v: int| #[trigger] ds_.nodes[j].pending_hs_reqs.contains((t, v))
                && v != -1 && (t > ds_.nodes[j].pers_term || (t == ds_.nodes[j].pers_term && ds_.nodes[j].pers_voted_for == -1))
            implies staged_vote_fresh(ds_, j, t, v) by {
                if t == next_term && v == i {
                    assert(ds.nodes[i].pers_term >= next_term);
                }
                assert(ds_.cand_req_log[(v, t)] == ds.cand_req_log[(v, t)]);
                lemma_staged_vote_fresh_same_acks(ds, ds_, j, t, v);
            }
            if ds_.nodes[j].role == AbsRole::Candidate {
                assert(ds_.cand_req_log[(j, ds_.nodes[j].vol_term)] == ds.cand_req_log[(j, ds_.nodes[j].vol_term)]);
                lemma_staged_vote_fresh_same_acks(ds, ds_, j, ds_.nodes[j].vol_term, j);
            }
            assert forall|m: AbsMsg| #[trigger] ds_.nodes[j].pending_hs_sends.contains(m)
            implies match m {
                AbsMsg::VoteResp { to, term: mt, granted: true, .. } => !(to == i && mt == next_term),
                _ => true,
            } by {
                match m {
                    AbsMsg::VoteResp { to, term: mt, granted: true, .. } => {
                        if to == i && mt == next_term {
                            assert(ds.nodes[i].pers_term >= next_term);
                        }
                    }
                    _ => {}
                }
            }
        } else {
            assert(s_.vol_log == s.pers_log);
            if ds_.term_log.contains_key(next_term) {
                lemma_pers_matches_vol_refl(s_.pers_log, ds_.term_log[next_term]);
            }
            assert(s_.pers_term < s_.vol_term);
            assert(!s_.pending_hs_reqs.contains((next_term, -1int)));
            assert(!ds_.voted_hist.contains_key((i, next_term))) by { reveal(inv_voted_hist); }
            assert(s_.votes_granted.subset_of(servers(cfg.n)));
            if s_.commit_index > 0 {
                lemma_committed_idx_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    s.vol_term, s_.vol_term, s_.commit_index,
                );
            }
            assert forall|k: int| 0 <= k < s_.commit_index && k < s_.vol_log.len()
            implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.vol_log[k]) by {
                lemma_committed_at_or_before_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    s.vol_term, s_.vol_term, (k + 1) as nat, s.pers_log[k],
                );
            }
            assert forall|k: int| 0 <= k < s_.commit_index && k < s_.pers_log.len()
            implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.pers_log[k]) by {
                lemma_committed_at_or_before_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    s.vol_term, s_.vol_term, (k + 1) as nat, s.pers_log[k],
                );
            }
            if s_.staged_leader_commit > 0 {
                lemma_committed_idx_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    s.vol_term, s_.vol_term, s_.staged_leader_commit,
                );
            }
            assert forall|k: int| 0 <= k < s_.staged_leader_commit && k < s_.vol_log.len()
            implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.vol_log[k]) by {
                lemma_committed_at_or_before_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    s.vol_term, s_.vol_term, (k + 1) as nat, s.pers_log[k],
                );
            }
            assert forall|t: nat, v: int| #[trigger] s_.pending_hs_reqs.contains((t, v))
                && v != -1 && (t > s_.pers_term || (t == s_.pers_term && s_.pers_voted_for == -1))
            implies staged_vote_fresh(ds_, i, t, v) by {
                if t == next_term && v == i {
                    assert(staged_vote_fresh(ds_, i, next_term, i));
                } else {
                    assert(s.pending_hs_reqs.contains((t, v)));
                    assert(t <= s.vol_term < next_term);
                    assert(ds_.cand_req_log[(v, t)] == ds.cand_req_log[(v, t)]);
                    lemma_staged_vote_fresh_same_acks(ds, ds_, i, t, v);
                }
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_step_start_election(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    next_term: nat,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        unanime_action_holds(
            UnanimeLabel::StartElection { next_term },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg,
        ds_ == unanime_dstep_raw(cfg, ds, i, s_, UnanimeLabel::StartElection { next_term }, new_pkts),
    ensures
        unanime_dinv(cfg, ds_),
{
    lemma_empty_pkts_from_empty_sent(i, new_pkts, sent);
    assert(ds_.net =~= ds.net);
    assert(ds_.net == ds.net);
    assert(ds_.committed == ds.committed);
    assert(ds_.commit_quorums == ds.commit_quorums);
    assert(ds_.term_leader == ds.term_leader);
    assert(ds_.term_quorum == ds.term_quorum);
    assert(ds_.term_log == ds.term_log);
    assert(ds_.leader_durable_max == ds.leader_durable_max);
    assert(ds_.voted_hist == ds.voted_hist);
    assert(ds_.vote_cand_log == ds.vote_cand_log);
    assert(ds_.term_epoch == ds.term_epoch);
    assert(ds_.next_epoch == ds.next_epoch);
    lemma_servers_props(cfg.n);

    let s = ds.nodes[i];
    assert(s_.pers_log == s.pers_log);
    assert(s.pers_term <= s.vol_term < next_term && log_last_term(s.pers_log) <= s.pers_term
        && log_refines_term_logs(s.pers_log, ds.term_log)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
    }
    assert(!ds.term_leader.contains_key(next_term)) by {
        reveal(inv_term_logs);
        if ds.term_leader.contains_key(next_term) {
            assert(ds.term_log.contains_key(next_term));
            assert(ds.term_leader[next_term] == i);
            assert(s.pers_term >= next_term);
        }
    }
    assert(inv_voted_hist(cfg, ds_)) by {
        reveal(inv_voted_hist);
        assert forall|j: int| 0 <= j < cfg.n && ds.voted_hist.contains_key((j, next_term))
        implies ds.voted_hist[(j, next_term)] != i by {
            if ds.voted_hist[(j, next_term)] == i {
                assert(ds.nodes[i].pers_term >= next_term);
            }
        }
    }
    assert(inv_term_logs(cfg, ds_)) by {
        reveal(inv_term_logs);
    }
    assert(inv_net_pkts(cfg, ds_)) by {
        reveal(inv_net_pkts);
        assert forall|p: AbsPkt| #[trigger] ds.net.contains(p) implies match p.msg {
            AbsMsg::VoteReq { from, term, .. } => !(from == i && term == next_term),
            AbsMsg::VoteResp { to, term, granted: true, .. } => !(to == i && term == next_term),
            _ => true,
        } by {
            match p.msg {
                AbsMsg::VoteReq { from, term, .. } => {
                    if from == i && term == next_term {
                        assert(ds.nodes[i].pers_term >= next_term);
                    }
                }
                AbsMsg::VoteResp { from, to, term, granted: true } => {
                    if to == i && term == next_term {
                        reveal(inv_voted_hist);
                        assert(ds.voted_hist[(from, term)] == i);
                        assert(ds.nodes[i].pers_term >= next_term);
                    }
                }
                _ => {}
            }
        }
    }
    assert(inv_cand_req_logs(cfg, ds_)) by { reveal(inv_cand_req_logs); }
    assert(inv_acked_persistence(cfg, ds_)) by {
        reveal(inv_acked_persistence);
        assert forall|t_c: nat, idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)]
            0 <= p < cfg.n && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)
        implies {
            (forall|t_m: nat| t_c < t_m && #[trigger] ds_.term_log.contains_key(t_m) ==>
                term_contains_prefix(ds_.term_log, t_m, t_c, idx))
            ==> (idx <= ds_.nodes[p].pers_log.len()
                && ds_.nodes[p].pers_log.take(idx as int) =~= ds_.term_log[t_c].take(idx as int)
                && idx <= ds_.nodes[p].vol_log.len()
                && ds_.nodes[p].vol_log.take(idx as int) =~= ds_.term_log[t_c].take(idx as int))
        } by {
            if p == i {
                assert(s_.pers_log == s.pers_log);
                assert(s_.vol_log == s.pers_log);
            }
        }
    }
    assert(inv_vote_preserves_acked(cfg, ds_)) by { reveal(inv_vote_preserves_acked); }
    assert(inv_committed(cfg, ds_)) by { reveal(inv_committed); }

    assert(staged_vote_fresh(ds_, i, next_term, i)) by {
        reveal(staged_vote_fresh_raw);
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(inv_term_logs);
        reveal(inv_acked_persistence);
        reveal(durably_acked);
        assert(!ds_.term_log.contains_key(next_term));
        assert(!ds_.term_epoch.contains_key(next_term));
        assert forall|t_c: nat, idx: nat|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, i)]
            t_c < next_term
            && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, i)
            && (forall|t_m: nat| t_c < t_m && #[trigger] ds_.term_log.contains_key(t_m)
                && (!ds_.term_epoch.contains_key(next_term) || ds_.term_epoch[t_m] < ds_.term_epoch[next_term]) ==>
                    term_contains_prefix(ds_.term_log, t_m, t_c, idx))
        implies log_at_least_as_up_to_date(
            log_last_term(s.pers_log),
            log_last_idx(s.pers_log),
            t_c,
            idx,
        ) by {
            assert(durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, i));
            assert(idx <= s.pers_log.len() && s.pers_log.take(idx as int) =~= ds.term_log[t_c].take(idx as int));
            let plt = log_last_term(s.pers_log);
            assert(s.pers_log.take(idx as int)[(idx - 1) as int] == ds.term_log[t_c].take(idx as int)[(idx - 1) as int]);
            assert(s.pers_log[(idx - 1) as int] == ds.term_log[t_c][(idx - 1) as int]);
            assert(s.pers_log[(idx - 1) as int].term == t_c);
            assert(s.pers_log[(idx - 1) as int].term <= s.pers_log[(s.pers_log.len() - 1) as int].term);
            assert(plt >= t_c);
            assert(s.pers_log.len() >= idx);
        }
    }
    lemma_start_election_inv_node(cfg, ds, ds_, i, s_, next_term, sent, new_pkts);
}

proof fn lemma_leader_commit_le_len(
    cfg: UnanimeCfg,
    ds_: UnanimeDState,
    t: nat,
    ci: nat,
)
    requires
        inv_committed(cfg, ds_),
        ds_.term_log.contains_key(t),
        ci > 0 ==> committed_idx_at_or_before(ds_.commit_quorums, ds_.term_log, t, ci),
    ensures
        ci <= ds_.term_log[t].len(),
{
    if ci > 0 {
        lemma_committed_idx_matches_term_log(cfg, ds_, t, t, ci);
    }
}

proof fn lemma_durably_acked_has_term(
    ds: UnanimeDState,
    t_c: nat,
    idx: nat,
    p: int,
)
    requires
        durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p),
    ensures
        ds.term_log.contains_key(t_c),
        1 <= idx <= ds.term_log[t_c].len(),
        ds.term_log[t_c][(idx - 1) as int].term == t_c,
{
    reveal(durably_acked);
}

proof fn lemma_persist_hs_staged_vote_fresh(
    ds: UnanimeDState,
    ds_: UnanimeDState,
    j: int,
    t0: nat,
    v: int,
)
    requires
        staged_vote_fresh(ds, j, t0, v),
        ds_.cand_req_log == ds.cand_req_log,
        forall|t_k: nat| #[trigger] ds.term_log.contains_key(t_k) ==>
            ds_.term_log.contains_key(t_k) && ds_.term_log[t_k] == ds.term_log[t_k]
            && ds_.term_quorum[t_k] == ds.term_quorum[t_k]
            && ds_.term_epoch.contains_key(t_k) && ds_.term_epoch[t_k] == ds.term_epoch[t_k],
        forall|t_k: nat| #[trigger] ds.term_epoch.contains_key(t_k) <==> ds.term_log.contains_key(t_k),
        forall|t_k: nat| #[trigger] ds_.term_epoch.contains_key(t_k) <==> ds_.term_log.contains_key(t_k),
        forall|t_k: nat| #[trigger] ds.term_log.contains_key(t_k) ==> ds.term_epoch[t_k] < ds.next_epoch,
        forall|t_k: nat| #[trigger] ds_.term_log.contains_key(t_k) && !ds.term_log.contains_key(t_k) ==>
            ds_.term_epoch[t_k] == ds.next_epoch,
        forall|t_c: nat, idx: nat|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)]
            t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)
            ==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, j),
    ensures
        staged_vote_fresh(ds_, j, t0, v),
{
    reveal(staged_vote_fresh_raw);
    if !ds_.term_log.contains_key(t0) || ds_.term_quorum[t0].contains(j) {
        assert(!ds.term_log.contains_key(t0) || ds.term_quorum[t0].contains(j));
        assert forall|t_c: nat, idx: nat|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)]
            t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)
            && (forall|t_m: nat| t_c < t_m && #[trigger] ds_.term_log.contains_key(t_m)
                && (!ds_.term_epoch.contains_key(t0) || ds_.term_epoch[t_m] < ds_.term_epoch[t0]) ==>
                    term_contains_prefix(ds_.term_log, t_m, t_c, idx))
        implies log_at_least_as_up_to_date(
            log_last_term(ds_.cand_req_log[(v, t0)]),
            log_last_idx(ds_.cand_req_log[(v, t0)]),
            t_c,
            idx,
        ) by {
            assert(durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, j));
            lemma_durably_acked_has_term(ds, t_c, idx, j);
            assert forall|t_m: nat| t_c < t_m && #[trigger] ds.term_log.contains_key(t_m)
                && (!ds.term_epoch.contains_key(t0) || ds.term_epoch[t_m] < ds.term_epoch[t0])
            implies term_contains_prefix(ds.term_log, t_m, t_c, idx) by {
                assert(ds_.term_log.contains_key(t_m));
                assert(ds_.term_log[t_m] == ds.term_log[t_m]);
                if ds_.term_epoch.contains_key(t0) {
                    if ds.term_epoch.contains_key(t0) {
                        assert(ds_.term_epoch[t_m] < ds_.term_epoch[t0]);
                    } else {
                        assert(ds_.term_epoch[t0] == ds.next_epoch);
                        assert(ds_.term_epoch[t_m] == ds.term_epoch[t_m] < ds.next_epoch);
                    }
                }
                assert(term_contains_prefix(ds_.term_log, t_m, t_c, idx));
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_persist_hs_no_new_acks_lt_vol(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    term: nat,
    voted_for: int,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
    t0: nat,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        t0 <= ds.nodes[i].vol_term,
        unanime_action_holds(
            UnanimeLabel::PersistHardState { term, voted_for },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        ds_ == unanime_dstep_raw(
            cfg,
            ds,
            i,
            s_,
            UnanimeLabel::PersistHardState { term, voted_for },
            new_pkts,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            p.src == i && 0 <= p.dst < cfg.n && msg_dst_matches(p.dst, p.msg)
            && (exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg),
        forall|t_c: nat, idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)]
            durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)
            && (p != i || t_c != s_.pers_term)
            ==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p),
    ensures
        forall|t_c: nat, idx: nat|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, i)]
            t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, i)
            ==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, i),
{
    let s = ds.nodes[i];
    let promote = s.role == AbsRole::Candidate && s_.role == AbsRole::Leader;
    assert(inv_node_basic(cfg, ds, i));
    reveal(inv_node_basic);
    assert forall|t_c: nat, idx: nat|
        #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, i)]
        t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, i)
    implies durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, i) by {
        if t_c == s_.pers_term {
            assert(s_.pers_term < s.vol_term);
            reveal(durably_acked);
            if !(ds_.term_leader[t_c] == i && ds_.leader_durable_max.contains_key(t_c) && ds_.leader_durable_max[t_c] >= idx) {
                let m = choose|m: nat| m >= idx && ds_.net.contains(AbsPkt {
                    src: i,
                    dst: ds_.term_leader[t_c],
                    msg: AbsMsg::AppendResp { from: i, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
                });
                let ap = AbsPkt {
                    src: i,
                    dst: ds_.term_leader[t_c],
                    msg: AbsMsg::AppendResp { from: i, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
                };
                if new_pkts.contains(ap) {
                    reveal(hs_flush_valid);
                    let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == ap.msg;
                    assert(s.pending_hs_sends.contains(ap.msg));
                    assert(t_c == s.vol_term);
                    assert(false);
                }
                assert(ds.net.contains(ap));
            } else {
                assert(promote ==> t_c != s_.vol_term);
                assert(ds.leader_durable_max.contains_key(t_c) && ds.leader_durable_max[t_c] == ds_.leader_durable_max[t_c]);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_persist_hs_inv_node_self(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    term: nat,
    voted_for: int,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        unanime_action_holds(
            UnanimeLabel::PersistHardState { term, voted_for },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        ds_ == unanime_dstep_raw(
            cfg,
            ds,
            i,
            s_,
            UnanimeLabel::PersistHardState { term, voted_for },
            new_pkts,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            p.src == i && 0 <= p.dst < cfg.n && msg_dst_matches(p.dst, p.msg)
            && (exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg),
        inv_voted_hist(cfg, ds_),
        inv_term_logs(cfg, ds_),
        inv_committed(cfg, ds_),
        forall|t0: nat| #[trigger] ds.term_log.contains_key(t0) ==>
            ds_.term_log.contains_key(t0) && ds_.term_log[t0] == ds.term_log[t0]
            && ds_.term_quorum[t0] == ds.term_quorum[t0]
            && ds_.term_epoch.contains_key(t0) && ds_.term_epoch[t0] == ds.term_epoch[t0],
        forall|t_c: nat, idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)]
            durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)
            && (p != i || t_c != s_.pers_term)
            ==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p),
    ensures
        inv_node_basic(cfg, ds_, i),
{
    let s = ds.nodes[i];
    let promote = s.role == AbsRole::Candidate && s_.role == AbsRole::Leader;
    assert(s_.pers_voted_for != -1 ==> s_.pers_term >= 1
        && ds_.voted_hist.contains_key((i, s_.pers_term))
        && ds_.voted_hist[(i, s_.pers_term)] == s_.pers_voted_for) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(inv_voted_hist);
        assert(s.pending_hs_reqs.contains((term, voted_for)));
        if s_.pers_voted_for != -1 {
            if s_.pers_term > s.pers_term {
                assert(s_.pers_term == term >= 1);
                assert(!ds.voted_hist.contains_key((i, s_.pers_term)));
            } else if s.pers_voted_for == -1 {
                assert(s_.pers_term == term && s_.pers_voted_for == voted_for);
                assert(staged_vote_fresh(ds, i, term, voted_for));
                reveal(staged_vote_fresh_raw);
                reveal(inv_cand_req_logs);
                assert(term >= 1);
                assert(!ds.voted_hist.contains_key((i, s_.pers_term)));
            } else {
                assert(s_.pers_term == s.pers_term && s_.pers_voted_for == s.pers_voted_for);
                assert(ds.voted_hist.contains_key((i, s_.pers_term)));
                assert(ds_.voted_hist[(i, s_.pers_term)] == ds.voted_hist[(i, s_.pers_term)]);
            }
        }
    }
    assert((forall|t_k: nat| #[trigger] ds.term_epoch.contains_key(t_k) <==> ds.term_log.contains_key(t_k))
        && (forall|t_k: nat| #[trigger] ds_.term_epoch.contains_key(t_k) <==> ds_.term_log.contains_key(t_k))
        && (forall|t_k: nat| #[trigger] ds.term_log.contains_key(t_k) ==> ds.term_epoch[t_k] < ds.next_epoch)
        && (forall|t_k: nat| #[trigger] ds_.term_log.contains_key(t_k) && !ds.term_log.contains_key(t_k) ==>
            ds_.term_epoch[t_k] == ds.next_epoch)) by {
        reveal(inv_term_logs);
    }
    assert(forall|t0: nat| #[trigger] ds.term_log.contains_key(t0) ==>
        ds_.term_log.contains_key(t0) && is_prefix(ds.term_log[t0], ds_.term_log[t0]));
    assert(inv_node_basic(cfg, ds, i));
    reveal(inv_node_basic);
    assert(promote ==> s_.pers_voted_for == i);
    if s_.commit_index > 0 {
        lemma_committed_idx_mono(
            ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
            s.vol_term, s_.vol_term, s_.commit_index,
        );
    }
    if promote {
        lemma_leader_commit_le_len(cfg, ds_, s_.vol_term, s_.commit_index);
        lemma_pers_matches_vol_refl(s_.pers_log, ds_.term_log[s_.vol_term]);
    }
    assert forall|k: int| 0 <= k < s_.commit_index && k < s_.vol_log.len()
    implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.vol_log[k]) by {
        lemma_committed_at_or_before_mono(
            ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
            s.vol_term, s_.vol_term, (k + 1) as nat, s_.vol_log[k],
        );
    }
    assert forall|k: int| 0 <= k < s_.commit_index && k < s_.pers_log.len()
    implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.pers_log[k]) by {
        lemma_committed_at_or_before_mono(
            ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
            s.vol_term, s_.vol_term, (k + 1) as nat, s_.pers_log[k],
        );
    }
    if s_.staged_leader_commit > 0 {
        lemma_committed_idx_mono(
            ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
            s.vol_term, s_.vol_term, s_.staged_leader_commit,
        );
    }
    assert forall|k: int| 0 <= k < s_.staged_leader_commit && k < s_.vol_log.len()
    implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.vol_log[k]) by {
        lemma_committed_at_or_before_mono(
            ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
            s.vol_term, s_.vol_term, (k + 1) as nat, s_.vol_log[k],
        );
    }
    lemma_log_refines_prefix_preserved(s_.pers_log, ds.term_log, ds_.term_log);
    lemma_log_refines_prefix_preserved(s_.vol_log, ds.term_log, ds_.term_log);
    assert forall|t0: nat, v: int| #[trigger] s_.pending_hs_reqs.contains((t0, v))
        && v != -1 && (t0 > s_.pers_term || (t0 == s_.pers_term && s_.pers_voted_for == -1))
    implies staged_vote_fresh(ds_, i, t0, v) by {
        assert(t0 > s.pers_term || (t0 == s.pers_term && s.pers_voted_for == -1));
        lemma_persist_hs_no_new_acks_lt_vol(cfg, ds, ds_, i, s_, term, voted_for, sent, new_pkts, t0);
        lemma_persist_hs_staged_vote_fresh(ds, ds_, i, t0, v);
    }
    if s_.role == AbsRole::Candidate {
        let t0 = s_.vol_term;
        lemma_persist_hs_no_new_acks_lt_vol(cfg, ds, ds_, i, s_, term, voted_for, sent, new_pkts, t0);
        lemma_persist_hs_staged_vote_fresh(ds, ds_, i, t0, i);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_persist_hs_inv_node_other(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    j: int,
    s_: AbsNodeState,
    term: nat,
    voted_for: int,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        0 <= j < cfg.n,
        j != i,
        unanime_action_holds(
            UnanimeLabel::PersistHardState { term, voted_for },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        ds_ == unanime_dstep_raw(
            cfg,
            ds,
            i,
            s_,
            UnanimeLabel::PersistHardState { term, voted_for },
            new_pkts,
        ),
        inv_voted_hist(cfg, ds_),
        inv_term_logs(cfg, ds_),
        inv_committed(cfg, ds_),
        forall|t0: nat| #[trigger] ds.term_log.contains_key(t0) ==>
            ds_.term_log.contains_key(t0) && ds_.term_log[t0] == ds.term_log[t0]
            && ds_.term_quorum[t0] == ds.term_quorum[t0]
            && ds_.term_epoch.contains_key(t0) && ds_.term_epoch[t0] == ds.term_epoch[t0],
        forall|t_c: nat, idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)]
            durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)
            && (p != i || t_c != s_.pers_term)
            ==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p),
    ensures
        inv_node_basic(cfg, ds_, j),
{
    let s = ds.nodes[i];
    let promote = s.role == AbsRole::Candidate && s_.role == AbsRole::Leader;
    assert(promote ==> !ds.term_leader.contains_key(s_.vol_term) && !ds.term_log.contains_key(s_.vol_term) && ((s_.vol_term - 1) as int) % 7 == i) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(inv_term_logs);
    }
    assert((forall|t_k: nat| #[trigger] ds.term_epoch.contains_key(t_k) <==> ds.term_log.contains_key(t_k))
        && (forall|t_k: nat| #[trigger] ds_.term_epoch.contains_key(t_k) <==> ds_.term_log.contains_key(t_k))
        && (forall|t_k: nat| #[trigger] ds.term_log.contains_key(t_k) ==> ds.term_epoch[t_k] < ds.next_epoch)
        && (forall|t_k: nat| #[trigger] ds_.term_log.contains_key(t_k) && !ds.term_log.contains_key(t_k) ==>
            ds_.term_epoch[t_k] == ds.next_epoch)) by {
        reveal(inv_term_logs);
    }
    assert(forall|t0: nat| #[trigger] ds.term_log.contains_key(t0) ==>
        ds_.term_log.contains_key(t0) && is_prefix(ds.term_log[t0], ds_.term_log[t0]));
    assert(inv_node_basic(cfg, ds, j));
    reveal(inv_node_basic);
    if ds.nodes[j].role == AbsRole::Leader {
        assert(promote ==> ds.nodes[j].vol_term != s_.vol_term);
    }
    if promote && ds_.nodes[j].vol_term == s_.vol_term {
        assert(!ds.term_log.contains_key(ds.nodes[j].vol_term));
        assert(ds_.nodes[j].vol_log == ds_.nodes[j].pers_log);
        lemma_pers_matches_vol_refl(ds_.nodes[j].pers_log, ds_.term_log[s_.vol_term]);
    }
    if ds_.nodes[j].commit_index > 0 {
        lemma_committed_idx_mono(
            ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
            ds.nodes[j].vol_term, ds_.nodes[j].vol_term, ds_.nodes[j].commit_index,
        );
    }
    assert forall|k: int| 0 <= k < ds_.nodes[j].commit_index && k < ds_.nodes[j].vol_log.len()
    implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, ds_.nodes[j].vol_term, (k + 1) as nat, ds_.nodes[j].vol_log[k]) by {
        lemma_committed_at_or_before_mono(
            ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
            ds.nodes[j].vol_term, ds_.nodes[j].vol_term, (k + 1) as nat, ds.nodes[j].vol_log[k],
        );
    }
    assert forall|k: int| 0 <= k < ds_.nodes[j].commit_index && k < ds_.nodes[j].pers_log.len()
    implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, ds_.nodes[j].vol_term, (k + 1) as nat, ds_.nodes[j].pers_log[k]) by {
        lemma_committed_at_or_before_mono(
            ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
            ds.nodes[j].vol_term, ds_.nodes[j].vol_term, (k + 1) as nat, ds.nodes[j].pers_log[k],
        );
    }
    if ds_.nodes[j].staged_leader_commit > 0 {
        lemma_committed_idx_mono(
            ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
            ds.nodes[j].vol_term, ds_.nodes[j].vol_term, ds_.nodes[j].staged_leader_commit,
        );
    }
    assert forall|k: int| 0 <= k < ds_.nodes[j].staged_leader_commit && k < ds_.nodes[j].vol_log.len()
    implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, ds_.nodes[j].vol_term, (k + 1) as nat, ds_.nodes[j].vol_log[k]) by {
        lemma_committed_at_or_before_mono(
            ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
            ds.nodes[j].vol_term, ds_.nodes[j].vol_term, (k + 1) as nat, ds.nodes[j].vol_log[k],
        );
    }
    lemma_log_refines_prefix_preserved(ds_.nodes[j].pers_log, ds.term_log, ds_.term_log);
    lemma_log_refines_prefix_preserved(ds_.nodes[j].vol_log, ds.term_log, ds_.term_log);
    if ds.nodes[j].role == AbsRole::Candidate {
        if promote && ds.nodes[j].vol_term == s_.vol_term {
            assert(((s_.vol_term - 1) as int) % 7 == j);
            assert(((s_.vol_term - 1) as int) % 7 == i);
        }
        assert(ds.nodes[j].vol_term != s_.vol_term || !promote);
    }
    assert forall|t0: nat, v: int| #[trigger] ds_.nodes[j].pending_hs_reqs.contains((t0, v))
        && v != -1 && (t0 > ds_.nodes[j].pers_term || (t0 == ds_.nodes[j].pers_term && ds_.nodes[j].pers_voted_for == -1))
    implies staged_vote_fresh(ds_, j, t0, v) by {
        lemma_persist_hs_staged_vote_fresh(ds, ds_, j, t0, v);
    }
    if ds_.nodes[j].role == AbsRole::Candidate {
        let t0 = ds_.nodes[j].vol_term;
        lemma_persist_hs_staged_vote_fresh(ds, ds_, j, t0, j);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_persist_hs_inv_nodes(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    term: nat,
    voted_for: int,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        unanime_action_holds(
            UnanimeLabel::PersistHardState { term, voted_for },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        ds_ == unanime_dstep_raw(
            cfg,
            ds,
            i,
            s_,
            UnanimeLabel::PersistHardState { term, voted_for },
            new_pkts,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            p.src == i && 0 <= p.dst < cfg.n && msg_dst_matches(p.dst, p.msg)
            && (exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg),
        inv_voted_hist(cfg, ds_),
        inv_term_logs(cfg, ds_),
        inv_committed(cfg, ds_),
        forall|t0: nat| #[trigger] ds.term_log.contains_key(t0) ==>
            ds_.term_log.contains_key(t0) && ds_.term_log[t0] == ds.term_log[t0]
            && ds_.term_quorum[t0] == ds.term_quorum[t0]
            && ds_.term_epoch.contains_key(t0) && ds_.term_epoch[t0] == ds.term_epoch[t0],
        forall|t_c: nat, idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)]
            durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)
            && (p != i || t_c != s_.pers_term)
            ==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p),
    ensures
        forall|j: int| 0 <= j < cfg.n ==> #[trigger] inv_node_basic(cfg, ds_, j),
{
    assert forall|j: int| 0 <= j < cfg.n implies #[trigger] inv_node_basic(cfg, ds_, j) by {
        if j == i {
            lemma_persist_hs_inv_node_self(cfg, ds, ds_, i, s_, term, voted_for, sent, new_pkts);
        } else {
            lemma_persist_hs_inv_node_other(cfg, ds, ds_, i, j, s_, term, voted_for, sent, new_pkts);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_persist_hs_inv_net_pkts(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    term: nat,
    voted_for: int,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        unanime_action_holds(
            UnanimeLabel::PersistHardState { term, voted_for },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            p.src == i && 0 <= p.dst < cfg.n && msg_dst_matches(p.dst, p.msg)
            && (exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg),
        ds_ == unanime_dstep_raw(cfg, ds, i, s_, UnanimeLabel::PersistHardState { term, voted_for }, new_pkts),
        inv_voted_hist(cfg, ds_),
        inv_term_logs(cfg, ds_),
        inv_cand_req_logs(cfg, ds_),
        inv_committed(cfg, ds_),
    ensures
        inv_net_pkts(cfg, ds_),
{
    let s = ds.nodes[i];
    let promote = s.role == AbsRole::Candidate && s_.pers_term == s.vol_term && is_quorum(s.votes_granted, cfg.n);
    assert(promote ==> !ds.term_log.contains_key(s_.vol_term)) by {
        if promote {
            assert(inv_node_basic(cfg, ds, i));
            reveal(inv_node_basic);
            reveal(inv_term_logs);
        }
    }
    assert(forall|t0: nat| ds.term_log.contains_key(t0) ==>
        ds_.term_log.contains_key(t0) && ds_.term_log[t0] == ds.term_log[t0]) by {
        reveal(inv_term_logs);
    }
    if promote {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        if s.commit_index > 0 {
            lemma_committed_idx_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                s.vol_term, s_.vol_term, s.commit_index,
            );
        }
        lemma_leader_commit_le_len(cfg, ds_, s_.vol_term, s.commit_index);
    }
    assert(inv_net_pkts(cfg, ds_)) by {
        reveal(inv_net_pkts);
        assert forall|p: AbsPkt| #[trigger] ds_.net.contains(p) implies {
            &&& 0 <= p.src < cfg.n
            &&& 0 <= p.dst < cfg.n
            &&& match p.msg {
                AbsMsg::VoteReq { from, term: mt, last_log_term, last_log_idx } =>
                    from == p.src && mt >= 1
                    && ds_.nodes[from].pers_term >= mt
                    && ds_.voted_hist.contains_key((from, mt))
                    && ds_.voted_hist[(from, mt)] == from
                    && ds_.cand_req_log.contains_key((from, mt))
                    && last_log_term == log_last_term(ds_.cand_req_log[(from, mt)])
                    && last_log_idx == log_last_idx(ds_.cand_req_log[(from, mt)]),
                AbsMsg::VoteResp { from, to, term: mt, granted } =>
                    from == p.src && to == p.dst
                    && ds_.nodes[from].pers_term >= mt
                    && (granted ==> mt >= 1
                        && ds_.voted_hist.contains_key((from, mt))
                        && ds_.voted_hist[(from, mt)] == to
                        && ds_.vote_cand_log.contains_key((from, mt))
                        && ds_.cand_req_log.contains_key((to, mt))
                        && ds_.vote_cand_log[(from, mt)] == (
                            log_last_term(ds_.cand_req_log[(to, mt)]),
                            log_last_idx(ds_.cand_req_log[(to, mt)]),
                        )),
                AbsMsg::AppendReq { from, term: mt, prev_idx, prev_term, idx, entry, leader_commit } =>
                    from == p.src && mt >= 1
                    && ds_.term_leader.contains_key(mt) && ds_.term_leader[mt] == from
                    && ds_.term_log.contains_key(mt)
                    && idx == prev_idx + 1
                    && 1 <= idx <= ds_.term_log[mt].len()
                    && ds_.term_log[mt][(idx - 1) as int] == entry
                    && (prev_idx == 0 || ds_.term_log[mt][(prev_idx - 1) as int].term == prev_term)
                    && leader_commit <= ds_.term_log[mt].len()
                    && (forall|j: int| 0 <= j < leader_commit && j < ds_.term_log[mt].len() ==>
                        ds_.committed.contains(((j + 1) as nat, ds_.term_log[mt][j]))
                        && committed_at_or_before(ds_.commit_quorums, ds_.term_log, mt, (j + 1) as nat, ds_.term_log[mt][j])),
                AbsMsg::Heartbeat { from, term: mt, prev_idx, prev_term, leader_commit } =>
                    from == p.src && mt >= 1
                    && ds_.term_leader.contains_key(mt) && ds_.term_leader[mt] == from
                    && ds_.term_log.contains_key(mt)
                    && prev_idx <= ds_.term_log[mt].len()
                    && (prev_idx == 0 || ds_.term_log[mt][(prev_idx - 1) as int].term == prev_term)
                    && leader_commit <= ds_.term_log[mt].len()
                    && (forall|j: int| 0 <= j < leader_commit && j < ds_.term_log[mt].len() ==>
                        ds_.committed.contains(((j + 1) as nat, ds_.term_log[mt][j]))
                        && committed_at_or_before(ds_.commit_quorums, ds_.term_log, mt, (j + 1) as nat, ds_.term_log[mt][j])),
                AbsMsg::AppendResp { from, to, term: mt, match_idx } =>
                    from == p.src && to == p.dst && mt >= 1
                    && ds_.nodes[from].pers_term >= mt
                    && ds_.term_leader.contains_key(mt) && ds_.term_leader[mt] == to
                    && ds_.term_log.contains_key(mt)
                    && 1 <= match_idx <= ds_.term_log[mt].len(),
                AbsMsg::AppendReject { from, to, term: mt } =>
                    from == p.src && to == p.dst
                    && ds_.nodes[from].pers_term >= mt,
            }
        } by {
            if ds.net.contains(p) {
                assert(ds_.nodes[p.src].pers_term >= ds.nodes[p.src].pers_term);
                match p.msg {
                    AbsMsg::AppendReq { term: mt, leader_commit, .. }
                    | AbsMsg::Heartbeat { term: mt, leader_commit, .. } => {
                        assert forall|j: int| 0 <= j < leader_commit && j < ds_.term_log[mt].len()
                        implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, mt, (j + 1) as nat, ds_.term_log[mt][j]) by {
                            lemma_committed_at_or_before_mono(
                                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                                mt, mt, (j + 1) as nat, ds.term_log[mt][j],
                            );
                        }
                    }
                    _ => {}
                }
            } else {
                reveal(hs_flush_valid);
                assert(inv_node_basic(cfg, ds, i));
                reveal(inv_node_basic);
                reveal(inv_voted_hist);
                assert(new_pkts.contains(p));
                let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == p.msg;
                if promote && p.msg is Heartbeat {
                    match p.msg {
                        AbsMsg::Heartbeat { from, term: mt, prev_idx, prev_term, leader_commit } => {
                            assert(from == i && mt == s_.vol_term && prev_idx == s.pers_log.len()
                                && prev_term == log_last_term(s.pers_log) && leader_commit == s.commit_index);
                            assert(ds_.term_log[mt] == s.pers_log);
                            assert(leader_commit <= ds_.term_log[mt].len());
                            assert forall|j: int| 0 <= j < leader_commit && j < ds_.term_log[mt].len()
                            implies ds_.committed.contains(((j + 1) as nat, ds_.term_log[mt][j]))
                                && committed_at_or_before(ds_.commit_quorums, ds_.term_log, mt, (j + 1) as nat, ds_.term_log[mt][j]) by {
                                assert(j < s.pers_log.len());
                                assert(ds_.term_log[mt][j] == s.pers_log[j]);
                                lemma_committed_at_or_before_mono(
                                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                                    s.vol_term, mt, (j + 1) as nat, s.pers_log[j],
                                );
                            }
                        }
                        _ => { assert(false); }
                    }
                } else {
                    assert(s.pending_hs_sends.contains(p.msg));
                    assert(s_.pers_term >= msg_term(p.msg));
                    assert(msg_term(p.msg) == s.vol_term);
                    assert(s_.pers_term == s.vol_term);
                    match p.msg {
                        AbsMsg::VoteReq { from, term: mt, .. } => {
                            assert(from == i && mt == s_.pers_term && s_.pers_voted_for == i);
                            assert(ds_.voted_hist.contains_key((i, mt)));
                        }
                        AbsMsg::VoteResp { from, to, term: mt, granted } => {
                            assert(from == i && to == p.dst && mt == s_.pers_term);
                            if granted {
                                assert(s_.pers_voted_for == to);
                                assert(ds_.voted_hist.contains_key((i, mt)));
                                assert(ds_.vote_cand_log.contains_key((i, mt)));
                            }
                        }
                        AbsMsg::AppendResp { from, to, term: mt, match_idx } => {
                            assert(from == i && to == p.dst && mt == s_.pers_term);
                            assert(ds_.term_leader.contains_key(mt) && ds_.term_leader[mt] == to);
                            assert(ds_.term_log.contains_key(mt) && 1 <= match_idx <= ds_.term_log[mt].len());
                        }
                        AbsMsg::AppendReject { from, to, term: mt } => {
                            assert(from == i && to == p.dst && mt == s_.pers_term);
                        }
                        _ => { assert(false); }
                    }
                }
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_step_persist_hardstate(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    term: nat,
    voted_for: int,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        unanime_action_holds(
            UnanimeLabel::PersistHardState { term, voted_for },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            p.src == i && 0 <= p.dst < cfg.n && msg_dst_matches(p.dst, p.msg)
            && (exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg),
        ds_ == unanime_dstep_raw(cfg, ds, i, s_, UnanimeLabel::PersistHardState { term, voted_for }, new_pkts),
    ensures
        unanime_dinv(cfg, ds_),
{
    let s = ds.nodes[i];
    let promote = s.role == AbsRole::Candidate && s_.pers_term == s.vol_term && is_quorum(s.votes_granted, cfg.n);

    // Any `AppendResp` emitted during `PersistHardState` comes from `s.pending_hs_sends`, hence has
    // `from == i && term == s.vol_term == s_.pers_term` and `ds.term_log.contains_key(term)`.
    assert(forall|p: AbsPkt| #[trigger] new_pkts.contains(p) && p.msg is AppendResp ==>
        !promote && p.src == i && msg_term(p.msg) == s.vol_term && s_.pers_term == s.vol_term
        && s.pending_hs_sends.contains(p.msg)) by {
        reveal(hs_flush_valid);
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        assert forall|p: AbsPkt| #[trigger] new_pkts.contains(p) && p.msg is AppendResp implies
            !promote && p.src == i && msg_term(p.msg) == s.vol_term && s_.pers_term == s.vol_term
            && s.pending_hs_sends.contains(p.msg) by {
            let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == p.msg;
            assert(s.pending_hs_sends.contains(p.msg));
            assert(msg_term(p.msg) == s.vol_term);
            assert(s_.pers_term >= s.vol_term);
            assert(s_.pers_term <= s.vol_term);
            if promote {
                assert(!ds.term_leader.contains_key(s.vol_term));
                assert(false);
            }
        }
    }
    assert(forall|t_c: nat, idx: nat, p: int|
        #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)]
        durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)
        && (p != i || t_c != s_.pers_term)
        ==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(durably_acked);
        assert forall|t_c: nat, idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)]
            durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)
            && (p != i || t_c != s_.pers_term)
        implies durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p) by {
            if promote && t_c == s_.vol_term {
                assert(log_last_term(s.pers_log) < t_c);
                assert(ds_.term_log[t_c][(idx - 1) as int].term <= log_last_term(s.pers_log));
            }
            assert(ds.term_log.contains_key(t_c));
            assert(ds_.term_log[t_c] == ds.term_log[t_c]);
            if !(ds_.term_leader[t_c] == p && ds_.leader_durable_max[t_c] >= idx) {
                let m = choose|m: nat| m >= idx && ds_.net.contains(AbsPkt {
                    src: p,
                    dst: ds_.term_leader[t_c],
                    msg: AbsMsg::AppendResp { from: p, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
                });
                let ap = AbsPkt {
                    src: p,
                    dst: ds_.term_leader[t_c],
                    msg: AbsMsg::AppendResp { from: p, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
                };
                assert(!new_pkts.contains(ap));
                assert(ds.net.contains(ap));
            }
        }
    }

    // 1. `voted_hist` and `vote_cand_log` stay well-formed & preserve `inv_vote_preserves_acked`.
    assert(inv_voted_hist(cfg, ds_)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(inv_voted_hist);
        if s_.pers_voted_for != -1 && s_.pers_term >= 1 && !ds.voted_hist.contains_key((i, s_.pers_term)) {
            assert(s.pending_hs_reqs.contains((term, voted_for)));
            assert(s_.pers_term == term && s_.pers_voted_for == voted_for);
            assert(term > s.pers_term || (term == s.pers_term && s.pers_voted_for == -1));
            assert(staged_vote_fresh(ds, i, term, voted_for));
            reveal(staged_vote_fresh_raw);
        }
    }

    assert(promote ==> !ds.term_log.contains_key(s_.vol_term)) by {
        if promote {
            assert(inv_node_basic(cfg, ds, i));
            reveal(inv_node_basic);
            reveal(inv_term_logs);
        }
    }
    assert(forall|t0: nat| ds.term_log.contains_key(t0) ==>
        ds_.term_log.contains_key(t0) && ds_.term_log[t0] == ds.term_log[t0]
        && ds_.term_quorum[t0] == ds.term_quorum[t0]
        && ds_.term_epoch.contains_key(t0) && ds_.term_epoch[t0] == ds.term_epoch[t0]) by {
        reveal(inv_term_logs);
    }

    assert(inv_vote_preserves_acked(cfg, ds_)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(inv_term_logs);
        reveal(inv_vote_preserves_acked);
        reveal(inv_voted_hist);
        assert forall|v: int, t_hi: nat, t_c: nat, idx: nat|
            #![trigger ds_.vote_cand_log.contains_key((v, t_hi)), durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, v)]
            0 <= v < cfg.n && t_c < t_hi
            && ds_.vote_cand_log.contains_key((v, t_hi))
            && (!ds_.term_log.contains_key(t_hi) || ds_.term_quorum[t_hi].contains(v))
            && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, v)
            && (forall|t_m: nat| t_c < t_m && #[trigger] ds_.term_log.contains_key(t_m)
                && (!ds_.term_epoch.contains_key(t_hi) || ds_.term_epoch[t_m] < ds_.term_epoch[t_hi]) ==>
                    term_contains_prefix(ds_.term_log, t_m, t_c, idx))
        implies log_at_least_as_up_to_date(
            ds_.vote_cand_log[(v, t_hi)].0,
            ds_.vote_cand_log[(v, t_hi)].1,
            t_c,
            idx,
        ) by {
            if v == i && t_c == s_.pers_term {
                assert(ds_.nodes[i].pers_term >= t_hi);
                assert(false);
            }
            assert(durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, v));
            lemma_durably_acked_has_term(ds, t_c, idx, v);
            assert forall|t_m: nat| t_c < t_m && #[trigger] ds.term_log.contains_key(t_m)
                && (!ds.term_epoch.contains_key(t_hi) || ds.term_epoch[t_m] < ds.term_epoch[t_hi])
            implies term_contains_prefix(ds.term_log, t_m, t_c, idx) by {
                assert(ds_.term_log.contains_key(t_m));
                assert(ds_.term_log[t_m] == ds.term_log[t_m]);
                if ds_.term_epoch.contains_key(t_hi) {
                    if ds.term_epoch.contains_key(t_hi) {
                        assert(ds_.term_epoch[t_m] < ds_.term_epoch[t_hi]);
                    } else {
                        assert(promote && t_hi == s_.vol_term);
                        assert(ds_.term_epoch[t_hi] == ds.next_epoch);
                        assert(ds_.term_epoch[t_m] == ds.term_epoch[t_m] < ds.next_epoch);
                    }
                }
                assert(term_contains_prefix(ds_.term_log, t_m, t_c, idx));
            }
            if ds.vote_cand_log.contains_key((v, t_hi)) {
                assert(ds_.vote_cand_log[(v, t_hi)] == ds.vote_cand_log[(v, t_hi)]);
                assert(!ds.term_log.contains_key(t_hi) || ds.term_quorum[t_hi].contains(v));
            } else {
                assert(v == i && t_hi == s_.pers_term && s_.pers_voted_for != -1);
                assert(!ds.voted_hist.contains_key((i, s_.pers_term)));
                assert(s_.pers_term == term && s_.pers_voted_for == voted_for);
                assert(term > s.pers_term || (term == s.pers_term && s.pers_voted_for == -1));
                assert(staged_vote_fresh(ds, i, term, voted_for));
                reveal(staged_vote_fresh_raw);
                assert(!ds.term_log.contains_key(t_hi) || ds.term_quorum[t_hi].contains(v));
            }
        }
    }

    // 2. `inv_term_logs`, `inv_cand_req_logs`, `inv_committed`.
    if promote {
        assert(s.vol_term >= 1 && ((s.vol_term - 1) as int) % 7 == i
            && !ds.term_leader.contains_key(s.vol_term) && !ds.term_log.contains_key(s.vol_term)
            && !ds.term_epoch.contains_key(s.vol_term)
            && ds.cand_req_log.contains_key((i, s.vol_term))
            && ds.cand_req_log[(i, s.vol_term)] == s.pers_log
            && s_.pers_voted_for == i) by {
            assert(inv_node_basic(cfg, ds, i));
            reveal(inv_node_basic);
            reveal(inv_term_logs);
        }
        assert forall|v: int| #[trigger] s.votes_granted.contains(v) implies
            ds_.voted_hist.contains_key((v, s.vol_term))
            && ds_.voted_hist[(v, s.vol_term)] == i
            && ds_.vote_cand_log.contains_key((v, s.vol_term))
            && ds_.vote_cand_log[(v, s.vol_term)] == (
                log_last_term(s.pers_log),
                log_last_idx(s.pers_log),
            ) by {
            assert(inv_node_basic(cfg, ds, i));
            reveal(inv_node_basic);
            reveal(inv_voted_hist);
            reveal(inv_net_pkts);
            if v == i {
                assert(s_.pers_term == s.vol_term);
                assert(s_.pers_voted_for == i);
                assert(ds_.voted_hist.contains_key((i, s.vol_term)));
                assert(ds_.voted_hist[(i, s.vol_term)] == i);
                assert(ds_.vote_cand_log.contains_key((i, s.vol_term)));
            } else {
                let vp = AbsPkt {
                    src: v,
                    dst: i,
                    msg: AbsMsg::VoteResp { from: v, to: i, term: s.vol_term, granted: true },
                };
                assert(ds.net.contains(vp));
            }
        }
        assert forall|v: int, t_c: nat, idx: nat|
            #![trigger s.votes_granted.contains(v), durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, v)]
            s.votes_granted.contains(v) && t_c < s.vol_term && durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, v)
            && (forall|t_m: nat| t_c < t_m && #[trigger] ds.term_log.contains_key(t_m) ==>
                term_contains_prefix(ds.term_log, t_m, t_c, idx))
        implies log_at_least_as_up_to_date(
            log_last_term(s.pers_log),
            log_last_idx(s.pers_log),
            t_c,
            idx,
        ) by {
            assert(inv_node_basic(cfg, ds, i));
            reveal(inv_node_basic);
            reveal(inv_net_pkts);
            reveal(inv_vote_preserves_acked);
            if v == i {
                assert(staged_vote_fresh(ds, i, s.vol_term, i));
                reveal(staged_vote_fresh_raw);
            } else {
                let vp = AbsPkt {
                    src: v,
                    dst: i,
                    msg: AbsMsg::VoteResp { from: v, to: i, term: s.vol_term, granted: true },
                };
                assert(ds.net.contains(vp));
                assert(ds.vote_cand_log.contains_key((v, s.vol_term)));
            }
        }
        lemma_leader_election_preserves_dinv(cfg, ds, ds_, i, s.vol_term, s.votes_granted);
    } else {
        assert(inv_term_logs(cfg, ds_)) by { reveal(inv_term_logs); }
        assert(inv_cand_req_logs(cfg, ds_)) by { reveal(inv_cand_req_logs); }
        assert(inv_committed(cfg, ds_)) by {
            reveal(inv_committed);
            assert(ds_.committed == ds.committed);
            assert(ds_.commit_quorums == ds.commit_quorums);
            assert(ds_.term_log == ds.term_log);
            assert forall|t_c: nat, c_idx: nat| #[trigger] ds_.commit_quorums.contains_key((t_c, c_idx)) implies {
                let q = ds_.commit_quorums[(t_c, c_idx)];
                &&& is_quorum(q, cfg.n)
                &&& ds_.term_log.contains_key(t_c)
                &&& 1 <= c_idx <= ds_.term_log[t_c].len()
                &&& ds_.term_log[t_c][(c_idx - 1) as int].term == t_c
                &&& commit_quorum_prefix_in_committed(ds_.committed, ds_.term_log[t_c], c_idx)
                &&& (forall|p: int| #[trigger] q.contains(p) ==> durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, c_idx, p))
                &&& (forall|t_hi: nat| t_hi > t_c && #[trigger] ds_.term_log.contains_key(t_hi) ==>
                    term_contains_prefix(ds_.term_log, t_hi, t_c, c_idx))
            } by {
                let q = ds.commit_quorums[(t_c, c_idx)];
                assert forall|p: int| #[trigger] q.contains(p) implies durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, c_idx, p) by {
                    lemma_node_durably_acked_mono_unchanged(ds, ds_, t_c, c_idx, p);
                }
            }
        }
    }

    // 3. `inv_net_pkts`: every flushed packet was in `s.pending_hs_sends` (or `Heartbeat` on `promote`).
    lemma_persist_hs_inv_net_pkts(cfg, ds, ds_, i, s_, term, voted_for, sent, new_pkts);

    // 4. `inv_acked_persistence` and `inv_node_basic` for all nodes.
    assert(inv_acked_persistence(cfg, ds_)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(inv_acked_persistence);
        assert forall|t_c: nat, idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)]
            0 <= p < cfg.n && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)
        implies {
            (forall|t_m: nat| t_c < t_m && #[trigger] ds_.term_log.contains_key(t_m) ==>
                term_contains_prefix(ds_.term_log, t_m, t_c, idx))
            ==> (idx <= ds_.nodes[p].pers_log.len()
                && ds_.nodes[p].pers_log.take(idx as int) =~= ds_.term_log[t_c].take(idx as int)
                && idx <= ds_.nodes[p].vol_log.len()
                && ds_.nodes[p].vol_log.take(idx as int) =~= ds_.term_log[t_c].take(idx as int))
        } by {
            if durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p) {
                lemma_durably_acked_has_term(ds, t_c, idx, p);
                if forall|t_m: nat| t_c < t_m && #[trigger] ds_.term_log.contains_key(t_m) ==>
                    term_contains_prefix(ds_.term_log, t_m, t_c, idx)
                {
                    assert forall|t_m: nat| t_c < t_m && #[trigger] ds.term_log.contains_key(t_m)
                    implies term_contains_prefix(ds.term_log, t_m, t_c, idx) by {
                        assert(ds_.term_log.contains_key(t_m));
                        assert(ds_.term_log[t_m] == ds.term_log[t_m]);
                        assert(term_contains_prefix(ds_.term_log, t_m, t_c, idx));
                    }
                    assert(ds_.nodes[p].pers_log == ds.nodes[p].pers_log);
                    if p == i && promote {
                        assert(ds_.nodes[i].vol_log == ds.nodes[i].pers_log);
                    } else {
                        assert(ds_.nodes[p].vol_log == ds.nodes[p].vol_log);
                    }
                }
            } else {
                reveal(durably_acked);
                assert(p == i && t_c == s_.pers_term);
                let m = choose|m: nat| m >= idx && ds_.net.contains(AbsPkt {
                    src: i,
                    dst: ds_.term_leader[t_c],
                    msg: AbsMsg::AppendResp { from: i, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
                });
                let ap = AbsPkt {
                    src: i,
                    dst: ds_.term_leader[t_c],
                    msg: AbsMsg::AppendResp { from: i, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
                };
                assert(new_pkts.contains(ap));
                assert(s.pending_hs_sends.contains(ap.msg));
                assert(idx <= m <= s_.pers_log.len() && m <= s_.vol_log.len());
                assert(s_.pers_log.take(m as int) =~= ds_.term_log[t_c].take(m as int));
                assert(s_.vol_log.take(m as int) =~= ds_.term_log[t_c].take(m as int));
                assert(s_.pers_log.take(idx as int) =~= ds_.term_log[t_c].take(idx as int));
                assert(s_.vol_log.take(idx as int) =~= ds_.term_log[t_c].take(idx as int));
            }
        }
    }

    lemma_persist_hs_inv_nodes(cfg, ds, ds_, i, s_, term, voted_for, sent, new_pkts);
}

proof fn lemma_step_recv_vote_req(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    from: int,
    term: nat,
    last_log_term: nat,
    last_log_idx: nat,
    grant: bool,
    rejected_early: bool,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
    rpkt: AbsPkt,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        ds.net.contains(rpkt),
        rpkt == (AbsPkt {
            src: from,
            dst: i,
            msg: AbsMsg::VoteReq { from, term, last_log_term, last_log_idx },
        }),
        unanime_action_holds(
            UnanimeLabel::RecvVoteReq { from, term, last_log_term, last_log_idx, grant, rejected_early },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            p.src == i && 0 <= p.dst < cfg.n
            && (exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg)
            && p.dst == from,
        ds_ == unanime_dstep_raw(
            cfg,
            ds,
            i,
            s_,
            UnanimeLabel::RecvVoteReq { from, term, last_log_term, last_log_idx, grant, rejected_early },
            new_pkts,
        ),
    ensures
        unanime_dinv(cfg, ds_),
{
    let s = ds.nodes[i];
    if rejected_early {
        assert forall|p: AbsPkt| #[trigger] new_pkts.contains(p) implies !(p.msg is AppendResp) by {
            let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == p.msg;
            assert(sent.len() == 1 && sent[0] == p.msg);
        }
        lemma_frame_follower_reply(cfg, ds, ds_, i, new_pkts);
        assert(inv_acked_persistence(cfg, ds_)) by { reveal(inv_acked_persistence); }
        assert(inv_net_pkts(cfg, ds_)) by {
            reveal(inv_net_pkts);
            assert forall|p: AbsPkt| #[trigger] new_pkts.contains(p) implies
                p.msg == (AbsMsg::VoteResp { from: i, to: from, term: s.pers_term, granted: false })
                && p.src == i && p.dst == from by {
                let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == p.msg;
                assert(sent.len() == 1 && sent[0] == p.msg);
            }
        }
        assert(inv_node_basic(cfg, ds_, i)) by {
            assert(inv_node_basic(cfg, ds, i));
            reveal(inv_node_basic);
            assert forall|t0: nat, v: int| #[trigger] s_.pending_hs_reqs.contains((t0, v))
                && v != -1 && (t0 > s_.pers_term || (t0 == s_.pers_term && s_.pers_voted_for == -1))
            implies staged_vote_fresh(ds_, i, t0, v) by {
                lemma_staged_vote_fresh_same_acks(ds, ds_, i, t0, v);
            }
            if s_.role == AbsRole::Candidate {
                lemma_staged_vote_fresh_same_acks(ds, ds_, i, s_.vol_term, i);
            }
        }
    } else {
        lemma_empty_pkts_from_empty_sent(i, new_pkts, sent);
        assert(ds_.net =~= ds.net);
        lemma_frame_node_only(cfg, ds, ds_, i);
        assert(term >= 1 && ds.nodes[from].pers_term >= term && ds.cand_req_log.contains_key((from, term))
            && last_log_term == log_last_term(ds.cand_req_log[(from, term)])
            && last_log_idx == log_last_idx(ds.cand_req_log[(from, term)])) by {
            reveal(inv_net_pkts);
        }
        let cand_lg = ds.cand_req_log[(from, term)];
        if grant {
            assert(s.pers_term <= s.vol_term <= term) by {
                assert(inv_node_basic(cfg, ds, i));
                reveal(inv_node_basic);
            }
            assert(log_at_least_as_up_to_date(
                log_last_term(cand_lg),
                log_last_idx(cand_lg),
                log_last_term(s.pers_log),
                log_last_idx(s.pers_log),
            ));
            lemma_establish_staged_vote_fresh(cfg, ds, i, term, from, cand_lg);
        }
        assert(inv_acked_persistence(cfg, ds_)) by {
            reveal(inv_acked_persistence);
            assert(inv_node_basic(cfg, ds, i));
            reveal(inv_node_basic);
        }
        assert(inv_node_basic(cfg, ds_, i)) by {
            assert(inv_node_basic(cfg, ds, i));
            reveal(inv_node_basic);
            if term > s.vol_term && ds_.term_log.contains_key(s_.vol_term) {
                lemma_pers_matches_vol_refl(s_.pers_log, ds_.term_log[s_.vol_term]);
            }
            if s_.commit_index > 0 {
                lemma_committed_idx_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    s.vol_term, s_.vol_term, s_.commit_index,
                );
            }
            assert forall|k: int| 0 <= k < s_.commit_index && k < s_.vol_log.len()
            implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.vol_log[k]) by {
                if term > s.vol_term {
                    assert(s_.vol_log == s.pers_log);
                    lemma_committed_at_or_before_mono(
                        ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                        s.vol_term, s_.vol_term, (k + 1) as nat, s.pers_log[k],
                    );
                } else {
                    assert(s_.vol_term == s.vol_term);
                    assert(s_.vol_log == s.vol_log);
                }
            }
            assert forall|k: int| 0 <= k < s_.commit_index && k < s_.pers_log.len()
            implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.pers_log[k]) by {
                lemma_committed_at_or_before_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    s.vol_term, s_.vol_term, (k + 1) as nat, s.pers_log[k],
                );
            }
            if s_.staged_leader_commit > 0 {
                lemma_committed_idx_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    s.vol_term, s_.vol_term, s_.staged_leader_commit,
                );
            }
            assert forall|k: int| 0 <= k < s_.staged_leader_commit && k < s_.vol_log.len()
            implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.vol_log[k]) by {
                if term > s.vol_term {
                    assert(s_.vol_log == s.pers_log);
                    assert(s_.staged_leader_commit == s_.commit_index);
                    assert(k < s.commit_index && k < s.pers_log.len());
                    lemma_committed_at_or_before_mono(
                        ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                        s.vol_term, s_.vol_term, (k + 1) as nat, s.pers_log[k],
                    );
                }
            }
            if grant {
                assert(staged_vote_fresh(ds_, i, term, from)) by {
                    assert(staged_vote_fresh(ds, i, term, from));
                }
            }
            if term > s.vol_term {
                assert(s_.vol_log == s.pers_log);
                assert(!ds.voted_hist.contains_key((i, term))) by {
                    reveal(inv_voted_hist);
                    if ds.voted_hist.contains_key((i, term)) {
                        assert(s.pers_term >= term);
                    }
                }
                assert forall|v2: int| s_.pending_hs_reqs.contains((term, v2)) && v2 != -1
                implies v2 == from by {
                    if s.pending_hs_reqs.contains((term, v2)) {
                        assert(term <= s.vol_term);
                    }
                }
            } else if grant {
                assert(ds.voted_hist.contains_key((i, term)) ==> ds.voted_hist[(i, term)] == from) by {
                    reveal(inv_voted_hist);
                    if ds.voted_hist.contains_key((i, term)) {
                        assert(s.pers_term == term);
                        assert(s.pers_voted_for == ds.voted_hist[(i, term)]);
                        assert(s.vol_voted_for == s.pers_voted_for);
                    }
                }
                assert forall|v2: int| s_.pending_hs_reqs.contains((term, v2)) && v2 != -1
                implies v2 == from by {
                    if s.pending_hs_reqs.contains((term, v2)) {
                        assert(s.vol_voted_for == v2);
                    }
                }
            } else {
                let nv = s_.vol_voted_for;
                if nv != -1 && (term > s.pers_term || (term == s.pers_term && s.pers_voted_for == -1)) {
                    assert(nv == s.vol_voted_for);
                    assert(s.pending_hs_reqs.contains((term, nv)));
                }
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_recv_vote_resp_promote_node(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    j: int,
    s_: AbsNodeState,
    from: int,
    term: nat,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        0 <= j < cfg.n,
        ds.nodes[i].role == AbsRole::Candidate,
        term == ds.nodes[i].vol_term,
        ds.nodes[i].pers_term == ds.nodes[i].vol_term,
        is_quorum(ds.nodes[i].votes_granted.insert(from), cfg.n),
        unanime_action_holds(
            UnanimeLabel::RecvVoteResp { from, term, granted: true },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        ds_ == unanime_dstep_raw(
            cfg,
            ds,
            i,
            s_,
            UnanimeLabel::RecvVoteResp { from, term, granted: true },
            new_pkts,
        ),
        inv_term_logs(cfg, ds_),
        inv_committed(cfg, ds_),
        forall|t_c: nat, idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)]
            durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)
            ==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p),
    ensures
        inv_node_basic(cfg, ds_, j),
{
    let s = ds.nodes[i];
    assert(!ds.term_leader.contains_key(s.vol_term) && !ds.term_log.contains_key(s.vol_term)
        && ((s.vol_term - 1) as int) % 7 == i
        && (forall|t_k: nat| #[trigger] ds.term_log.contains_key(t_k) ==>
            ds_.term_log.contains_key(t_k) && ds_.term_log[t_k] == ds.term_log[t_k]
            && ds_.term_quorum[t_k] == ds.term_quorum[t_k]
            && ds_.term_epoch.contains_key(t_k) && ds_.term_epoch[t_k] == ds.term_epoch[t_k])
        && (forall|t_k: nat| #[trigger] ds.term_epoch.contains_key(t_k) <==> ds.term_log.contains_key(t_k))
        && (forall|t_k: nat| #[trigger] ds_.term_epoch.contains_key(t_k) <==> ds_.term_log.contains_key(t_k))
        && (forall|t_k: nat| #[trigger] ds.term_log.contains_key(t_k) ==> ds.term_epoch[t_k] < ds.next_epoch)
        && (forall|t_k: nat| #[trigger] ds_.term_log.contains_key(t_k) && !ds.term_log.contains_key(t_k) ==>
            ds_.term_epoch[t_k] == ds.next_epoch)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(inv_term_logs);
    }
    assert(inv_node_basic(cfg, ds, j));
    reveal(inv_node_basic);
    lemma_log_refines_prefix_preserved(ds_.nodes[j].pers_log, ds.term_log, ds_.term_log);
    lemma_log_refines_prefix_preserved(ds_.nodes[j].vol_log, ds.term_log, ds_.term_log);
    if j != i && ds_.nodes[j].vol_term == s.vol_term {
        assert(!ds.term_log.contains_key(s.vol_term));
        assert(ds_.nodes[j].vol_log == ds_.nodes[j].pers_log);
        lemma_pers_matches_vol_refl(ds_.nodes[j].pers_log, ds_.term_log[s.vol_term]);
    }
    if ds_.nodes[j].commit_index > 0 {
        lemma_committed_idx_mono(
            ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
            ds.nodes[j].vol_term, ds_.nodes[j].vol_term, ds_.nodes[j].commit_index,
        );
    }
    if j == i {
        lemma_leader_commit_le_len(cfg, ds_, s.vol_term, s_.commit_index);
        lemma_pers_matches_vol_refl(s_.pers_log, ds_.term_log[s.vol_term]);
    }
    assert forall|k: int| 0 <= k < ds_.nodes[j].commit_index && k < ds_.nodes[j].vol_log.len()
    implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, ds_.nodes[j].vol_term, (k + 1) as nat, ds_.nodes[j].vol_log[k]) by {
        lemma_committed_at_or_before_mono(
            ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
            ds.nodes[j].vol_term, ds_.nodes[j].vol_term, (k + 1) as nat, ds.nodes[j].vol_log[k],
        );
    }
    assert forall|k: int| 0 <= k < ds_.nodes[j].commit_index && k < ds_.nodes[j].pers_log.len()
    implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, ds_.nodes[j].vol_term, (k + 1) as nat, ds_.nodes[j].pers_log[k]) by {
        lemma_committed_at_or_before_mono(
            ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
            ds.nodes[j].vol_term, ds_.nodes[j].vol_term, (k + 1) as nat, ds.nodes[j].pers_log[k],
        );
    }
    if ds_.nodes[j].staged_leader_commit > 0 {
        lemma_committed_idx_mono(
            ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
            ds.nodes[j].vol_term, ds_.nodes[j].vol_term, ds_.nodes[j].staged_leader_commit,
        );
    }
    assert forall|k: int| 0 <= k < ds_.nodes[j].staged_leader_commit && k < ds_.nodes[j].vol_log.len()
    implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, ds_.nodes[j].vol_term, (k + 1) as nat, ds_.nodes[j].vol_log[k]) by {
        lemma_committed_at_or_before_mono(
            ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
            ds.nodes[j].vol_term, ds_.nodes[j].vol_term, (k + 1) as nat, ds.nodes[j].vol_log[k],
        );
    }
    if j != i && ds.nodes[j].role == AbsRole::Candidate {
        assert(ds.nodes[j].vol_term != s.vol_term);
    }
    assert forall|t0: nat, v: int| #[trigger] ds_.nodes[j].pending_hs_reqs.contains((t0, v))
        && v != -1 && (t0 > ds_.nodes[j].pers_term || (t0 == ds_.nodes[j].pers_term && ds_.nodes[j].pers_voted_for == -1))
    implies staged_vote_fresh(ds_, j, t0, v) by {
        lemma_persist_hs_staged_vote_fresh(ds, ds_, j, t0, v);
    }
    if ds_.nodes[j].role == AbsRole::Candidate {
        let t0 = ds_.nodes[j].vol_term;
        lemma_persist_hs_staged_vote_fresh(ds, ds_, j, t0, j);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_recv_vote_resp_promote(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    from: int,
    to: int,
    term: nat,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
    rpkt: AbsPkt,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        ds.net.contains(rpkt),
        rpkt == (AbsPkt {
            src: from,
            dst: i,
            msg: AbsMsg::VoteResp { from, to, term, granted: true },
        }),
        ds.nodes[i].role == AbsRole::Candidate,
        term == ds.nodes[i].vol_term,
        ds.nodes[i].pers_term == ds.nodes[i].vol_term,
        is_quorum(ds.nodes[i].votes_granted.insert(from), cfg.n),
        unanime_action_holds(
            UnanimeLabel::RecvVoteResp { from, term, granted: true },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            p.src == i && 0 <= p.dst < cfg.n
            && (exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg),
        ds_ == unanime_dstep_raw(
            cfg,
            ds,
            i,
            s_,
            UnanimeLabel::RecvVoteResp { from, term, granted: true },
            new_pkts,
        ),
    ensures
        unanime_dinv(cfg, ds_),
{
    let s = ds.nodes[i];
    let new_votes = s.votes_granted.insert(from);
    lemma_servers_props(cfg.n);
    assert(to == i) by { reveal(inv_net_pkts); }
    assert(new_votes.subset_of(servers(cfg.n))) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
    }
    assert(s.vol_term >= 1 && ((s.vol_term - 1) as int) % 7 == i
        && !ds.term_leader.contains_key(s.vol_term) && !ds.term_log.contains_key(s.vol_term)
        && !ds.term_epoch.contains_key(s.vol_term)
        && ds.cand_req_log.contains_key((i, s.vol_term))
        && ds.cand_req_log[(i, s.vol_term)] == s.pers_log
        && s.pers_voted_for == i) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(inv_term_logs);
    }
    assert forall|v: int| #[trigger] new_votes.contains(v) implies
        ds_.voted_hist.contains_key((v, s.vol_term))
        && ds_.voted_hist[(v, s.vol_term)] == i
        && ds_.vote_cand_log.contains_key((v, s.vol_term))
        && ds_.vote_cand_log[(v, s.vol_term)] == (
            log_last_term(s.pers_log),
            log_last_idx(s.pers_log),
        ) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(inv_voted_hist);
        reveal(inv_net_pkts);
        if v == i {
            assert(s.pers_term == s.vol_term && s.pers_voted_for == i);
        } else if v == from {
            assert(ds.net.contains(rpkt));
        } else {
            let vp = AbsPkt {
                src: v,
                dst: i,
                msg: AbsMsg::VoteResp { from: v, to: i, term: s.vol_term, granted: true },
            };
            assert(ds.net.contains(vp));
        }
    }
    assert forall|v: int, t_c: nat, idx: nat|
        #![trigger new_votes.contains(v), durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, v)]
        new_votes.contains(v) && t_c < s.vol_term && durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, v)
        && (forall|t_m: nat| t_c < t_m && #[trigger] ds.term_log.contains_key(t_m) ==>
            term_contains_prefix(ds.term_log, t_m, t_c, idx))
    implies log_at_least_as_up_to_date(
        log_last_term(s.pers_log),
        log_last_idx(s.pers_log),
        t_c,
        idx,
    ) by {
        reveal(inv_vote_preserves_acked);
        assert(ds.vote_cand_log.contains_key((v, s.vol_term)));
    }
    assert(ds.net.subset_of(ds_.net));
    lemma_leader_election_preserves_dinv(cfg, ds, ds_, i, s.vol_term, new_votes);
    assert(inv_voted_hist(cfg, ds_)) by { reveal(inv_voted_hist); }
    assert(inv_net_pkts(cfg, ds_)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(inv_net_pkts);
        if s.commit_index > 0 {
            lemma_committed_idx_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                s.vol_term, s.vol_term, s.commit_index,
            );
        }
        lemma_leader_commit_le_len(cfg, ds_, s.vol_term, s.commit_index);
        assert forall|p: AbsPkt| #[trigger] ds_.net.contains(p) implies match p.msg {
            AbsMsg::AppendReq { from: af, term: mt, prev_idx, prev_term, idx, entry, leader_commit } =>
                af == p.src && mt >= 1
                && ds_.term_leader.contains_key(mt) && ds_.term_leader[mt] == af
                && ds_.term_log.contains_key(mt)
                && idx == prev_idx + 1
                && 1 <= idx <= ds_.term_log[mt].len()
                && ds_.term_log[mt][(idx - 1) as int] == entry
                && (prev_idx == 0 || ds_.term_log[mt][(prev_idx - 1) as int].term == prev_term)
                && leader_commit <= ds_.term_log[mt].len()
                && (forall|j: int| 0 <= j < leader_commit && j < ds_.term_log[mt].len() ==>
                    ds_.committed.contains(((j + 1) as nat, ds_.term_log[mt][j]))
                    && committed_at_or_before(ds_.commit_quorums, ds_.term_log, mt, (j + 1) as nat, ds_.term_log[mt][j])),
            AbsMsg::Heartbeat { from: hf, term: mt, prev_idx, prev_term, leader_commit } =>
                hf == p.src && mt >= 1
                && ds_.term_leader.contains_key(mt) && ds_.term_leader[mt] == hf
                && ds_.term_log.contains_key(mt)
                && prev_idx <= ds_.term_log[mt].len()
                && (prev_idx == 0 || ds_.term_log[mt][(prev_idx - 1) as int].term == prev_term)
                && leader_commit <= ds_.term_log[mt].len()
                && (forall|j: int| 0 <= j < leader_commit && j < ds_.term_log[mt].len() ==>
                    ds_.committed.contains(((j + 1) as nat, ds_.term_log[mt][j]))
                    && committed_at_or_before(ds_.commit_quorums, ds_.term_log, mt, (j + 1) as nat, ds_.term_log[mt][j])),
            _ => ds.net.contains(p),
        } by {
            if ds.net.contains(p) {
                match p.msg {
                    AbsMsg::AppendReq { term: mt, leader_commit, .. }
                    | AbsMsg::Heartbeat { term: mt, leader_commit, .. } => {
                        assert forall|j: int| 0 <= j < leader_commit && j < ds_.term_log[mt].len()
                        implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, mt, (j + 1) as nat, ds_.term_log[mt][j]) by {
                            lemma_committed_at_or_before_mono(
                                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                                mt, mt, (j + 1) as nat, ds.term_log[mt][j],
                            );
                        }
                    }
                    _ => {}
                }
            } else {
                assert(new_pkts.contains(p));
                let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == p.msg;
                assert(p.msg == (AbsMsg::Heartbeat {
                    from: i,
                    term: s.vol_term,
                    prev_idx: s.pers_log.len(),
                    prev_term: log_last_term(s.pers_log),
                    leader_commit: s.commit_index,
                }));
                assert forall|j: int| 0 <= j < s.commit_index && j < ds_.term_log[s.vol_term].len()
                implies ds_.committed.contains(((j + 1) as nat, ds_.term_log[s.vol_term][j]))
                    && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s.vol_term, (j + 1) as nat, ds_.term_log[s.vol_term][j]) by {
                    assert(ds_.term_log[s.vol_term][j] == s.pers_log[j]);
                    lemma_committed_at_or_before_mono(
                        ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                        s.vol_term, s.vol_term, (j + 1) as nat, s.pers_log[j],
                    );
                }
            }
        }
    }
    assert(forall|t_c: nat, idx: nat, p: int|
        #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)]
        durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)
        ==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(durably_acked);
        assert forall|t_c: nat, idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)]
            durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)
        implies durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p) by {
            if t_c == s.vol_term {
                assert(log_last_term(s.pers_log) < t_c);
                assert(ds_.term_log[t_c][(idx - 1) as int].term <= log_last_term(s.pers_log));
            }
            if !(ds_.term_leader[t_c] == p && ds_.leader_durable_max[t_c] >= idx) {
                let m = choose|m: nat| m >= idx && ds_.net.contains(AbsPkt {
                    src: p,
                    dst: ds_.term_leader[t_c],
                    msg: AbsMsg::AppendResp { from: p, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
                });
                let ap = AbsPkt {
                    src: p,
                    dst: ds_.term_leader[t_c],
                    msg: AbsMsg::AppendResp { from: p, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
                };
                if new_pkts.contains(ap) {
                    let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == ap.msg;
                    assert(sent[k_idx] is Heartbeat);
                    assert(false);
                }
                assert(ds.net.contains(ap));
            }
        }
    }
    assert(inv_acked_persistence(cfg, ds_)) by {
        reveal(inv_acked_persistence);
        assert forall|t_c: nat, idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)]
            0 <= p < cfg.n && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)
        implies {
            (forall|t_m: nat| t_c < t_m && #[trigger] ds_.term_log.contains_key(t_m) ==>
                term_contains_prefix(ds_.term_log, t_m, t_c, idx))
            ==> (idx <= ds_.nodes[p].pers_log.len()
                && ds_.nodes[p].pers_log.take(idx as int) =~= ds_.term_log[t_c].take(idx as int)
                && idx <= ds_.nodes[p].vol_log.len()
                && ds_.nodes[p].vol_log.take(idx as int) =~= ds_.term_log[t_c].take(idx as int))
        } by {
            assert(durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p));
            assert(ds.term_log.contains_key(t_c) && ds_.term_log[t_c] == ds.term_log[t_c]) by { reveal(durably_acked); }
            if forall|t_m: nat| t_c < t_m && #[trigger] ds_.term_log.contains_key(t_m) ==>
                term_contains_prefix(ds_.term_log, t_m, t_c, idx)
            {
                assert forall|t_m: nat| t_c < t_m && #[trigger] ds.term_log.contains_key(t_m)
                implies term_contains_prefix(ds.term_log, t_m, t_c, idx) by {
                    assert(ds_.term_log.contains_key(t_m));
                    assert(ds_.term_log[t_m] == ds.term_log[t_m]);
                    assert(term_contains_prefix(ds_.term_log, t_m, t_c, idx));
                }
            }
        }
    }
    assert(inv_vote_preserves_acked(cfg, ds_)) by {
        reveal(inv_vote_preserves_acked);
        reveal(inv_term_logs);
        assert forall|v: int, t_hi: nat, t_c: nat, idx: nat|
            #![trigger ds_.vote_cand_log.contains_key((v, t_hi)), durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, v)]
            0 <= v < cfg.n && t_c < t_hi
            && ds_.vote_cand_log.contains_key((v, t_hi))
            && (!ds_.term_log.contains_key(t_hi) || ds_.term_quorum[t_hi].contains(v))
            && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, v)
            && (forall|t_m: nat| t_c < t_m && #[trigger] ds_.term_log.contains_key(t_m)
                && (!ds_.term_epoch.contains_key(t_hi) || ds_.term_epoch[t_m] < ds_.term_epoch[t_hi]) ==>
                    term_contains_prefix(ds_.term_log, t_m, t_c, idx))
        implies log_at_least_as_up_to_date(
            ds_.vote_cand_log[(v, t_hi)].0,
            ds_.vote_cand_log[(v, t_hi)].1,
            t_c,
            idx,
        ) by {
            assert(durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, v));
            assert(ds.term_log.contains_key(t_c) && ds_.term_log[t_c] == ds.term_log[t_c]) by { reveal(durably_acked); }
            assert(!ds.term_log.contains_key(t_hi) || ds.term_quorum[t_hi].contains(v));
            assert forall|t_m: nat| t_c < t_m && #[trigger] ds.term_log.contains_key(t_m)
                && (!ds.term_epoch.contains_key(t_hi) || ds.term_epoch[t_m] < ds.term_epoch[t_hi])
            implies term_contains_prefix(ds.term_log, t_m, t_c, idx) by {
                assert(ds_.term_log.contains_key(t_m));
                assert(ds_.term_log[t_m] == ds.term_log[t_m]);
                if ds_.term_epoch.contains_key(t_hi) {
                    if ds.term_epoch.contains_key(t_hi) {
                        assert(ds_.term_epoch[t_m] < ds_.term_epoch[t_hi]);
                    } else {
                        assert(t_hi == s.vol_term);
                        assert(ds_.term_epoch[t_hi] == ds.next_epoch);
                        assert(ds_.term_epoch[t_m] == ds.term_epoch[t_m] < ds.next_epoch);
                    }
                }
                assert(term_contains_prefix(ds_.term_log, t_m, t_c, idx));
            }
        }
    }
    assert forall|j: int| 0 <= j < cfg.n implies #[trigger] inv_node_basic(cfg, ds_, j) by {
        lemma_recv_vote_resp_promote_node(cfg, ds, ds_, i, j, s_, from, term, sent, new_pkts);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_step_recv_vote_resp(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    from: int,
    to: int,
    term: nat,
    granted: bool,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
    rpkt: AbsPkt,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        ds.net.contains(rpkt),
        rpkt == (AbsPkt {
            src: from,
            dst: i,
            msg: AbsMsg::VoteResp { from, to, term, granted },
        }),
        unanime_action_holds(
            UnanimeLabel::RecvVoteResp { from, term, granted },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            p.src == i && 0 <= p.dst < cfg.n
            && (exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg),
        ds_ == unanime_dstep_raw(
            cfg,
            ds,
            i,
            s_,
            UnanimeLabel::RecvVoteResp { from, term, granted },
            new_pkts,
        ),
    ensures
        unanime_dinv(cfg, ds_),
{
    lemma_servers_props(cfg.n);
    let s = ds.nodes[i];
    assert(to == i) by { reveal(inv_net_pkts); }
    if term > s.vol_term {
        lemma_empty_pkts_from_empty_sent(i, new_pkts, sent);
        assert(ds_.net =~= ds.net);
        lemma_frame_node_only(cfg, ds, ds_, i);
        assert(inv_acked_persistence(cfg, ds_)) by {
            reveal(inv_acked_persistence);
            assert(inv_node_basic(cfg, ds, i));
            reveal(inv_node_basic);
        }
        assert(inv_node_basic(cfg, ds_, i)) by {
            assert(inv_node_basic(cfg, ds, i));
            reveal(inv_node_basic);
            if ds_.term_log.contains_key(s_.vol_term) {
                lemma_pers_matches_vol_refl(s_.pers_log, ds_.term_log[s_.vol_term]);
            }
            if s_.commit_index > 0 {
                lemma_committed_idx_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    s.vol_term, s_.vol_term, s_.commit_index,
                );
            }
            assert forall|k: int| 0 <= k < s_.commit_index && k < s_.vol_log.len()
            implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.vol_log[k]) by {
                lemma_committed_at_or_before_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    s.vol_term, s_.vol_term, (k + 1) as nat, s.pers_log[k],
                );
            }
            assert forall|k: int| 0 <= k < s_.commit_index && k < s_.pers_log.len()
            implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.pers_log[k]) by {
                lemma_committed_at_or_before_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    s.vol_term, s_.vol_term, (k + 1) as nat, s.pers_log[k],
                );
            }
            if s_.staged_leader_commit > 0 {
                lemma_committed_idx_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    s.vol_term, s_.vol_term, s_.staged_leader_commit,
                );
            }
            assert forall|k: int| 0 <= k < s_.staged_leader_commit && k < s_.vol_log.len()
            implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.vol_log[k]) by {
                lemma_committed_at_or_before_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    s.vol_term, s_.vol_term, (k + 1) as nat, s.pers_log[k],
                );
            }
        }
    } else if s.role == AbsRole::Candidate && term == s.vol_term && granted {
        let new_votes = s.votes_granted.insert(from);
        let promote = is_quorum(new_votes, cfg.n) && s.pers_term == s.vol_term;
        if promote {
            lemma_recv_vote_resp_promote(cfg, ds, ds_, i, s_, from, to, term, sent, new_pkts, rpkt);
        } else {
            lemma_empty_pkts_from_empty_sent(i, new_pkts, sent);
            assert(ds_.net =~= ds.net);
            lemma_frame_node_only(cfg, ds, ds_, i);
            assert(inv_acked_persistence(cfg, ds_)) by { reveal(inv_acked_persistence); }
            assert(inv_node_basic(cfg, ds_, i)) by {
                assert(inv_node_basic(cfg, ds, i));
                reveal(inv_node_basic);
            }
        }
    } else {
        lemma_empty_pkts_from_empty_sent(i, new_pkts, sent);
        assert(ds_.net =~= ds.net);
        lemma_frame_node_only(cfg, ds, ds_, i);
        assert(inv_acked_persistence(cfg, ds_)) by { reveal(inv_acked_persistence); }
        assert(inv_node_basic(cfg, ds_, i)) by {
            assert(inv_node_basic(cfg, ds, i));
            reveal(inv_node_basic);
        }
    }
}

proof fn lemma_propose_term_prefix_back(
    ds: UnanimeDState,
    ds_: UnanimeDState,
    t: nat,
    entry: AbsEntry,
    t_m: nat,
    t_c: nat,
    idx: nat,
    p: int,
)
    requires
        ds.term_log.contains_key(t),
        entry.term == t,
        ds_.term_log == ds.term_log.insert(t, ds.term_log[t].push(entry)),
        t_c < t_m,
        ds.term_log.contains_key(t_m),
        durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p),
        term_contains_prefix(ds_.term_log, t_m, t_c, idx),
    ensures
        term_contains_prefix(ds.term_log, t_m, t_c, idx),
        ds_.term_log[t_c].take(idx as int) =~= ds.term_log[t_c].take(idx as int),
{
    reveal(durably_acked);
    assert(ds.term_log.contains_key(t_c));
    assert(1 <= idx <= ds.term_log[t_c].len());
    assert(ds.term_log[t_c][(idx - 1) as int].term == t_c);
    assert(is_prefix(ds.term_log[t_c], ds_.term_log[t_c]));
    assert(ds_.term_log[t_c].take(idx as int) =~= ds.term_log[t_c].take(idx as int));
    if t_m == t {
        if idx == ds_.term_log[t].len() {
            assert(ds_.term_log[t].take(idx as int)[(idx - 1) as int] == ds_.term_log[t_c].take(idx as int)[(idx - 1) as int]);
            assert(ds_.term_log[t][(idx - 1) as int] == entry);
            assert(ds.term_log[t_c].take(idx as int)[(idx - 1) as int] == ds_.term_log[t_c].take(idx as int)[(idx - 1) as int]);
            assert(ds.term_log[t_c][(idx - 1) as int].term == t_c < t);
        }
        assert(idx <= ds.term_log[t].len());
        assert(ds.term_log[t].take(idx as int) =~= ds_.term_log[t].take(idx as int));
        assert(ds.term_log[t].take(idx as int) =~= ds.term_log[t_c].take(idx as int));
    } else {
        assert(ds_.term_log[t_m] == ds.term_log[t_m]);
        assert(ds.term_log[t_m].take(idx as int) =~= ds.term_log[t_c].take(idx as int));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_propose_inv_nodes(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    t: nat,
    entry: AbsEntry,
    s_: AbsNodeState,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        ds.nodes[i].role == AbsRole::Leader,
        t == ds.nodes[i].vol_term,
        entry.term == t,
        ds.term_log.contains_key(t),
        ds.term_log[t] == ds.nodes[i].vol_log,
        s_ == (AbsNodeState { vol_log: ds.nodes[i].vol_log.push(entry), clock: s_.clock, ..ds.nodes[i] }),
        ds_.nodes == ds.nodes.update(i, s_),
        ds_.term_log == ds.term_log.insert(t, ds.nodes[i].vol_log.push(entry)),
        ds_.term_leader == ds.term_leader,
        ds_.term_quorum == ds.term_quorum,
        ds_.leader_durable_max == ds.leader_durable_max,
        ds_.voted_hist == ds.voted_hist,
        ds_.vote_cand_log == ds.vote_cand_log,
        ds_.cand_req_log == ds.cand_req_log,
        ds_.committed == ds.committed,
        ds_.commit_quorums == ds.commit_quorums,
        ds_.term_epoch == ds.term_epoch,
        ds_.next_epoch == ds.next_epoch,
        ds.net.subset_of(ds_.net),
        log_refines_term_logs(ds.nodes[i].vol_log.push(entry), ds_.term_log),
        forall|t_c: nat, idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)]
            durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)
            ==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p),
    ensures
        forall|j: int| 0 <= j < cfg.n ==> #[trigger] inv_node_basic(cfg, ds_, j),
{
    let s = ds.nodes[i];
    let new_log = s.vol_log.push(entry);
    assert(forall|t0: nat| ds.term_log.contains_key(t0) ==>
        ds_.term_log.contains_key(t0) && is_prefix(ds.term_log[t0], ds_.term_log[t0]));
    assert forall|j: int| 0 <= j < cfg.n implies #[trigger] inv_node_basic(cfg, ds_, j) by {
        assert(inv_node_basic(cfg, ds, j));
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        lemma_log_refines_prefix_preserved(ds_.nodes[j].pers_log, ds.term_log, ds_.term_log);
        if j != i {
            lemma_log_refines_prefix_preserved(ds_.nodes[j].vol_log, ds.term_log, ds_.term_log);
            if ds_.nodes[j].role == AbsRole::Leader {
                assert(ds.term_leader[t] == i);
                assert(ds.term_leader[ds.nodes[j].vol_term] == j);
                assert(ds.nodes[j].vol_term != t);
            }
            if ds_.nodes[j].vol_term == t {
                lemma_pers_matches_vol_extend_tlog(
                    ds.nodes[j].pers_log,
                    ds.nodes[j].vol_log,
                    ds.term_log[t],
                    entry,
                    ds.term_log,
                    t,
                );
            }
        } else {
            assert(is_prefix(s.pers_log, new_log));
            assert(match_of(ds_.nodes[i].match_index, i) == match_of(s.match_index, i) <= s.pers_log.len());
            assert(log_last_term(new_log) == t);
            assert(ds_.nodes[i].commit_index <= new_log.len());
            lemma_pers_matches_vol_eq_tlog(s_.pers_log, ds_.term_log[t]);
        }
        if ds_.nodes[j].commit_index > 0 {
            lemma_committed_idx_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                ds.nodes[j].vol_term, ds_.nodes[j].vol_term, ds_.nodes[j].commit_index,
            );
        }
        assert forall|k: int| 0 <= k < ds_.nodes[j].commit_index && k < ds_.nodes[j].vol_log.len()
        implies ds_.committed.contains(((k + 1) as nat, ds_.nodes[j].vol_log[k]))
            && committed_at_or_before(ds_.commit_quorums, ds_.term_log, ds_.nodes[j].vol_term, (k + 1) as nat, ds_.nodes[j].vol_log[k]) by {
            if j == i {
                assert(k < s.commit_index <= s.vol_log.len());
                assert(new_log[k] == s.vol_log[k]);
            }
            lemma_committed_at_or_before_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                ds.nodes[j].vol_term, ds_.nodes[j].vol_term, (k + 1) as nat, ds.nodes[j].vol_log[k],
            );
        }
        assert forall|k: int| 0 <= k < ds_.nodes[j].commit_index && k < ds_.nodes[j].pers_log.len()
        implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, ds_.nodes[j].vol_term, (k + 1) as nat, ds_.nodes[j].pers_log[k]) by {
            lemma_committed_at_or_before_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                ds.nodes[j].vol_term, ds_.nodes[j].vol_term, (k + 1) as nat, ds.nodes[j].pers_log[k],
            );
        }
        if ds_.nodes[j].staged_leader_commit > 0 {
            lemma_committed_idx_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                ds.nodes[j].vol_term, ds_.nodes[j].vol_term, ds_.nodes[j].staged_leader_commit,
            );
        }
        assert forall|k: int| 0 <= k < ds_.nodes[j].staged_leader_commit && k < ds_.nodes[j].vol_log.len()
        implies ds_.committed.contains(((k + 1) as nat, ds_.nodes[j].vol_log[k]))
            && committed_at_or_before(ds_.commit_quorums, ds_.term_log, ds_.nodes[j].vol_term, (k + 1) as nat, ds_.nodes[j].vol_log[k]) by {
            if j == i && k == s.vol_log.len() {
                lemma_committed_idx_le(ds.commit_quorums, ds.term_log, t, s.staged_leader_commit, (k + 1) as nat);
                lemma_committed_idx_matches_term_log(cfg, ds, t, t, (k + 1) as nat);
                assert(k + 1 <= ds.term_log[t].len() == s.vol_log.len());
                assert(false);
            }
            if j == i {
                assert(new_log[k] == s.vol_log[k]);
            }
            lemma_committed_at_or_before_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                ds.nodes[j].vol_term, ds_.nodes[j].vol_term, (k + 1) as nat, ds.nodes[j].vol_log[k],
            );
        }
        assert forall|m: AbsMsg| #[trigger] ds_.nodes[j].pending_hs_sends.contains(m) implies match m {
            AbsMsg::VoteReq { from, term: mt, last_log_term, last_log_idx } =>
                from == j && mt == ds_.nodes[j].vol_term && mt >= 1 && ds_.nodes[j].vol_voted_for == j
                && ds_.cand_req_log.contains_key((j, mt))
                && last_log_term == log_last_term(ds_.cand_req_log[(j, mt)])
                && last_log_idx == log_last_idx(ds_.cand_req_log[(j, mt)]),
            AbsMsg::VoteResp { from, to, term: mt, granted } =>
                from == j && 0 <= to < cfg.n && mt == ds_.nodes[j].vol_term
                && (granted ==> ds_.nodes[j].vol_voted_for == to && mt >= 1
                    && ds_.nodes[to].pers_term >= mt
                    && ds_.cand_req_log.contains_key((to, mt))),
            AbsMsg::AppendResp { from, to, term: mt, match_idx } =>
                from == j && mt == ds_.nodes[j].vol_term && mt >= 1
                && ds_.term_leader.contains_key(mt) && ds_.term_leader[mt] == to
                && ds_.term_log.contains_key(mt)
                && 1 <= match_idx <= ds_.nodes[j].pers_log.len()
                && match_idx <= ds_.nodes[j].vol_log.len()
                && match_idx <= ds_.term_log[mt].len()
                && ds_.nodes[j].pers_log.take(match_idx as int) =~= ds_.term_log[mt].take(match_idx as int)
                && ds_.nodes[j].vol_log.take(match_idx as int) =~= ds_.term_log[mt].take(match_idx as int),
            AbsMsg::AppendReject { from, to, term: mt } =>
                from == j && 0 <= to < cfg.n && mt == ds_.nodes[j].vol_term,
            _ => false,
        } by {
            match m {
                AbsMsg::AppendResp { term: mt, match_idx, .. } => {
                    assert(is_prefix(ds.term_log[mt], ds_.term_log[mt]));
                    assert(ds_.term_log[mt].take(match_idx as int) =~= ds.term_log[mt].take(match_idx as int));
                    if j == i {
                        assert(new_log.take(match_idx as int) =~= s.vol_log.take(match_idx as int));
                    }
                }
                _ => {}
            }
        }
        assert forall|m: AbsMsg| #[trigger] ds_.nodes[j].pending_wal_sends.contains(m) implies match m {
            AbsMsg::AppendResp { from, to, term: mt, match_idx } =>
                from == j && mt == ds_.nodes[j].vol_term && mt >= 1
                && ds_.term_leader.contains_key(mt) && ds_.term_leader[mt] == to
                && ds_.term_log.contains_key(mt)
                && 1 <= match_idx <= ds_.nodes[j].vol_log.len()
                && match_idx <= ds_.term_log[mt].len()
                && ds_.nodes[j].vol_log.take(match_idx as int) =~= ds_.term_log[mt].take(match_idx as int),
            _ => false,
        } by {
            match m {
                AbsMsg::AppendResp { term: mt, match_idx, .. } => {
                    assert(is_prefix(ds.term_log[mt], ds_.term_log[mt]));
                    assert(ds_.term_log[mt].take(match_idx as int) =~= ds.term_log[mt].take(match_idx as int));
                    if j == i {
                        assert(new_log.take(match_idx as int) =~= s.vol_log.take(match_idx as int));
                    }
                }
                _ => {}
            }
        }
        assert forall|t0: nat, v: int| #[trigger] ds_.nodes[j].pending_hs_reqs.contains((t0, v))
            && v != -1 && (t0 > ds_.nodes[j].pers_term || (t0 == ds_.nodes[j].pers_term && ds_.nodes[j].pers_voted_for == -1))
        implies staged_vote_fresh(ds_, j, t0, v) by {
            assert(staged_vote_fresh(ds, j, t0, v));
            reveal(staged_vote_fresh_raw);
            if !ds_.term_log.contains_key(t0) || ds_.term_quorum[t0].contains(j) {
                assert forall|t_c: nat, idx: nat|
                    #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)]
                    t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)
                    && (forall|t_m: nat| t_c < t_m && #[trigger] ds_.term_log.contains_key(t_m)
                        && (!ds_.term_epoch.contains_key(t0) || ds_.term_epoch[t_m] < ds_.term_epoch[t0]) ==>
                            term_contains_prefix(ds_.term_log, t_m, t_c, idx))
                implies log_at_least_as_up_to_date(
                    log_last_term(ds_.cand_req_log[(v, t0)]),
                    log_last_idx(ds_.cand_req_log[(v, t0)]),
                    t_c,
                    idx,
                ) by {
                    assert(durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, j));
                    assert forall|t_m: nat| t_c < t_m && #[trigger] ds.term_log.contains_key(t_m)
                        && (!ds.term_epoch.contains_key(t0) || ds.term_epoch[t_m] < ds.term_epoch[t0])
                    implies term_contains_prefix(ds.term_log, t_m, t_c, idx) by {
                        assert(ds_.term_log.contains_key(t_m));
                        lemma_propose_term_prefix_back(ds, ds_, t, entry, t_m, t_c, idx, j);
                    }
                }
            }
        }
        if ds_.nodes[j].role == AbsRole::Candidate {
            let t0 = ds_.nodes[j].vol_term;
            assert(staged_vote_fresh(ds_, j, t0, j)) by {
                assert(staged_vote_fresh(ds, j, t0, j));
                reveal(staged_vote_fresh_raw);
                if !ds_.term_log.contains_key(t0) || ds_.term_quorum[t0].contains(j) {
                    assert forall|t_c: nat, idx: nat|
                        #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)]
                        t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)
                        && (forall|t_m: nat| t_c < t_m && #[trigger] ds_.term_log.contains_key(t_m)
                            && (!ds_.term_epoch.contains_key(t0) || ds_.term_epoch[t_m] < ds_.term_epoch[t0]) ==>
                                term_contains_prefix(ds_.term_log, t_m, t_c, idx))
                    implies log_at_least_as_up_to_date(
                        log_last_term(ds_.cand_req_log[(j, t0)]),
                        log_last_idx(ds_.cand_req_log[(j, t0)]),
                        t_c,
                        idx,
                    ) by {
                        assert(durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, j));
                        assert forall|t_m: nat| t_c < t_m && #[trigger] ds.term_log.contains_key(t_m)
                            && (!ds.term_epoch.contains_key(t0) || ds.term_epoch[t_m] < ds.term_epoch[t0])
                        implies term_contains_prefix(ds.term_log, t_m, t_c, idx) by {
                            assert(ds_.term_log.contains_key(t_m));
                            lemma_propose_term_prefix_back(ds, ds_, t, entry, t_m, t_c, idx, j);
                        }
                    }
                }
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_propose_inv_acked(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    t: nat,
    entry: AbsEntry,
    s_: AbsNodeState,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        ds.nodes[i].role == AbsRole::Leader,
        t == ds.nodes[i].vol_term,
        entry.term == t,
        ds.term_log.contains_key(t),
        ds.term_log[t] == ds.nodes[i].vol_log,
        s_ == (AbsNodeState { vol_log: ds.nodes[i].vol_log.push(entry), clock: s_.clock, ..ds.nodes[i] }),
        ds_.nodes == ds.nodes.update(i, s_),
        ds_.term_log == ds.term_log.insert(t, ds.nodes[i].vol_log.push(entry)),
        ds_.term_leader == ds.term_leader,
        ds_.term_quorum == ds.term_quorum,
        ds_.leader_durable_max == ds.leader_durable_max,
        ds_.vote_cand_log == ds.vote_cand_log,
        ds_.term_epoch == ds.term_epoch,
        ds_.next_epoch == ds.next_epoch,
        forall|t_c: nat, idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)]
            durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)
            ==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p),
    ensures
        inv_acked_persistence(cfg, ds_),
        inv_vote_preserves_acked(cfg, ds_),
{
    let s = ds.nodes[i];
    let new_log = s.vol_log.push(entry);
    assert(inv_acked_persistence(cfg, ds_)) by {
        reveal(inv_acked_persistence);
        assert forall|t_c: nat, idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)]
            0 <= p < cfg.n && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)
        implies {
            (forall|t_m: nat| t_c < t_m && #[trigger] ds_.term_log.contains_key(t_m) ==>
                term_contains_prefix(ds_.term_log, t_m, t_c, idx))
            ==> (idx <= ds_.nodes[p].pers_log.len()
                && ds_.nodes[p].pers_log.take(idx as int) =~= ds_.term_log[t_c].take(idx as int)
                && idx <= ds_.nodes[p].vol_log.len()
                && ds_.nodes[p].vol_log.take(idx as int) =~= ds_.term_log[t_c].take(idx as int))
        } by {
            assert(durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p));
            lemma_durably_acked_has_term(ds, t_c, idx, p);
            assert(is_prefix(ds.term_log[t_c], ds_.term_log[t_c]));
            assert(ds_.term_log[t_c].take(idx as int) =~= ds.term_log[t_c].take(idx as int));
            if forall|t_m: nat| t_c < t_m && #[trigger] ds_.term_log.contains_key(t_m) ==>
                term_contains_prefix(ds_.term_log, t_m, t_c, idx)
            {
                assert forall|t_m: nat| t_c < t_m && #[trigger] ds.term_log.contains_key(t_m)
                implies term_contains_prefix(ds.term_log, t_m, t_c, idx) by {
                    assert(ds_.term_log.contains_key(t_m));
                    lemma_propose_term_prefix_back(ds, ds_, t, entry, t_m, t_c, idx, p);
                }
                if p == i {
                    assert(is_prefix(s.vol_log, new_log));
                    assert(idx <= s.vol_log.len() && s.vol_log.take(idx as int) =~= ds.term_log[t_c].take(idx as int));
                    assert(new_log.take(idx as int) =~= s.vol_log.take(idx as int));
                }
            }
        }
    }
    assert(inv_vote_preserves_acked(cfg, ds_)) by {
        reveal(inv_vote_preserves_acked);
        assert forall|v: int, t_hi: nat, t_c: nat, idx: nat|
            #![trigger ds_.vote_cand_log.contains_key((v, t_hi)), durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, v)]
            0 <= v < cfg.n && t_c < t_hi
            && ds_.vote_cand_log.contains_key((v, t_hi))
            && (!ds_.term_log.contains_key(t_hi) || ds_.term_quorum[t_hi].contains(v))
            && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, v)
            && (forall|t_m: nat| t_c < t_m && #[trigger] ds_.term_log.contains_key(t_m)
                && (!ds_.term_epoch.contains_key(t_hi) || ds_.term_epoch[t_m] < ds_.term_epoch[t_hi]) ==>
                    term_contains_prefix(ds_.term_log, t_m, t_c, idx))
        implies log_at_least_as_up_to_date(
            ds_.vote_cand_log[(v, t_hi)].0,
            ds_.vote_cand_log[(v, t_hi)].1,
            t_c,
            idx,
        ) by {
            assert(durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, v));
            assert forall|t_m: nat| t_c < t_m && #[trigger] ds.term_log.contains_key(t_m)
                && (!ds.term_epoch.contains_key(t_hi) || ds.term_epoch[t_m] < ds.term_epoch[t_hi])
            implies term_contains_prefix(ds.term_log, t_m, t_c, idx) by {
                assert(ds_.term_log.contains_key(t_m));
                lemma_propose_term_prefix_back(ds, ds_, t, entry, t_m, t_c, idx, v);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_propose_inv_committed(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    t: nat,
    entry: AbsEntry,
)
    requires
        unanime_dinv(cfg, ds),
        ds.term_log.contains_key(t),
        ds_.term_log == ds.term_log.insert(t, ds.term_log[t].push(entry)),
        ds_.term_leader == ds.term_leader,
        ds_.leader_durable_max == ds.leader_durable_max,
        ds_.committed == ds.committed,
        ds_.commit_quorums == ds.commit_quorums,
        ds.net.subset_of(ds_.net),
    ensures
        inv_committed(cfg, ds_),
{
    reveal(inv_committed);
    assert(forall|t0: nat| ds.term_log.contains_key(t0) ==>
        ds_.term_log.contains_key(t0) && is_prefix(ds.term_log[t0], ds_.term_log[t0]));
    assert forall|idx: nat, e: AbsEntry| #[trigger] ds_.committed.contains((idx, e)) implies
        exists|t_c: nat, c_idx: nat|
            ds_.commit_quorums.contains_key((t_c, c_idx))
            && is_quorum(ds_.commit_quorums[(t_c, c_idx)], cfg.n)
            && ds_.term_log.contains_key(t_c)
            && 1 <= idx <= c_idx <= ds_.term_log[t_c].len()
            && ds_.term_log[t_c][(c_idx - 1) as int].term == t_c
            && ds_.term_log[t_c][(idx - 1) as int] == e by {
        let (t_c, c_idx) = choose|t_c: nat, c_idx: nat|
            ds.commit_quorums.contains_key((t_c, c_idx))
            && is_quorum(ds.commit_quorums[(t_c, c_idx)], cfg.n)
            && ds.term_log.contains_key(t_c)
            && 1 <= idx <= c_idx <= ds.term_log[t_c].len()
            && ds.term_log[t_c][(c_idx - 1) as int].term == t_c
            && ds.term_log[t_c][(idx - 1) as int] == e;
        assert(is_prefix(ds.term_log[t_c], ds_.term_log[t_c]));
        assert(ds_.term_log[t_c][(c_idx - 1) as int] == ds.term_log[t_c][(c_idx - 1) as int]);
        assert(ds_.term_log[t_c][(idx - 1) as int] == ds.term_log[t_c][(idx - 1) as int]);
        assert(ds_.commit_quorums.contains_key((t_c, c_idx))
            && is_quorum(ds_.commit_quorums[(t_c, c_idx)], cfg.n)
            && ds_.term_log.contains_key(t_c)
            && 1 <= idx <= c_idx <= ds_.term_log[t_c].len()
            && ds_.term_log[t_c][(c_idx - 1) as int].term == t_c
            && ds_.term_log[t_c][(idx - 1) as int] == e);
    }
    assert forall|t_c: nat, c_idx: nat| #[trigger] ds_.commit_quorums.contains_key((t_c, c_idx)) implies {
        let q = ds_.commit_quorums[(t_c, c_idx)];
        &&& is_quorum(q, cfg.n)
        &&& ds_.term_log.contains_key(t_c)
        &&& 1 <= c_idx <= ds_.term_log[t_c].len()
        &&& ds_.term_log[t_c][(c_idx - 1) as int].term == t_c
        &&& commit_quorum_prefix_in_committed(ds_.committed, ds_.term_log[t_c], c_idx)
        &&& (forall|p: int| #[trigger] q.contains(p) ==> durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, c_idx, p))
        &&& (forall|t_hi: nat| t_hi > t_c && #[trigger] ds_.term_log.contains_key(t_hi) ==>
            term_contains_prefix(ds_.term_log, t_hi, t_c, c_idx))
    } by {
        let q = ds.commit_quorums[(t_c, c_idx)];
        assert(is_prefix(ds.term_log[t_c], ds_.term_log[t_c]));
        assert(ds_.term_log[t_c][(c_idx - 1) as int] == ds.term_log[t_c][(c_idx - 1) as int]);
        lemma_commit_quorum_prefix_extend(ds.committed, ds_.committed, ds.term_log[t_c], ds_.term_log[t_c], c_idx);
        assert forall|p: int| #[trigger] q.contains(p) implies durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, c_idx, p) by {
            lemma_node_durably_acked_mono_unchanged(ds, ds_, t_c, c_idx, p);
        }
        assert forall|t_hi: nat| t_hi > t_c && #[trigger] ds_.term_log.contains_key(t_hi)
        implies term_contains_prefix(ds_.term_log, t_hi, t_c, c_idx) by {
            assert(term_contains_prefix(ds.term_log, t_hi, t_c, c_idx));
            assert(ds_.term_log[t_hi].take(c_idx as int) =~= ds.term_log[t_hi].take(c_idx as int));
            assert(ds_.term_log[t_c].take(c_idx as int) =~= ds.term_log[t_c].take(c_idx as int));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_propose_inv_net_pkts(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    t: nat,
    entry: AbsEntry,
    s_: AbsNodeState,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        ds.nodes[i].role == AbsRole::Leader,
        t == ds.nodes[i].vol_term,
        entry.term == t,
        ds.term_leader.contains_key(t),
        ds.term_leader[t] == i,
        ds.term_log.contains_key(t),
        ds.term_log[t] == ds.nodes[i].vol_log,
        s_ == (AbsNodeState { vol_log: ds.nodes[i].vol_log.push(entry), clock: s_.clock, ..ds.nodes[i] }),
        ds_.net == ds.net.union(new_pkts),
        ds_.nodes == ds.nodes.update(i, s_),
        ds_.term_log == ds.term_log.insert(t, ds.nodes[i].vol_log.push(entry)),
        ds_.term_leader == ds.term_leader,
        ds_.voted_hist == ds.voted_hist,
        ds_.vote_cand_log == ds.vote_cand_log,
        ds_.cand_req_log == ds.cand_req_log,
        ds_.committed == ds.committed,
        ds_.commit_quorums == ds.commit_quorums,
        forall|k: int| 0 <= k < sent.len() ==> sent[k] == (AbsMsg::AppendReq {
            from: i,
            term: t,
            prev_idx: ds.nodes[i].vol_log.len(),
            prev_term: log_last_term(ds.nodes[i].vol_log),
            idx: ds.nodes[i].vol_log.len() + 1,
            entry,
            leader_commit: ds.nodes[i].commit_index,
        }),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            p.src == i && 0 <= p.dst < cfg.n
            && (exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg),
    ensures
        inv_net_pkts(cfg, ds_),
{
    let s = ds.nodes[i];
    assert(forall|t0: nat| ds.term_log.contains_key(t0) ==>
        ds_.term_log.contains_key(t0) && is_prefix(ds.term_log[t0], ds_.term_log[t0]));
    assert(inv_node_basic(cfg, ds, i));
    reveal(inv_node_basic);
    reveal(inv_net_pkts);
    assert forall|p: AbsPkt| #[trigger] ds_.net.contains(p) implies match p.msg {
        AbsMsg::AppendReq { from, term: mt, prev_idx, prev_term, idx, entry: e2, leader_commit } =>
            from == p.src && mt >= 1
            && ds_.term_leader.contains_key(mt) && ds_.term_leader[mt] == from
            && ds_.term_log.contains_key(mt)
            && idx == prev_idx + 1
            && 1 <= idx <= ds_.term_log[mt].len()
            && ds_.term_log[mt][(idx - 1) as int] == e2
            && (prev_idx == 0 || ds_.term_log[mt][(prev_idx - 1) as int].term == prev_term)
            && leader_commit <= ds_.term_log[mt].len()
            && (forall|j: int| 0 <= j < leader_commit && j < ds_.term_log[mt].len() ==>
                ds_.committed.contains(((j + 1) as nat, ds_.term_log[mt][j]))
                && committed_at_or_before(ds_.commit_quorums, ds_.term_log, mt, (j + 1) as nat, ds_.term_log[mt][j])),
        AbsMsg::Heartbeat { from, term: mt, prev_idx, prev_term, leader_commit } =>
            from == p.src && mt >= 1
            && ds_.term_leader.contains_key(mt) && ds_.term_leader[mt] == from
            && ds_.term_log.contains_key(mt)
            && prev_idx <= ds_.term_log[mt].len()
            && (prev_idx == 0 || ds_.term_log[mt][(prev_idx - 1) as int].term == prev_term)
            && leader_commit <= ds_.term_log[mt].len()
            && (forall|j: int| 0 <= j < leader_commit && j < ds_.term_log[mt].len() ==>
                ds_.committed.contains(((j + 1) as nat, ds_.term_log[mt][j]))
                && committed_at_or_before(ds_.commit_quorums, ds_.term_log, mt, (j + 1) as nat, ds_.term_log[mt][j])),
        _ => ds.net.contains(p),
    } by {
        if ds.net.contains(p) {
            match p.msg {
                AbsMsg::AppendReq { term: mt, leader_commit, .. }
                | AbsMsg::Heartbeat { term: mt, leader_commit, .. } => {
                    assert(leader_commit <= ds.term_log[mt].len() <= ds_.term_log[mt].len());
                    assert forall|j: int| 0 <= j < leader_commit && j < ds_.term_log[mt].len()
                    implies ds_.committed.contains(((j + 1) as nat, ds_.term_log[mt][j]))
                        && committed_at_or_before(ds_.commit_quorums, ds_.term_log, mt, (j + 1) as nat, ds_.term_log[mt][j]) by {
                        assert(j < ds.term_log[mt].len());
                        assert(ds_.term_log[mt][j] == ds.term_log[mt][j]);
                        lemma_committed_at_or_before_mono(
                            ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                            mt, mt, (j + 1) as nat, ds.term_log[mt][j],
                        );
                    }
                }
                _ => {}
            }
        } else {
            let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == p.msg;
            assert(sent[k_idx] == p.msg);
            match p.msg {
                AbsMsg::AppendReq { term: mt, leader_commit, .. } => {
                    assert(mt == t && leader_commit == s.commit_index);
                    assert forall|j: int| 0 <= j < leader_commit && j < ds_.term_log[t].len()
                    implies ds_.committed.contains(((j + 1) as nat, ds_.term_log[t][j]))
                        && committed_at_or_before(ds_.commit_quorums, ds_.term_log, t, (j + 1) as nat, ds_.term_log[t][j]) by {
                        assert(j < s.commit_index <= s.vol_log.len());
                        assert(ds_.term_log[t][j] == s.vol_log[j]);
                        lemma_committed_at_or_before_mono(
                            ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                            t, t, (j + 1) as nat, s.vol_log[j],
                        );
                    }
                }
                _ => { assert(false); }
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_step_propose_and_forward(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    entry: AbsEntry,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        unanime_action_holds(
            UnanimeLabel::ProposeAndForward { entry },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            p.src == i && 0 <= p.dst < cfg.n
            && (exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg),
        ds_ == unanime_dstep_raw(cfg, ds, i, s_, UnanimeLabel::ProposeAndForward { entry }, new_pkts),
    ensures
        unanime_dinv(cfg, ds_),
{
    let s = ds.nodes[i];
    let t = s.vol_term;
    let new_log = s.vol_log.push(entry);
    assert(t >= 1 && ds.term_leader.contains_key(t) && ds.term_leader[t] == i
        && ds.term_log.contains_key(t) && ds.term_log[t] == s.vol_log
        && log_refines_term_logs(s.vol_log, ds.term_log)
        && log_last_term(s.vol_log) <= t) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
    }
    assert(is_prefix(s.vol_log, new_log));
    assert(forall|t0: nat| ds.term_log.contains_key(t0) ==>
        ds_.term_log.contains_key(t0) && is_prefix(ds.term_log[t0], ds_.term_log[t0]));
    lemma_log_refines_prefix_preserved(s.vol_log, ds.term_log, ds_.term_log);

    assert(log_refines_term_logs(new_log, ds_.term_log)) by {
        assert(log_terms_mono(new_log)) by {
            assert forall|a: int, b: int| 0 <= a <= b < new_log.len() implies new_log[a].term <= new_log[b].term by {
                if b == s.vol_log.len() {
                    if a < b {
                        assert(s.vol_log[a].term <= log_last_term(s.vol_log) <= t == entry.term);
                    }
                }
            }
        }
        assert forall|j: int| 0 <= j < new_log.len() implies {
            let e = #[trigger] new_log[j];
            &&& e.term >= 1
            &&& ds_.term_log.contains_key(e.term)
            &&& j < ds_.term_log[e.term].len()
            &&& new_log.take(j + 1) =~= ds_.term_log[e.term].take(j + 1)
        } by {
            if j == s.vol_log.len() {
                assert(new_log[j] == entry);
                assert(entry.term == t);
                assert(new_log.take(j + 1) =~= new_log);
                assert(ds_.term_log[t].take(j + 1) =~= new_log);
            } else {
                assert(new_log[j] == s.vol_log[j]);
                assert(new_log.take(j + 1) =~= s.vol_log.take(j + 1));
            }
        }
    }

    assert forall|t_c: nat, idx: nat, p: int|
        #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)]
        durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)
        implies durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p) by {
        reveal(inv_term_logs);
        reveal(inv_net_pkts);
        reveal(durably_acked);
        if ds_.term_leader[t_c] == p && ds_.leader_durable_max.contains_key(t_c) && ds_.leader_durable_max[t_c] >= idx {
            assert(ds_.leader_durable_max[t_c] == ds.leader_durable_max[t_c]);
            assert(idx <= ds.term_log[t_c].len());
            assert(ds_.term_log[t_c][(idx - 1) as int] == ds.term_log[t_c][(idx - 1) as int]);
        } else {
            let m = choose|m: nat| m >= idx && ds_.net.contains(AbsPkt {
                src: p,
                dst: ds_.term_leader[t_c],
                msg: AbsMsg::AppendResp { from: p, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
            });
            let ap = AbsPkt {
                src: p,
                dst: ds_.term_leader[t_c],
                msg: AbsMsg::AppendResp { from: p, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
            };
            assert(!new_pkts.contains(ap));
            assert(ds.net.contains(ap));
            assert(idx <= m <= ds.term_log[t_c].len());
        }
    }

    assert(inv_voted_hist(cfg, ds_)) by { reveal(inv_voted_hist); }
    assert(inv_term_logs(cfg, ds_)) by {
        reveal(inv_term_logs);
        assert forall|t0: nat| #[trigger] ds_.term_log.contains_key(t0) implies
            log_refines_term_logs(ds_.term_log[t0], ds_.term_log)
            && is_prefix(ds_.cand_req_log[(ds_.term_leader[t0], t0)], ds_.term_log[t0])
            && log_last_term(ds_.term_log[t0]) <= t0 by {
            if t0 == t {
                assert(is_prefix(ds.cand_req_log[(i, t)], s.vol_log));
                assert(is_prefix(ds.cand_req_log[(i, t)], new_log));
                assert(log_last_term(new_log) == t);
            } else {
                lemma_log_refines_prefix_preserved(ds.term_log[t0], ds.term_log, ds_.term_log);
            }
        }
    }
    assert(inv_cand_req_logs(cfg, ds_)) by {
        reveal(inv_cand_req_logs);
        assert forall|c: int, t0: nat| #[trigger] ds_.cand_req_log.contains_key((c, t0)) implies
            log_refines_term_logs(ds_.cand_req_log[(c, t0)], ds_.term_log) by {
            lemma_log_refines_prefix_preserved(ds.cand_req_log[(c, t0)], ds.term_log, ds_.term_log);
        }
    }
    lemma_propose_inv_net_pkts(cfg, ds, ds_, i, t, entry, s_, sent, new_pkts);
    assert(ds.net.subset_of(ds_.net));
    lemma_propose_inv_committed(cfg, ds, ds_, t, entry);
    lemma_propose_inv_acked(cfg, ds, ds_, i, t, entry, s_);
    lemma_propose_inv_nodes(cfg, ds, ds_, i, t, entry, s_);
}

#[verifier::spinoff_prover]
proof fn lemma_step_replicate_existing(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    idx: nat,
    dst: int,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        unanime_action_holds(
            UnanimeLabel::ReplicateExisting { idx, dst },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            p.src == i && 0 <= p.dst < cfg.n
            && (exists|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == p.msg),
        ds_ == unanime_dstep_raw(cfg, ds, i, s_, UnanimeLabel::ReplicateExisting { idx, dst }, new_pkts),
    ensures
        unanime_dinv(cfg, ds_),
{
    assert forall|p: AbsPkt| #[trigger] new_pkts.contains(p) implies !(p.msg is AppendResp) by {
        let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == p.msg;
        assert(k_idx == 0);
    }
    lemma_frame_follower_reply(cfg, ds, ds_, i, new_pkts);
    assert(inv_acked_persistence(cfg, ds_)) by { reveal(inv_acked_persistence); }
    assert(inv_net_pkts(cfg, ds_)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(inv_net_pkts);
        assert forall|p: AbsPkt| #[trigger] new_pkts.contains(p) implies p.msg == sent[0] by {
            let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == p.msg;
            assert(k_idx == 0);
        }
    }
    assert(inv_node_basic(cfg, ds_, i)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        assert forall|t0: nat, v: int| #[trigger] s_.pending_hs_reqs.contains((t0, v))
            && v != -1 && (t0 > s_.pers_term || (t0 == s_.pers_term && s_.pers_voted_for == -1))
        implies staged_vote_fresh(ds_, i, t0, v) by {
            lemma_staged_vote_fresh_same_acks(ds, ds_, i, t0, v);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_step_check_quorum_step_down(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        unanime_action_holds(
            UnanimeLabel::CheckQuorumStepDown,
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg,
        ds_ == unanime_dstep_raw(cfg, ds, i, s_, UnanimeLabel::CheckQuorumStepDown, new_pkts),
    ensures
        unanime_dinv(cfg, ds_),
{
    lemma_empty_pkts_from_empty_sent(i, new_pkts, sent);
    assert(ds_.net =~= ds.net);
    assert(ds_.net == ds.net);
    lemma_frame_node_only(cfg, ds, ds_, i);
    assert(inv_acked_persistence(cfg, ds_)) by {
        reveal(inv_acked_persistence);
    }
    assert(inv_node_basic(cfg, ds_, i)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        assert(s_.vol_log == ds.nodes[i].pers_log);
        assert(s_.pers_log == ds.nodes[i].pers_log);
        if ds_.term_log.contains_key(s_.vol_term) {
            lemma_pers_matches_vol_refl(s_.pers_log, ds_.term_log[s_.vol_term]);
        }
        assert forall|t0: nat, v: int| #[trigger] s_.pending_hs_reqs.contains((t0, v))
            && v != -1 && (t0 > s_.pers_term || (t0 == s_.pers_term && s_.pers_voted_for == -1))
        implies staged_vote_fresh(ds_, i, t0, v) by {
            lemma_staged_vote_fresh_same_acks(ds, ds_, i, t0, v);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_step_persist_leader_wal(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    durable_index: nat,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        unanime_action_holds(
            UnanimeLabel::PersistLeaderWal { durable_index },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg,
        ds_ == unanime_dstep_raw(cfg, ds, i, s_, UnanimeLabel::PersistLeaderWal { durable_index }, new_pkts),
    ensures
        unanime_dinv(cfg, ds_),
{
    lemma_empty_pkts_from_empty_sent(i, new_pkts, sent);
    assert(ds_.net =~= ds.net);
    assert(ds_.net == ds.net);

    let s = ds.nodes[i];
    let t = s.vol_term;
    assert(log_refines_term_logs(s.vol_log, ds.term_log)
        && ds.term_leader.contains_key(t) && ds.term_leader[t] == i
        && ds.term_log.contains_key(t) && ds.term_log[t] == s.vol_log
        && is_prefix(s.pers_log, s.vol_log)
        && ds.leader_durable_max.contains_key(t)
        && ds.leader_durable_max[t] >= s.pers_log.len()
        && s.pers_term == t) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
    }
    lemma_log_refines_take(s.vol_log, durable_index as int, ds.term_log);
    assert(is_prefix(s.pers_log, s_.pers_log));
    assert(is_prefix(s_.pers_log, s.vol_log));
    assert(ds_.leader_durable_max[t] >= durable_index);

    assert(ds_.term_log == ds.term_log);
    assert(ds_.term_leader == ds.term_leader);
    assert(ds_.term_quorum == ds.term_quorum);
    assert(ds_.committed == ds.committed);
    assert(ds_.commit_quorums == ds.commit_quorums);
    assert(ds_.voted_hist == ds.voted_hist);
    assert(ds_.vote_cand_log == ds.vote_cand_log);
    assert(ds_.cand_req_log == ds.cand_req_log);
    assert(ds_.term_epoch == ds.term_epoch);
    assert(ds_.next_epoch == ds.next_epoch);
    assert(inv_voted_hist(cfg, ds_)) by { reveal(inv_voted_hist); }
    assert(inv_term_logs(cfg, ds_)) by { reveal(inv_term_logs); }
    assert(inv_net_pkts(cfg, ds_)) by { reveal(inv_net_pkts); }
    assert(inv_cand_req_logs(cfg, ds_)) by { reveal(inv_cand_req_logs); }

    assert(forall|t_c: nat, idx: nat, p: int|
        #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)]
        durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)
        && !durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p)
        ==> t_c == t && p == i && 1 <= idx <= durable_index) by {
        reveal(durably_acked);
    }

    assert(inv_acked_persistence(cfg, ds_)) by {
        reveal(inv_acked_persistence);
        assert forall|t_c: nat, idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)]
            0 <= p < cfg.n && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)
        implies {
            (forall|t_m: nat| t_c < t_m && #[trigger] ds_.term_log.contains_key(t_m) ==>
                term_contains_prefix(ds_.term_log, t_m, t_c, idx))
            ==> (idx <= ds_.nodes[p].pers_log.len()
                && ds_.nodes[p].pers_log.take(idx as int) =~= ds_.term_log[t_c].take(idx as int)
                && idx <= ds_.nodes[p].vol_log.len()
                && ds_.nodes[p].vol_log.take(idx as int) =~= ds_.term_log[t_c].take(idx as int))
        } by {
            if durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p) {
                if p == i {
                    if forall|t_m: nat| t_c < t_m && #[trigger] ds.term_log.contains_key(t_m) ==>
                        term_contains_prefix(ds.term_log, t_m, t_c, idx)
                    {
                        assert(idx <= s.pers_log.len() && s.pers_log.take(idx as int) =~= ds.term_log[t_c].take(idx as int));
                        assert(s_.pers_log.take(idx as int) =~= s.pers_log.take(idx as int));
                    }
                }
            } else {
                assert(t_c == t && p == i && 1 <= idx <= durable_index);
                assert(s_.pers_log == s.vol_log.take(durable_index as int));
                assert(s.vol_log == ds.term_log[t]);
                assert(s_.pers_log.take(idx as int) =~= ds.term_log[t].take(idx as int));
                assert(s.vol_log.take(idx as int) =~= ds.term_log[t].take(idx as int));
            }
        }
    }

    assert(inv_vote_preserves_acked(cfg, ds_)) by {
        reveal(inv_vote_preserves_acked);
        reveal(inv_voted_hist);
        assert forall|v: int, t_hi: nat, t_c: nat, idx: nat|
            #![trigger ds_.vote_cand_log.contains_key((v, t_hi)), durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, v)]
            0 <= v < cfg.n && t_c < t_hi
            && ds_.vote_cand_log.contains_key((v, t_hi))
            && (!ds_.term_log.contains_key(t_hi) || ds_.term_quorum[t_hi].contains(v))
            && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, v)
            && (forall|t_m: nat| t_c < t_m && #[trigger] ds_.term_log.contains_key(t_m)
                && (!ds_.term_epoch.contains_key(t_hi) || ds_.term_epoch[t_m] < ds_.term_epoch[t_hi]) ==>
                    term_contains_prefix(ds_.term_log, t_m, t_c, idx))
        implies log_at_least_as_up_to_date(
            ds_.vote_cand_log[(v, t_hi)].0,
            ds_.vote_cand_log[(v, t_hi)].1,
            t_c,
            idx,
        ) by {
            if !durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, v) {
                assert(t_c == t && v == i);
                assert(s.pers_term == t < t_hi);
                assert(!ds.vote_cand_log.contains_key((i, t_hi)));
            }
        }
    }

    assert(inv_committed(cfg, ds_)) by {
        reveal(inv_committed);
        assert forall|t_c: nat, c_idx: nat| #[trigger] ds_.commit_quorums.contains_key((t_c, c_idx)) implies {
            let q = ds_.commit_quorums[(t_c, c_idx)];
            forall|p: int| #[trigger] q.contains(p) ==> durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, c_idx, p)
        } by {
            let q = ds.commit_quorums[(t_c, c_idx)];
            assert forall|p: int| #[trigger] q.contains(p) implies durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, c_idx, p) by {
                lemma_node_durably_acked_mono_unchanged(ds, ds_, t_c, c_idx, p);
            }
        }
    }

    assert forall|j: int| 0 <= j < cfg.n implies #[trigger] inv_node_basic(cfg, ds_, j) by {
        assert(inv_node_basic(cfg, ds, j));
        reveal(inv_node_basic);
        if j == i {
            if durable_index > 0 {
                assert(s_.pers_log[(durable_index - 1) as int] == s.vol_log[(durable_index - 1) as int]);
                assert(s.vol_log[(durable_index - 1) as int].term <= s.vol_log[(s.vol_log.len() - 1) as int].term);
            }
            assert(log_last_term(s_.pers_log) <= s_.pers_term);
            lemma_pers_matches_vol_eq_tlog(s_.pers_log, ds_.term_log[t]);
            assert forall|k: int| 0 <= k < s_.commit_index && k < s_.pers_log.len()
            implies ds_.committed.contains(((k + 1) as nat, s_.pers_log[k]))
                && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.pers_log[k]) by {
                assert(s_.pers_log[k] == s.vol_log[k]);
            }
            assert forall|m: AbsMsg| #[trigger] s_.pending_hs_sends.contains(m) implies match m {
                AbsMsg::AppendResp { from, to, term: mt, match_idx } =>
                    from == i && mt == s_.vol_term && mt >= 1
                    && ds_.term_leader.contains_key(mt) && ds_.term_leader[mt] == to
                    && ds_.term_log.contains_key(mt)
                    && 1 <= match_idx <= s_.pers_log.len()
                    && match_idx <= s_.vol_log.len()
                    && match_idx <= ds_.term_log[mt].len()
                    && s_.pers_log.take(match_idx as int) =~= ds_.term_log[mt].take(match_idx as int)
                    && s_.vol_log.take(match_idx as int) =~= ds_.term_log[mt].take(match_idx as int),
                _ => true,
            } by {
                match m {
                    AbsMsg::AppendResp { match_idx, .. } => {
                        assert(is_prefix(s.pers_log, s_.pers_log));
                        assert(s_.pers_log.take(match_idx as int) =~= s.pers_log.take(match_idx as int));
                    }
                    _ => {}
                }
            }
            assert forall|t0: nat, v: int| #[trigger] s_.pending_hs_reqs.contains((t0, v))
                && v != -1 && (t0 > s_.pers_term || (t0 == s_.pers_term && s_.pers_voted_for == -1))
            implies staged_vote_fresh(ds_, i, t0, v) by {
                assert forall|t_c: nat, idx: nat|
                    #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, i)]
                    t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, i)
                implies durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, i) by {
                    assert(t_c < t0 <= t);
                }
                lemma_staged_vote_fresh_same_acks(ds, ds_, i, t0, v);
            }
        } else {
            assert forall|t0: nat, v: int| #[trigger] ds_.nodes[j].pending_hs_reqs.contains((t0, v))
                && v != -1 && (t0 > ds_.nodes[j].pers_term || (t0 == ds_.nodes[j].pers_term && ds_.nodes[j].pers_voted_for == -1))
            implies staged_vote_fresh(ds_, j, t0, v) by {
                assert forall|t_c: nat, idx: nat|
                    #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)]
                    t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)
                implies durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, j) by {
                    assert(j != i);
                }
                lemma_staged_vote_fresh_same_acks(ds, ds_, j, t0, v);
            }
            if ds_.nodes[j].role == AbsRole::Candidate {
                let t0 = ds_.nodes[j].vol_term;
                assert(staged_vote_fresh(ds_, j, t0, j)) by {
                    assert forall|t_c: nat, idx: nat|
                        #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)]
                        t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)
                    implies durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, j) by {
                        assert(j != i);
                    }
                    lemma_staged_vote_fresh_same_acks(ds, ds_, j, t0, j);
                }
            }
        }
    }
}

/// Reusable frame helper when node `i` updates its own volatile state (same `pers_term`,
/// `pers_voted_for`, `pers_log`) and adds `new_pkts` containing only `AppendReject` or
/// `AppendResp { from: i, term: ds.nodes[i].pers_term, .. }`.
#[verifier::spinoff_prover]
proof fn lemma_frame_follower_reply(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        ds_.nodes == ds.nodes.update(i, ds_.nodes[i]),
        ds_.nodes[i].pers_term == ds.nodes[i].pers_term,
        ds_.nodes[i].pers_voted_for == ds.nodes[i].pers_voted_for,
        ds_.nodes[i].pers_log == ds.nodes[i].pers_log,
        ds_.net == ds.net.union(new_pkts),
        ds_.committed == ds.committed,
        ds_.term_leader == ds.term_leader,
        ds_.term_quorum == ds.term_quorum,
        ds_.term_log == ds.term_log,
        ds_.leader_durable_max == ds.leader_durable_max,
        ds_.voted_hist == ds.voted_hist,
        ds_.vote_cand_log == ds.vote_cand_log,
        ds_.cand_req_log == ds.cand_req_log,
        ds_.commit_quorums == ds.commit_quorums,
        ds_.term_epoch == ds.term_epoch,
        ds_.next_epoch == ds.next_epoch,
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) && p.msg is AppendResp ==>
            p.src == i && msg_term(p.msg) == ds.nodes[i].pers_term,
    ensures
        inv_voted_hist(cfg, ds_),
        inv_term_logs(cfg, ds_),
        inv_cand_req_logs(cfg, ds_),
        inv_vote_preserves_acked(cfg, ds_),
        inv_committed(cfg, ds_),
        forall|j: int| 0 <= j < cfg.n && j != i ==> #[trigger] inv_node_basic(cfg, ds_, j),
        forall|t_c: nat, a_idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)]
            durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)
            && (p != i || t_c != ds.nodes[i].pers_term)
            ==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, p),
        (forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==> !(p.msg is AppendResp)) ==>
            forall|t_c: nat, a_idx: nat, p: int|
                #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)]
                durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)
                ==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, p),
{
    let s = ds.nodes[i];
    assert(ds.net.subset_of(ds_.net));
    assert(inv_voted_hist(cfg, ds_)) by { reveal(inv_voted_hist); }
    assert(inv_term_logs(cfg, ds_)) by { reveal(inv_term_logs); }
    assert(inv_cand_req_logs(cfg, ds_)) by { reveal(inv_cand_req_logs); }
    assert forall|t_c: nat, a_idx: nat, p: int|
        #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)]
        durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)
        && ((p != i || t_c != s.pers_term) || (forall|q: AbsPkt| #[trigger] new_pkts.contains(q) ==> !(q.msg is AppendResp)))
    implies durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, p) by {
        reveal(durably_acked);
        if !(ds_.term_leader[t_c] == p && ds_.leader_durable_max.contains_key(t_c) && ds_.leader_durable_max[t_c] >= a_idx) {
            let m = choose|m: nat| m >= a_idx && ds_.net.contains(AbsPkt {
                src: p,
                dst: ds_.term_leader[t_c],
                msg: AbsMsg::AppendResp { from: p, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
            });
            let ap = AbsPkt {
                src: p,
                dst: ds_.term_leader[t_c],
                msg: AbsMsg::AppendResp { from: p, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
            };
            assert(!new_pkts.contains(ap));
            assert(ds.net.contains(ap));
        }
    }
    assert(inv_vote_preserves_acked(cfg, ds_)) by {
        reveal(inv_vote_preserves_acked);
        reveal(inv_voted_hist);
        assert forall|v: int, t_hi: nat, t_c: nat, a_idx: nat|
            #![trigger ds_.vote_cand_log.contains_key((v, t_hi)), durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, v)]
            0 <= v < cfg.n && t_c < t_hi
            && ds_.vote_cand_log.contains_key((v, t_hi))
            && (!ds_.term_log.contains_key(t_hi) || ds_.term_quorum[t_hi].contains(v))
            && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, v)
            && (forall|t_m: nat| t_c < t_m && #[trigger] ds_.term_log.contains_key(t_m)
                && (!ds_.term_epoch.contains_key(t_hi) || ds_.term_epoch[t_m] < ds_.term_epoch[t_hi]) ==>
                    term_contains_prefix(ds_.term_log, t_m, t_c, a_idx))
        implies log_at_least_as_up_to_date(
            ds_.vote_cand_log[(v, t_hi)].0,
            ds_.vote_cand_log[(v, t_hi)].1,
            t_c,
            a_idx,
        ) by {
            if v == i && t_c == s.pers_term {
                assert(s.pers_term < t_hi);
                assert(!ds.vote_cand_log.contains_key((i, t_hi)));
            }
        }
    }
    assert(inv_committed(cfg, ds_)) by {
        reveal(inv_committed);
        assert forall|t_c: nat, c_idx: nat| #[trigger] ds_.commit_quorums.contains_key((t_c, c_idx)) implies {
            let q = ds_.commit_quorums[(t_c, c_idx)];
            forall|p: int| #[trigger] q.contains(p) ==> durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, c_idx, p)
        } by {
            let q = ds.commit_quorums[(t_c, c_idx)];
            assert forall|p: int| #[trigger] q.contains(p) implies durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, c_idx, p) by {
                lemma_node_durably_acked_mono_unchanged(ds, ds_, t_c, c_idx, p);
            }
        }
    }
    assert forall|j: int| 0 <= j < cfg.n && j != i implies #[trigger] inv_node_basic(cfg, ds_, j) by {
        assert(inv_node_basic(cfg, ds, j));
        reveal(inv_node_basic);
        assert forall|t0: nat, v: int| #[trigger] ds_.nodes[j].pending_hs_reqs.contains((t0, v))
            && v != -1 && (t0 > ds_.nodes[j].pers_term || (t0 == ds_.nodes[j].pers_term && ds_.nodes[j].pers_voted_for == -1))
        implies staged_vote_fresh(ds_, j, t0, v) by {
            assert forall|t_c: nat, a_idx: nat|
                #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, j)]
                t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, j)
            implies durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, j) by {
                assert(j != i);
            }
            lemma_staged_vote_fresh_same_acks(ds, ds_, j, t0, v);
        }
        if ds_.nodes[j].role == AbsRole::Candidate {
            let t0 = ds_.nodes[j].vol_term;
            assert(staged_vote_fresh(ds_, j, t0, j)) by {
                assert forall|t_c: nat, a_idx: nat|
                    #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, j)]
                    t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, j)
                implies durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, j) by {
                    assert(j != i);
                }
                lemma_staged_vote_fresh_same_acks(ds, ds_, j, t0, j);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_recv_append_req_prev_ok_acked(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    term: nat,
    prev_idx: nat,
    entry: AbsEntry,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        term >= ds.nodes[i].vol_term,
        ds.term_log.contains_key(term),
        prev_idx + 1 <= ds.term_log[term].len(),
        ds.term_log[term][prev_idx as int] == entry,
        ds_.net == ds.net,
        ds_.term_leader == ds.term_leader,
        ds_.term_log == ds.term_log,
        ds_.term_quorum == ds.term_quorum,
        ds_.leader_durable_max == ds.leader_durable_max,
        ds_.nodes == ds.nodes.update(i, ds_.nodes[i]),
        ds_.nodes[i].pers_term == ds.nodes[i].pers_term,
        ds_.nodes[i].pers_log == ds.nodes[i].pers_log,
        ds_.nodes[i].vol_term == term,
        ({
            let s = ds.nodes[i];
            let became_f = term > s.vol_term || s.role != AbsRole::Follower;
            let base_log = if became_f { s.pers_log } else { s.vol_log };
            let idx = prev_idx + 1;
            let already_matches = idx <= base_log.len() && base_log[(idx - 1) as int].term == entry.term;
            &&& (already_matches ==> ds_.nodes[i].vol_log == base_log)
            &&& (!already_matches ==> ds_.nodes[i].vol_log == ds.term_log[term].take(idx as int))
        }),
    ensures
        inv_acked_persistence(cfg, ds_),
{
    let s = ds.nodes[i];
    let became_f = term > s.vol_term || s.role != AbsRole::Follower;
    let base_log = if became_f { s.pers_log } else { s.vol_log };
    let tlog = ds.term_log[term];
    let idx = prev_idx + 1;
    let already_matches = idx <= base_log.len() && base_log[(idx - 1) as int].term == entry.term;
    let new_log = ds_.nodes[i].vol_log;
    assert(s.pers_term <= s.vol_term <= term) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
    }
    reveal(inv_acked_persistence);
    assert forall|t_c: nat, a_idx: nat, p: int|
        #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)]
        0 <= p < cfg.n && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)
        && (forall|t_m: nat| t_c < t_m && #[trigger] ds_.term_log.contains_key(t_m) ==>
            term_contains_prefix(ds_.term_log, t_m, t_c, a_idx))
    implies a_idx <= ds_.nodes[p].pers_log.len()
        && ds_.nodes[p].pers_log.take(a_idx as int) =~= ds_.term_log[t_c].take(a_idx as int)
        && a_idx <= ds_.nodes[p].vol_log.len()
        && ds_.nodes[p].vol_log.take(a_idx as int) =~= ds_.term_log[t_c].take(a_idx as int) by {
        if p == i {
            assert(a_idx <= base_log.len()
                && base_log.take(a_idx as int) =~= ds.term_log[t_c].take(a_idx as int));
            if !already_matches {
                assert(ds.nodes[i].pers_term >= t_c) by {
                    reveal(inv_term_logs);
                    reveal(inv_net_pkts);
                    reveal(durably_acked);
                    if ds.term_leader[t_c] == i && ds.leader_durable_max[t_c] >= a_idx {
                        assert(ds.nodes[i].pers_term >= t_c);
                    } else {
                        let m = choose|m: nat| m >= a_idx && ds.net.contains(AbsPkt {
                            src: i,
                            dst: ds.term_leader[t_c],
                            msg: AbsMsg::AppendResp { from: i, to: ds.term_leader[t_c], term: t_c, match_idx: m },
                        });
                        assert(ds.nodes[i].pers_term >= t_c);
                    }
                }
                assert(term >= t_c);
                assert(a_idx <= tlog.len() && tlog.take(a_idx as int) =~= ds.term_log[t_c].take(a_idx as int)) by {
                    if term == t_c {
                        lemma_durably_acked_has_term(ds, t_c, a_idx, i);
                        assert(tlog == ds.term_log[t_c]);
                    } else {
                        assert(t_c < term);
                        assert(term_contains_prefix(ds.term_log, term, t_c, a_idx));
                    }
                }
                if idx <= a_idx {
                    assert(base_log.take(a_idx as int)[(idx - 1) as int] == ds.term_log[t_c].take(a_idx as int)[(idx - 1) as int]);
                    assert(tlog.take(a_idx as int)[(idx - 1) as int] == ds.term_log[t_c].take(a_idx as int)[(idx - 1) as int]);
                    assert(base_log[(idx - 1) as int] == ds.term_log[t_c][(idx - 1) as int]);
                    assert(tlog[(idx - 1) as int] == ds.term_log[t_c][(idx - 1) as int]);
                    assert(base_log[(idx - 1) as int].term == entry.term);
                    assert(already_matches);
                }
                assert(idx > a_idx);
                assert(new_log == tlog.take(idx as int));
                assert(new_log.take(a_idx as int) =~= tlog.take(a_idx as int));
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_recv_append_req_prev_ok_pending(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    from: int,
    term: nat,
    prev_idx: nat,
    prev_term: nat,
    entry: AbsEntry,
    leader_commit: nat,
    sent: Seq<AbsMsg>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        term >= ds.nodes[i].vol_term,
        term >= 1,
        ds.term_leader.contains_key(term),
        ds.term_leader[term] == from,
        ds.term_log.contains_key(term),
        prev_idx + 1 <= ds.term_log[term].len(),
        ds.term_log[term][prev_idx as int] == entry,
        prev_idx == 0 || ds.term_log[term][(prev_idx - 1) as int].term == prev_term,
        unanime_action_holds(
            UnanimeLabel::RecvAppendReq { from, term, prev_idx, prev_term, entry, leader_commit, fast_durable: false, window_full: false },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        ds_.nodes == ds.nodes.update(i, s_),
        ds_.net == ds.net,
        ds_.term_leader == ds.term_leader,
        ds_.term_log == ds.term_log,
        ds_.cand_req_log == ds.cand_req_log,
        ({
            let s = ds.nodes[i];
            let became_f = term > s.vol_term || s.role != AbsRole::Follower;
            let base_log = if became_f { s.pers_log } else { s.vol_log };
            prev_idx == 0 || (prev_idx <= base_log.len() && base_log[(prev_idx - 1) as int].term == prev_term)
        }),
        s_.vol_log.take((prev_idx + 1) as int) =~= ds.term_log[term].take((prev_idx + 1) as int),
    ensures
        forall|m: AbsMsg| #[trigger] s_.pending_hs_sends.contains(m) ==> match m {
            AbsMsg::VoteReq { from: rf, term: mt, last_log_term, last_log_idx } =>
                rf == i && mt == s_.vol_term && mt >= 1 && s_.vol_voted_for == i
                && ds_.cand_req_log.contains_key((i, mt))
                && last_log_term == log_last_term(ds_.cand_req_log[(i, mt)])
                && last_log_idx == log_last_idx(ds_.cand_req_log[(i, mt)]),
            AbsMsg::VoteResp { from: rf, to, term: mt, granted } =>
                rf == i && 0 <= to < cfg.n && mt == s_.vol_term
                && (granted ==> s_.vol_voted_for == to && mt >= 1
                    && ds_.nodes[to].pers_term >= mt
                    && ds_.cand_req_log.contains_key((to, mt))),
            AbsMsg::AppendResp { from: rf, to, term: mt, match_idx } =>
                rf == i && mt == s_.vol_term && mt >= 1
                && ds_.term_leader.contains_key(mt) && ds_.term_leader[mt] == to
                && ds_.term_log.contains_key(mt)
                && 1 <= match_idx <= s_.pers_log.len()
                && match_idx <= s_.vol_log.len()
                && match_idx <= ds_.term_log[mt].len()
                && s_.pers_log.take(match_idx as int) =~= ds_.term_log[mt].take(match_idx as int)
                && s_.vol_log.take(match_idx as int) =~= ds_.term_log[mt].take(match_idx as int),
            AbsMsg::AppendReject { from: rf, to, term: mt } =>
                rf == i && 0 <= to < cfg.n && mt == s_.vol_term,
            _ => false,
        },
        forall|m: AbsMsg| #[trigger] s_.pending_wal_sends.contains(m) ==> match m {
            AbsMsg::AppendResp { from: rf, to, term: mt, match_idx } =>
                rf == i && mt == s_.vol_term && mt >= 1
                && ds_.term_leader.contains_key(mt) && ds_.term_leader[mt] == to
                && ds_.term_log.contains_key(mt)
                && 1 <= match_idx <= s_.vol_log.len()
                && match_idx <= ds_.term_log[mt].len()
                && s_.vol_log.take(match_idx as int) =~= ds_.term_log[mt].take(match_idx as int),
            _ => false,
        },
{
    let s = ds.nodes[i];
    let term_changed = term > s.vol_term;
    let became_f = term_changed || s.role != AbsRole::Follower;
    let base_log = if became_f { s.pers_log } else { s.vol_log };
    let tlog = ds.term_log[term];
    let idx = prev_idx + 1;
    let already_matches = idx <= base_log.len() && base_log[(idx - 1) as int].term == entry.term;
    let new_log = s_.vol_log;
    assert(inv_node_basic(cfg, ds, i));
    reveal(inv_node_basic);
    assert(became_f == term_changed) by {
        if !term_changed && s.role != AbsRole::Follower {
            reveal(inv_term_logs);
            assert(((term - 1) as int) % 7 == from);
            assert(((term - 1) as int) % 7 == i);
            assert(false);
        }
    }
    assert forall|m: AbsMsg| #[trigger] s_.pending_hs_sends.contains(m) implies match m {
        AbsMsg::VoteReq { from: rf, term: mt, last_log_term, last_log_idx } =>
            rf == i && mt == s_.vol_term && mt >= 1 && s_.vol_voted_for == i
            && ds_.cand_req_log.contains_key((i, mt))
            && last_log_term == log_last_term(ds_.cand_req_log[(i, mt)])
            && last_log_idx == log_last_idx(ds_.cand_req_log[(i, mt)]),
        AbsMsg::VoteResp { from: rf, to, term: mt, granted } =>
            rf == i && 0 <= to < cfg.n && mt == s_.vol_term
            && (granted ==> s_.vol_voted_for == to && mt >= 1
                && ds_.nodes[to].pers_term >= mt
                && ds_.cand_req_log.contains_key((to, mt))),
        AbsMsg::AppendResp { from: rf, to, term: mt, match_idx } =>
            rf == i && mt == s_.vol_term && mt >= 1
            && ds_.term_leader.contains_key(mt) && ds_.term_leader[mt] == to
            && ds_.term_log.contains_key(mt)
            && 1 <= match_idx <= s_.pers_log.len()
            && match_idx <= new_log.len()
            && match_idx <= ds_.term_log[mt].len()
            && s_.pers_log.take(match_idx as int) =~= ds_.term_log[mt].take(match_idx as int)
            && new_log.take(match_idx as int) =~= ds_.term_log[mt].take(match_idx as int),
        AbsMsg::AppendReject { from: rf, to, term: mt } =>
            rf == i && 0 <= to < cfg.n && mt == s_.vol_term,
        _ => false,
    } by {
        match m {
            AbsMsg::AppendResp { term: mt, match_idx, .. } => {
                if !term_changed && !already_matches {
                    assert(mt == term);
                    if match_idx >= idx {
                        assert(s.vol_log.take(match_idx as int)[(idx - 1) as int] == tlog.take(match_idx as int)[(idx - 1) as int]);
                        assert(s.vol_log[(idx - 1) as int] == entry);
                        assert(already_matches);
                    }
                    assert(match_idx <= prev_idx);
                    assert(new_log.take(match_idx as int) =~= s.vol_log.take(match_idx as int));
                }
            }
            _ => {}
        }
    }
    assert forall|m: AbsMsg| #[trigger] s_.pending_wal_sends.contains(m) implies match m {
        AbsMsg::AppendResp { from: rf, to, term: mt, match_idx } =>
            rf == i && mt == s_.vol_term && mt >= 1
            && ds_.term_leader.contains_key(mt) && ds_.term_leader[mt] == to
            && ds_.term_log.contains_key(mt)
            && 1 <= match_idx <= new_log.len()
            && match_idx <= ds_.term_log[mt].len()
            && new_log.take(match_idx as int) =~= ds_.term_log[mt].take(match_idx as int),
        _ => false,
    } by {
        match m {
            AbsMsg::AppendResp { term: mt, match_idx, .. } => {
                if !term_changed && !already_matches && s.pending_wal_sends.contains(m) {
                    assert(mt == term);
                    if match_idx >= idx {
                        assert(s.vol_log.take(match_idx as int)[(idx - 1) as int] == tlog.take(match_idx as int)[(idx - 1) as int]);
                        assert(s.vol_log[(idx - 1) as int] == entry);
                        assert(already_matches);
                    }
                    assert(match_idx <= prev_idx);
                    assert(new_log.take(match_idx as int) =~= s.vol_log.take(match_idx as int));
                }
            }
            _ => {}
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_recv_append_req_prev_ok_staged(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    from: int,
    term: nat,
    prev_idx: nat,
    prev_term: nat,
    entry: AbsEntry,
    leader_commit: nat,
    sent: Seq<AbsMsg>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        term >= ds.nodes[i].vol_term,
        term >= 1,
        ds.term_leader.contains_key(term),
        ds.term_leader[term] == from,
        ds.term_log.contains_key(term),
        prev_idx + 1 <= ds.term_log[term].len(),
        ds.term_log[term][prev_idx as int] == entry,
        prev_idx == 0 || ds.term_log[term][(prev_idx - 1) as int].term == prev_term,
        forall|j: int| 0 <= j < leader_commit && j < ds.term_log[term].len() ==>
            ds.committed.contains(((j + 1) as nat, ds.term_log[term][j]))
            && committed_at_or_before(ds.commit_quorums, ds.term_log, term, (j + 1) as nat, ds.term_log[term][j]),
        unanime_action_holds(
            UnanimeLabel::RecvAppendReq { from, term, prev_idx, prev_term, entry, leader_commit, fast_durable: false, window_full: false },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        ds_.nodes == ds.nodes.update(i, s_),
        ds_.term_log == ds.term_log,
        ds_.committed == ds.committed,
        ds_.commit_quorums == ds.commit_quorums,
        ({
            let s = ds.nodes[i];
            let became_f = term > s.vol_term || s.role != AbsRole::Follower;
            let base_log = if became_f { s.pers_log } else { s.vol_log };
            prev_idx == 0 || (prev_idx <= base_log.len() && base_log[(prev_idx - 1) as int].term == prev_term)
        }),
        s_.vol_log.take((prev_idx + 1) as int) =~= ds.term_log[term].take((prev_idx + 1) as int),
    ensures
        s_.staged_leader_commit > 0 ==> committed_idx_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, s_.staged_leader_commit),
        forall|j: int| 0 <= j < s_.staged_leader_commit && j < s_.vol_log.len() ==>
            ds_.committed.contains(((j + 1) as nat, s_.vol_log[j]))
            && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (j + 1) as nat, s_.vol_log[j]),
{
    let s = ds.nodes[i];
    let term_changed = term > s.vol_term;
    let became_f = term_changed || s.role != AbsRole::Follower;
    let base_log = if became_f { s.pers_log } else { s.vol_log };
    let tlog = ds.term_log[term];
    let idx = prev_idx + 1;
    let already_matches = idx <= base_log.len() && base_log[(idx - 1) as int].term == entry.term;
    let new_log = s_.vol_log;
    assert(inv_node_basic(cfg, ds, i));
    reveal(inv_node_basic);
    if s_.staged_leader_commit > 0 {
        if s_.staged_leader_commit <= idx && s_.staged_leader_commit <= leader_commit {
            lemma_committed_idx_from_entry(
                ds_.commit_quorums, ds_.term_log, term, s_.staged_leader_commit, tlog[(s_.staged_leader_commit - 1) as int],
            );
        } else if became_f {
            assert(s_.staged_leader_commit == s.commit_index);
            lemma_committed_idx_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                s.vol_term, s_.vol_term, s_.staged_leader_commit,
            );
        } else {
            assert(s_.staged_leader_commit == s.staged_leader_commit);
            lemma_committed_idx_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                s.vol_term, s_.vol_term, s_.staged_leader_commit,
            );
        }
    }
    assert forall|j: int| 0 <= j < s_.staged_leader_commit && j < new_log.len() implies
        ds_.committed.contains(((j + 1) as nat, new_log[j]))
        && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (j + 1) as nat, new_log[j]) by {
        if j < idx && j < leader_commit {
            assert(new_log.take(idx as int)[j] == tlog.take(idx as int)[j]);
            assert(new_log[j] == tlog[j]);
            assert(ds.committed.contains(((j + 1) as nat, tlog[j])));
        } else if j < base_log.len() && (already_matches || j < prev_idx) {
            assert(new_log[j] == base_log[j]);
            lemma_committed_at_or_before_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                s.vol_term, s_.vol_term, (j + 1) as nat, base_log[j],
            );
        } else {
            assert(j < idx);
            assert(new_log.take(idx as int)[j] == tlog.take(idx as int)[j]);
            assert(new_log[j] == tlog[j]);
            if became_f {
                lemma_committed_idx_le(ds.commit_quorums, ds.term_log, s.vol_term, s.commit_index, (j + 1) as nat);
            } else {
                lemma_committed_idx_le(ds.commit_quorums, ds.term_log, s.vol_term, s.staged_leader_commit, (j + 1) as nat);
            }
            lemma_committed_idx_matches_term_log(cfg, ds, s.vol_term, term, (j + 1) as nat);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_recv_append_req_prev_ok_commit(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    from: int,
    term: nat,
    prev_idx: nat,
    prev_term: nat,
    entry: AbsEntry,
    leader_commit: nat,
    sent: Seq<AbsMsg>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        term >= ds.nodes[i].vol_term,
        term >= 1,
        ds.term_leader.contains_key(term),
        ds.term_leader[term] == from,
        ds.term_log.contains_key(term),
        prev_idx + 1 <= ds.term_log[term].len(),
        ds.term_log[term][prev_idx as int] == entry,
        prev_idx == 0 || ds.term_log[term][(prev_idx - 1) as int].term == prev_term,
        forall|j: int| 0 <= j < leader_commit && j < ds.term_log[term].len() ==>
            ds.committed.contains(((j + 1) as nat, ds.term_log[term][j]))
            && committed_at_or_before(ds.commit_quorums, ds.term_log, term, (j + 1) as nat, ds.term_log[term][j]),
        unanime_action_holds(
            UnanimeLabel::RecvAppendReq { from, term, prev_idx, prev_term, entry, leader_commit, fast_durable: false, window_full: false },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        ds_.nodes == ds.nodes.update(i, s_),
        ds_.term_log == ds.term_log,
        ds_.committed == ds.committed,
        ds_.commit_quorums == ds.commit_quorums,
        ({
            let s = ds.nodes[i];
            let became_f = term > s.vol_term || s.role != AbsRole::Follower;
            let base_log = if became_f { s.pers_log } else { s.vol_log };
            prev_idx == 0 || (prev_idx <= base_log.len() && base_log[(prev_idx - 1) as int].term == prev_term)
        }),
        s_.vol_log.take((prev_idx + 1) as int) =~= ds.term_log[term].take((prev_idx + 1) as int),
    ensures
        s_.commit_index > 0 ==> committed_idx_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, s_.commit_index),
        forall|j: int| 0 <= j < s_.commit_index && j < s_.vol_log.len() ==>
            ds_.committed.contains(((j + 1) as nat, s_.vol_log[j]))
            && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (j + 1) as nat, s_.vol_log[j]),
        forall|j: int| 0 <= j < s_.commit_index && j < s_.pers_log.len() ==>
            ds_.committed.contains(((j + 1) as nat, s_.pers_log[j]))
            && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (j + 1) as nat, s_.pers_log[j]),
{
    let s = ds.nodes[i];
    let term_changed = term > s.vol_term;
    let became_f = term_changed || s.role != AbsRole::Follower;
    let base_log = if became_f { s.pers_log } else { s.vol_log };
    let tlog = ds.term_log[term];
    let idx = prev_idx + 1;
    let already_matches = idx <= base_log.len() && base_log[(idx - 1) as int].term == entry.term;
    let new_log = s_.vol_log;
    let prev_durable = prev_idx <= s.pers_log.len()
        && (prev_idx == 0 || s.pers_log[(prev_idx - 1) as int].term == prev_term);
    assert(inv_node_basic(cfg, ds, i));
    reveal(inv_node_basic);
    assert(prev_durable ==> s.pers_log.take(prev_idx as int) =~= tlog.take(prev_idx as int)) by {
        if prev_durable && prev_idx > 0 {
            let p_j = (prev_idx - 1) as int;
            assert(s.pers_log[p_j].term == prev_term);
            assert(tlog[p_j].term == prev_term);
            assert(s.pers_log.take(p_j + 1) =~= ds.term_log[prev_term].take(p_j + 1));
            assert(tlog.take(p_j + 1) =~= ds.term_log[prev_term].take(p_j + 1));
        }
    }
    if s_.commit_index > 0 {
        if s_.commit_index <= s.commit_index {
            lemma_committed_idx_le(ds.commit_quorums, ds.term_log, s.vol_term, s.commit_index, s_.commit_index);
            lemma_committed_idx_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                s.vol_term, s_.vol_term, s_.commit_index,
            );
        } else {
            assert(prev_durable && s_.commit_index <= leader_commit && s_.commit_index <= prev_idx);
            lemma_committed_idx_from_entry(
                ds_.commit_quorums, ds_.term_log, term, s_.commit_index, tlog[(s_.commit_index - 1) as int],
            );
        }
    }
    assert forall|j: int| 0 <= j < s_.commit_index && j < new_log.len() implies
        ds_.committed.contains(((j + 1) as nat, new_log[j]))
        && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (j + 1) as nat, new_log[j]) by {
        if j < s.commit_index {
            if j < base_log.len() && (already_matches || j < prev_idx) {
                assert(new_log[j] == base_log[j]);
                lemma_committed_at_or_before_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    s.vol_term, s_.vol_term, (j + 1) as nat, base_log[j],
                );
            } else {
                assert(j < idx);
                assert(new_log.take(idx as int)[j] == tlog.take(idx as int)[j]);
                assert(new_log[j] == tlog[j]);
                lemma_committed_idx_le(ds.commit_quorums, ds.term_log, s.vol_term, s.commit_index, (j + 1) as nat);
                lemma_committed_idx_matches_term_log(cfg, ds, s.vol_term, term, (j + 1) as nat);
            }
        } else {
            assert(prev_durable && j < leader_commit && j < prev_idx);
            assert(new_log.take(idx as int)[j] == tlog.take(idx as int)[j]);
            assert(new_log[j] == tlog[j]);
        }
    }
    assert forall|j: int| 0 <= j < s_.commit_index && j < s_.pers_log.len() implies
        ds_.committed.contains(((j + 1) as nat, s_.pers_log[j]))
        && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (j + 1) as nat, s_.pers_log[j]) by {
        if j < s.commit_index {
            lemma_committed_at_or_before_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                s.vol_term, s_.vol_term, (j + 1) as nat, s.pers_log[j],
            );
        } else {
            assert(prev_durable && j < leader_commit && j < prev_idx);
            assert(s.pers_log.take(prev_idx as int)[j] == tlog.take(prev_idx as int)[j]);
            assert(s_.pers_log[j] == tlog[j]);
        }
    }
}

/// Pure sequence lemma for `pers_matches_vol_in_term` preservation across a single-entry
/// follower `AppendReq` append/truncate step (zero protocol-invariant quantifiers in scope).
#[verifier::spinoff_prover]
proof fn lemma_pers_matches_vol_append_step(
    pers_log: Seq<AbsEntry>,
    base_log: Seq<AbsEntry>,
    new_log: Seq<AbsEntry>,
    tlog: Seq<AbsEntry>,
    prev_idx: nat,
    entry: AbsEntry,
)
    requires
        pers_matches_vol_in_term(pers_log, base_log, tlog),
        prev_idx + 1 <= tlog.len(),
        tlog[prev_idx as int] == entry,
        ({
            let idx = prev_idx + 1;
            let already_matches = idx <= base_log.len() && base_log[(idx - 1) as int].term == entry.term;
            if already_matches {
                new_log == base_log
            } else {
                prev_idx <= base_log.len() && new_log == base_log.take(prev_idx as int).push(entry)
            }
        }),
    ensures
        pers_matches_vol_in_term(pers_log, new_log, tlog),
{
    let idx = prev_idx + 1;
    let already_matches = idx <= base_log.len() && base_log[(idx - 1) as int].term == entry.term;
    reveal(pers_matches_vol_in_term);
    assert forall|k: nat| 1 <= k <= pers_log.len() && k <= tlog.len()
        && (#[trigger] pers_log.take(k as int)) =~= tlog.take(k as int)
    implies k <= new_log.len() && new_log.take(k as int) =~= tlog.take(k as int) by {
        assert(k <= base_log.len() && base_log.take(k as int) =~= tlog.take(k as int));
        if !already_matches {
            if idx <= k {
                assert(base_log.take(k as int)[(idx - 1) as int] == tlog.take(k as int)[(idx - 1) as int]);
                assert(base_log[(idx - 1) as int] == entry);
                assert(already_matches);
            }
            assert(k <= prev_idx);
            assert(new_log.take(k as int) =~= base_log.take(k as int));
            assert(new_log.take(k as int) =~= tlog.take(k as int));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_recv_append_req_prev_ok_node(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    from: int,
    term: nat,
    prev_idx: nat,
    prev_term: nat,
    entry: AbsEntry,
    leader_commit: nat,
    fast_durable: bool,
    window_full: bool,
    sent: Seq<AbsMsg>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        term >= ds.nodes[i].vol_term,
        term >= 1,
        ds.term_leader.contains_key(term),
        ds.term_leader[term] == from,
        ds.term_log.contains_key(term),
        prev_idx + 1 <= ds.term_log[term].len(),
        ds.term_log[term][prev_idx as int] == entry,
        prev_idx == 0 || ds.term_log[term][(prev_idx - 1) as int].term == prev_term,
        !window_full,
        !fast_durable,
        forall|j: int| 0 <= j < leader_commit && j < ds.term_log[term].len() ==>
            ds.committed.contains(((j + 1) as nat, ds.term_log[term][j]))
            && committed_at_or_before(ds.commit_quorums, ds.term_log, term, (j + 1) as nat, ds.term_log[term][j]),
        unanime_action_holds(
            UnanimeLabel::RecvAppendReq { from, term, prev_idx, prev_term, entry, leader_commit, fast_durable: false, window_full: false },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        ds_.nodes == ds.nodes.update(i, s_),
        ds_.net == ds.net,
        ds_.term_leader == ds.term_leader,
        ds_.term_log == ds.term_log,
        ds_.term_quorum == ds.term_quorum,
        ds_.leader_durable_max == ds.leader_durable_max,
        ds_.voted_hist == ds.voted_hist,
        ds_.vote_cand_log == ds.vote_cand_log,
        ds_.cand_req_log == ds.cand_req_log,
        ds_.committed == ds.committed,
        ds_.commit_quorums == ds.commit_quorums,
        ds_.term_epoch == ds.term_epoch,
        ds_.next_epoch == ds.next_epoch,
        ({
            let s = ds.nodes[i];
            let became_f = term > s.vol_term || s.role != AbsRole::Follower;
            let base_log = if became_f { s.pers_log } else { s.vol_log };
            prev_idx == 0 || (prev_idx <= base_log.len() && base_log[(prev_idx - 1) as int].term == prev_term)
        }),
        s_.vol_log.take((prev_idx + 1) as int) =~= ds.term_log[term].take((prev_idx + 1) as int),
        log_refines_term_logs(s_.vol_log, ds.term_log),
        log_last_term(s_.vol_log) <= term,
    ensures
        inv_node_basic(cfg, ds_, i),
{
    lemma_recv_append_req_prev_ok_commit(
        cfg, ds, ds_, i, s_, from, term, prev_idx, prev_term, entry, leader_commit, sent,
    );
    lemma_recv_append_req_prev_ok_staged(
        cfg, ds, ds_, i, s_, from, term, prev_idx, prev_term, entry, leader_commit, sent,
    );
    lemma_recv_append_req_prev_ok_pending(
        cfg, ds, ds_, i, s_, from, term, prev_idx, prev_term, entry, leader_commit, sent,
    );
    let s = ds.nodes[i];
    let term_changed = term > s.vol_term;
    let became_f = term_changed || s.role != AbsRole::Follower;
    let base_log = if became_f { s.pers_log } else { s.vol_log };
    let tlog = ds.term_log[term];
    assert(inv_node_basic(cfg, ds, i));
    reveal(inv_node_basic);
    if became_f {
        lemma_pers_matches_vol_refl(s.pers_log, tlog);
    } else {
        assert(term == s.vol_term && base_log == s.vol_log);
    }
    lemma_pers_matches_vol_append_step(s.pers_log, base_log, s_.vol_log, tlog, prev_idx, entry);
    if !term_changed && s.pers_term < term && s.vol_voted_for != -1 {
        assert(s.pending_hs_reqs.contains((term, s.vol_voted_for)));
    }
    assert forall|t0: nat, v: int| #[trigger] s_.pending_hs_reqs.contains((t0, v)) implies {
        &&& t0 <= s_.vol_term
        &&& (v == -1 || (0 <= v < cfg.n))
        &&& (t0 == s_.vol_term && v != -1 ==> s_.vol_voted_for == v)
        &&& (v != -1 && (t0 > s_.pers_term || (t0 == s_.pers_term && s_.pers_voted_for == -1)) ==>
            staged_vote_fresh(ds_, i, t0, v)
            && (v != i ==> ds_.nodes[v].pers_term >= t0)
            && (ds_.voted_hist.contains_key((i, t0)) ==> ds_.voted_hist[(i, t0)] == v)
            && (forall|v2: int| s_.pending_hs_reqs.contains((t0, v2)) && v2 != -1 ==> v2 == v))
    } by {
        if v != -1 {
            assert(s.pending_hs_reqs.contains((t0, v)));
            if t0 > s_.pers_term || (t0 == s_.pers_term && s_.pers_voted_for == -1) {
                lemma_staged_vote_fresh_same_acks(ds, ds_, i, t0, v);
                assert forall|v2: int| s_.pending_hs_reqs.contains((t0, v2)) && v2 != -1 implies v2 == v by {
                    assert(s.pending_hs_reqs.contains((t0, v2)));
                }
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_recv_append_req_fast_durable(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    from: int,
    term: nat,
    prev_idx: nat,
    prev_term: nat,
    entry: AbsEntry,
    leader_commit: nat,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        term >= ds.nodes[i].vol_term,
        term >= 1,
        ds.term_leader.contains_key(term),
        ds.term_leader[term] == from,
        ds.term_log.contains_key(term),
        prev_idx + 1 <= ds.term_log[term].len(),
        ds.term_log[term][prev_idx as int] == entry,
        prev_idx == 0 || ds.term_log[term][(prev_idx - 1) as int].term == prev_term,
        forall|j: int| 0 <= j < leader_commit && j < ds.term_log[term].len() ==>
            ds.committed.contains(((j + 1) as nat, ds.term_log[term][j]))
            && committed_at_or_before(ds.commit_quorums, ds.term_log, term, (j + 1) as nat, ds.term_log[term][j]),
        term == ds.nodes[i].vol_term ==> ds.nodes[i].role == AbsRole::Follower,
        ({
            let s = ds.nodes[i];
            let base_log = if term > s.vol_term { s.pers_log } else { s.vol_log };
            prev_idx == 0 || (prev_idx <= base_log.len() && base_log[(prev_idx - 1) as int].term == prev_term)
        }),
        unanime_action_holds(
            UnanimeLabel::RecvAppendReq { from, term, prev_idx, prev_term, entry, leader_commit, fast_durable: true, window_full: false },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            p.src == i && 0 <= p.dst < cfg.n && msg_dst_matches(p.dst, p.msg)
            && (exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg)
            && p.dst == from,
        ds_ == unanime_dstep_raw(
            cfg,
            ds,
            i,
            s_,
            UnanimeLabel::RecvAppendReq { from, term, prev_idx, prev_term, entry, leader_commit, fast_durable: true, window_full: false },
            new_pkts,
        ),
    ensures
        unanime_dinv(cfg, ds_),
{
    let s = ds.nodes[i];
    let term_changed = term > s.vol_term;
    let became_f = term_changed || s.role != AbsRole::Follower;
    let base_log = if became_f { s.pers_log } else { s.vol_log };
    let hs_needed = term_changed || s.pers_term < term;
    let tlog = ds.term_log[term];
    let idx = prev_idx + 1;
    assert(log_refines_term_logs(tlog, ds.term_log) && log_last_term(tlog) <= term) by {
        reveal(inv_term_logs);
    }
    assert(log_refines_term_logs(base_log, ds.term_log)
        && log_refines_term_logs(s.pers_log, ds.term_log)
        && s.pers_term <= s.vol_term && log_last_term(base_log) <= s.vol_term) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
    }
    assert(base_log.take(idx as int) =~= tlog.take(idx as int)) by {
        assert(base_log[(idx - 1) as int].term == entry.term);
        assert(tlog[(idx - 1) as int].term == entry.term);
        assert(base_log.take(idx as int) =~= ds.term_log[entry.term].take(idx as int));
        assert(tlog.take(idx as int) =~= ds.term_log[entry.term].take(idx as int));
    }
    assert(s.pers_log.take(idx as int) =~= tlog.take(idx as int)) by {
        assert(s.pers_log[(idx - 1) as int].term == entry.term);
        assert(tlog[(idx - 1) as int].term == entry.term);
        assert(s.pers_log.take(idx as int) =~= ds.term_log[entry.term].take(idx as int));
        assert(tlog.take(idx as int) =~= ds.term_log[entry.term].take(idx as int));
    }
    assert forall|p: AbsPkt| #[trigger] new_pkts.contains(p) && p.msg is AppendResp
    implies p.src == i && msg_term(p.msg) == s.pers_term by {
        let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == p.msg;
        assert(!hs_needed);
        assert(s.pers_term == term);
        assert(sent == seq![AbsMsg::AppendResp { from: i, to: from, term, match_idx: idx }]);
    }
    lemma_frame_follower_reply(cfg, ds, ds_, i, new_pkts);
    assert(inv_net_pkts(cfg, ds_)) by {
        reveal(inv_net_pkts);
        assert forall|p: AbsPkt| #[trigger] new_pkts.contains(p) implies
            p.msg == (AbsMsg::AppendResp { from: i, to: from, term, match_idx: idx })
            && !hs_needed && s.pers_term == term by {
            let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == p.msg;
            assert(!hs_needed);
        }
    }
    assert(inv_acked_persistence(cfg, ds_)) by {
        reveal(inv_acked_persistence);
        assert forall|t_c: nat, a_idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)]
            0 <= p < cfg.n && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)
            && (forall|t_m: nat| t_c < t_m && #[trigger] ds_.term_log.contains_key(t_m) ==>
                term_contains_prefix(ds_.term_log, t_m, t_c, a_idx))
        implies a_idx <= ds_.nodes[p].pers_log.len()
            && ds_.nodes[p].pers_log.take(a_idx as int) =~= ds_.term_log[t_c].take(a_idx as int)
            && a_idx <= ds_.nodes[p].vol_log.len()
            && ds_.nodes[p].vol_log.take(a_idx as int) =~= ds_.term_log[t_c].take(a_idx as int) by {
            if !durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, p) {
                reveal(durably_acked);
                assert(p == i && t_c == s.pers_term == term);
                let m = choose|m: nat| m >= a_idx && ds_.net.contains(AbsPkt {
                    src: i,
                    dst: ds_.term_leader[t_c],
                    msg: AbsMsg::AppendResp { from: i, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
                });
                let ap = AbsPkt {
                    src: i,
                    dst: ds_.term_leader[t_c],
                    msg: AbsMsg::AppendResp { from: i, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
                };
                assert(new_pkts.contains(ap));
                let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == ap.msg;
                assert(m == idx);
                assert(a_idx <= idx);
                assert(s_.pers_log.take(a_idx as int) =~= tlog.take(a_idx as int));
                assert(s_.vol_log.take(a_idx as int) =~= tlog.take(a_idx as int));
            }
        }
    }
    assert(inv_node_basic(cfg, ds_, i)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        if became_f {
            lemma_pers_matches_vol_refl(s_.pers_log, tlog);
        }
        if s_.commit_index > 0 {
            if s_.commit_index <= s.commit_index {
                lemma_committed_idx_le(ds.commit_quorums, ds.term_log, s.vol_term, s.commit_index, s_.commit_index);
                lemma_committed_idx_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    s.vol_term, s_.vol_term, s_.commit_index,
                );
            } else {
                assert(s_.commit_index <= leader_commit && s_.commit_index <= idx);
                lemma_committed_idx_from_entry(
                    ds_.commit_quorums, ds_.term_log, term, s_.commit_index, tlog[(s_.commit_index - 1) as int],
                );
            }
        }
        assert forall|k: int| 0 <= k < s_.commit_index && k < s_.vol_log.len()
        implies ds_.committed.contains(((k + 1) as nat, s_.vol_log[k]))
            && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.vol_log[k]) by {
            if k < s.commit_index {
                lemma_committed_at_or_before_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    s.vol_term, s_.vol_term, (k + 1) as nat, base_log[k],
                );
            } else {
                assert(k < leader_commit && k < idx);
                assert(base_log.take(idx as int)[k] == tlog.take(idx as int)[k]);
                assert(s_.vol_log[k] == tlog[k]);
            }
        }
        assert forall|k: int| 0 <= k < s_.commit_index && k < s_.pers_log.len()
        implies ds_.committed.contains(((k + 1) as nat, s_.pers_log[k]))
            && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.pers_log[k]) by {
            if k < s.commit_index {
                lemma_committed_at_or_before_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    s.vol_term, s_.vol_term, (k + 1) as nat, s.pers_log[k],
                );
            } else {
                assert(k < leader_commit && k < idx);
                assert(s.pers_log.take(idx as int)[k] == tlog.take(idx as int)[k]);
                assert(s_.pers_log[k] == tlog[k]);
            }
        }
        if s_.staged_leader_commit > 0 {
            lemma_committed_idx_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                s.vol_term, s_.vol_term, s_.staged_leader_commit,
            );
        }
        assert forall|k: int| 0 <= k < s_.staged_leader_commit && k < s_.vol_log.len()
        implies ds_.committed.contains(((k + 1) as nat, s_.vol_log[k]))
            && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.vol_log[k]) by {
            lemma_committed_at_or_before_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                s.vol_term, s_.vol_term, (k + 1) as nat, base_log[k],
            );
        }
        assert forall|t0: nat, v: int| #[trigger] s_.pending_hs_reqs.contains((t0, v))
            && v != -1 && (t0 > s_.pers_term || (t0 == s_.pers_term && s_.pers_voted_for == -1))
        implies staged_vote_fresh(ds_, i, t0, v) by {
            assert(s.pending_hs_reqs.contains((t0, v)));
            assert forall|t_c: nat, a_idx: nat|
                #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, i)]
                t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, i)
            implies durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, i) by {
                assert(t_c < t0 <= s.vol_term <= term);
                if !hs_needed {
                    assert(s.pers_term == term);
                    assert(t_c < s.pers_term);
                } else {
                    assert(sent == Seq::<AbsMsg>::empty());
                    lemma_empty_pkts_from_empty_sent(i, new_pkts, sent);
                    assert(ds_.net =~= ds.net);
                }
            }
            lemma_staged_vote_fresh_same_acks(ds, ds_, i, t0, v);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_recv_append_req_reject(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    from: int,
    term: nat,
    prev_idx: nat,
    prev_term: nat,
    entry: AbsEntry,
    leader_commit: nat,
    fast_durable: bool,
    window_full: bool,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        term >= ds.nodes[i].vol_term,
        term >= 1,
        ds.term_leader.contains_key(term),
        ds.term_leader[term] == from,
        ds.term_log.contains_key(term),
        prev_idx + 1 <= ds.term_log[term].len(),
        ds.term_log[term][prev_idx as int] == entry,
        prev_idx == 0 || ds.term_log[term][(prev_idx - 1) as int].term == prev_term,
        forall|j: int| 0 <= j < leader_commit && j < ds.term_log[term].len() ==>
            ds.committed.contains(((j + 1) as nat, ds.term_log[term][j]))
            && committed_at_or_before(ds.commit_quorums, ds.term_log, term, (j + 1) as nat, ds.term_log[term][j]),
        term == ds.nodes[i].vol_term ==> ds.nodes[i].role == AbsRole::Follower,
        ({
            let s = ds.nodes[i];
            let base_log = if term > s.vol_term { s.pers_log } else { s.vol_log };
            let prev_ok = prev_idx == 0 || (prev_idx <= base_log.len() && base_log[(prev_idx - 1) as int].term == prev_term);
            !(prev_ok && !window_full)
        }),
        unanime_action_holds(
            UnanimeLabel::RecvAppendReq { from, term, prev_idx, prev_term, entry, leader_commit, fast_durable, window_full },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            p.src == i && 0 <= p.dst < cfg.n && msg_dst_matches(p.dst, p.msg)
            && (exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg)
            && p.dst == from,
        ds_ == unanime_dstep_raw(
            cfg,
            ds,
            i,
            s_,
            UnanimeLabel::RecvAppendReq { from, term, prev_idx, prev_term, entry, leader_commit, fast_durable, window_full },
            new_pkts,
        ),
    ensures
        unanime_dinv(cfg, ds_),
{
    let s = ds.nodes[i];
    let term_changed = term > s.vol_term;
    let became_f = term_changed || s.role != AbsRole::Follower;
    let base_log = if became_f { s.pers_log } else { s.vol_log };
    let hs_needed = term_changed || s.pers_term < term;
    let prev_durable = prev_idx <= s.pers_log.len()
        && (prev_idx == 0 || s.pers_log[(prev_idx - 1) as int].term == prev_term);
    let tlog = ds.term_log[term];
    assert(log_refines_term_logs(tlog, ds.term_log) && log_last_term(tlog) <= term) by {
        reveal(inv_term_logs);
    }
    assert(log_refines_term_logs(base_log, ds.term_log)
        && log_refines_term_logs(s.pers_log, ds.term_log)
        && s.pers_term <= s.vol_term && log_last_term(base_log) <= s.vol_term) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
    }
    assert forall|p: AbsPkt| #[trigger] new_pkts.contains(p) implies !(p.msg is AppendResp) by {
        let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == p.msg;
        assert(!hs_needed);
        assert(sent == seq![AbsMsg::AppendReject { from: i, to: from, term }]);
    }
    lemma_frame_follower_reply(cfg, ds, ds_, i, new_pkts);
    assert(inv_net_pkts(cfg, ds_)) by {
        reveal(inv_net_pkts);
        assert forall|p: AbsPkt| #[trigger] new_pkts.contains(p) implies
            p.msg == (AbsMsg::AppendReject { from: i, to: from, term })
            && !hs_needed && s.pers_term == term by {
            let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == p.msg;
            assert(!hs_needed);
        }
    }
    assert(inv_acked_persistence(cfg, ds_)) by {
        reveal(inv_acked_persistence);
    }
    assert(prev_durable ==> s.pers_log.take(prev_idx as int) =~= tlog.take(prev_idx as int)) by {
        if prev_durable && prev_idx > 0 {
            let p_j = (prev_idx - 1) as int;
            assert(s.pers_log[p_j].term == prev_term);
            assert(tlog[p_j].term == prev_term);
            assert(s.pers_log.take(p_j + 1) =~= ds.term_log[prev_term].take(p_j + 1));
            assert(tlog.take(p_j + 1) =~= ds.term_log[prev_term].take(p_j + 1));
        }
    }
    assert(inv_node_basic(cfg, ds_, i)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        if became_f {
            lemma_pers_matches_vol_refl(s_.pers_log, tlog);
        }
        if s_.commit_index > 0 {
            if s_.commit_index <= s.commit_index {
                lemma_committed_idx_le(ds.commit_quorums, ds.term_log, s.vol_term, s.commit_index, s_.commit_index);
                lemma_committed_idx_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    s.vol_term, s_.vol_term, s_.commit_index,
                );
            } else {
                assert(window_full && prev_durable && s_.commit_index <= leader_commit && s_.commit_index <= prev_idx);
                lemma_committed_idx_from_entry(
                    ds_.commit_quorums, ds_.term_log, term, s_.commit_index, tlog[(s_.commit_index - 1) as int],
                );
            }
        }
        assert forall|k: int| 0 <= k < s_.commit_index && k < s_.vol_log.len()
        implies ds_.committed.contains(((k + 1) as nat, s_.vol_log[k]))
            && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.vol_log[k]) by {
            if k < s.commit_index {
                lemma_committed_at_or_before_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    s.vol_term, s_.vol_term, (k + 1) as nat, base_log[k],
                );
            } else {
                assert(window_full && prev_durable && k < leader_commit && k < prev_idx);
                assert(s.pers_log.take(prev_idx as int) =~= tlog.take(prev_idx as int));
                if !became_f {
                    lemma_pers_matches_vol_use(s.pers_log, s.vol_log, tlog, prev_idx);
                }
                assert(prev_idx <= base_log.len() && base_log.take(prev_idx as int) =~= tlog.take(prev_idx as int));
                assert(base_log.take(prev_idx as int)[k] == tlog.take(prev_idx as int)[k]);
                assert(s_.vol_log[k] == tlog[k]);
            }
        }
        assert forall|k: int| 0 <= k < s_.commit_index && k < s_.pers_log.len()
        implies ds_.committed.contains(((k + 1) as nat, s_.pers_log[k]))
            && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.pers_log[k]) by {
            if k < s.commit_index {
                lemma_committed_at_or_before_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    s.vol_term, s_.vol_term, (k + 1) as nat, s.pers_log[k],
                );
            } else {
                assert(window_full && prev_durable && k < leader_commit && k < prev_idx);
                assert(s.pers_log.take(prev_idx as int)[k] == tlog.take(prev_idx as int)[k]);
                assert(s_.pers_log[k] == tlog[k]);
            }
        }
        if s_.staged_leader_commit > 0 {
            lemma_committed_idx_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                s.vol_term, s_.vol_term, s_.staged_leader_commit,
            );
        }
        assert forall|k: int| 0 <= k < s_.staged_leader_commit && k < s_.vol_log.len()
        implies ds_.committed.contains(((k + 1) as nat, s_.vol_log[k]))
            && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.vol_log[k]) by {
            lemma_committed_at_or_before_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                s.vol_term, s_.vol_term, (k + 1) as nat, base_log[k],
            );
        }
        assert forall|t0: nat, v: int| #[trigger] s_.pending_hs_reqs.contains((t0, v))
            && v != -1 && (t0 > s_.pers_term || (t0 == s_.pers_term && s_.pers_voted_for == -1))
        implies staged_vote_fresh(ds_, i, t0, v) by {
            assert(s.pending_hs_reqs.contains((t0, v)));
            lemma_staged_vote_fresh_same_acks(ds, ds_, i, t0, v);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_step_recv_append_req(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    from: int,
    term: nat,
    prev_idx: nat,
    prev_term: nat,
    entry: AbsEntry,
    leader_commit: nat,
    fast_durable: bool,
    window_full: bool,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
    rpkt: AbsPkt,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        ds.net.contains(rpkt),
        rpkt == (AbsPkt {
            src: from,
            dst: i,
            msg: AbsMsg::AppendReq {
                from,
                term,
                prev_idx,
                prev_term,
                idx: prev_idx + 1,
                entry,
                leader_commit,
            },
        }),
        unanime_action_holds(
            UnanimeLabel::RecvAppendReq { from, term, prev_idx, prev_term, entry, leader_commit, fast_durable, window_full },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            p.src == i && 0 <= p.dst < cfg.n && msg_dst_matches(p.dst, p.msg)
            && (exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg)
            && p.dst == from,
        ds_ == unanime_dstep_raw(
            cfg,
            ds,
            i,
            s_,
            UnanimeLabel::RecvAppendReq { from, term, prev_idx, prev_term, entry, leader_commit, fast_durable, window_full },
            new_pkts,
        ),
    ensures
        unanime_dinv(cfg, ds_),
{
    let s = ds.nodes[i];
    if term < s.vol_term {
        assert forall|p: AbsPkt| #[trigger] new_pkts.contains(p) implies !(p.msg is AppendResp) by {
            let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == p.msg;
            assert(sent.len() == 1 && sent[0] == p.msg);
        }
        lemma_frame_follower_reply(cfg, ds, ds_, i, new_pkts);
        assert(inv_acked_persistence(cfg, ds_)) by { reveal(inv_acked_persistence); }
        assert(inv_net_pkts(cfg, ds_)) by {
            reveal(inv_net_pkts);
            assert forall|p: AbsPkt| #[trigger] new_pkts.contains(p) implies
                p.msg == (AbsMsg::AppendReject { from: i, to: from, term: s.pers_term })
                && p.src == i && p.dst == from by {
                let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == p.msg;
                assert(sent.len() == 1 && sent[0] == p.msg);
            }
        }
        assert(inv_node_basic(cfg, ds_, i)) by {
            assert(inv_node_basic(cfg, ds, i));
            reveal(inv_node_basic);
            assert forall|t0: nat, v: int| #[trigger] s_.pending_hs_reqs.contains((t0, v))
                && v != -1 && (t0 > s_.pers_term || (t0 == s_.pers_term && s_.pers_voted_for == -1))
            implies staged_vote_fresh(ds_, i, t0, v) by {
                lemma_staged_vote_fresh_same_acks(ds, ds_, i, t0, v);
            }
            if s_.role == AbsRole::Candidate {
                lemma_staged_vote_fresh_same_acks(ds, ds_, i, s_.vol_term, i);
            }
        }
        return;
    }

    let term_changed = term > s.vol_term;
    let became_f = term_changed || s.role != AbsRole::Follower;
    let base_log = if became_f { s.pers_log } else { s.vol_log };
    let prev_ok = prev_idx == 0
        || (prev_idx <= base_log.len() && base_log[(prev_idx - 1) as int].term == prev_term);
    let tlog = ds.term_log[term];
    let idx = prev_idx + 1;
    assert(term >= 1 && ds.term_leader.contains_key(term) && ds.term_leader[term] == from
        && ds.term_log.contains_key(term) && 1 <= idx <= tlog.len()
        && tlog[(idx - 1) as int] == entry
        && (prev_idx == 0 || tlog[(prev_idx - 1) as int].term == prev_term)
        && (forall|j: int| 0 <= j < leader_commit && j < tlog.len() ==>
            ds.committed.contains(((j + 1) as nat, tlog[j]))
            && committed_at_or_before(ds.commit_quorums, ds.term_log, term, (j + 1) as nat, tlog[j]))) by {
        reveal(inv_net_pkts);
    }
    assert(log_refines_term_logs(tlog, ds.term_log) && log_last_term(tlog) <= term) by {
        reveal(inv_term_logs);
    }
    assert(log_refines_term_logs(base_log, ds.term_log)
        && log_refines_term_logs(s.pers_log, ds.term_log)
        && s.pers_term <= s.vol_term && log_last_term(base_log) <= s.vol_term) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
    }
    assert(became_f == term_changed) by {
        if !term_changed && s.role != AbsRole::Follower {
            assert(inv_node_basic(cfg, ds, i));
            reveal(inv_node_basic);
            reveal(inv_term_logs);
            assert(((term - 1) as int) % 7 == from);
            assert(((term - 1) as int) % 7 == i);
            assert(false);
        }
    }

    if prev_ok && !window_full && fast_durable {
        lemma_recv_append_req_fast_durable(
            cfg, ds, ds_, i, s_, from, term, prev_idx, prev_term, entry, leader_commit, sent, new_pkts,
        );
    } else if prev_ok && !window_full {
        lemma_empty_pkts_from_empty_sent(i, new_pkts, sent);
        assert(ds_.net =~= ds.net);
        assert(ds_.net == ds.net);
        lemma_frame_node_only(cfg, ds, ds_, i);
        assert(base_log.take(prev_idx as int) =~= tlog.take(prev_idx as int)) by {
            if prev_idx > 0 {
                let p_j = (prev_idx - 1) as int;
                assert(base_log[p_j].term == prev_term);
                assert(tlog[p_j].term == prev_term);
                assert(base_log.take(p_j + 1) =~= ds.term_log[prev_term].take(p_j + 1));
                assert(tlog.take(p_j + 1) =~= ds.term_log[prev_term].take(p_j + 1));
            }
        }
        let already_matches = idx <= base_log.len() && base_log[(idx - 1) as int].term == entry.term;
        let new_log = s_.vol_log;
        if already_matches {
            assert(new_log == base_log);
            assert(base_log[(idx - 1) as int].term == entry.term);
            assert(tlog[(idx - 1) as int].term == entry.term);
            assert(base_log.take(idx as int) =~= ds.term_log[entry.term].take(idx as int));
            assert(tlog.take(idx as int) =~= ds.term_log[entry.term].take(idx as int));
            assert(new_log.take(idx as int) =~= tlog.take(idx as int));
        } else {
            assert(new_log == base_log.take(prev_idx as int).push(entry));
            assert(new_log =~= tlog.take(idx as int));
            lemma_log_refines_take(tlog, idx as int, ds.term_log);
            assert(log_refines_term_logs(new_log, ds.term_log));
            assert(log_last_term(new_log) <= log_last_term(tlog) <= term);
        }
        lemma_recv_append_req_prev_ok_acked(cfg, ds, ds_, i, term, prev_idx, entry);
        lemma_recv_append_req_prev_ok_node(cfg, ds, ds_, i, s_, from, term, prev_idx, prev_term, entry, leader_commit, fast_durable, window_full, sent);
    } else {
        lemma_recv_append_req_reject(
            cfg, ds, ds_, i, s_, from, term, prev_idx, prev_term, entry, leader_commit, fast_durable, window_full, sent, new_pkts,
        );
    }
}

#[verifier::spinoff_prover]
proof fn lemma_recv_heartbeat_inv_node_basic(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    from: int,
    term: nat,
    prev_idx: nat,
    prev_term: nat,
    leader_commit: nat,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        term >= ds.nodes[i].vol_term,
        term >= 1,
        ds.term_leader.contains_key(term),
        ds.term_leader[term] == from,
        ds.term_log.contains_key(term),
        prev_idx <= ds.term_log[term].len(),
        prev_idx == 0 || ds.term_log[term][(prev_idx - 1) as int].term == prev_term,
        forall|j: int| 0 <= j < leader_commit && j < ds.term_log[term].len() ==>
            ds.committed.contains(((j + 1) as nat, ds.term_log[term][j]))
            && committed_at_or_before(ds.commit_quorums, ds.term_log, term, (j + 1) as nat, ds.term_log[term][j]),
        term == ds.nodes[i].vol_term ==> ds.nodes[i].role == AbsRole::Follower,
        unanime_action_holds(
            UnanimeLabel::RecvHeartbeat { from, term, prev_idx, prev_term, leader_commit },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            p.src == i && 0 <= p.dst < cfg.n && msg_dst_matches(p.dst, p.msg)
            && (exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg)
            && p.dst == from,
        ds_ == unanime_dstep_raw(
            cfg,
            ds,
            i,
            s_,
            UnanimeLabel::RecvHeartbeat { from, term, prev_idx, prev_term, leader_commit },
            new_pkts,
        ),
        forall|t_c: nat, a_idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)]
            durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)
            && (p != i || t_c != ds.nodes[i].pers_term)
            ==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, p),
        ({
            let s = ds.nodes[i];
            let prev_ok = prev_idx <= s.pers_log.len()
                && (prev_idx == 0 || s.pers_log[(prev_idx - 1) as int].term == prev_term);
            let base_log = if term > s.vol_term { s.pers_log } else { s.vol_log };
            (prev_ok ==> s.pers_log.take(prev_idx as int) =~= ds.term_log[term].take(prev_idx as int))
            && (prev_ok && prev_idx >= 1 ==> prev_idx <= base_log.len()
                && base_log.take(prev_idx as int) =~= ds.term_log[term].take(prev_idx as int))
        }),
    ensures
        inv_node_basic(cfg, ds_, i),
{
    let s = ds.nodes[i];
    let term_changed = term > s.vol_term;
    let became_f = term_changed || s.role != AbsRole::Follower;
    let base_log = if became_f { s.pers_log } else { s.vol_log };
    let hs_needed = term_changed || s.pers_term < term;
    let prev_ok = prev_idx <= s.pers_log.len()
        && (prev_idx == 0 || s.pers_log[(prev_idx - 1) as int].term == prev_term);
    let tlog = ds.term_log[term];
    assert(inv_node_basic(cfg, ds, i));
    reveal(inv_node_basic);
    if became_f {
        lemma_pers_matches_vol_refl(s_.pers_log, tlog);
    }
    if s_.commit_index > 0 {
        if s_.commit_index <= s.commit_index {
            lemma_committed_idx_le(ds.commit_quorums, ds.term_log, s.vol_term, s.commit_index, s_.commit_index);
            lemma_committed_idx_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                s.vol_term, s_.vol_term, s_.commit_index,
            );
        } else {
            assert(prev_ok && s_.commit_index <= leader_commit && s_.commit_index <= prev_idx);
            lemma_committed_idx_from_entry(
                ds_.commit_quorums, ds_.term_log, term, s_.commit_index, tlog[(s_.commit_index - 1) as int],
            );
        }
    }
    assert forall|k: int| 0 <= k < s_.commit_index && k < s_.vol_log.len()
    implies ds_.committed.contains(((k + 1) as nat, s_.vol_log[k]))
        && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.vol_log[k]) by {
        if k < s.commit_index {
            lemma_committed_at_or_before_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                s.vol_term, s_.vol_term, (k + 1) as nat, base_log[k],
            );
        } else {
            assert(prev_ok && k < leader_commit && k < prev_idx);
            assert(prev_idx >= 1);
            assert(base_log.take(prev_idx as int)[k] == tlog.take(prev_idx as int)[k]);
            assert(s_.vol_log[k] == tlog[k]);
        }
    }
    assert forall|k: int| 0 <= k < s_.commit_index && k < s_.pers_log.len()
    implies ds_.committed.contains(((k + 1) as nat, s_.pers_log[k]))
        && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.pers_log[k]) by {
        if k < s.commit_index {
            lemma_committed_at_or_before_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                s.vol_term, s_.vol_term, (k + 1) as nat, s.pers_log[k],
            );
        } else {
            assert(prev_ok && k < leader_commit && k < prev_idx);
            assert(s.pers_log.take(prev_idx as int)[k] == tlog.take(prev_idx as int)[k]);
            assert(s_.pers_log[k] == tlog[k]);
        }
    }
    if s_.staged_leader_commit > 0 {
        lemma_committed_idx_mono(
            ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
            s.vol_term, s_.vol_term, s_.staged_leader_commit,
        );
    }
    assert forall|k: int| 0 <= k < s_.staged_leader_commit && k < s_.vol_log.len()
    implies ds_.committed.contains(((k + 1) as nat, s_.vol_log[k]))
        && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.vol_log[k]) by {
        lemma_committed_at_or_before_mono(
            ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
            s.vol_term, s_.vol_term, (k + 1) as nat, base_log[k],
        );
    }
    assert forall|t0: nat, v: int| #[trigger] s_.pending_hs_reqs.contains((t0, v))
        && v != -1 && (t0 > s_.pers_term || (t0 == s_.pers_term && s_.pers_voted_for == -1))
    implies staged_vote_fresh(ds_, i, t0, v) by {
        assert(s.pending_hs_reqs.contains((t0, v)));
        assert forall|t_c: nat, a_idx: nat|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, i)]
            t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, i)
        implies durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, i) by {
            assert(t_c < t0 <= s.vol_term <= term);
            if !hs_needed {
                assert(s.pers_term == term);
                assert(t_c < s.pers_term);
            } else {
                assert(sent == Seq::<AbsMsg>::empty());
                lemma_empty_pkts_from_empty_sent(i, new_pkts, sent);
                assert(ds_.net =~= ds.net);
            }
        }
        lemma_staged_vote_fresh_same_acks(ds, ds_, i, t0, v);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_step_recv_heartbeat(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    from: int,
    term: nat,
    prev_idx: nat,
    prev_term: nat,
    leader_commit: nat,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
    rpkt: AbsPkt,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        ds.net.contains(rpkt),
        rpkt == (AbsPkt {
            src: from,
            dst: i,
            msg: AbsMsg::Heartbeat { from, term, prev_idx, prev_term, leader_commit },
        }),
        unanime_action_holds(
            UnanimeLabel::RecvHeartbeat { from, term, prev_idx, prev_term, leader_commit },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            p.src == i && 0 <= p.dst < cfg.n && msg_dst_matches(p.dst, p.msg)
            && (exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg)
            && p.dst == from,
        ds_ == unanime_dstep_raw(
            cfg,
            ds,
            i,
            s_,
            UnanimeLabel::RecvHeartbeat { from, term, prev_idx, prev_term, leader_commit },
            new_pkts,
        ),
    ensures
        unanime_dinv(cfg, ds_),
{
    let s = ds.nodes[i];
    if term < s.vol_term {
        assert forall|p: AbsPkt| #[trigger] new_pkts.contains(p) implies !(p.msg is AppendResp) by {
            let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == p.msg;
            assert(sent.len() == 1 && sent[0] == p.msg);
        }
        lemma_frame_follower_reply(cfg, ds, ds_, i, new_pkts);
        assert(inv_acked_persistence(cfg, ds_)) by { reveal(inv_acked_persistence); }
        assert(inv_net_pkts(cfg, ds_)) by {
            reveal(inv_net_pkts);
            assert forall|p: AbsPkt| #[trigger] new_pkts.contains(p) implies
                p.msg == (AbsMsg::AppendReject { from: i, to: from, term: s.pers_term })
                && p.src == i && p.dst == from by {
                let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == p.msg;
                assert(sent.len() == 1 && sent[0] == p.msg);
            }
        }
        assert(inv_node_basic(cfg, ds_, i)) by {
            assert(inv_node_basic(cfg, ds, i));
            reveal(inv_node_basic);
            assert forall|t0: nat, v: int| #[trigger] s_.pending_hs_reqs.contains((t0, v))
                && v != -1 && (t0 > s_.pers_term || (t0 == s_.pers_term && s_.pers_voted_for == -1))
            implies staged_vote_fresh(ds_, i, t0, v) by {
                lemma_staged_vote_fresh_same_acks(ds, ds_, i, t0, v);
            }
            if s_.role == AbsRole::Candidate {
                lemma_staged_vote_fresh_same_acks(ds, ds_, i, s_.vol_term, i);
            }
        }
        return;
    }

    let term_changed = term > s.vol_term;
    let became_f = term_changed || s.role != AbsRole::Follower;
    let base_log = if became_f { s.pers_log } else { s.vol_log };
    let hs_needed = term_changed || s.pers_term < term;
    let prev_ok = prev_idx <= s.pers_log.len()
        && (prev_idx == 0 || s.pers_log[(prev_idx - 1) as int].term == prev_term);
    let tlog = ds.term_log[term];
    assert(term >= 1 && ds.term_leader.contains_key(term) && ds.term_leader[term] == from
        && ds.term_log.contains_key(term) && prev_idx <= tlog.len()
        && (prev_idx == 0 || tlog[(prev_idx - 1) as int].term == prev_term)
        && (forall|j: int| 0 <= j < leader_commit && j < tlog.len() ==>
            ds.committed.contains(((j + 1) as nat, tlog[j]))
            && committed_at_or_before(ds.commit_quorums, ds.term_log, term, (j + 1) as nat, tlog[j]))) by {
        reveal(inv_net_pkts);
    }
    assert(log_refines_term_logs(tlog, ds.term_log)) by { reveal(inv_term_logs); }
    assert(log_refines_term_logs(s.pers_log, ds.term_log) && s.pers_term <= s.vol_term) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
    }
    if !term_changed && s.role != AbsRole::Follower {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(inv_term_logs);
        assert(((term - 1) as int) % 7 == from);
        assert(((term - 1) as int) % 7 == i);
        assert(false);
    }
    assert(became_f == term_changed);
    assert(prev_ok ==> s.pers_log.take(prev_idx as int) =~= tlog.take(prev_idx as int)) by {
        if prev_ok && prev_idx > 0 {
            let p_j = (prev_idx - 1) as int;
            assert(s.pers_log[p_j].term == prev_term);
            assert(tlog[p_j].term == prev_term);
            assert(s.pers_log.take(p_j + 1) =~= ds.term_log[prev_term].take(p_j + 1));
            assert(tlog.take(p_j + 1) =~= ds.term_log[prev_term].take(p_j + 1));
        }
    }
    assert(prev_ok && prev_idx >= 1 ==> prev_idx <= base_log.len() && base_log.take(prev_idx as int) =~= tlog.take(prev_idx as int)) by {
        if prev_ok && prev_idx >= 1 {
            assert(inv_node_basic(cfg, ds, i));
            reveal(inv_node_basic);
            if term_changed {
                assert(base_log == s.pers_log);
            } else {
                assert(s.vol_term == term);
                assert(base_log == s.vol_log);
                lemma_pers_matches_vol_use(s.pers_log, s.vol_log, tlog, prev_idx);
            }
        }
    }

    assert forall|p: AbsPkt| #[trigger] new_pkts.contains(p) && p.msg is AppendResp
    implies p.src == i && msg_term(p.msg) == s.pers_term by {
        let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == p.msg;
        assert(!hs_needed);
        assert(s.pers_term == term);
    }
    lemma_frame_follower_reply(cfg, ds, ds_, i, new_pkts);
    assert(inv_net_pkts(cfg, ds_)) by {
        reveal(inv_net_pkts);
        assert forall|p: AbsPkt| #[trigger] new_pkts.contains(p) implies
            !hs_needed && s.pers_term == term && match p.msg {
                AbsMsg::AppendResp { from: af, to, term: mt, match_idx } =>
                    af == i && to == from && mt == term && prev_ok && prev_idx >= 1 && match_idx == prev_idx,
                AbsMsg::AppendReject { from: af, to, term: mt } =>
                    af == i && to == from && mt == term,
                _ => false,
            } by {
            let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == p.msg;
            assert(!hs_needed);
        }
    }
    assert(inv_acked_persistence(cfg, ds_)) by {
        reveal(inv_acked_persistence);
        assert forall|t_c: nat, a_idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)]
            0 <= p < cfg.n && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)
            && (forall|t_m: nat| t_c < t_m && #[trigger] ds_.term_log.contains_key(t_m) ==>
                term_contains_prefix(ds_.term_log, t_m, t_c, a_idx))
        implies a_idx <= ds_.nodes[p].pers_log.len()
            && ds_.nodes[p].pers_log.take(a_idx as int) =~= ds_.term_log[t_c].take(a_idx as int)
            && a_idx <= ds_.nodes[p].vol_log.len()
            && ds_.nodes[p].vol_log.take(a_idx as int) =~= ds_.term_log[t_c].take(a_idx as int) by {
            if !durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, p) {
                reveal(durably_acked);
                assert(p == i && t_c == s.pers_term == term);
                let m = choose|m: nat| m >= a_idx && ds_.net.contains(AbsPkt {
                    src: i,
                    dst: ds_.term_leader[t_c],
                    msg: AbsMsg::AppendResp { from: i, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
                });
                let ap = AbsPkt {
                    src: i,
                    dst: ds_.term_leader[t_c],
                    msg: AbsMsg::AppendResp { from: i, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
                };
                assert(new_pkts.contains(ap));
                let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == ap.msg;
                assert(prev_ok && prev_idx >= 1 && m == prev_idx);
                assert(a_idx <= prev_idx);
                assert(s_.pers_log.take(a_idx as int) =~= tlog.take(a_idx as int));
                assert(s_.vol_log.take(a_idx as int) =~= tlog.take(a_idx as int));
            }
        }
    }
    lemma_recv_heartbeat_inv_node_basic(
        cfg, ds, ds_, i, s_, from, term, prev_idx, prev_term, leader_commit, sent, new_pkts,
    );
}

#[verifier::spinoff_prover]
proof fn lemma_persist_fwal_no_new_acks_lt_vol(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    durable_index: nat,
    new_commit: nat,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
    t0: nat,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        t0 <= ds.nodes[i].vol_term,
        unanime_action_holds(
            UnanimeLabel::PersistFollowerWal { durable_index, new_commit },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        ds_ == unanime_dstep_raw(
            cfg,
            ds,
            i,
            s_,
            UnanimeLabel::PersistFollowerWal { durable_index, new_commit },
            new_pkts,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            p.src == i && 0 <= p.dst < cfg.n && msg_dst_matches(p.dst, p.msg)
            && (exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg),
        forall|t_c: nat, a_idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)]
            durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)
            && (p != i || t_c != ds.nodes[i].pers_term)
            ==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, p),
    ensures
        forall|t_c: nat, a_idx: nat|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, i)]
            t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, i)
            ==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, i),
{
    let s = ds.nodes[i];
    assert(inv_node_basic(cfg, ds, i));
    reveal(inv_node_basic);
    assert forall|t_c: nat, a_idx: nat|
        #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, i)]
        t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, i)
    implies durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, i) by {
        if t_c == s.pers_term {
            reveal(durably_acked);
            if !(ds_.term_leader[t_c] == i && ds_.leader_durable_max.contains_key(t_c) && ds_.leader_durable_max[t_c] >= a_idx) {
                let m = choose|m: nat| m >= a_idx && ds_.net.contains(AbsPkt {
                    src: i,
                    dst: ds_.term_leader[t_c],
                    msg: AbsMsg::AppendResp { from: i, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
                });
                let ap = AbsPkt {
                    src: i,
                    dst: ds_.term_leader[t_c],
                    msg: AbsMsg::AppendResp { from: i, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
                };
                if new_pkts.contains(ap) {
                    reveal(wal_flush_valid);
                    let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == ap.msg;
                    assert(s.pending_wal_sends.contains(ap.msg));
                    assert(t_c == s.vol_term);
                    assert(false);
                }
                assert(ds.net.contains(ap));
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_persist_fwal_pending_hs_sends(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    durable_index: nat,
    new_commit: nat,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        unanime_action_holds(
            UnanimeLabel::PersistFollowerWal { durable_index, new_commit },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        ds_ == unanime_dstep_raw(
            cfg,
            ds,
            i,
            s_,
            UnanimeLabel::PersistFollowerWal { durable_index, new_commit },
            new_pkts,
        ),
    ensures
        forall|m: AbsMsg| #[trigger] s_.pending_hs_sends.contains(m) ==> match m {
            AbsMsg::VoteReq { from, term, last_log_term, last_log_idx } =>
                from == i && term == s_.vol_term && term >= 1 && s_.vol_voted_for == i
                && ds_.cand_req_log.contains_key((i, term))
                && last_log_term == log_last_term(ds_.cand_req_log[(i, term)])
                && last_log_idx == log_last_idx(ds_.cand_req_log[(i, term)]),
            AbsMsg::VoteResp { from, to, term, granted } =>
                from == i && 0 <= to < cfg.n && term == s_.vol_term
                && (granted ==> s_.vol_voted_for == to && term >= 1
                    && ds_.nodes[to].pers_term >= term
                    && ds_.cand_req_log.contains_key((to, term))),
            AbsMsg::AppendResp { from, to, term, match_idx } =>
                from == i && term == s_.vol_term && term >= 1
                && ds_.term_leader.contains_key(term) && ds_.term_leader[term] == to
                && ds_.term_log.contains_key(term)
                && 1 <= match_idx <= s_.pers_log.len()
                && match_idx <= s_.vol_log.len()
                && match_idx <= ds_.term_log[term].len()
                && s_.pers_log.take(match_idx as int) =~= ds_.term_log[term].take(match_idx as int)
                && s_.vol_log.take(match_idx as int) =~= ds_.term_log[term].take(match_idx as int),
            AbsMsg::AppendReject { from, to, term } =>
                from == i && 0 <= to < cfg.n && term == s_.vol_term,
            _ => false,
        },
{
    let s = ds.nodes[i];
    assert(log_refines_term_logs(s.pers_log, ds.term_log) && log_refines_term_logs(s.vol_log, ds.term_log)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
    }
    lemma_follower_wal_pers_log_refines(s.pers_log, s.vol_log, durable_index, ds.term_log);
    let kept_longer = s.pers_log.len() > durable_index
        && !(s.vol_log.len() < s.pers_log.len() && durable_index >= s.vol_log.len())
        && logs_agree_upto(s.pers_log, s.vol_log, durable_index);
    assert(log_refines_term_logs(s_.pers_log, ds.term_log)) by {
        if !kept_longer {
            assert(s_.pers_log =~= s.vol_log.take(durable_index as int));
            assert forall|k: int| 0 <= k < s_.pers_log.len() implies ({
                let et = (#[trigger] s_.pers_log[k]).term;
                ds.term_log.contains_key(et)
                    && (k + 1) <= ds.term_log[et].len()
                    && s_.pers_log.take(k + 1) =~= ds.term_log[et].take(k + 1)
            }) by {
                assert(s_.pers_log[k] == s.vol_log[k]);
                assert(s_.pers_log.take(k + 1) =~= s.vol_log.take(k + 1));
            }
        }
    }
    assert forall|m: AbsMsg| #[trigger] s_.pending_hs_sends.contains(m) implies match m {
        AbsMsg::VoteReq { from, term, last_log_term, last_log_idx } =>
            from == i && term == s_.vol_term && term >= 1 && s_.vol_voted_for == i
            && ds_.cand_req_log.contains_key((i, term))
            && last_log_term == log_last_term(ds_.cand_req_log[(i, term)])
            && last_log_idx == log_last_idx(ds_.cand_req_log[(i, term)]),
        AbsMsg::VoteResp { from, to, term, granted } =>
            from == i && 0 <= to < cfg.n && term == s_.vol_term
            && (granted ==> s_.vol_voted_for == to && term >= 1
                && ds_.nodes[to].pers_term >= term
                && ds_.cand_req_log.contains_key((to, term))),
        AbsMsg::AppendResp { from, to, term, match_idx } =>
            from == i && term == s_.vol_term && term >= 1
            && ds_.term_leader.contains_key(term) && ds_.term_leader[term] == to
            && ds_.term_log.contains_key(term)
            && 1 <= match_idx <= s_.pers_log.len()
            && match_idx <= s_.vol_log.len()
            && match_idx <= ds_.term_log[term].len()
            && s_.pers_log.take(match_idx as int) =~= ds_.term_log[term].take(match_idx as int)
            && s_.vol_log.take(match_idx as int) =~= ds_.term_log[term].take(match_idx as int),
        AbsMsg::AppendReject { from, to, term } =>
            from == i && 0 <= to < cfg.n && term == s_.vol_term,
        _ => false,
    } by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        if s.pending_hs_sends.contains(m) {
            match m {
                AbsMsg::AppendResp { term: mt, match_idx, .. } => {
                    if match_idx <= durable_index {
                        assert(s_.pers_log.take(durable_index as int) =~= s.vol_log.take(durable_index as int));
                        assert(s_.pers_log.take(match_idx as int) =~= s.vol_log.take(match_idx as int));
                    } else {
                        assert(s.pers_log.len() > durable_index);
                        assert(s.vol_log.len() >= match_idx > durable_index);
                        assert(logs_agree_upto(s.pers_log, s.vol_log, durable_index)) by {
                            assert forall|q: int| 0 <= q < durable_index && q < s.pers_log.len() && q < s.vol_log.len()
                            implies s.pers_log[q].term == s.vol_log[q].term by {
                                assert(s.pers_log.take(match_idx as int)[q] == ds.term_log[mt].take(match_idx as int)[q]);
                                assert(s.vol_log.take(match_idx as int)[q] == ds.term_log[mt].take(match_idx as int)[q]);
                                assert(s.pers_log[q] == s.vol_log[q]);
                            }
                        }
                        assert(kept_longer);
                        assert(s_.pers_log =~= s.pers_log);
                    }
                }
                _ => {}
            }
        } else {
            assert(s.pending_wal_sends.contains(m) && wal_msg_durable(i, s_, m));
            match m {
                AbsMsg::AppendResp { term: mt, match_idx, .. } => {
                    assert(1 <= match_idx <= s_.pers_log.len()
                        && match_idx <= s.vol_log.len()
                        && s_.pers_log.take(match_idx as int) =~= s.vol_log.take(match_idx as int)) by {
                        reveal(wal_msg_durable);
                        lemma_logs_agree_upto_eq(s_.pers_log, s.vol_log, match_idx, ds.term_log);
                    }
                    assert(s.vol_log.take(match_idx as int) =~= ds.term_log[mt].take(match_idx as int));
                }
                _ => {
                    assert(false) by { reveal(wal_msg_durable); }
                }
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_persist_fwal_logs_and_commit(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    durable_index: nat,
    new_commit: nat,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        unanime_action_holds(
            UnanimeLabel::PersistFollowerWal { durable_index, new_commit },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        ds_ == unanime_dstep_raw(
            cfg,
            ds,
            i,
            s_,
            UnanimeLabel::PersistFollowerWal { durable_index, new_commit },
            new_pkts,
        ),
        log_refines_term_logs(ds.nodes[i].vol_log.take(durable_index as int), ds.term_log),
    ensures
        log_refines_term_logs(s_.pers_log, ds_.term_log),
        log_last_term(s_.pers_log) <= s_.pers_term,
        !ds_.term_log.contains_key(s_.vol_term) ==> s_.vol_log == s_.pers_log && s_.pers_log == ds.nodes[i].pers_log,
        ds_.term_log.contains_key(s_.vol_term) ==> pers_matches_vol_in_term(s_.pers_log, s_.vol_log, ds_.term_log[s_.vol_term]),
        s_.commit_index > 0 ==> committed_idx_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, s_.commit_index),
        forall|k: int| 0 <= k < s_.commit_index && k < s_.vol_log.len() ==>
            ds_.committed.contains(((k + 1) as nat, s_.vol_log[k]))
            && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.vol_log[k]),
        forall|k: int| 0 <= k < s_.commit_index && k < s_.pers_log.len() ==>
            ds_.committed.contains(((k + 1) as nat, s_.pers_log[k]))
            && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.pers_log[k]),
{
    let s = ds.nodes[i];
    assert(log_refines_term_logs(s.pers_log, ds.term_log) && log_refines_term_logs(s.vol_log, ds.term_log)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
    }
    lemma_follower_wal_pers_log_refines(s.pers_log, s.vol_log, durable_index, ds.term_log);
    let kept_longer = s.pers_log.len() > durable_index
        && !(s.vol_log.len() < s.pers_log.len() && durable_index >= s.vol_log.len())
        && logs_agree_upto(s.pers_log, s.vol_log, durable_index);

    assert(inv_node_basic(cfg, ds, i));
    reveal(inv_node_basic);
    if !kept_longer {
        assert(s_.pers_log =~= s.vol_log.take(durable_index as int));
        assert(log_refines_term_logs(s_.pers_log, ds_.term_log));
        assert(s_.pers_log[(durable_index - 1) as int] == s.vol_log[(durable_index - 1) as int]);
        assert(log_last_term(s_.pers_log) <= s_.pers_term);
    }
    if !ds.term_log.contains_key(s.vol_term) {
        assert(s.vol_log == s.pers_log);
        assert(s_.pers_log =~= s.pers_log);
    }
    if ds_.term_log.contains_key(s_.vol_term) {
        let tlog = ds_.term_log[s_.vol_term];
        assert(pers_matches_vol_in_term(s_.pers_log, s_.vol_log, tlog)) by {
            reveal(pers_matches_vol_in_term);
            assert forall|k: nat| 1 <= k <= s_.pers_log.len() && k <= tlog.len()
                && (#[trigger] s_.pers_log.take(k as int)) =~= tlog.take(k as int)
            implies k <= s_.vol_log.len() && s_.vol_log.take(k as int) =~= tlog.take(k as int) by {
                if k <= durable_index {
                    assert(s_.pers_log.take(durable_index as int) =~= s.vol_log.take(durable_index as int));
                    assert(s_.pers_log.take(k as int) =~= s.vol_log.take(k as int));
                } else {
                    assert(kept_longer);
                    assert(s_.pers_log =~= s.pers_log);
                }
            }
        }
    }
    if s_.commit_index > 0 {
        if s_.commit_index <= s.commit_index {
            lemma_committed_idx_le(ds.commit_quorums, ds.term_log, s.vol_term, s.commit_index, s_.commit_index);
        } else {
            assert(s_.commit_index == new_commit <= s.staged_leader_commit);
            lemma_committed_idx_le(ds.commit_quorums, ds.term_log, s.vol_term, s.staged_leader_commit, s_.commit_index);
        }
    }
    assert forall|k: int| 0 <= k < s_.commit_index && k < s_.vol_log.len()
    implies ds_.committed.contains(((k + 1) as nat, s_.vol_log[k]))
        && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.vol_log[k]) by {
        if k >= s.commit_index {
            assert(k < new_commit <= s.staged_leader_commit);
        }
    }
    assert forall|k: int| 0 <= k < s_.commit_index && k < s_.pers_log.len()
    implies ds_.committed.contains(((k + 1) as nat, s_.pers_log[k]))
        && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.pers_log[k]) by {
        if k < durable_index {
            assert(s_.pers_log.take(durable_index as int)[k] == s.vol_log.take(durable_index as int)[k]);
            assert(s_.pers_log[k] == s.vol_log[k]);
            if k >= s.commit_index {
                assert(k < new_commit <= s.staged_leader_commit);
            }
        } else {
            assert(k < s.commit_index);
            assert(kept_longer);
            assert(s_.pers_log =~= s.pers_log);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_persist_fwal_inv_node_self(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    durable_index: nat,
    new_commit: nat,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        unanime_action_holds(
            UnanimeLabel::PersistFollowerWal { durable_index, new_commit },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        ds_ == unanime_dstep_raw(
            cfg,
            ds,
            i,
            s_,
            UnanimeLabel::PersistFollowerWal { durable_index, new_commit },
            new_pkts,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            p.src == i && 0 <= p.dst < cfg.n && msg_dst_matches(p.dst, p.msg)
            && (exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg),
        log_refines_term_logs(ds.nodes[i].vol_log.take(durable_index as int), ds.term_log),
        forall|t_c: nat, a_idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)]
            durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)
            && (p != i || t_c != ds.nodes[i].pers_term)
            ==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, p),
    ensures
        inv_node_basic(cfg, ds_, i),
{
    lemma_persist_fwal_logs_and_commit(cfg, ds, ds_, i, s_, durable_index, new_commit, sent, new_pkts);
    lemma_persist_fwal_pending_hs_sends(cfg, ds, ds_, i, s_, durable_index, new_commit, sent, new_pkts);
    let s = ds.nodes[i];
    assert(s_.role == AbsRole::Candidate ==> !ds_.term_log.contains_key(s_.vol_term)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(inv_term_logs);
    }
    assert(ds_.nodes[i] == s_);
    assert(ds_.term_log == ds.term_log);
    assert(ds_.term_leader == ds.term_leader);
    assert(ds_.term_quorum == ds.term_quorum);
    assert(ds_.leader_durable_max == ds.leader_durable_max);
    assert(ds_.voted_hist == ds.voted_hist);
    assert(ds_.vote_cand_log == ds.vote_cand_log);
    assert(ds_.cand_req_log == ds.cand_req_log);
    assert(ds_.committed == ds.committed);
    assert(ds_.commit_quorums == ds.commit_quorums);
    assert(ds_.term_epoch == ds.term_epoch);
    assert(ds_.next_epoch == ds.next_epoch);
    assert(forall|j: int| 0 <= j < cfg.n && j != i ==> ds_.nodes[j] == ds.nodes[j]);
    assert(forall|m: AbsMsg| #[trigger] s_.pending_wal_sends.contains(m) ==> s.pending_wal_sends.contains(m));
    assert(inv_node_basic(cfg, ds, i));
    reveal(inv_node_basic);
    assert forall|t0: nat, v: int| #[trigger] s_.pending_hs_reqs.contains((t0, v))
        && v != -1 && (t0 > s_.pers_term || (t0 == s_.pers_term && s_.pers_voted_for == -1))
    implies staged_vote_fresh(ds_, i, t0, v) by {
        lemma_persist_fwal_no_new_acks_lt_vol(cfg, ds, ds_, i, s_, durable_index, new_commit, sent, new_pkts, t0);
        lemma_staged_vote_fresh_same_acks(ds, ds_, i, t0, v);
    }
    if s_.role == AbsRole::Candidate {
        let t0 = s_.vol_term;
        assert(s_.pers_log == s.pers_log);
        assert(s_.vol_log == s_.pers_log);
        lemma_persist_fwal_no_new_acks_lt_vol(cfg, ds, ds_, i, s_, durable_index, new_commit, sent, new_pkts, t0);
        lemma_staged_vote_fresh_same_acks(ds, ds_, i, t0, i);
    }
    assert forall|m: AbsMsg| #[trigger] s_.pending_wal_sends.contains(m) implies match m {
        AbsMsg::AppendResp { from, to, term, match_idx } =>
            from == i && term == s_.vol_term && term >= 1
            && ds_.term_leader.contains_key(term) && ds_.term_leader[term] == to
            && ds_.term_log.contains_key(term)
            && 1 <= match_idx <= s_.vol_log.len()
            && match_idx <= ds_.term_log[term].len()
            && s_.vol_log.take(match_idx as int) =~= ds_.term_log[term].take(match_idx as int),
        _ => false,
    } by {
        assert(s.pending_wal_sends.contains(m));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_persist_fwal_inv_node_other(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    j: int,
    s_: AbsNodeState,
    durable_index: nat,
    new_commit: nat,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        0 <= j < cfg.n,
        j != i,
        s_.role != AbsRole::Leader,
        s_.pers_term == ds.nodes[i].pers_term,
        ds_ == unanime_dstep_raw(
            cfg,
            ds,
            i,
            s_,
            UnanimeLabel::PersistFollowerWal { durable_index, new_commit },
            new_pkts,
        ),
        forall|t_c: nat, a_idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)]
            durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)
            && (p != i || t_c != ds.nodes[i].pers_term)
            ==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, p),
    ensures
        inv_node_basic(cfg, ds_, j),
{
    assert(inv_node_basic(cfg, ds, j));
    reveal(inv_node_basic);
    assert forall|t0: nat, v: int| #[trigger] ds_.nodes[j].pending_hs_reqs.contains((t0, v))
        && v != -1 && (t0 > ds_.nodes[j].pers_term || (t0 == ds_.nodes[j].pers_term && ds_.nodes[j].pers_voted_for == -1))
    implies staged_vote_fresh(ds_, j, t0, v) by {
        assert forall|t_c: nat, a_idx: nat|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, j)]
            t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, j)
        implies durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, j) by {
            assert(j != i);
        }
        lemma_staged_vote_fresh_same_acks(ds, ds_, j, t0, v);
    }
    if ds_.nodes[j].role == AbsRole::Candidate {
        let t0 = ds_.nodes[j].vol_term;
        assert(staged_vote_fresh(ds_, j, t0, j)) by {
            assert forall|t_c: nat, a_idx: nat|
                #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, j)]
                t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, j)
            implies durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, j) by {
                assert(j != i);
            }
            lemma_staged_vote_fresh_same_acks(ds, ds_, j, t0, j);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_persist_fwal_inv_nodes(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    durable_index: nat,
    new_commit: nat,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        unanime_action_holds(
            UnanimeLabel::PersistFollowerWal { durable_index, new_commit },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        ds_ == unanime_dstep_raw(
            cfg,
            ds,
            i,
            s_,
            UnanimeLabel::PersistFollowerWal { durable_index, new_commit },
            new_pkts,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            p.src == i && 0 <= p.dst < cfg.n && msg_dst_matches(p.dst, p.msg)
            && (exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg),
        log_refines_term_logs(ds.nodes[i].vol_log.take(durable_index as int), ds.term_log),
        forall|t_c: nat, a_idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)]
            durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)
            && (p != i || t_c != ds.nodes[i].pers_term)
            ==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, p),
    ensures
        forall|j: int| 0 <= j < cfg.n ==> #[trigger] inv_node_basic(cfg, ds_, j),
{
    assert forall|j: int| 0 <= j < cfg.n implies #[trigger] inv_node_basic(cfg, ds_, j) by {
        if j == i {
            lemma_persist_fwal_inv_node_self(cfg, ds, ds_, i, s_, durable_index, new_commit, sent, new_pkts);
        } else {
            lemma_persist_fwal_inv_node_other(cfg, ds, ds_, i, j, s_, durable_index, new_commit, new_pkts);
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_persist_fwal_inv_acked(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    durable_index: nat,
    new_commit: nat,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        unanime_action_holds(
            UnanimeLabel::PersistFollowerWal { durable_index, new_commit },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            p.src == i && 0 <= p.dst < cfg.n && msg_dst_matches(p.dst, p.msg)
            && (exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg),
        ds_ == unanime_dstep_raw(
            cfg,
            ds,
            i,
            s_,
            UnanimeLabel::PersistFollowerWal { durable_index, new_commit },
            new_pkts,
        ),
    ensures
        inv_acked_persistence(cfg, ds_),
{
    let s = ds.nodes[i];
    reveal(wal_flush_valid);
    assert(log_refines_term_logs(s.vol_log, ds.term_log)
        && log_refines_term_logs(s.pers_log, ds.term_log)
        && log_last_term(s.vol_log) <= s.vol_term) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
    }
    lemma_log_refines_take(s.vol_log, durable_index as int, ds.term_log);
    lemma_follower_wal_pers_log_refines(s.pers_log, s.vol_log, durable_index, ds.term_log);
    let kept_longer = s.pers_log.len() > durable_index
        && !(s.vol_log.len() < s.pers_log.len() && durable_index >= s.vol_log.len())
        && logs_agree_upto(s.pers_log, s.vol_log, durable_index);
    assert(inv_node_basic(cfg, ds, i));
    reveal(inv_node_basic);
    reveal(inv_acked_persistence);
    assert forall|t_c: nat, a_idx: nat, p: int|
        #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)]
        0 <= p < cfg.n && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)
        && (forall|t_m: nat| t_c < t_m && #[trigger] ds_.term_log.contains_key(t_m) ==>
            term_contains_prefix(ds_.term_log, t_m, t_c, a_idx))
    implies a_idx <= ds_.nodes[p].pers_log.len()
        && ds_.nodes[p].pers_log.take(a_idx as int) =~= ds_.term_log[t_c].take(a_idx as int)
        && a_idx <= ds_.nodes[p].vol_log.len()
        && ds_.nodes[p].vol_log.take(a_idx as int) =~= ds_.term_log[t_c].take(a_idx as int) by {
        if durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, p) {
            if p == i {
                assert(a_idx <= s.pers_log.len()
                    && s.pers_log.take(a_idx as int) =~= ds.term_log[t_c].take(a_idx as int));
                assert(a_idx <= s.vol_log.len()
                    && s.vol_log.take(a_idx as int) =~= ds.term_log[t_c].take(a_idx as int));
                if durable_index < a_idx {
                    assert(a_idx <= ds.term_log[t_c].len()) by { reveal(durably_acked); }
                    assert(s.pers_log.len() > durable_index);
                    assert(s.vol_log.len() >= a_idx > durable_index);
                    assert(logs_agree_upto(s.pers_log, s.vol_log, durable_index)) by {
                        assert forall|j: int| 0 <= j < durable_index && j < s.pers_log.len() && j < s.vol_log.len()
                        implies s.pers_log[j].term == s.vol_log[j].term by {
                            assert(s.pers_log.take(a_idx as int)[j] == ds.term_log[t_c].take(a_idx as int)[j]);
                            assert(s.vol_log.take(a_idx as int)[j] == ds.term_log[t_c].take(a_idx as int)[j]);
                            assert(s.pers_log[j] == ds.term_log[t_c][j]);
                            assert(s.vol_log[j] == ds.term_log[t_c][j]);
                        }
                    }
                    assert(kept_longer);
                    assert(s_.pers_log =~= s.pers_log);
                } else {
                    assert(s_.pers_log.take(durable_index as int) =~= s.vol_log.take(durable_index as int));
                    assert(s_.pers_log.take(a_idx as int) =~= s.vol_log.take(a_idx as int));
                }
            }
        } else {
            reveal(durably_acked);
            let m = choose|m: nat| m >= a_idx && ds_.net.contains(AbsPkt {
                src: p,
                dst: ds_.term_leader[t_c],
                msg: AbsMsg::AppendResp { from: p, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
            });
            let ap = AbsPkt {
                src: p,
                dst: ds_.term_leader[t_c],
                msg: AbsMsg::AppendResp { from: p, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
            };
            assert(new_pkts.contains(ap));
            assert(p == i && t_c == s.pers_term && t_c == s.vol_term);
            reveal(wal_flush_valid);
            let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == ap.msg;
            assert(s.pending_wal_sends.contains(ap.msg));
            reveal(wal_msg_durable);
            assert(1 <= m <= s_.pers_log.len());
            assert(log_refines_term_logs(s_.pers_log, ds.term_log));
            lemma_logs_agree_upto_eq(s_.pers_log, s_.vol_log, m, ds.term_log);
            assert(s_.pers_log.take(m as int) =~= s_.vol_log.take(m as int));
            assert(a_idx <= m <= s.vol_log.len());
            assert(s.vol_log.take(m as int) =~= ds.term_log[t_c].take(m as int));
            assert(s.vol_log.take(a_idx as int) =~= ds.term_log[t_c].take(a_idx as int));
            assert(s_.pers_log.take(a_idx as int) =~= s_.vol_log.take(a_idx as int));
            assert(s_.pers_log.take(a_idx as int) =~= ds.term_log[t_c].take(a_idx as int));
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_step_persist_follower_wal(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    durable_index: nat,
    new_commit: nat,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        unanime_action_holds(
            UnanimeLabel::PersistFollowerWal { durable_index, new_commit },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            p.src == i && 0 <= p.dst < cfg.n && msg_dst_matches(p.dst, p.msg)
            && (exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg),
        ds_ == unanime_dstep_raw(
            cfg,
            ds,
            i,
            s_,
            UnanimeLabel::PersistFollowerWal { durable_index, new_commit },
            new_pkts,
        ),
    ensures
        unanime_dinv(cfg, ds_),
{
    let s = ds.nodes[i];
    reveal(wal_flush_valid);
    assert(log_refines_term_logs(s.vol_log, ds.term_log)
        && log_refines_term_logs(s.pers_log, ds.term_log)
        && log_last_term(s.vol_log) <= s.vol_term) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
    }
    lemma_log_refines_take(s.vol_log, durable_index as int, ds.term_log);

    assert(ds_.committed == ds.committed);
    assert(ds_.commit_quorums == ds.commit_quorums);
    assert(ds_.term_leader == ds.term_leader);
    assert(ds_.term_quorum == ds.term_quorum);
    assert(ds_.term_log == ds.term_log);
    assert(ds_.leader_durable_max == ds.leader_durable_max);
    assert(ds_.voted_hist == ds.voted_hist);
    assert(ds_.vote_cand_log == ds.vote_cand_log);
    assert(ds_.cand_req_log == ds.cand_req_log);
    assert(ds_.term_epoch == ds.term_epoch);
    assert(ds_.next_epoch == ds.next_epoch);
    assert(inv_voted_hist(cfg, ds_)) by { reveal(inv_voted_hist); }
    assert(inv_term_logs(cfg, ds_)) by { reveal(inv_term_logs); }
    assert(inv_cand_req_logs(cfg, ds_)) by { reveal(inv_cand_req_logs); }

    assert(inv_net_pkts(cfg, ds_)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(inv_net_pkts);
        assert forall|p: AbsPkt| #[trigger] new_pkts.contains(p) implies match p.msg {
            AbsMsg::AppendResp { from, to, term, match_idx } =>
                from == p.src && to == p.dst && term == s.pers_term && term == s.vol_term && term >= 1
                && ds.term_leader.contains_key(term) && ds.term_leader[term] == to
                && ds.term_log.contains_key(term)
                && 1 <= match_idx <= ds.term_log[term].len(),
            _ => false,
        } by {
            let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == p.msg;
            assert(s.pending_wal_sends.contains(p.msg));
            assert(s.pers_term >= msg_term(p.msg));
            assert(msg_term(p.msg) == s.vol_term);
            assert(s.pers_term <= s.vol_term);
            assert(msg_dst_matches(p.dst, p.msg));
        }
    }

    lemma_persist_fwal_inv_acked(cfg, ds, ds_, i, s_, durable_index, new_commit, sent, new_pkts);

    assert(inv_vote_preserves_acked(cfg, ds_)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(inv_vote_preserves_acked);
        reveal(inv_voted_hist);
        assert forall|v: int, t_hi: nat, t_c: nat, a_idx: nat|
            #![trigger ds_.vote_cand_log.contains_key((v, t_hi)), durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, v)]
            0 <= v < cfg.n && t_c < t_hi
            && ds_.vote_cand_log.contains_key((v, t_hi))
            && (!ds_.term_log.contains_key(t_hi) || ds_.term_quorum[t_hi].contains(v))
            && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, v)
            && (forall|t_m: nat| t_c < t_m && #[trigger] ds_.term_log.contains_key(t_m)
                && (!ds_.term_epoch.contains_key(t_hi) || ds_.term_epoch[t_m] < ds_.term_epoch[t_hi]) ==>
                    term_contains_prefix(ds_.term_log, t_m, t_c, a_idx))
        implies log_at_least_as_up_to_date(
            ds_.vote_cand_log[(v, t_hi)].0,
            ds_.vote_cand_log[(v, t_hi)].1,
            t_c,
            a_idx,
        ) by {
            if !durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, v) {
                reveal(durably_acked);
                let m = choose|m: nat| m >= a_idx && ds_.net.contains(AbsPkt {
                    src: v,
                    dst: ds_.term_leader[t_c],
                    msg: AbsMsg::AppendResp { from: v, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
                });
                let ap = AbsPkt {
                    src: v,
                    dst: ds_.term_leader[t_c],
                    msg: AbsMsg::AppendResp { from: v, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
                };
                assert(new_pkts.contains(ap));
                assert(v == i && t_c == s.pers_term);
                assert(s.pers_term < t_hi);
                assert(!ds.vote_cand_log.contains_key((i, t_hi)));
            }
        }
    }

    assert(inv_committed(cfg, ds_)) by {
        reveal(inv_committed);
        assert forall|t_c: nat, c_idx: nat| #[trigger] ds_.commit_quorums.contains_key((t_c, c_idx)) implies {
            let q = ds_.commit_quorums[(t_c, c_idx)];
            forall|p: int| #[trigger] q.contains(p) ==> durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, c_idx, p)
        } by {
            let q = ds.commit_quorums[(t_c, c_idx)];
            assert forall|p: int| #[trigger] q.contains(p) implies durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, c_idx, p) by {
                lemma_node_durably_acked_mono_unchanged(ds, ds_, t_c, c_idx, p);
            }
        }
    }

    assert(forall|t_c: nat, a_idx: nat, p: int|
        #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)]
        durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)
        && (p != i || t_c != s.pers_term)
        ==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, p)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(durably_acked);
        assert forall|t_c: nat, a_idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)]
            durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)
            && (p != i || t_c != s.pers_term)
        implies durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, p) by {
            if !(ds_.term_leader[t_c] == p && ds_.leader_durable_max.contains_key(t_c) && ds_.leader_durable_max[t_c] >= a_idx) {
                let m = choose|m: nat| m >= a_idx && ds_.net.contains(AbsPkt {
                    src: p,
                    dst: ds_.term_leader[t_c],
                    msg: AbsMsg::AppendResp { from: p, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
                });
                let ap = AbsPkt {
                    src: p,
                    dst: ds_.term_leader[t_c],
                    msg: AbsMsg::AppendResp { from: p, to: ds_.term_leader[t_c], term: t_c, match_idx: m },
                };
                if new_pkts.contains(ap) {
                    reveal(wal_flush_valid);
                    let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == ap.msg;
                    assert(s.pending_wal_sends.contains(ap.msg));
                    assert(p == i && t_c == s.pers_term);
                }
                assert(ds.net.contains(ap));
            }
        }
    }

    lemma_persist_fwal_inv_nodes(cfg, ds, ds_, i, s_, durable_index, new_commit, sent, new_pkts);
}

#[verifier::spinoff_prover]
proof fn lemma_step_recv_append_resp(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    from: int,
    to: int,
    term: nat,
    match_idx: nat,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
    rpkt: AbsPkt,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        ds.net.contains(rpkt),
        rpkt == (AbsPkt {
            src: from,
            dst: i,
            msg: AbsMsg::AppendResp { from, to, term, match_idx },
        }),
        unanime_action_holds(
            UnanimeLabel::RecvAppendResp { from, term, match_idx },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg,
        ds_ == unanime_dstep_raw(
            cfg,
            ds,
            i,
            s_,
            UnanimeLabel::RecvAppendResp { from, term, match_idx },
            new_pkts,
        ),
    ensures
        unanime_dinv(cfg, ds_),
{
    lemma_empty_pkts_from_empty_sent(i, new_pkts, sent);
    assert(ds_.net =~= ds.net);
    assert(ds_.net == ds.net);
    lemma_frame_node_only(cfg, ds, ds_, i);

    assert(to == i) by { reveal(inv_net_pkts); }
    assert(inv_acked_persistence(cfg, ds_)) by {
        reveal(inv_acked_persistence);
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
    }
    assert(inv_node_basic(cfg, ds_, i)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        if s_.role == AbsRole::Leader {
            assert forall|p: int| 0 <= p < cfg.n && p != i && #[trigger] s_.match_index.contains_key(p) && s_.match_index[p] > 0
            implies ds_.net.contains(AbsPkt {
                src: p,
                dst: i,
                msg: AbsMsg::AppendResp { from: p, to: i, term: s_.vol_term, match_idx: s_.match_index[p] },
            }) by {
                if term == ds.nodes[i].vol_term && p == from && match_idx > match_of(ds.nodes[i].match_index, from) {
                    assert(s_.match_index[from] == match_idx);
                    assert(ds.net.contains(rpkt));
                } else {
                    assert(ds.nodes[i].match_index.contains_key(p) && ds.nodes[i].match_index[p] == s_.match_index[p]);
                }
            }
        }
        if term > ds.nodes[i].vol_term && ds_.term_log.contains_key(s_.vol_term) {
            lemma_pers_matches_vol_refl(s_.pers_log, ds_.term_log[s_.vol_term]);
        }
        if s_.commit_index > 0 {
            lemma_committed_idx_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                ds.nodes[i].vol_term, s_.vol_term, s_.commit_index,
            );
        }
        assert forall|k: int| 0 <= k < s_.commit_index && k < s_.vol_log.len()
        implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.vol_log[k]) by {
            lemma_committed_at_or_before_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                ds.nodes[i].vol_term, s_.vol_term, (k + 1) as nat, s_.vol_log[k],
            );
        }
        assert forall|k: int| 0 <= k < s_.commit_index && k < s_.pers_log.len()
        implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.pers_log[k]) by {
            lemma_committed_at_or_before_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                ds.nodes[i].vol_term, s_.vol_term, (k + 1) as nat, s_.pers_log[k],
            );
        }
        if s_.staged_leader_commit > 0 {
            lemma_committed_idx_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                ds.nodes[i].vol_term, s_.vol_term, s_.staged_leader_commit,
            );
        }
        assert forall|k: int| 0 <= k < s_.staged_leader_commit && k < s_.vol_log.len()
        implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.vol_log[k]) by {
            lemma_committed_at_or_before_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                ds.nodes[i].vol_term, s_.vol_term, (k + 1) as nat, s_.vol_log[k],
            );
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_step_recv_append_reject(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    from: int,
    to: int,
    term: nat,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
    rpkt: AbsPkt,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        ds.net.contains(rpkt),
        rpkt == (AbsPkt {
            src: from,
            dst: i,
            msg: AbsMsg::AppendReject { from, to, term },
        }),
        unanime_action_holds(
            UnanimeLabel::RecvAppendReject { from, term },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg,
        ds_ == unanime_dstep_raw(
            cfg,
            ds,
            i,
            s_,
            UnanimeLabel::RecvAppendReject { from, term },
            new_pkts,
        ),
    ensures
        unanime_dinv(cfg, ds_),
{
    lemma_empty_pkts_from_empty_sent(i, new_pkts, sent);
    assert(ds_.net =~= ds.net);
    assert(ds_.net == ds.net);
    lemma_frame_node_only(cfg, ds, ds_, i);

    assert(inv_acked_persistence(cfg, ds_)) by {
        reveal(inv_acked_persistence);
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
    }
    assert(inv_node_basic(cfg, ds_, i)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        if term > ds.nodes[i].vol_term && ds_.term_log.contains_key(s_.vol_term) {
            lemma_pers_matches_vol_refl(s_.pers_log, ds_.term_log[s_.vol_term]);
        }
        if s_.commit_index > 0 {
            lemma_committed_idx_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                ds.nodes[i].vol_term, s_.vol_term, s_.commit_index,
            );
        }
        assert forall|k: int| 0 <= k < s_.commit_index && k < s_.vol_log.len()
        implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.vol_log[k]) by {
            lemma_committed_at_or_before_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                ds.nodes[i].vol_term, s_.vol_term, (k + 1) as nat, s_.vol_log[k],
            );
        }
        assert forall|k: int| 0 <= k < s_.commit_index && k < s_.pers_log.len()
        implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.pers_log[k]) by {
            lemma_committed_at_or_before_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                ds.nodes[i].vol_term, s_.vol_term, (k + 1) as nat, s_.pers_log[k],
            );
        }
        if s_.staged_leader_commit > 0 {
            lemma_committed_idx_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                ds.nodes[i].vol_term, s_.vol_term, s_.staged_leader_commit,
            );
        }
        assert forall|k: int| 0 <= k < s_.staged_leader_commit && k < s_.vol_log.len()
        implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.vol_log[k]) by {
            lemma_committed_at_or_before_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                ds.nodes[i].vol_term, s_.vol_term, (k + 1) as nat, s_.vol_log[k],
            );
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_advance_commit_inv_net_pkts(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    t: nat,
    new_commit: nat,
    quorum: Set<int>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        ds_.net == ds.net,
        ds_.term_log == ds.term_log,
        ds_.term_leader == ds.term_leader,
        ds_.voted_hist == ds.voted_hist,
        ds_.vote_cand_log == ds.vote_cand_log,
        ds_.cand_req_log == ds.cand_req_log,
        ds_.nodes.len() == cfg.n,
        forall|j: int| 0 <= j < cfg.n ==> ds_.nodes[j].pers_term == ds.nodes[j].pers_term,
        ds.committed.subset_of(ds_.committed),
        ds_.commit_quorums == ds.commit_quorums.insert((t, new_commit), quorum),
    ensures
        inv_net_pkts(cfg, ds_),
{
    reveal(inv_net_pkts);
    assert forall|p: AbsPkt| #[trigger] ds_.net.contains(p) implies ({
        &&& 0 <= p.src < cfg.n
        &&& 0 <= p.dst < cfg.n
        &&& match p.msg {
            AbsMsg::VoteReq { from, term: mt, last_log_term, last_log_idx } =>
                from == p.src && mt >= 1
                && ds_.nodes[from].pers_term >= mt
                && ds_.voted_hist.contains_key((from, mt))
                && ds_.voted_hist[(from, mt)] == from
                && ds_.cand_req_log.contains_key((from, mt))
                && last_log_term == log_last_term(ds_.cand_req_log[(from, mt)])
                && last_log_idx == log_last_idx(ds_.cand_req_log[(from, mt)]),
            AbsMsg::VoteResp { from, to, term: mt, granted } =>
                from == p.src && to == p.dst
                && ds_.nodes[from].pers_term >= mt
                && (granted ==> mt >= 1
                    && ds_.voted_hist.contains_key((from, mt))
                    && ds_.voted_hist[(from, mt)] == to
                    && ds_.vote_cand_log.contains_key((from, mt))
                    && ds_.cand_req_log.contains_key((to, mt))
                    && ds_.vote_cand_log[(from, mt)] == (
                        log_last_term(ds_.cand_req_log[(to, mt)]),
                        log_last_idx(ds_.cand_req_log[(to, mt)]),
                    )),
            AbsMsg::AppendReq { from, term: mt, prev_idx, prev_term, idx, entry, leader_commit } =>
                from == p.src && mt >= 1
                && ds_.term_leader.contains_key(mt) && ds_.term_leader[mt] == from
                && ds_.term_log.contains_key(mt)
                && idx == prev_idx + 1
                && 1 <= idx <= ds_.term_log[mt].len()
                && ds_.term_log[mt][(idx - 1) as int] == entry
                && (prev_idx == 0 || ds_.term_log[mt][(prev_idx - 1) as int].term == prev_term)
                && leader_commit <= ds_.term_log[mt].len()
                && (forall|j: int| 0 <= j < leader_commit && j < ds_.term_log[mt].len() ==>
                    ds_.committed.contains(((j + 1) as nat, ds_.term_log[mt][j]))
                    && committed_at_or_before(ds_.commit_quorums, ds_.term_log, mt, (j + 1) as nat, ds_.term_log[mt][j])),
            AbsMsg::Heartbeat { from, term: mt, prev_idx, prev_term, leader_commit } =>
                from == p.src && mt >= 1
                && ds_.term_leader.contains_key(mt) && ds_.term_leader[mt] == from
                && ds_.term_log.contains_key(mt)
                && prev_idx <= ds_.term_log[mt].len()
                && (prev_idx == 0 || ds_.term_log[mt][(prev_idx - 1) as int].term == prev_term)
                && leader_commit <= ds_.term_log[mt].len()
                && (forall|j: int| 0 <= j < leader_commit && j < ds_.term_log[mt].len() ==>
                    ds_.committed.contains(((j + 1) as nat, ds_.term_log[mt][j]))
                    && committed_at_or_before(ds_.commit_quorums, ds_.term_log, mt, (j + 1) as nat, ds_.term_log[mt][j])),
            AbsMsg::AppendResp { from, to, term: mt, match_idx } =>
                from == p.src && to == p.dst && mt >= 1
                && ds_.nodes[from].pers_term >= mt
                && ds_.term_leader.contains_key(mt) && ds_.term_leader[mt] == to
                && ds_.term_log.contains_key(mt)
                && 1 <= match_idx <= ds_.term_log[mt].len(),
            AbsMsg::AppendReject { from, to, term: mt } =>
                from == p.src && to == p.dst
                && ds_.nodes[from].pers_term >= mt,
        }
    }) by {
        assert(ds.net.contains(p));
        match p.msg {
            AbsMsg::AppendReq { term: mt, leader_commit, .. }
            | AbsMsg::Heartbeat { term: mt, leader_commit, .. } => {
                assert forall|j: int| 0 <= j < leader_commit && j < ds_.term_log[mt].len()
                implies ds_.committed.contains(((j + 1) as nat, ds_.term_log[mt][j]))
                    && committed_at_or_before(ds_.commit_quorums, ds_.term_log, mt, (j + 1) as nat, ds_.term_log[mt][j]) by {
                    assert(ds.committed.contains(((j + 1) as nat, ds.term_log[mt][j])));
                    lemma_committed_at_or_before_mono(
                        ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                        mt, mt, (j + 1) as nat, ds.term_log[mt][j],
                    );
                }
            }
            _ => {}
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_advance_commit_inv_committed(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    t: nat,
    new_commit: nat,
    quorum: Set<int>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        is_quorum(quorum, cfg.n),
        ds.term_log.contains_key(t),
        ds.term_log[t] == ds.nodes[i].vol_log,
        1 <= new_commit <= ds.nodes[i].vol_log.len(),
        ds.nodes[i].vol_log[(new_commit - 1) as int].term == t,
        ds_.net == ds.net,
        ds_.term_log == ds.term_log,
        ds_.term_leader == ds.term_leader,
        ds_.leader_durable_max == ds.leader_durable_max,
        ds_.committed == ds.committed.union(committed_prefix(ds.nodes[i].vol_log, new_commit)),
        ds_.commit_quorums == ds.commit_quorums.insert((t, new_commit), quorum),
        forall|p: int| #[trigger] quorum.contains(p) ==>
            durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t, new_commit, p),
        forall|t_hi: nat| t_hi > t && #[trigger] ds.term_log.contains_key(t_hi) ==>
            term_contains_prefix(ds.term_log, t_hi, t, new_commit),
    ensures
        inv_committed(cfg, ds_),
{
    let s = ds.nodes[i];
    reveal(inv_committed);
    assert forall|idx: nat, e: AbsEntry| #[trigger] ds_.committed.contains((idx, e)) implies
        exists|t_c: nat, c_idx: nat|
            ds_.commit_quorums.contains_key((t_c, c_idx))
            && is_quorum(ds_.commit_quorums[(t_c, c_idx)], cfg.n)
            && ds_.term_log.contains_key(t_c)
            && 1 <= idx <= c_idx <= ds_.term_log[t_c].len()
            && ds_.term_log[t_c][(c_idx - 1) as int].term == t_c
            && ds_.term_log[t_c][(idx - 1) as int] == e by {
        if ds.committed.contains((idx, e)) {
            let (t_c, c_idx) = choose|t_c: nat, c_idx: nat|
                ds.commit_quorums.contains_key((t_c, c_idx))
                && is_quorum(ds.commit_quorums[(t_c, c_idx)], cfg.n)
                && ds.term_log.contains_key(t_c)
                && 1 <= idx <= c_idx <= ds.term_log[t_c].len()
                && ds.term_log[t_c][(c_idx - 1) as int].term == t_c
                && ds.term_log[t_c][(idx - 1) as int] == e;
            assert(ds_.commit_quorums.contains_key((t_c, c_idx)));
        } else {
            lemma_committed_prefix_mem(s.vol_log, new_commit, (idx, e));
            assert(ds_.commit_quorums.contains_key((t, new_commit)));
        }
    }
    assert forall|t_c: nat, c_idx: nat| #[trigger] ds_.commit_quorums.contains_key((t_c, c_idx)) implies {
        let q = ds_.commit_quorums[(t_c, c_idx)];
        &&& is_quorum(q, cfg.n)
        &&& ds_.term_log.contains_key(t_c)
        &&& 1 <= c_idx <= ds_.term_log[t_c].len()
        &&& ds_.term_log[t_c][(c_idx - 1) as int].term == t_c
        &&& commit_quorum_prefix_in_committed(ds_.committed, ds_.term_log[t_c], c_idx)
        &&& (forall|p: int| #[trigger] q.contains(p) ==> durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, c_idx, p))
        &&& (forall|t_hi: nat| t_hi > t_c && #[trigger] ds_.term_log.contains_key(t_hi) ==>
            term_contains_prefix(ds_.term_log, t_hi, t_c, c_idx))
    } by {
        if t_c == t && c_idx == new_commit {
            lemma_commit_quorum_prefix_intro(ds_.committed, ds_.term_log[t], new_commit);
        } else {
            lemma_commit_quorum_prefix_extend(ds.committed, ds_.committed, ds.term_log[t_c], ds_.term_log[t_c], c_idx);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_step_advance_commit(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    new_commit: nat,
    quorum: Set<int>,
    now: nat,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        unanime_action_holds(
            UnanimeLabel::AdvanceCommit { new_commit, quorum, now },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg,
        ds_ == unanime_dstep_raw(
            cfg,
            ds,
            i,
            s_,
            UnanimeLabel::AdvanceCommit { new_commit, quorum, now },
            new_pkts,
        ),
    ensures
        unanime_dinv(cfg, ds_),
{
    lemma_empty_pkts_from_empty_sent(i, new_pkts, sent);
    assert(ds_.net =~= ds.net);
    assert(ds_.net == ds.net);
    lemma_servers_props(cfg.n);

    let s = ds.nodes[i];
    let t = s.vol_term;
    assert(ds.term_leader.contains_key(t) && ds.term_leader[t] == i
        && ds.term_log.contains_key(t) && ds.term_log[t] == s.vol_log
        && ds.leader_durable_max.contains_key(t) && ds.leader_durable_max[t] >= s.pers_log.len()
        && match_of(s.match_index, i) <= s.pers_log.len()) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
    }

    assert forall|p: int| #[trigger] quorum.contains(p) implies durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t, new_commit, p) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(durably_acked);
        assert(servers(cfg.n).contains(p));
        assert(0 <= p < cfg.n);
        let m = match_of(s.match_index, p);
        assert(m >= new_commit >= 1);
        if p == i {
            assert(m <= s.pers_log.len() <= ds.leader_durable_max[t]);
        } else {
            assert(s.match_index.contains_key(p));
            let ap = AbsPkt {
                src: p,
                dst: i,
                msg: AbsMsg::AppendResp { from: p, to: i, term: t, match_idx: m },
            };
            assert(ds.net.contains(ap));
        }
    }

    assert forall|t_hi: nat| t_hi > t && #[trigger] ds.term_log.contains_key(t_hi)
    implies term_contains_prefix(ds.term_log, t_hi, t, new_commit) by {
        lemma_quorum_acked_in_higher_term(cfg, ds, t, new_commit, quorum, t_hi);
    }

    assert(ds_.term_log == ds.term_log);
    assert(ds_.term_leader == ds.term_leader);
    assert(ds_.term_quorum == ds.term_quorum);
    assert(ds_.leader_durable_max == ds.leader_durable_max);
    assert(ds_.voted_hist == ds.voted_hist);
    assert(ds_.vote_cand_log == ds.vote_cand_log);
    assert(ds_.cand_req_log == ds.cand_req_log);
    assert(ds_.term_epoch == ds.term_epoch);
    assert(ds_.next_epoch == ds.next_epoch);
    assert(inv_voted_hist(cfg, ds_)) by { reveal(inv_voted_hist); }
    assert(inv_term_logs(cfg, ds_)) by { reveal(inv_term_logs); }
    lemma_advance_commit_inv_net_pkts(cfg, ds, ds_, i, t, new_commit, quorum);
    assert(inv_cand_req_logs(cfg, ds_)) by { reveal(inv_cand_req_logs); }
    assert(inv_acked_persistence(cfg, ds_)) by { reveal(inv_acked_persistence); }
    assert(inv_vote_preserves_acked(cfg, ds_)) by { reveal(inv_vote_preserves_acked); }
    lemma_advance_commit_inv_committed(cfg, ds, ds_, i, t, new_commit, quorum);

    assert forall|j: int| 0 <= j < cfg.n implies #[trigger] inv_node_basic(cfg, ds_, j) by {
        assert(inv_node_basic(cfg, ds, j));
        reveal(inv_node_basic);
        if j == i {
            lemma_committed_idx_intro(ds_.commit_quorums, ds_.term_log, t, new_commit, t, new_commit);
            assert forall|k: int| 0 <= k < new_commit implies
                ds_.committed.contains(((k + 1) as nat, s.vol_log[k]))
                && committed_at_or_before(ds_.commit_quorums, ds_.term_log, t, (k + 1) as nat, s.vol_log[k]) by {
                lemma_committed_prefix_mem(s.vol_log, new_commit, ((k + 1) as nat, s.vol_log[k]));
                lemma_committed_at_or_before_intro(
                    ds_.commit_quorums, ds_.term_log, t, new_commit, t, (k + 1) as nat, s.vol_log[k],
                );
            }
            assert forall|k: int| 0 <= k < new_commit && k < s.pers_log.len()
            implies ds_.committed.contains(((k + 1) as nat, s.pers_log[k]))
                && committed_at_or_before(ds_.commit_quorums, ds_.term_log, t, (k + 1) as nat, s.pers_log[k]) by {
                assert(is_prefix(s.pers_log, s.vol_log));
                assert(s.pers_log[k] == s.vol_log[k]);
                lemma_committed_prefix_mem(s.vol_log, new_commit, ((k + 1) as nat, s.vol_log[k]));
                lemma_committed_at_or_before_intro(
                    ds_.commit_quorums, ds_.term_log, t, new_commit, t, (k + 1) as nat, s.vol_log[k],
                );
            }
            if s_.staged_leader_commit > 0 {
                lemma_committed_idx_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    t, t, s_.staged_leader_commit,
                );
            }
            assert forall|k: int| 0 <= k < s_.staged_leader_commit && k < s.vol_log.len() implies
                committed_at_or_before(ds_.commit_quorums, ds_.term_log, t, (k + 1) as nat, s.vol_log[k]) by {
                lemma_committed_at_or_before_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    t, t, (k + 1) as nat, s.vol_log[k],
                );
            }
        } else {
            if ds_.nodes[j].commit_index > 0 {
                lemma_committed_idx_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    ds.nodes[j].vol_term, ds_.nodes[j].vol_term, ds_.nodes[j].commit_index,
                );
            }
            assert forall|k: int| 0 <= k < ds_.nodes[j].commit_index && k < ds_.nodes[j].vol_log.len()
            implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, ds_.nodes[j].vol_term, (k + 1) as nat, ds_.nodes[j].vol_log[k]) by {
                lemma_committed_at_or_before_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    ds.nodes[j].vol_term, ds_.nodes[j].vol_term, (k + 1) as nat, ds.nodes[j].vol_log[k],
                );
            }
            assert forall|k: int| 0 <= k < ds_.nodes[j].commit_index && k < ds_.nodes[j].pers_log.len()
            implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, ds_.nodes[j].vol_term, (k + 1) as nat, ds_.nodes[j].pers_log[k]) by {
                lemma_committed_at_or_before_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    ds.nodes[j].vol_term, ds_.nodes[j].vol_term, (k + 1) as nat, ds.nodes[j].pers_log[k],
                );
            }
            if ds_.nodes[j].staged_leader_commit > 0 {
                lemma_committed_idx_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    ds.nodes[j].vol_term, ds_.nodes[j].vol_term, ds_.nodes[j].staged_leader_commit,
                );
            }
            assert forall|k: int| 0 <= k < ds_.nodes[j].staged_leader_commit && k < ds_.nodes[j].vol_log.len()
            implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, ds_.nodes[j].vol_term, (k + 1) as nat, ds_.nodes[j].vol_log[k]) by {
                lemma_committed_at_or_before_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    ds.nodes[j].vol_term, ds_.nodes[j].vol_term, (k + 1) as nat, ds.nodes[j].vol_log[k],
                );
            }
        }
    }
}

proof fn lemma_step_lease_guard_read(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    key: nat,
    now: nat,
    mode_b: bool,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        unanime_action_holds(
            UnanimeLabel::LeaseGuardRead { key, now, mode_b },
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg,
        ds_ == unanime_dstep_raw(cfg, ds, i, s_, UnanimeLabel::LeaseGuardRead { key, now, mode_b }, new_pkts),
    ensures
        unanime_dinv(cfg, ds_),
{
    lemma_empty_pkts_from_empty_sent(i, new_pkts, sent);
    assert(ds_.nodes =~= ds.nodes);
    assert(ds_.net =~= ds.net);
    assert(ds_ == ds);
}

proof fn lemma_step_crash_and_restart(
    cfg: UnanimeCfg,
    ds: UnanimeDState,
    ds_: UnanimeDState,
    i: int,
    s_: AbsNodeState,
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        unanime_action_holds(
            UnanimeLabel::CrashAndRestart,
            ds.nodes[i],
            s_,
            UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta },
            sent,
        ),
        forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==>
            exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg,
        ds_ == unanime_dstep_raw(cfg, ds, i, s_, UnanimeLabel::CrashAndRestart, new_pkts),
    ensures
        unanime_dinv(cfg, ds_),
{
    lemma_empty_pkts_from_empty_sent(i, new_pkts, sent);
    assert(ds_.net =~= ds.net);
    assert(ds_.net == ds.net);
    lemma_frame_node_only(cfg, ds, ds_, i);

    assert(inv_acked_persistence(cfg, ds_)) by {
        reveal(inv_acked_persistence);
    }
    assert(inv_node_basic(cfg, ds_, i)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        assert(s_.pers_term == ds.nodes[i].pers_term);
        assert(s_.pers_voted_for == ds.nodes[i].pers_voted_for);
        assert(s_.pers_log == ds.nodes[i].pers_log);
        assert(s_.vol_log == ds.nodes[i].pers_log);
        assert(s_.vol_term == ds.nodes[i].pers_term);
        if ds_.term_log.contains_key(s_.vol_term) {
            lemma_pers_matches_vol_refl(s_.pers_log, ds_.term_log[s_.vol_term]);
        }
    }
}

// ---------------------------------------------------------------------------
// ComposeProtocol, RunProtocol, ExecBridge (`!at_close()` for CrashRun!)
// ---------------------------------------------------------------------------

impl ComposeProtocol for UnanimeProto {
    type Cfg = UnanimeCfg;
    type DState = UnanimeDState;

    open spec fn n(cfg: Self::Cfg) -> int {
        cfg.n
    }

    open spec fn cfg_ok(cfg: Self::Cfg) -> bool {
        1 <= cfg.n <= 7
    }

    open spec fn consts(cfg: Self::Cfg, i: int) -> Self::Consts {
        UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta }
    }

    open spec fn init_of(_cfg: Self::Cfg, _i: int) -> Self::State {
        init_node_state()
    }

    open spec fn node_of(ds: Self::DState, i: int) -> Self::State {
        ds.nodes[i]
    }

    open spec fn dinit(cfg: Self::Cfg) -> Self::DState {
        unanime_dinit(cfg)
    }

    open spec fn dstep(cfg: Self::Cfg, ds: Self::DState, i: int, log: Seq<Entry<Self>>, k: int) -> Self::DState {
        unanime_dstep_raw(
            cfg,
            ds,
            i,
            seg_post_from::<Self>(init_node_state(), log, k),
            seg_label::<Self>(log, k),
            pkts_from_log_segment(i, log, seg_lo::<Self>(log, k), seg_hi::<Self>(log, k) - 1),
        )
    }

    open spec fn dnext(cfg: Self::Cfg, ds: Self::DState, ds_: Self::DState) -> bool {
        unanime_dnext(cfg, ds, ds_)
    }

    open spec fn dinv(cfg: Self::Cfg, ds: Self::DState) -> bool {
        unanime_dinv(cfg, ds)
    }

    open spec fn admits(cfg: Self::Cfg, ds: Self::DState, i: int, log: Seq<Entry<Self>>, k: int) -> bool {
        &&& (segment_consumed(i, log, k) matches Some(p) ==> ds.net.contains(p))
        &&& (forall|t: int| seg_lo::<Self>(log, k) <= t < seg_hi::<Self>(log, k) - 1
            && (#[trigger] log[t]) is Send ==>
                0 <= log[t]->Send_0 < cfg.n && msg_dst_matches(log[t]->Send_0, log[t]->Send_1))
    }

    proof fn lemma_init(cfg: Self::Cfg) {
        lemma_dinit_ok(cfg);
    }

    proof fn lemma_step(cfg: Self::Cfg, ds: Self::DState, i: int, log: Seq<Entry<Self>>, k: int) {
        lemma_dstep_ok(cfg, ds, i, log, k);
    }
}

impl RunProtocol for UnanimeProto {
    type Pkt = AbsPkt;

    open spec fn consumed(_cfg: Self::Cfg, i: int, log: Seq<Entry<Self>>, k: int) -> Option<Self::Pkt> {
        segment_consumed(i, log, k)
    }

    open spec fn emits(_cfg: Self::Cfg, j: int, log: Seq<Entry<Self>>, k: int, p: Self::Pkt) -> bool {
        pkts_from_log_segment(j, log, seg_lo::<Self>(log, k), seg_hi::<Self>(log, k) - 1).contains(p)
    }

    open spec fn in_net(_cfg: Self::Cfg, ds: Self::DState, p: Self::Pkt) -> bool {
        ds.net.contains(p)
    }

    open spec fn node_scope(cfg: Self::Cfg, _i: int, log: Seq<Entry<Self>>) -> bool {
        forall|t: int| 0 <= t < log.len() && (#[trigger] log[t]) is Send ==>
            0 <= log[t]->Send_0 < cfg.n && msg_dst_matches(log[t]->Send_0, log[t]->Send_1)
    }

    proof fn lemma_emits_in_net(cfg: Self::Cfg, ds: Self::DState, j: int, log: Seq<Entry<Self>>, k: int, p: Self::Pkt) {
        assert(Self::dstep(cfg, ds, j, log, k).net.contains(p));
    }

    proof fn lemma_in_net_kept(cfg: Self::Cfg, ds: Self::DState, j: int, log: Seq<Entry<Self>>, k: int, p: Self::Pkt) {
        assert(Self::dstep(cfg, ds, j, log, k).net.contains(p));
    }

    proof fn lemma_admits(cfg: Self::Cfg, ds: Self::DState, i: int, log: Seq<Entry<Self>>, k: int) {
        lemma_boundaries_basic::<Self>(log);
        lemma_boundaries_adjacent::<Self>(log, k);
    }
}

/// Wire bridge for `UnanimeProto` with `at_close() == false` (unlocks both `theorem_exec_run`
/// and `ghost_log_crash::theorem_crash_run`!).
pub struct UnanimeBridge;

impl ExecBridge<UnanimeProto> for UnanimeBridge {
    type Wire = AbsPkt;

    open spec fn reads(&self, _cfg: UnanimeCfg, i: int, e: Entry<UnanimeProto>, w: AbsPkt) -> bool {
        w.dst == i && e == Entry::<UnanimeProto>::Recv(w.src, w.msg)
    }

    open spec fn recorded(&self, _cfg: UnanimeCfg, j: int, l: Seq<Entry<UnanimeProto>>, w: AbsPkt) -> bool {
        w.src == j && exists|t: int| 0 <= t < l.len() && l[t] == Entry::<UnanimeProto>::Send(w.dst, w.msg)
    }

    open spec fn dst(&self, _cfg: UnanimeCfg, w: AbsPkt) -> int {
        w.dst
    }

    open spec fn is_rcv(&self, e: Entry<UnanimeProto>) -> bool {
        e is Recv
    }

    open spec fn rcv_pos(&self, _cfg: UnanimeCfg, log: Seq<Entry<UnanimeProto>>, k: int) -> int {
        trig_pos::<UnanimeProto>(log, k)
    }

    open spec fn at_close(&self) -> bool {
        false
    }

    proof fn lemma_consumed_pos(&self, _cfg: UnanimeCfg, _i: int, log: Seq<Entry<UnanimeProto>>, k: int) {
        lemma_boundaries_basic::<UnanimeProto>(log);
        lemma_boundaries_adjacent::<UnanimeProto>(log, k);
        lemma_opener_pos::<UnanimeProto>(log, seg_hi::<UnanimeProto>(log, k) - 1);
        assert(seg_trig::<UnanimeProto>(log, k) is Some);
    }

    proof fn lemma_bridge(
        &self,
        cfg: UnanimeCfg,
        i: int,
        li: Seq<Entry<UnanimeProto>>,
        k: int,
        j: int,
        lj: Seq<Entry<UnanimeProto>>,
        h: int,
        w: AbsPkt,
    ) {
        lemma_boundaries_basic::<UnanimeProto>(li);
        lemma_boundaries_adjacent::<UnanimeProto>(li, k);
        lemma_opener_pos::<UnanimeProto>(li, seg_hi::<UnanimeProto>(li, k) - 1);
        let p = UnanimeProto::consumed(cfg, i, li, k).unwrap();
        assert(p == w);
        let t = choose|t: int| 0 <= t < lj.take(h).len()
            && lj.take(h)[t] == Entry::<UnanimeProto>::Send(w.dst, w.msg);
        assert(lj[t] == Entry::<UnanimeProto>::Send(w.dst, w.msg));
        assert(!is_close::<UnanimeProto>(lj[t]));
        assert(!is_mark::<UnanimeProto>(lj[t]));
        let k1 = lemma_seg_containing::<UnanimeProto>(lj, t);
        lemma_boundaries_basic::<UnanimeProto>(lj);
        lemma_boundaries_adjacent::<UnanimeProto>(lj, k1);
        assert(is_close::<UnanimeProto>(lj[seg_hi::<UnanimeProto>(lj, k1) - 1]));
        assert(t < seg_hi::<UnanimeProto>(lj, k1) - 1);
        lemma_pkts_from_log_segment_mem(j, lj, seg_lo::<UnanimeProto>(lj, k1), seg_hi::<UnanimeProto>(lj, k1) - 1, p);
        assert(UnanimeProto::emits(cfg, j, lj, k1, p));
    }
}

// ---------------------------------------------------------------------------
// Phase 2 Top Spec Safety Theorem over Raw Distributed Behaviors
// ---------------------------------------------------------------------------

/// Every state of any finite distributed behavior starting at `unanime_dinit(cfg)`
/// and advancing by raw `unanime_dnext(cfg, ..)` satisfies `unanime_safety(cfg, ..)`:
/// Election Safety, Log Matching, State Machine Safety, Leader Completeness,
/// Deferred-Persistence Safety (Rules P1-P2), and LeaseGuard Read Safety.
pub proof fn theorem_spec_safety(cfg: UnanimeCfg, trace: Seq<UnanimeDState>)
    requires
        1 <= cfg.n <= 7,
        trace.len() >= 1,
        trace[0] == unanime_dinit(cfg),
        forall|k: int| 0 <= k < trace.len() - 1 ==>
            unanime_dnext(cfg, #[trigger] trace[k], trace[k + 1]),
    ensures
        forall|k: int| 0 <= k < trace.len() ==> unanime_dinv(cfg, #[trigger] trace[k]),
        forall|k: int| 0 <= k < trace.len() ==> unanime_safety(cfg, #[trigger] trace[k]),
    decreases trace.len(),
{
    if trace.len() == 1 {
        lemma_dinit_ok(cfg);
    } else {
        let prev = trace.drop_last();
        theorem_spec_safety(cfg, prev);
        let last_idx = (trace.len() - 1) as int;
        assert(prev[last_idx - 1] == trace[last_idx - 1]);
        assert(unanime_dinv(cfg, trace[last_idx - 1]));
        assert(unanime_dnext(cfg, trace[last_idx - 1], trace[last_idx]));
        let (i, log, k) = choose|i: int, log: Seq<Entry<UnanimeProto>>, k: int|
            0 <= i < cfg.n
            && node_cert_from::<UnanimeProto>(init_node_state(), log, UnanimeConsts { id: i, n: cfg.n, lease_delta: cfg.lease_delta })
            && 0 <= k < nsegs::<UnanimeProto>(log)
            && trace[last_idx - 1].nodes[i] == seg_pre_from::<UnanimeProto>(init_node_state(), log, k)
            && (segment_consumed(i, log, k) matches Some(p) ==> trace[last_idx - 1].net.contains(p))
            && (forall|t: int| seg_lo::<UnanimeProto>(log, k) <= t < seg_hi::<UnanimeProto>(log, k) - 1
                && (#[trigger] log[t]) is Send ==>
                    0 <= log[t]->Send_0 < cfg.n && msg_dst_matches(log[t]->Send_0, log[t]->Send_1))
            && trace[last_idx] == unanime_dstep_raw(
                cfg,
                trace[last_idx - 1],
                i,
                seg_post_from::<UnanimeProto>(init_node_state(), log, k),
                seg_label::<UnanimeProto>(log, k),
                pkts_from_log_segment(i, log, seg_lo::<UnanimeProto>(log, k), seg_hi::<UnanimeProto>(log, k) - 1),
            );
        lemma_dstep_ok(cfg, trace[last_idx - 1], i, log, k);
        lemma_dinv_implies_safety(cfg, trace[last_idx]);
        assert forall|m: int| 0 <= m < trace.len() implies
            unanime_dinv(cfg, #[trigger] trace[m]) && unanime_safety(cfg, trace[m]) by {
            if m < last_idx {
                assert(trace[m] == prev[m]);
            }
        }
    }
}

} // verus!
