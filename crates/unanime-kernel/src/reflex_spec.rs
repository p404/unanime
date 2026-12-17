//! Phase 2 abstract distributed specification, inductive safety proofs, and ReFlex
//! composition bridge (`LogProtocol`, `LocalInv`, `ComposeProtocol`, `RunProtocol`,
//! `ExecBridge`) for `unanime-kernel`.
//!
//! Co-designed 1-to-1 with `specs/tla/UnanimeBase.tla` and `crates/unanime-kernel/src/machine.rs`
//! (Wave 1 scope: disjoint-term election, `PersistAck(HardState|Wal)` barriers,
//! forward-before-leader-sync `Propose`, `AppendReq`/`AppendResp`, quorum commit advancement,
//! `CrashAndRestart`, and LeaseGuard Mode A/B read authorization).

#![cfg(verus_keep_ghost)]

use vstd::prelude::*;
use reflex_ghost_log::ghost_log_core::{
    Entry, LogProtocol, boundaries, close_label, is_close, is_mark, last_boundary,
    lemma_boundaries_basic, replay_from, sends_between,
};
use reflex_ghost_log::ghost_log_local::{LocalInv, routed, wf};
use reflex_ghost_log::ghost_log_compose::{
    ComposeProtocol, behavior_of, count, ds_at, lemma_boundaries_adjacent, lemma_seg_facts,
    node_cert_from, nsegs, seg_hi, seg_label, seg_lo, seg_post_from, seg_pre_from, seg_sent,
    seg_trig,
};
use reflex_ghost_log::ghost_log_run::RunProtocol;
use reflex_ghost_log::ghost_log_exec::{
    ExecBridge, lemma_opener_pos, lemma_seg_containing, trig_pos,
};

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
    AppendResp {
        from: int,
        to: int,
        term: nat,
        match_idx: nat,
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

/// Abstract protocol action labels (1-to-1 with `UnanimeBase.tla` + split PersistAck).
pub enum UnanimeLabel {
    /// Stage disjoint owned term & self-vote; queue `VoteReq` behind `PersistHardState` (Rule P1).
    StartElection { next_term: nat },
    /// Complete superblock `PersistAck(HardState)`, releasing held `VoteReq`/`VoteResp`.
    PersistHardState { term: nat, voted_for: int },
    /// Receive `VoteReq`; stage term/vote and queue `VoteResp` behind `PersistHardState`
    /// (or immediately emit reject if `pers_term >= term && !grant`).
    RecvVoteReq {
        from: int,
        term: nat,
        last_log_term: nat,
        last_log_idx: nat,
        grant: bool,
    },
    /// Receive `VoteResp`; step down on higher term, or tally vote & become Leader when quorum + durable term.
    RecvVoteResp {
        from: int,
        term: nat,
        granted: bool,
    },
    /// Leader appends to `vol_log` and forwards `AppendReq` BEFORE local WAL sync (Rule P2; match_index unchanged!).
    ProposeAndForward { entry: AbsEntry },
    /// Leader retransmits an existing `vol_log` entry `idx` to peer `dst`.
    ReplicateExisting { idx: nat, dst: int },
    /// Leader local WAL `PersistAck`: advances `pers_log` along `vol_log` and `match_index[id] = durable_index`.
    PersistLeaderWal { durable_index: nat },
    /// Follower receives `AppendReq`, stages `vol_log` (Rule 3 duplicate-safe), and queues `AppendResp` behind WAL sync.
    RecvAppendReq {
        from: int,
        term: nat,
        prev_idx: nat,
        prev_term: nat,
        entry: AbsEntry,
        leader_commit: nat,
    },
    /// Follower local WAL `PersistAck`: advances `pers_log`, updates `commit_index`, releases held `AppendResp`.
    PersistFollowerWal { durable_index: nat, new_commit: nat },
    /// Leader receives `AppendResp` and monotonically advances `match_index[from]`.
    RecvAppendResp {
        from: int,
        term: nat,
        match_idx: nat,
    },
    /// Leader advances `commit_index` on durable quorum + current-term entry + LeaseGuard deferral.
    AdvanceCommit { new_commit: nat, quorum: Set<int> },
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
        AbsMsg::AppendResp { term, .. } => term,
    }
}

pub open spec fn msg_src(m: AbsMsg) -> int {
    match m {
        AbsMsg::VoteReq { from, .. } => from,
        AbsMsg::VoteResp { from, .. } => from,
        AbsMsg::AppendReq { from, .. } => from,
        AbsMsg::AppendResp { from, .. } => from,
    }
}

pub open spec fn min_nat(a: nat, b: nat) -> nat {
    if a <= b { a } else { b }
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
        clock: 1,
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

/// Follower WAL persistence matching `machine.rs:3604-3665`:
/// advances `pers_log` along `vol_log` up to `durable_index`, preserving any
/// non-conflicting durable suffix above `durable_index` and truncating only on conflict.
pub open spec fn follower_wal_pers_log(
    pers_log: Seq<AbsEntry>,
    vol_log: Seq<AbsEntry>,
    durable_index: nat,
) -> Seq<AbsEntry> {
    if pers_log.len() > durable_index && logs_agree_upto(pers_log, vol_log, durable_index) {
        pers_log
    } else {
        vol_log.take(durable_index as int)
    }
}

/// Every message emitted during `PersistHardState` was held in `pending_hs_sends`,
/// has its term persisted (`s_.pers_term >= msg_term(m)`), and if it is a granted
/// `VoteResp` or `VoteReq`, matches the durable vote (`s_.pers_term > term || s_.pers_voted_for == cand`).
pub open spec fn hs_flush_valid(
    id: int,
    pending_before: Set<AbsMsg>,
    s_after: AbsNodeState,
    sent: Seq<AbsMsg>,
) -> bool {
    forall|k: int| 0 <= k < sent.len() ==> {
        let m = #[trigger] sent[k];
        &&& pending_before.contains(m)
        &&& msg_src(m) == id
        &&& s_after.pers_term >= msg_term(m)
        &&& match m {
            AbsMsg::VoteReq { from, term, last_log_term, last_log_idx } =>
                from == id
                && (s_after.pers_term > term || s_after.pers_voted_for == id)
                && last_log_term == log_last_term(s_after.pers_log)
                && last_log_idx == log_last_idx(s_after.pers_log),
            AbsMsg::VoteResp { from, to, term, granted } =>
                from == id
                && (granted ==> (s_after.pers_term > term || s_after.pers_voted_for == to)),
            _ => false,
        }
    }
}

/// Every message emitted during `PersistFollowerWal` was held in `pending_wal_sends`,
/// has `s_.pers_term == term`, and its `match_idx` is durably present in `s_.pers_log`.
pub open spec fn wal_flush_valid(
    id: int,
    pending_before: Set<AbsMsg>,
    s_after: AbsNodeState,
    sent: Seq<AbsMsg>,
) -> bool {
    forall|k: int| 0 <= k < sent.len() ==> {
        let m = #[trigger] sent[k];
        &&& pending_before.contains(m)
        &&& match m {
            AbsMsg::AppendResp { from, to: _, term, match_idx } =>
                from == id
                && term == s_after.pers_term
                && term == s_after.vol_term
                && 1 <= match_idx <= s_after.pers_log.len()
                && s_after.pers_log.take(match_idx as int) =~= s_after.vol_log.take(match_idx as int),
            _ => false,
        }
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
            let ci = min_nat(s.commit_index, s.pers_log.len());
            &&& next_term > s.vol_term
            &&& ((next_term - 1) as int) % 7 == c.id
            &&& sent == Seq::<AbsMsg>::empty()
            &&& s_ == AbsNodeState {
                vol_term: next_term,
                vol_voted_for: c.id,
                vol_log: s.pers_log,
                role: AbsRole::Candidate,
                commit_index: ci,
                staged_leader_commit: ci,
                votes_granted: Set::empty().insert(c.id),
                pending_hs_reqs: s.pending_hs_reqs.insert((next_term, c.id)),
                pending_hs_sends: Set::empty().insert(AbsMsg::VoteReq {
                    from: c.id,
                    term: next_term,
                    last_log_term: log_last_term(s.pers_log),
                    last_log_idx: log_last_idx(s.pers_log),
                }),
                pending_wal_sends: Set::empty(),
                ..s
            }
        }

        // 2. PersistHardState (Monotonic HardState lattice + Rule P1 flush)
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
                Map::<int, nat>::empty().insert(c.id, s.pers_log.len())
            } else {
                s.match_index
            };
            let new_vol_log = if promote { s.pers_log } else { s.vol_log };
            let new_commit = min_nat(s.commit_index, new_vol_log.len());
            let new_staged_commit = min_nat(s.staged_leader_commit, new_vol_log.len());
            &&& s.pending_hs_reqs.contains((term, voted_for))
            &&& hs_flush_valid(c.id, s.pending_hs_sends, s_, sent)
            &&& s_.pers_term == new_pers_term
            &&& s_.pers_voted_for == new_pers_vote
            &&& s_.pers_log == s.pers_log
            &&& s_.vol_term == s.vol_term
            &&& s_.vol_voted_for == s.vol_voted_for
            &&& s_.vol_log == new_vol_log
            &&& s_.role == new_role
            &&& s_.commit_index == new_commit
            &&& s_.staged_leader_commit == new_staged_commit
            &&& s_.match_index == new_match
            &&& s_.votes_granted == s.votes_granted
            &&& s_.pending_hs_reqs == s.pending_hs_reqs
            &&& s_.pending_hs_sends.subset_of(s.pending_hs_sends)
            &&& s_.pending_wal_sends == if promote { Set::empty() } else { s.pending_wal_sends }
            &&& s_.clock == s.clock
        }

        // 3. RecvVoteReq (Stage vote behind PersistHardState; immediate reject allowed only if pers_term >= term && !grant)
        UnanimeLabel::RecvVoteReq { from, term, last_log_term, last_log_idx, grant } => {
            &&& 0 <= from < c.n
            &&& from != c.id
            &&& if term < s.vol_term {
                &&& !grant
                &&& s_ == s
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
                let new_commit = min_nat(s.commit_index, new_vol_log.len());
                let new_staged_commit = if stepped_down { new_commit } else { min_nat(s.staged_leader_commit, new_vol_log.len()) };
                &&& grant == (can_vote && up_to_date)
                &&& sent == Seq::<AbsMsg>::empty()
                &&& s_ == AbsNodeState {
                    vol_term: term,
                    vol_voted_for: new_vote,
                    vol_log: new_vol_log,
                    role: if stepped_down { AbsRole::Follower } else { s.role },
                    commit_index: new_commit,
                    staged_leader_commit: new_staged_commit,
                    pending_hs_reqs: if stepped_down || grant { s.pending_hs_reqs.insert((term, new_vote)) } else { s.pending_hs_reqs },
                    pending_hs_sends: (if stepped_down { Set::empty() } else { s.pending_hs_sends }).insert(resp),
                    pending_wal_sends: if stepped_down { Set::empty() } else { s.pending_wal_sends },
                    ..s
                }
            }
        }

        // 4. RecvVoteResp
        UnanimeLabel::RecvVoteResp { from, term, granted } => {
            &&& 0 <= from < c.n
            &&& sent == Seq::<AbsMsg>::empty()
            &&& if term > s.vol_term {
                let ci = min_nat(s.commit_index, s.pers_log.len());
                s_ == AbsNodeState {
                    vol_term: term,
                    vol_voted_for: -1,
                    vol_log: s.pers_log,
                    role: AbsRole::Follower,
                    commit_index: ci,
                    staged_leader_commit: ci,
                    pending_hs_reqs: s.pending_hs_reqs.insert((term, -1int)),
                    pending_hs_sends: Set::empty(),
                    pending_wal_sends: Set::empty(),
                    ..s
                }
            } else if s.role == AbsRole::Candidate && term == s.vol_term && granted {
                let new_votes = s.votes_granted.insert(from);
                let promote = is_quorum(new_votes, c.n) && s.pers_term == s.vol_term;
                let new_vol_log = if promote { s.pers_log } else { s.vol_log };
                let ci = min_nat(s.commit_index, new_vol_log.len());
                s_ == AbsNodeState {
                    votes_granted: new_votes,
                    role: if promote { AbsRole::Leader } else { AbsRole::Candidate },
                    vol_log: new_vol_log,
                    commit_index: ci,
                    staged_leader_commit: ci,
                    match_index: if promote {
                        Map::<int, nat>::empty().insert(c.id, s.pers_log.len())
                    } else {
                        s.match_index
                    },
                    pending_wal_sends: if promote { Set::empty() } else { s.pending_wal_sends },
                    ..s
                }
            } else {
                s_ == s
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
            &&& s_ == AbsNodeState {
                vol_log: s.vol_log.push(entry),
                ..s
            }
        }

        // 6. ReplicateExisting
        UnanimeLabel::ReplicateExisting { idx, dst } => {
            let prev_idx = (idx - 1) as nat;
            let prev_term = if prev_idx == 0 { 0nat } else { s.vol_log[(prev_idx - 1) as int].term };
            &&& s.role == AbsRole::Leader
            &&& s.pers_term == s.vol_term
            &&& 0 <= dst < c.n
            &&& dst != c.id
            &&& 1 <= idx <= s.vol_log.len()
            &&& sent == seq![AbsMsg::AppendReq {
                from: c.id,
                term: s.vol_term,
                prev_idx,
                prev_term,
                idx,
                entry: s.vol_log[(idx - 1) as int],
                leader_commit: s.commit_index,
            }]
            &&& s_ == s
        }

        // 7. PersistLeaderWal (Leader local WAL PersistAck advances pers_log and match_index[id])
        UnanimeLabel::PersistLeaderWal { durable_index } => {
            &&& s.role == AbsRole::Leader
            &&& s.pers_term == s.vol_term
            &&& s.pers_log.len() < durable_index <= s.vol_log.len()
            &&& sent == Seq::<AbsMsg>::empty()
            &&& s_ == AbsNodeState {
                pers_log: s.vol_log.take(durable_index as int),
                match_index: s.match_index.insert(c.id, durable_index),
                ..s
            }
        }

        // 8. RecvAppendReq (Follower stages vol_log preserving matching duplicates; holds AppendResp behind WAL!)
        UnanimeLabel::RecvAppendReq { from, term, prev_idx, prev_term, entry, leader_commit } => {
            &&& 0 <= from < c.n
            &&& from != c.id
            &&& sent == Seq::<AbsMsg>::empty()
            &&& if term < s.vol_term {
                s_ == s
            } else {
                let stepped_down = term > s.vol_term;
                let base_log = if stepped_down { s.pers_log } else { s.vol_log };
                let base_commit = min_nat(s.commit_index, base_log.len());
                let base_staged = if stepped_down { base_commit } else { min_nat(s.staged_leader_commit, base_log.len()) };
                let base_hs_reqs = if stepped_down {
                    s.pending_hs_reqs.insert((term, -1int))
                } else {
                    s.pending_hs_reqs
                };
                let base_hs = if stepped_down { Set::empty() } else { s.pending_hs_sends };
                let base_wal = if stepped_down { Set::empty() } else { s.pending_wal_sends };
                let prev_ok = prev_idx == 0
                    || (prev_idx <= base_log.len() && base_log[(prev_idx - 1) as int].term == prev_term);
                if prev_ok {
                    let idx = prev_idx + 1;
                    let already_matches = idx <= base_log.len() && base_log[(idx - 1) as int].term == entry.term;
                    let new_log = if already_matches {
                        base_log
                    } else {
                        base_log.take(prev_idx as int).push(entry)
                    };
                    let new_commit = min_nat(base_commit, new_log.len());
                    let cand_staged = min_nat(leader_commit, idx);
                    let prev_staged = min_nat(base_staged, new_log.len());
                    let new_staged = if cand_staged > prev_staged { cand_staged } else { prev_staged };
                    let ack = AbsMsg::AppendResp {
                        from: c.id,
                        to: from,
                        term,
                        match_idx: idx,
                    };
                    s_ == AbsNodeState {
                        vol_term: term,
                        vol_voted_for: if stepped_down { -1int } else { s.vol_voted_for },
                        vol_log: new_log,
                        role: AbsRole::Follower,
                        commit_index: new_commit,
                        staged_leader_commit: new_staged,
                        pending_hs_reqs: base_hs_reqs,
                        pending_hs_sends: base_hs,
                        pending_wal_sends: base_wal.insert(ack),
                        ..s
                    }
                } else {
                    s_ == AbsNodeState {
                        vol_term: term,
                        vol_voted_for: if stepped_down { -1int } else { s.vol_voted_for },
                        vol_log: base_log,
                        role: AbsRole::Follower,
                        commit_index: base_commit,
                        staged_leader_commit: base_staged,
                        pending_hs_reqs: base_hs_reqs,
                        pending_hs_sends: base_hs,
                        pending_wal_sends: base_wal,
                        ..s
                    }
                }
            }
        }

        // 9. PersistFollowerWal (Follower WAL PersistAck advances pers_log and releases held AppendResp)
        UnanimeLabel::PersistFollowerWal { durable_index, new_commit } => {
            &&& s.role == AbsRole::Follower
            &&& s.pers_term == s.vol_term
            &&& durable_index <= s.vol_log.len()
            &&& new_commit >= s.commit_index
            &&& new_commit <= durable_index
            &&& new_commit <= s.staged_leader_commit
            &&& wal_flush_valid(c.id, s.pending_wal_sends, s_, sent)
            &&& s_.pers_term == s.pers_term
            &&& s_.pers_voted_for == s.pers_voted_for
            &&& s_.pers_log == follower_wal_pers_log(s.pers_log, s.vol_log, durable_index)
            &&& s_.vol_term == s.vol_term
            &&& s_.vol_voted_for == s.vol_voted_for
            &&& s_.vol_log == s.vol_log
            &&& s_.role == s.role
            &&& s_.commit_index == new_commit
            &&& s_.staged_leader_commit == s.staged_leader_commit
            &&& s_.match_index == s.match_index
            &&& s_.votes_granted == s.votes_granted
            &&& s_.pending_hs_reqs == s.pending_hs_reqs
            &&& s_.pending_hs_sends == s.pending_hs_sends
            &&& s_.pending_wal_sends.subset_of(s.pending_wal_sends)
            &&& s_.clock == s.clock
        }

        // 10. RecvAppendResp
        UnanimeLabel::RecvAppendResp { from, term, match_idx } => {
            &&& 0 <= from < c.n
            &&& sent == Seq::<AbsMsg>::empty()
            &&& if term > s.vol_term {
                let ci = min_nat(s.commit_index, s.pers_log.len());
                s_ == AbsNodeState {
                    vol_term: term,
                    vol_voted_for: -1,
                    vol_log: s.pers_log,
                    role: AbsRole::Follower,
                    commit_index: ci,
                    staged_leader_commit: ci,
                    pending_hs_reqs: s.pending_hs_reqs.insert((term, -1int)),
                    pending_hs_sends: Set::empty(),
                    pending_wal_sends: Set::empty(),
                    ..s
                }
            } else if s.role == AbsRole::Leader && term == s.vol_term && from != c.id && match_idx > match_of(s.match_index, from) {
                s_ == AbsNodeState {
                    match_index: s.match_index.insert(from, match_idx),
                    ..s
                }
            } else {
                s_ == s
            }
        }

        // 11. AdvanceCommit (Quorum durable match_index + current-term entry + LeaseGuard deferral)
        UnanimeLabel::AdvanceCommit { new_commit, quorum } => {
            &&& s.role == AbsRole::Leader
            &&& s.pers_term == s.vol_term
            &&& new_commit > s.commit_index
            &&& new_commit <= s.vol_log.len()
            &&& s.vol_log[(new_commit - 1) as int].term == s.vol_term
            &&& is_quorum(quorum, c.n)
            &&& forall|p: int| quorum.contains(p) ==> match_of(s.match_index, p) >= new_commit
            &&& prior_term_deferral_met(s.vol_log, s.vol_term, c.lease_delta, s.clock)
            &&& sent == Seq::<AbsMsg>::empty()
            &&& s_ == AbsNodeState {
                commit_index: new_commit,
                staged_leader_commit: if new_commit > s.staged_leader_commit { new_commit } else { s.staged_leader_commit },
                ..s
            }
        }

        // 12. LeaseGuardRead (Read-only authorization check)
        UnanimeLabel::LeaseGuardRead { key, now, mode_b } => {
            &&& lease_read_allowed(s, c.lease_delta, key, now, mode_b)
            &&& sent == Seq::<AbsMsg>::empty()
            &&& s_ == s
        }

        // 13. CrashAndRestart (Reset all volatile state from durable PersistedState)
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
                clock: s.clock,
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
            UnanimeLabel::RecvVoteResp { from, term, granted } =>
                exists|to: int| trigger == Some(Entry::<Self>::Recv(
                    from,
                    AbsMsg::VoteResp { from, to, term, granted },
                )),
            UnanimeLabel::RecvAppendReq { from, term, prev_idx, prev_term, entry, leader_commit } =>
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
            UnanimeLabel::RecvAppendResp { from, term, match_idx } =>
                exists|to: int| trigger == Some(Entry::<Self>::Recv(
                    from,
                    AbsMsg::AppendResp { from, to, term, match_idx },
                )),
            _ => trigger == Some(Entry::<Self>::Tick),
        }
    }

    open spec fn dst_ok(label: Self::Label, _trigger: Option<Entry<Self>>, dst: int) -> bool {
        match label {
            UnanimeLabel::ReplicateExisting { dst: d, .. } => dst == d,
            UnanimeLabel::RecvVoteReq { from, .. } => dst == from,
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
        AbsMsg::VoteReq { .. } | AbsMsg::AppendReq { .. } => true,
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
        AbsMsg::AppendReq { .. } => true,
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

/// Freshness obligation carried by a staged vote `(term, voted_for)` in `pending_hs_reqs`
/// so out-of-order `PersistHardState` acks transfer the exact proof into `vote_cand_log`.
pub open spec fn staged_vote_fresh(ds: UnanimeDState, i: int, t_hi: nat, cand: int) -> bool {
    &&& t_hi >= 1
    &&& ds.cand_req_log.contains_key((cand, t_hi))
    &&& (forall|t_c: nat, idx: nat|
        #![trigger durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, i)]
        t_c < t_hi
        && durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, i)
        && (forall|t_m: nat| t_c < t_m < t_hi && #[trigger] ds.term_log.contains_key(t_m) ==>
            term_contains_prefix(ds.term_log, t_m, t_c, idx))
        && (ds.term_log.contains_key(t_hi) && !ds.term_quorum[t_hi].contains(i) ==>
            term_contains_prefix(ds.term_log, t_hi, t_c, idx))
        ==> log_at_least_as_up_to_date(
            log_last_term(ds.cand_req_log[(cand, t_hi)]),
            log_last_idx(ds.cand_req_log[(cand, t_hi)]),
            t_c,
            idx,
        ))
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
    &&& log_refines_term_logs(s.pers_log, ds.term_log)
    &&& log_refines_term_logs(s.vol_log, ds.term_log)
    &&& log_last_term(s.pers_log) <= s.pers_term
    &&& log_last_term(s.vol_log) <= s.vol_term
    &&& s.commit_index <= s.vol_log.len()
    &&& s.staged_leader_commit <= s.vol_log.len()
    &&& (forall|j: int| 0 <= j < s.commit_index ==>
        ds.committed.contains(((j + 1) as nat, s.vol_log[j]))
        && committed_at_or_before(ds.commit_quorums, ds.term_log, s.vol_term, (j + 1) as nat, s.vol_log[j]))
    &&& (forall|j: int| 0 <= j < s.commit_index && j < s.pers_log.len() ==>
        ds.committed.contains(((j + 1) as nat, s.pers_log[j]))
        && committed_at_or_before(ds.commit_quorums, ds.term_log, s.vol_term, (j + 1) as nat, s.pers_log[j]))
    &&& (forall|j: int| 0 <= j < s.staged_leader_commit ==>
        ds.committed.contains(((j + 1) as nat, s.vol_log[j]))
        && committed_at_or_before(ds.commit_quorums, ds.term_log, s.vol_term, (j + 1) as nat, s.vol_log[j]))
    &&& (forall|t: nat, v: int| #[trigger] s.pending_hs_reqs.contains((t, v)) ==> {
        &&& t <= s.vol_term
        &&& (v == -1 || (0 <= v < cfg.n))
        &&& (t == s.vol_term && v != -1 ==> s.vol_voted_for == v)
        &&& (v != -1 ==> staged_vote_fresh(ds, i, t, v)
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
        &&& is_prefix(s.pers_log, s.vol_log)
        &&& match_of(s.match_index, i) <= s.pers_log.len()
        &&& ds.leader_durable_max.contains_key(s.vol_term)
        &&& ds.leader_durable_max[s.vol_term] >= s.pers_log.len()
        &&& (forall|p: int| 0 <= p < cfg.n && p != i && match_of(s.match_index, p) > 0 ==>
            ds.net.contains(AbsPkt {
                src: p,
                dst: i,
                msg: AbsMsg::AppendResp {
                    from: p,
                    to: i,
                    term: s.vol_term,
                    match_idx: match_of(s.match_index, p),
                },
            }))
    })
    // Pending HardState sends: every held message belongs to `vol_term` and matches staged state.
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
    &&& (forall|t: nat| ds.leader_durable_max.contains_key(t) ==> ds.term_log.contains_key(t))
    &&& (forall|t: nat| #[trigger] ds.term_log.contains_key(t) ==> {
        &&& t >= 1
        &&& ds.term_leader.contains_key(t)
        &&& 0 <= ds.term_leader[t] < cfg.n
        &&& ((t - 1) as int) % 7 == ds.term_leader[t]
        &&& ds.nodes[ds.term_leader[t]].pers_term >= t
        &&& ds.term_quorum.contains_key(t)
        &&& is_quorum(ds.term_quorum[t], cfg.n)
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
            AbsMsg::AppendResp { from, to, term, match_idx } =>
                from == p.src && to == p.dst && term >= 1
                && ds.nodes[from].pers_term >= term
                && ds.term_leader.contains_key(term) && ds.term_leader[term] == to
                && ds.term_log.contains_key(term)
                && 1 <= match_idx <= ds.term_log[term].len(),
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
            &&& (forall|t_m: nat| t_c < t_m <= ds.nodes[p].pers_term
                && #[trigger] ds.term_log.contains_key(t_m) ==>
                    term_contains_prefix(ds.term_log, t_m, t_c, idx))
                ==> idx <= ds.nodes[p].pers_log.len()
                    && ds.nodes[p].pers_log.take(idx as int) =~= ds.term_log[t_c].take(idx as int)
            &&& (forall|t_m: nat| t_c < t_m <= ds.nodes[p].vol_term
                && #[trigger] ds.term_log.contains_key(t_m) ==>
                    term_contains_prefix(ds.term_log, t_m, t_c, idx))
                ==> idx <= ds.nodes[p].vol_log.len()
                    && ds.nodes[p].vol_log.take(idx as int) =~= ds.term_log[t_c].take(idx as int)
        }
}

#[verifier::opaque]
pub open spec fn inv_vote_preserves_acked(cfg: UnanimeCfg, ds: UnanimeDState) -> bool {
    forall|v: int, t_hi: nat, t_c: nat, idx: nat|
        #![trigger ds.vote_cand_log.contains_key((v, t_hi)), durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, v)]
        0 <= v < cfg.n && t_c < t_hi
        && ds.vote_cand_log.contains_key((v, t_hi))
        && durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, v)
        && (forall|t_m: nat| t_c < t_m < t_hi && #[trigger] ds.term_log.contains_key(t_m) ==>
            term_contains_prefix(ds.term_log, t_m, t_c, idx))
        && (ds.term_log.contains_key(t_hi) && !ds.term_quorum[t_hi].contains(v) ==>
            term_contains_prefix(ds.term_log, t_hi, t_c, idx))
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
        forall|t_m: nat| t_c < t_m < t_hi && #[trigger] ds.term_log.contains_key(t_m) ==>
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

/// Strong induction on `t_hi`: any quorum-acked `(t_c, c_idx)` is present in EVERY
/// `ds.term_log[t_hi]` with `t_hi > t_c`.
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
    decreases t_hi,
{
    assert forall|t_m: nat| t_c < t_m < t_hi && #[trigger] ds.term_log.contains_key(t_m)
    implies term_contains_prefix(ds.term_log, t_m, t_c, c_idx) by {
        lemma_quorum_acked_in_higher_term(cfg, ds, t_c, c_idx, q, t_m);
    }
    reveal(inv_term_logs);
    reveal(inv_cand_req_logs);
    reveal(inv_vote_preserves_acked);
    let qe = ds.term_quorum[t_hi];
    assert(ds.term_log.contains_key(t_hi));
    assert(ds.term_quorum.contains_key(t_hi));
    assert(is_quorum(qe, cfg.n));
    let v = lemma_quorum_intersect(q, qe, cfg.n);
    assert(qe.contains(v));
    assert(durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, c_idx, v));
    assert(ds.vote_cand_log.contains_key((v, t_hi)));
    let l_hi = ds.term_leader[t_hi];
    let cand_lg = ds.cand_req_log[(l_hi, t_hi)];
    assert(ds.vote_cand_log[(v, t_hi)] == (log_last_term(cand_lg), log_last_idx(cand_lg)));
    assert(log_at_least_as_up_to_date(log_last_term(cand_lg), log_last_idx(cand_lg), t_c, c_idx));
    lemma_up_to_date_log_contains_prefix(ds, cand_lg, t_hi, t_c, c_idx);
    assert(is_prefix(cand_lg, ds.term_log[t_hi]));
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
            AbsMsg::AppendReq { .. } => true,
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
                AbsMsg::AppendResp { .. } => {}
                AbsMsg::AppendReq { .. } => {}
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
        UnanimeLabel::AdvanceCommit { new_commit, quorum } =>
            ds.commit_quorums.insert((s.vol_term, new_commit), quorum),
        _ => ds.commit_quorums,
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
    assert(inv_voted_hist(cfg, ds_)) by { reveal(inv_voted_hist); }
    assert(inv_term_logs(cfg, ds_)) by { reveal(inv_term_logs); }
    assert(inv_net_pkts(cfg, ds_)) by {
        reveal(inv_net_pkts);
        assert forall|p: AbsPkt| #[trigger] ds_.net.contains(p) implies match p.msg {
            AbsMsg::AppendReq { term: mt, leader_commit, .. } =>
                leader_commit <= ds_.term_log[mt].len()
                && (forall|j: int| 0 <= j < leader_commit && j < ds_.term_log[mt].len() ==>
                    ds_.committed.contains(((j + 1) as nat, ds_.term_log[mt][j]))
                    && committed_at_or_before(ds_.commit_quorums, ds_.term_log, mt, (j + 1) as nat, ds_.term_log[mt][j])),
            _ => true,
        } by {
            match p.msg {
                AbsMsg::AppendReq { term: mt, leader_commit, .. } => {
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
    assert(inv_voted_hist(cfg, ds_)) by { reveal(inv_voted_hist); }
    assert(inv_term_logs(cfg, ds_)) by { reveal(inv_term_logs); }
    assert(inv_cand_req_logs(cfg, ds_)) by { reveal(inv_cand_req_logs); }
    assert(inv_acked_persistence(cfg, ds_)) by { reveal(inv_acked_persistence); }
    assert(inv_vote_preserves_acked(cfg, ds_)) by { reveal(inv_vote_preserves_acked); }
    assert(inv_committed(cfg, ds_)) by { reveal(inv_committed); }
    assert forall|j: int| 0 <= j < cfg.n implies #[trigger] inv_node_basic(cfg, ds_, j) by {
        assert(inv_node_basic(cfg, ds, j));
        reveal(inv_node_basic);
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
    let s = ds.nodes[i];
    assert(log_terms_mono(s.pers_log)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
    }
    assert forall|t_c: nat, idx: nat|
        #![trigger durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, i)]
        t_c < t_hi
        && durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, i)
        && (forall|t_m: nat| t_c < t_m < t_hi && #[trigger] ds.term_log.contains_key(t_m) ==>
            term_contains_prefix(ds.term_log, t_m, t_c, idx))
        && (ds.term_log.contains_key(t_hi) && !ds.term_quorum[t_hi].contains(i) ==>
            term_contains_prefix(ds.term_log, t_hi, t_c, idx))
    implies log_at_least_as_up_to_date(
        log_last_term(cand_lg),
        log_last_idx(cand_lg),
        t_c,
        idx,
    ) by {
        if ds.term_log.contains_key(t_hi) && ds.term_quorum[t_hi].contains(i) {
            reveal(inv_term_logs);
            reveal(inv_voted_hist);
            reveal(inv_vote_preserves_acked);
            reveal(inv_cand_req_logs);
            assert(ds.voted_hist.contains_key((i, t_hi)));
            assert(ds.vote_cand_log.contains_key((i, t_hi)));
            assert(((t_hi - 1) as int) % 7 == ds.term_leader[t_hi]);
            assert(((t_hi - 1) as int) % 7 == cand);
            assert(ds.term_leader[t_hi] == cand);
            assert(ds.vote_cand_log[(i, t_hi)] == (log_last_term(cand_lg), log_last_idx(cand_lg)));
        } else {
            reveal(inv_acked_persistence);
            reveal(durably_acked);
            assert forall|t_m: nat| t_c < t_m <= s.pers_term && #[trigger] ds.term_log.contains_key(t_m)
            implies term_contains_prefix(ds.term_log, t_m, t_c, idx) by {
                if t_m == t_hi {
                    assert(ds.term_log.contains_key(t_hi));
                    assert(!ds.term_quorum[t_hi].contains(i));
                } else {
                    assert(t_m < t_hi);
                }
            }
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
            && (forall|t_m: nat| t_c < t_m < t && #[trigger] ds.term_log.contains_key(t_m) ==>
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
            &&& ds_.leader_durable_max.contains_key(t0)
            &&& ds_.leader_durable_max[t0] <= ds_.term_log[t0].len()
            &&& log_refines_term_logs(ds_.term_log[t0], ds_.term_log)
            &&& log_last_term(ds_.term_log[t0]) <= t0
        } by {
            if t0 == t {
                assert(is_prefix(lg, lg));
                assert(log_last_term(lg) < t);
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
                    assert(forall|t_m: nat| t_c < t_m < t && #[trigger] ds.term_log.contains_key(t_m) ==>
                        term_contains_prefix(ds.term_log, t_m, t_c, c_idx));
                    assert(log_at_least_as_up_to_date(log_last_term(lg), log_last_idx(lg), t_c, c_idx));
                    assert(t_c >= 1 && log_last_term(ds.term_log[t_c]) <= t_c && log_terms_mono(ds.term_log[t_c])) by {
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

    // Dispatch on the 13 protocol actions.
    match label {
        UnanimeLabel::StartElection { next_term } => {
            lemma_step_start_election(cfg, ds, ds_, i, s_, next_term, sent, new_pkts);
        }
        UnanimeLabel::PersistHardState { term, voted_for } => {
            lemma_step_persist_hardstate(cfg, ds, ds_, i, s_, term, voted_for, sent, new_pkts);
        }
        UnanimeLabel::RecvVoteReq { from, term, last_log_term, last_log_idx, grant } => {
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
            lemma_step_recv_vote_req(cfg, ds, ds_, i, s_, from, term, last_log_term, last_log_idx, grant, sent, new_pkts, rpkt);
        }
        UnanimeLabel::RecvVoteResp { from, term, granted } => {
            let to = choose|to: int| trig == Some(Entry::<UnanimeProto>::Recv(
                from,
                AbsMsg::VoteResp { from, to, term, granted },
            ));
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
        UnanimeLabel::PersistLeaderWal { durable_index } => {
            lemma_step_persist_leader_wal(cfg, ds, ds_, i, s_, durable_index, sent, new_pkts);
        }
        UnanimeLabel::RecvAppendReq { from, term, prev_idx, prev_term, entry, leader_commit } => {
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
            lemma_step_recv_append_req(cfg, ds, ds_, i, s_, from, term, prev_idx, prev_term, entry, leader_commit, sent, new_pkts, rpkt);
        }
        UnanimeLabel::PersistFollowerWal { durable_index, new_commit } => {
            lemma_step_persist_follower_wal(cfg, ds, ds_, i, s_, durable_index, new_commit, sent, new_pkts);
        }
        UnanimeLabel::RecvAppendResp { from, term, match_idx } => {
            let to = choose|to: int| trig == Some(Entry::<UnanimeProto>::Recv(
                from,
                AbsMsg::AppendResp { from, to, term, match_idx },
            ));
            let rpkt = AbsPkt {
                src: from,
                dst: i,
                msg: AbsMsg::AppendResp { from, to, term, match_idx },
            };
            assert(segment_consumed(i, log, k) == Some(rpkt));
            assert(ds.net.contains(rpkt));
            lemma_step_recv_append_resp(cfg, ds, ds_, i, s_, from, to, term, match_idx, sent, new_pkts, rpkt);
        }
        UnanimeLabel::AdvanceCommit { new_commit, quorum } => {
            lemma_step_advance_commit(cfg, ds, ds_, i, s_, new_commit, quorum, sent, new_pkts);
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
            &&& (forall|t_m: nat| t_c < t_m <= ds_.nodes[p].pers_term
                && #[trigger] ds_.term_log.contains_key(t_m) ==>
                    term_contains_prefix(ds_.term_log, t_m, t_c, idx))
                ==> idx <= ds_.nodes[p].pers_log.len()
                    && ds_.nodes[p].pers_log.take(idx as int) =~= ds_.term_log[t_c].take(idx as int)
            &&& (forall|t_m: nat| t_c < t_m <= ds_.nodes[p].vol_term
                && #[trigger] ds_.term_log.contains_key(t_m) ==>
                    term_contains_prefix(ds_.term_log, t_m, t_c, idx))
                ==> idx <= ds_.nodes[p].vol_log.len()
                    && ds_.nodes[p].vol_log.take(idx as int) =~= ds_.term_log[t_c].take(idx as int)
        } by {
            if p == i {
                assert(s_.pers_term == s.pers_term);
                assert(s_.vol_term == next_term > s.pers_term);
                assert(s_.vol_log == s.pers_log);
            }
        }
    }
    assert(inv_vote_preserves_acked(cfg, ds_)) by { reveal(inv_vote_preserves_acked); }
    assert(inv_committed(cfg, ds_)) by { reveal(inv_committed); }

    assert(staged_vote_fresh(ds_, i, next_term, i)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(inv_acked_persistence);
        reveal(durably_acked);
        assert forall|t_c: nat, idx: nat|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, i)]
            t_c < next_term
            && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, i)
            && (forall|t_m: nat| t_c < t_m < next_term && #[trigger] ds_.term_log.contains_key(t_m) ==>
                term_contains_prefix(ds_.term_log, t_m, t_c, idx))
            && (ds_.term_log.contains_key(next_term) && !ds_.term_quorum[next_term].contains(i) ==>
                term_contains_prefix(ds_.term_log, next_term, t_c, idx))
        implies log_at_least_as_up_to_date(
            log_last_term(s.pers_log),
            log_last_idx(s.pers_log),
            t_c,
            idx,
        ) by {
            assert(durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, i));
            assert(s.pers_term < next_term);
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
    assert forall|j: int| 0 <= j < cfg.n implies #[trigger] inv_node_basic(cfg, ds_, j) by {
        assert(inv_node_basic(cfg, ds, j));
        reveal(inv_node_basic);
        if j != i {
            assert forall|t: nat, v: int| #[trigger] ds_.nodes[j].pending_hs_reqs.contains((t, v)) && v != -1
            implies staged_vote_fresh(ds_, j, t, v) by {
                if t == next_term && v == i {
                    assert(ds.nodes[i].pers_term >= next_term);
                }
                assert(ds_.cand_req_log[(v, t)] == ds.cand_req_log[(v, t)]);
                assert(staged_vote_fresh(ds, j, t, v));
            }
            if ds_.nodes[j].role == AbsRole::Candidate {
                assert(ds_.cand_req_log[(j, ds_.nodes[j].vol_term)] == ds.cand_req_log[(j, ds_.nodes[j].vol_term)]);
                assert(staged_vote_fresh(ds, j, ds_.nodes[j].vol_term, j));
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
            assert(s_.pers_term < s_.vol_term);
            assert(!s_.pending_hs_reqs.contains((next_term, -1int)));
            assert(!ds_.voted_hist.contains_key((i, next_term))) by { reveal(inv_voted_hist); }
            assert(s_.votes_granted.subset_of(servers(cfg.n)));
            assert forall|k: int| 0 <= k < s_.commit_index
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
            assert forall|k: int| 0 <= k < s_.staged_leader_commit
            implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.vol_log[k]) by {
                lemma_committed_at_or_before_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    s.vol_term, s_.vol_term, (k + 1) as nat, s.pers_log[k],
                );
            }
            assert forall|t: nat, v: int| #[trigger] s_.pending_hs_reqs.contains((t, v)) && v != -1
            implies staged_vote_fresh(ds_, i, t, v) by {
                if t == next_term && v == i {
                    assert(staged_vote_fresh(ds_, i, next_term, i));
                } else {
                    assert(s.pending_hs_reqs.contains((t, v)));
                    assert(t <= s.vol_term < next_term);
                    assert(ds_.cand_req_log[(v, t)] == ds.cand_req_log[(v, t)]);
                    assert(staged_vote_fresh(ds, i, t, v));
                }
            }
        }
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
            && ds_.term_quorum[t_k] == ds.term_quorum[t_k],
        forall|t_c: nat, idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)]
            durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)
            ==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p),
    ensures
        staged_vote_fresh(ds_, j, t0, v),
{
    assert forall|t_c: nat, idx: nat|
        #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)]
        t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)
        && (forall|t_m: nat| t_c < t_m < t0 && #[trigger] ds_.term_log.contains_key(t_m) ==>
            term_contains_prefix(ds_.term_log, t_m, t_c, idx))
        && (ds_.term_log.contains_key(t0) && !ds_.term_quorum[t0].contains(j) ==>
            term_contains_prefix(ds_.term_log, t0, t_c, idx))
    implies log_at_least_as_up_to_date(
        log_last_term(ds_.cand_req_log[(v, t0)]),
        log_last_idx(ds_.cand_req_log[(v, t0)]),
        t_c,
        idx,
    ) by {
        assert(durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, j));
        lemma_durably_acked_has_term(ds, t_c, idx, j);
        assert forall|t_m: nat| t_c < t_m < t0 && #[trigger] ds.term_log.contains_key(t_m)
        implies term_contains_prefix(ds.term_log, t_m, t_c, idx) by {
            assert(ds_.term_log.contains_key(t_m));
            assert(ds_.term_log[t_m] == ds.term_log[t_m]);
            assert(term_contains_prefix(ds_.term_log, t_m, t_c, idx));
        }
        if ds.term_log.contains_key(t0) && !ds.term_quorum[t0].contains(j) {
            assert(ds_.term_log.contains_key(t0));
            assert(ds_.term_log[t0] == ds.term_log[t0]);
            assert(ds_.term_quorum[t0] == ds.term_quorum[t0]);
            assert(term_contains_prefix(ds_.term_log, t0, t_c, idx));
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
        inv_voted_hist(cfg, ds_),
        inv_term_logs(cfg, ds_),
        forall|t0: nat| #[trigger] ds.term_log.contains_key(t0) ==>
            ds_.term_log.contains_key(t0) && ds_.term_log[t0] == ds.term_log[t0]
            && ds_.term_quorum[t0] == ds.term_quorum[t0],
        forall|t_c: nat, idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)]
            durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)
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
    }
    assert(forall|t0: nat| #[trigger] ds.term_log.contains_key(t0) ==>
        ds_.term_log.contains_key(t0) && is_prefix(ds.term_log[t0], ds_.term_log[t0]));
    assert(inv_node_basic(cfg, ds, i));
    reveal(inv_node_basic);
    assert(promote ==> s_.pers_voted_for == i);
    assert forall|k: int| 0 <= k < s_.commit_index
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
    assert forall|k: int| 0 <= k < s_.staged_leader_commit
    implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.vol_log[k]) by {
        lemma_committed_at_or_before_mono(
            ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
            s.vol_term, s_.vol_term, (k + 1) as nat, s_.vol_log[k],
        );
    }
    lemma_log_refines_prefix_preserved(s_.pers_log, ds.term_log, ds_.term_log);
    lemma_log_refines_prefix_preserved(s_.vol_log, ds.term_log, ds_.term_log);
    assert forall|t0: nat, v: int| #[trigger] s_.pending_hs_reqs.contains((t0, v)) && v != -1
    implies staged_vote_fresh(ds_, i, t0, v) by {
        lemma_persist_hs_staged_vote_fresh(ds, ds_, i, t0, v);
    }
    if s_.role == AbsRole::Candidate {
        let t0 = s_.vol_term;
        lemma_persist_hs_staged_vote_fresh(ds, ds_, i, t0, i);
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
        inv_voted_hist(cfg, ds_),
        inv_term_logs(cfg, ds_),
        forall|t0: nat| #[trigger] ds.term_log.contains_key(t0) ==>
            ds_.term_log.contains_key(t0) && ds_.term_log[t0] == ds.term_log[t0]
            && ds_.term_quorum[t0] == ds.term_quorum[t0],
        forall|t_c: nat, idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)]
            durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)
            ==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p),
    ensures
        forall|j: int| 0 <= j < cfg.n ==> #[trigger] inv_node_basic(cfg, ds_, j),
{
    lemma_persist_hs_inv_node_self(cfg, ds, ds_, i, s_, term, voted_for, sent, new_pkts);
    let s = ds.nodes[i];
    let promote = s.role == AbsRole::Candidate && s_.role == AbsRole::Leader;
    assert(promote ==> !ds.term_leader.contains_key(s_.vol_term) && ((s_.vol_term - 1) as int) % 7 == i) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
    }
    assert(forall|t0: nat| #[trigger] ds.term_log.contains_key(t0) ==>
        ds_.term_log.contains_key(t0) && is_prefix(ds.term_log[t0], ds_.term_log[t0]));
    assert forall|j: int| 0 <= j < cfg.n implies #[trigger] inv_node_basic(cfg, ds_, j) by {
        if j != i {
            assert(inv_node_basic(cfg, ds, j));
            reveal(inv_node_basic);
            if ds.nodes[j].role == AbsRole::Leader {
                assert(promote ==> ds.nodes[j].vol_term != s_.vol_term);
            }
            assert forall|k: int| 0 <= k < ds_.nodes[j].commit_index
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
            assert forall|k: int| 0 <= k < ds_.nodes[j].staged_leader_commit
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
            assert forall|t0: nat, v: int| #[trigger] ds_.nodes[j].pending_hs_reqs.contains((t0, v)) && v != -1
            implies staged_vote_fresh(ds_, j, t0, v) by {
                lemma_persist_hs_staged_vote_fresh(ds, ds_, j, t0, v);
            }
            if ds_.nodes[j].role == AbsRole::Candidate {
                let t0 = ds_.nodes[j].vol_term;
                lemma_persist_hs_staged_vote_fresh(ds, ds_, j, t0, j);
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

    // No `AppendResp` is emitted during `PersistHardState`, and if `promote`, `term_log[s_.vol_term]` has last term < `s_.vol_term`.
    assert(forall|p: AbsPkt| #[trigger] new_pkts.contains(p) ==> !(p.msg is AppendResp)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        assert forall|p: AbsPkt| #[trigger] new_pkts.contains(p) implies !(p.msg is AppendResp) by {
            let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == p.msg;
            assert(s.pending_hs_sends.contains(p.msg));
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
            assert(staged_vote_fresh(ds, i, term, voted_for));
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
        ds_.term_log.contains_key(t0) && ds_.term_log[t0] == ds.term_log[t0]);
    assert(forall|t0: nat| ds.term_log.contains_key(t0) ==>
        ds_.term_quorum[t0] == ds.term_quorum[t0]);

    assert(inv_vote_preserves_acked(cfg, ds_)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(inv_vote_preserves_acked);
        reveal(inv_voted_hist);
        assert forall|v: int, t_hi: nat, t_c: nat, idx: nat|
            #![trigger ds_.vote_cand_log.contains_key((v, t_hi)), durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, v)]
            0 <= v < cfg.n && t_c < t_hi
            && ds_.vote_cand_log.contains_key((v, t_hi))
            && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, v)
            && (forall|t_m: nat| t_c < t_m < t_hi && #[trigger] ds_.term_log.contains_key(t_m) ==>
                term_contains_prefix(ds_.term_log, t_m, t_c, idx))
            && (ds_.term_log.contains_key(t_hi) && !ds_.term_quorum[t_hi].contains(v) ==>
                term_contains_prefix(ds_.term_log, t_hi, t_c, idx))
        implies log_at_least_as_up_to_date(
            ds_.vote_cand_log[(v, t_hi)].0,
            ds_.vote_cand_log[(v, t_hi)].1,
            t_c,
            idx,
        ) by {
            assert(durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, v));
            lemma_durably_acked_has_term(ds, t_c, idx, v);
            assert forall|t_m: nat| t_c < t_m < t_hi && #[trigger] ds.term_log.contains_key(t_m)
            implies term_contains_prefix(ds.term_log, t_m, t_c, idx) by {
                assert(ds_.term_log.contains_key(t_m));
                assert(ds_.term_log[t_m] == ds.term_log[t_m]);
                assert(term_contains_prefix(ds_.term_log, t_m, t_c, idx));
            }
            if ds.vote_cand_log.contains_key((v, t_hi)) {
                assert(ds_.vote_cand_log[(v, t_hi)] == ds.vote_cand_log[(v, t_hi)]);
                if ds.term_log.contains_key(t_hi) && !ds.term_quorum[t_hi].contains(v) {
                    assert(ds_.term_log.contains_key(t_hi));
                    assert(ds_.term_log[t_hi] == ds.term_log[t_hi]);
                    assert(ds_.term_quorum[t_hi] == ds.term_quorum[t_hi]);
                    assert(term_contains_prefix(ds_.term_log, t_hi, t_c, idx));
                }
            } else {
                assert(v == i && t_hi == s_.pers_term && s_.pers_voted_for != -1);
                assert(!ds.voted_hist.contains_key((i, s_.pers_term)));
                assert(s_.pers_term == term && s_.pers_voted_for == voted_for);
                assert(staged_vote_fresh(ds, i, term, voted_for));
                if ds.term_log.contains_key(t_hi) && !ds.term_quorum[t_hi].contains(v) {
                    assert(ds_.term_log.contains_key(t_hi));
                    assert(ds_.term_log[t_hi] == ds.term_log[t_hi]);
                    assert(ds_.term_quorum[t_hi] == ds.term_quorum[t_hi]);
                    assert(term_contains_prefix(ds_.term_log, t_hi, t_c, idx));
                }
            }
        }
    }

    // 2. `inv_term_logs`, `inv_cand_req_logs`, `inv_committed`.
    if promote {
        assert(s.vol_term >= 1 && ((s.vol_term - 1) as int) % 7 == i
            && !ds.term_leader.contains_key(s.vol_term) && !ds.term_log.contains_key(s.vol_term)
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
            && (forall|t_m: nat| t_c < t_m < s.vol_term && #[trigger] ds.term_log.contains_key(t_m) ==>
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

    // 3. `inv_net_pkts`: every flushed packet was in `s.pending_hs_sends` and satisfies `hs_flush_valid`.
    assert(inv_net_pkts(cfg, ds_)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(inv_net_pkts);
        reveal(inv_voted_hist);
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
                AbsMsg::AppendResp { from, to, term: mt, match_idx } =>
                    from == p.src && to == p.dst && mt >= 1
                    && ds_.nodes[from].pers_term >= mt
                    && ds_.term_leader.contains_key(mt) && ds_.term_leader[mt] == to
                    && ds_.term_log.contains_key(mt)
                    && 1 <= match_idx <= ds_.term_log[mt].len(),
            }
        } by {
            if ds.net.contains(p) {
                assert(ds_.nodes[p.src].pers_term >= ds.nodes[p.src].pers_term);
                match p.msg {
                    AbsMsg::AppendReq { term: mt, leader_commit, .. } => {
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
                    _ => { assert(false); }
                }
            }
        }
    }

    // 4. `inv_acked_persistence` and `inv_node_basic` for all nodes.
    assert(inv_acked_persistence(cfg, ds_)) by {
        reveal(inv_acked_persistence);
        assert forall|t_c: nat, idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)]
            0 <= p < cfg.n && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)
        implies {
            &&& (forall|t_m: nat| t_c < t_m <= ds_.nodes[p].pers_term
                && #[trigger] ds_.term_log.contains_key(t_m) ==>
                    term_contains_prefix(ds_.term_log, t_m, t_c, idx))
                ==> idx <= ds_.nodes[p].pers_log.len()
                    && ds_.nodes[p].pers_log.take(idx as int) =~= ds_.term_log[t_c].take(idx as int)
            &&& (forall|t_m: nat| t_c < t_m <= ds_.nodes[p].vol_term
                && #[trigger] ds_.term_log.contains_key(t_m) ==>
                    term_contains_prefix(ds_.term_log, t_m, t_c, idx))
                ==> idx <= ds_.nodes[p].vol_log.len()
                    && ds_.nodes[p].vol_log.take(idx as int) =~= ds_.term_log[t_c].take(idx as int)
        } by {
            assert(durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p));
            lemma_durably_acked_has_term(ds, t_c, idx, p);
            assert(ds_.nodes[p].pers_term >= ds.nodes[p].pers_term);
            assert(ds_.nodes[p].vol_term == ds.nodes[p].vol_term);
            assert(ds_.nodes[p].pers_log == ds.nodes[p].pers_log);
            if forall|t_m: nat| t_c < t_m <= ds_.nodes[p].pers_term && #[trigger] ds_.term_log.contains_key(t_m) ==>
                term_contains_prefix(ds_.term_log, t_m, t_c, idx)
            {
                assert forall|t_m: nat| t_c < t_m <= ds.nodes[p].pers_term && #[trigger] ds.term_log.contains_key(t_m)
                implies term_contains_prefix(ds.term_log, t_m, t_c, idx) by {
                    assert(ds_.term_log.contains_key(t_m));
                    assert(ds_.term_log[t_m] == ds.term_log[t_m]);
                    assert(term_contains_prefix(ds_.term_log, t_m, t_c, idx));
                }
            }
            if forall|t_m: nat| t_c < t_m <= ds_.nodes[p].vol_term && #[trigger] ds_.term_log.contains_key(t_m) ==>
                term_contains_prefix(ds_.term_log, t_m, t_c, idx)
            {
                assert forall|t_m: nat| t_c < t_m <= ds.nodes[p].vol_term && #[trigger] ds.term_log.contains_key(t_m)
                implies term_contains_prefix(ds.term_log, t_m, t_c, idx) by {
                    assert(ds_.term_log.contains_key(t_m));
                    assert(ds_.term_log[t_m] == ds.term_log[t_m]);
                    assert(term_contains_prefix(ds_.term_log, t_m, t_c, idx));
                }
            }
            if p == i && promote {
                assert(inv_node_basic(cfg, ds, i));
                reveal(inv_node_basic);
                assert(ds_.nodes[i].vol_log == ds.nodes[i].pers_log);
            } else {
                assert(ds_.nodes[p].vol_log == ds.nodes[p].vol_log);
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
            UnanimeLabel::RecvVoteReq { from, term, last_log_term, last_log_idx, grant },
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
            UnanimeLabel::RecvVoteReq { from, term, last_log_term, last_log_idx, grant },
            new_pkts,
        ),
    ensures
        unanime_dinv(cfg, ds_),
{
    let s = ds.nodes[i];
    if term < s.vol_term {
        assert(s_ == s);
        assert(ds_.nodes =~= ds.nodes);
        assert forall|p: AbsPkt| #[trigger] new_pkts.contains(p) implies !(p.msg is AppendResp) by {
            let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == p.msg;
            assert(sent.len() == 1 && sent[0] == p.msg);
        }
        lemma_frame_net_no_append_resp(cfg, ds, ds_, new_pkts);
        assert(inv_net_pkts(cfg, ds_)) by {
            reveal(inv_net_pkts);
            assert forall|p: AbsPkt| #[trigger] new_pkts.contains(p) implies
                p.msg == (AbsMsg::VoteResp { from: i, to: from, term: s.pers_term, granted: false })
                && p.src == i && p.dst == from by {
                let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == p.msg;
                assert(sent.len() == 1 && sent[0] == p.msg);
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
            assert forall|t_c: nat, idx: nat, p: int|
                #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)]
                0 <= p < cfg.n && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)
            implies {
                &&& (forall|t_m: nat| t_c < t_m <= ds_.nodes[p].pers_term
                    && #[trigger] ds_.term_log.contains_key(t_m) ==>
                        term_contains_prefix(ds_.term_log, t_m, t_c, idx))
                    ==> idx <= ds_.nodes[p].pers_log.len()
                        && ds_.nodes[p].pers_log.take(idx as int) =~= ds_.term_log[t_c].take(idx as int)
                &&& (forall|t_m: nat| t_c < t_m <= ds_.nodes[p].vol_term
                    && #[trigger] ds_.term_log.contains_key(t_m) ==>
                        term_contains_prefix(ds_.term_log, t_m, t_c, idx))
                    ==> idx <= ds_.nodes[p].vol_log.len()
                        && ds_.nodes[p].vol_log.take(idx as int) =~= ds_.term_log[t_c].take(idx as int)
            } by {
                if p == i {
                    assert(inv_node_basic(cfg, ds, i));
                    reveal(inv_node_basic);
                    assert(s_.pers_term == s.pers_term);
                    assert(s_.vol_term == term >= s.vol_term >= s.pers_term);
                }
            }
        }
        assert(inv_node_basic(cfg, ds_, i)) by {
            assert(inv_node_basic(cfg, ds, i));
            reveal(inv_node_basic);
            assert forall|k: int| 0 <= k < s_.commit_index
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
            assert forall|k: int| 0 <= k < s_.staged_leader_commit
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
            }
        }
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
            exists|idx: int| 0 <= idx < sent.len() && sent[idx] == p.msg,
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
    lemma_empty_pkts_from_empty_sent(i, new_pkts, sent);
    assert(ds_.net =~= ds.net);
    assert(ds_.net == ds.net);
    assert(ds_.committed == ds.committed);
    assert(ds_.commit_quorums == ds.commit_quorums);
    assert(ds_.voted_hist == ds.voted_hist);
    assert(ds_.vote_cand_log == ds.vote_cand_log);
    assert(ds_.cand_req_log == ds.cand_req_log);
    lemma_servers_props(cfg.n);

    let s = ds.nodes[i];
    assert(to == i) by { reveal(inv_net_pkts); }
    if term > s.vol_term {
        lemma_frame_node_only(cfg, ds, ds_, i);
        assert(inv_acked_persistence(cfg, ds_)) by {
            reveal(inv_acked_persistence);
            assert(inv_node_basic(cfg, ds, i));
            reveal(inv_node_basic);
        }
        assert(inv_node_basic(cfg, ds_, i)) by {
            assert(inv_node_basic(cfg, ds, i));
            reveal(inv_node_basic);
            assert forall|k: int| 0 <= k < s_.commit_index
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
            assert forall|k: int| 0 <= k < s_.staged_leader_commit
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
        assert(new_votes.subset_of(servers(cfg.n))) by {
            assert(inv_node_basic(cfg, ds, i));
            reveal(inv_node_basic);
        }
        if promote {
            assert(s.vol_term >= 1 && ((s.vol_term - 1) as int) % 7 == i
                && !ds.term_leader.contains_key(s.vol_term) && !ds.term_log.contains_key(s.vol_term)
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
                && (forall|t_m: nat| t_c < t_m < s.vol_term && #[trigger] ds.term_log.contains_key(t_m) ==>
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
            lemma_leader_election_preserves_dinv(cfg, ds, ds_, i, s.vol_term, new_votes);
            assert(inv_voted_hist(cfg, ds_)) by { reveal(inv_voted_hist); }
            assert(inv_net_pkts(cfg, ds_)) by {
                reveal(inv_net_pkts);
                assert forall|p: AbsPkt| #[trigger] ds_.net.contains(p) implies match p.msg {
                    AbsMsg::AppendReq { term: mt, leader_commit, .. } =>
                        leader_commit <= ds_.term_log[mt].len()
                        && (forall|j: int| 0 <= j < leader_commit && j < ds_.term_log[mt].len() ==>
                            committed_at_or_before(ds_.commit_quorums, ds_.term_log, mt, (j + 1) as nat, ds_.term_log[mt][j])),
                    _ => true,
                } by {
                    match p.msg {
                        AbsMsg::AppendReq { term: mt, leader_commit, .. } => {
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
                }
            }
            assert(inv_acked_persistence(cfg, ds_)) by {
                reveal(inv_acked_persistence);
                assert forall|t_c: nat, idx: nat, p: int|
                    #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)]
                    0 <= p < cfg.n && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, p)
                implies {
                    &&& (forall|t_m: nat| t_c < t_m <= ds_.nodes[p].pers_term
                        && #[trigger] ds_.term_log.contains_key(t_m) ==>
                            term_contains_prefix(ds_.term_log, t_m, t_c, idx))
                        ==> idx <= ds_.nodes[p].pers_log.len()
                            && ds_.nodes[p].pers_log.take(idx as int) =~= ds_.term_log[t_c].take(idx as int)
                    &&& (forall|t_m: nat| t_c < t_m <= ds_.nodes[p].vol_term
                        && #[trigger] ds_.term_log.contains_key(t_m) ==>
                            term_contains_prefix(ds_.term_log, t_m, t_c, idx))
                        ==> idx <= ds_.nodes[p].vol_log.len()
                            && ds_.nodes[p].vol_log.take(idx as int) =~= ds_.term_log[t_c].take(idx as int)
                } by {
                    assert(durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p));
                    assert(ds.term_log.contains_key(t_c) && ds_.term_log[t_c] == ds.term_log[t_c]) by { reveal(durably_acked); }
                    if forall|t_m: nat| t_c < t_m <= ds_.nodes[p].pers_term && #[trigger] ds_.term_log.contains_key(t_m) ==>
                        term_contains_prefix(ds_.term_log, t_m, t_c, idx)
                    {
                        assert forall|t_m: nat| t_c < t_m <= ds.nodes[p].pers_term && #[trigger] ds.term_log.contains_key(t_m)
                        implies term_contains_prefix(ds.term_log, t_m, t_c, idx) by {
                            assert(ds_.term_log.contains_key(t_m));
                            assert(ds_.term_log[t_m] == ds.term_log[t_m]);
                            assert(term_contains_prefix(ds_.term_log, t_m, t_c, idx));
                        }
                    }
                    if forall|t_m: nat| t_c < t_m <= ds_.nodes[p].vol_term && #[trigger] ds_.term_log.contains_key(t_m) ==>
                        term_contains_prefix(ds_.term_log, t_m, t_c, idx)
                    {
                        assert forall|t_m: nat| t_c < t_m <= ds.nodes[p].vol_term && #[trigger] ds.term_log.contains_key(t_m)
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
                assert forall|v: int, t_hi: nat, t_c: nat, idx: nat|
                    #![trigger ds_.vote_cand_log.contains_key((v, t_hi)), durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, v)]
                    0 <= v < cfg.n && t_c < t_hi
                    && ds_.vote_cand_log.contains_key((v, t_hi))
                    && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, v)
                    && (forall|t_m: nat| t_c < t_m < t_hi && #[trigger] ds_.term_log.contains_key(t_m) ==>
                        term_contains_prefix(ds_.term_log, t_m, t_c, idx))
                    && (ds_.term_log.contains_key(t_hi) && !ds_.term_quorum[t_hi].contains(v) ==>
                        term_contains_prefix(ds_.term_log, t_hi, t_c, idx))
                implies log_at_least_as_up_to_date(
                    ds_.vote_cand_log[(v, t_hi)].0,
                    ds_.vote_cand_log[(v, t_hi)].1,
                    t_c,
                    idx,
                ) by {
                    assert(durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, v));
                    assert(ds.term_log.contains_key(t_c) && ds_.term_log[t_c] == ds.term_log[t_c]) by { reveal(durably_acked); }
                    assert forall|t_m: nat| t_c < t_m < t_hi && #[trigger] ds.term_log.contains_key(t_m)
                    implies term_contains_prefix(ds.term_log, t_m, t_c, idx) by {
                        assert(ds_.term_log.contains_key(t_m));
                        assert(ds_.term_log[t_m] == ds.term_log[t_m]);
                        assert(term_contains_prefix(ds_.term_log, t_m, t_c, idx));
                    }
                    if ds.term_log.contains_key(t_hi) && !ds.term_quorum[t_hi].contains(v) {
                        assert(ds_.term_log.contains_key(t_hi));
                        assert(ds_.term_log[t_hi] == ds.term_log[t_hi]);
                        assert(ds_.term_quorum[t_hi] == ds.term_quorum[t_hi]);
                        assert(term_contains_prefix(ds_.term_log, t_hi, t_c, idx));
                    }
                }
            }
            assert forall|j: int| 0 <= j < cfg.n implies #[trigger] inv_node_basic(cfg, ds_, j) by {
                assert(inv_node_basic(cfg, ds, j));
                reveal(inv_node_basic);
                lemma_log_refines_prefix_preserved(ds_.nodes[j].pers_log, ds.term_log, ds_.term_log);
                lemma_log_refines_prefix_preserved(ds_.nodes[j].vol_log, ds.term_log, ds_.term_log);
                assert forall|k: int| 0 <= k < ds_.nodes[j].commit_index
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
                assert forall|k: int| 0 <= k < ds_.nodes[j].staged_leader_commit
                implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, ds_.nodes[j].vol_term, (k + 1) as nat, ds_.nodes[j].vol_log[k]) by {
                    lemma_committed_at_or_before_mono(
                        ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                        ds.nodes[j].vol_term, ds_.nodes[j].vol_term, (k + 1) as nat, ds.nodes[j].vol_log[k],
                    );
                }
                if j != i && ds.nodes[j].role == AbsRole::Candidate {
                    assert(ds.nodes[j].vol_term != s.vol_term);
                }
                assert forall|t0: nat, v: int| #[trigger] ds_.nodes[j].pending_hs_reqs.contains((t0, v)) && v != -1
                implies staged_vote_fresh(ds_, j, t0, v) by {
                    assert(staged_vote_fresh(ds, j, t0, v));
                    assert forall|t_c: nat, idx: nat|
                        #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)]
                        t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)
                        && (forall|t_m: nat| t_c < t_m < t0 && #[trigger] ds_.term_log.contains_key(t_m) ==>
                            term_contains_prefix(ds_.term_log, t_m, t_c, idx))
                        && (ds_.term_log.contains_key(t0) && !ds_.term_quorum[t0].contains(j) ==>
                            term_contains_prefix(ds_.term_log, t0, t_c, idx))
                    implies log_at_least_as_up_to_date(
                        log_last_term(ds_.cand_req_log[(v, t0)]),
                        log_last_idx(ds_.cand_req_log[(v, t0)]),
                        t_c,
                        idx,
                    ) by {
                        assert(durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, j));
                        assert(ds.term_log.contains_key(t_c) && ds_.term_log[t_c] == ds.term_log[t_c]) by { reveal(durably_acked); }
                        assert forall|t_m: nat| t_c < t_m < t0 && #[trigger] ds.term_log.contains_key(t_m)
                        implies term_contains_prefix(ds.term_log, t_m, t_c, idx) by {
                            assert(ds_.term_log.contains_key(t_m));
                            assert(ds_.term_log[t_m] == ds.term_log[t_m]);
                            assert(term_contains_prefix(ds_.term_log, t_m, t_c, idx));
                        }
                        if ds.term_log.contains_key(t0) && !ds.term_quorum[t0].contains(j) {
                            assert(ds_.term_log.contains_key(t0));
                            assert(ds_.term_log[t0] == ds.term_log[t0]);
                            assert(ds_.term_quorum[t0] == ds.term_quorum[t0]);
                            assert(term_contains_prefix(ds_.term_log, t0, t_c, idx));
                        }
                    }
                }
                if ds_.nodes[j].role == AbsRole::Candidate {
                    let t0 = ds_.nodes[j].vol_term;
                    assert(staged_vote_fresh(ds_, j, t0, j)) by {
                        assert(staged_vote_fresh(ds, j, t0, j));
                        assert forall|t_c: nat, idx: nat|
                            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)]
                            t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)
                            && (forall|t_m: nat| t_c < t_m < t0 && #[trigger] ds_.term_log.contains_key(t_m) ==>
                                term_contains_prefix(ds_.term_log, t_m, t_c, idx))
                            && (ds_.term_log.contains_key(t0) && !ds_.term_quorum[t0].contains(j) ==>
                                term_contains_prefix(ds_.term_log, t0, t_c, idx))
                        implies log_at_least_as_up_to_date(
                            log_last_term(ds_.cand_req_log[(j, t0)]),
                            log_last_idx(ds_.cand_req_log[(j, t0)]),
                            t_c,
                            idx,
                        ) by {
                            assert(durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, j));
                            assert(ds.term_log.contains_key(t_c) && ds_.term_log[t_c] == ds.term_log[t_c]) by { reveal(durably_acked); }
                            assert forall|t_m: nat| t_c < t_m < t0 && #[trigger] ds.term_log.contains_key(t_m)
                            implies term_contains_prefix(ds.term_log, t_m, t_c, idx) by {
                                assert(ds_.term_log.contains_key(t_m));
                                assert(ds_.term_log[t_m] == ds.term_log[t_m]);
                                assert(term_contains_prefix(ds_.term_log, t_m, t_c, idx));
                            }
                            if ds.term_log.contains_key(t0) && !ds.term_quorum[t0].contains(j) {
                                assert(ds_.term_log.contains_key(t0));
                                assert(ds_.term_log[t0] == ds.term_log[t0]);
                                assert(ds_.term_quorum[t0] == ds.term_quorum[t0]);
                                assert(term_contains_prefix(ds_.term_log, t0, t_c, idx));
                            }
                        }
                    }
                }
            }
        } else {
            lemma_frame_node_only(cfg, ds, ds_, i);
            assert(inv_acked_persistence(cfg, ds_)) by { reveal(inv_acked_persistence); }
            assert(inv_node_basic(cfg, ds_, i)) by {
                assert(inv_node_basic(cfg, ds, i));
                reveal(inv_node_basic);
            }
        }
    } else {
        assert(ds_.nodes =~= ds.nodes);
        assert(ds_ == ds);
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
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        ds.nodes[i].role == AbsRole::Leader,
        t == ds.nodes[i].vol_term,
        entry.term == t,
        ds.term_log.contains_key(t),
        ds.term_log[t] == ds.nodes[i].vol_log,
        ds_.nodes == ds.nodes.update(i, AbsNodeState { vol_log: ds.nodes[i].vol_log.push(entry), ..ds.nodes[i] }),
        ds_.term_log == ds.term_log.insert(t, ds.nodes[i].vol_log.push(entry)),
        ds_.term_leader == ds.term_leader,
        ds_.term_quorum == ds.term_quorum,
        ds_.leader_durable_max == ds.leader_durable_max,
        ds_.voted_hist == ds.voted_hist,
        ds_.vote_cand_log == ds.vote_cand_log,
        ds_.cand_req_log == ds.cand_req_log,
        ds_.committed == ds.committed,
        ds_.commit_quorums == ds.commit_quorums,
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
        } else {
            assert(is_prefix(s.pers_log, new_log));
            assert(match_of(ds_.nodes[i].match_index, i) == match_of(s.match_index, i) <= s.pers_log.len());
            assert(log_last_term(new_log) == t);
        }
        assert forall|k: int| 0 <= k < ds_.nodes[j].commit_index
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
        assert forall|k: int| 0 <= k < ds_.nodes[j].staged_leader_commit
        implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, ds_.nodes[j].vol_term, (k + 1) as nat, ds_.nodes[j].vol_log[k]) by {
            lemma_committed_at_or_before_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                ds.nodes[j].vol_term, ds_.nodes[j].vol_term, (k + 1) as nat, ds.nodes[j].vol_log[k],
            );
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
        assert forall|t0: nat, v: int| #[trigger] ds_.nodes[j].pending_hs_reqs.contains((t0, v)) && v != -1
        implies staged_vote_fresh(ds_, j, t0, v) by {
            assert(staged_vote_fresh(ds, j, t0, v));
            assert forall|t_c: nat, idx: nat|
                #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)]
                t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)
                && (forall|t_m: nat| t_c < t_m < t0 && #[trigger] ds_.term_log.contains_key(t_m) ==>
                    term_contains_prefix(ds_.term_log, t_m, t_c, idx))
                && (ds_.term_log.contains_key(t0) && !ds_.term_quorum[t0].contains(j) ==>
                    term_contains_prefix(ds_.term_log, t0, t_c, idx))
            implies log_at_least_as_up_to_date(
                log_last_term(ds_.cand_req_log[(v, t0)]),
                log_last_idx(ds_.cand_req_log[(v, t0)]),
                t_c,
                idx,
            ) by {
                assert(durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, j));
                assert forall|t_m: nat| t_c < t_m < t0 && #[trigger] ds.term_log.contains_key(t_m)
                implies term_contains_prefix(ds.term_log, t_m, t_c, idx) by {
                    assert(ds_.term_log.contains_key(t_m));
                    lemma_propose_term_prefix_back(ds, ds_, t, entry, t_m, t_c, idx, j);
                }
                if ds.term_log.contains_key(t0) && !ds.term_quorum[t0].contains(j) {
                    assert(ds_.term_log.contains_key(t0));
                    lemma_propose_term_prefix_back(ds, ds_, t, entry, t0, t_c, idx, j);
                }
            }
        }
        if ds_.nodes[j].role == AbsRole::Candidate {
            let t0 = ds_.nodes[j].vol_term;
            assert(staged_vote_fresh(ds_, j, t0, j)) by {
                assert(staged_vote_fresh(ds, j, t0, j));
                assert forall|t_c: nat, idx: nat|
                    #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)]
                    t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)
                    && (forall|t_m: nat| t_c < t_m < t0 && #[trigger] ds_.term_log.contains_key(t_m) ==>
                        term_contains_prefix(ds_.term_log, t_m, t_c, idx))
                    && (ds_.term_log.contains_key(t0) && !ds_.term_quorum[t0].contains(j) ==>
                        term_contains_prefix(ds_.term_log, t0, t_c, idx))
                implies log_at_least_as_up_to_date(
                    log_last_term(ds_.cand_req_log[(j, t0)]),
                    log_last_idx(ds_.cand_req_log[(j, t0)]),
                    t_c,
                    idx,
                ) by {
                    assert(durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, j));
                    assert forall|t_m: nat| t_c < t_m < t0 && #[trigger] ds.term_log.contains_key(t_m)
                    implies term_contains_prefix(ds.term_log, t_m, t_c, idx) by {
                        assert(ds_.term_log.contains_key(t_m));
                        lemma_propose_term_prefix_back(ds, ds_, t, entry, t_m, t_c, idx, j);
                    }
                    if ds.term_log.contains_key(t0) && !ds.term_quorum[t0].contains(j) {
                        assert(ds_.term_log.contains_key(t0));
                        lemma_propose_term_prefix_back(ds, ds_, t, entry, t0, t_c, idx, j);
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
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        ds.nodes[i].role == AbsRole::Leader,
        t == ds.nodes[i].vol_term,
        entry.term == t,
        ds.term_log.contains_key(t),
        ds.term_log[t] == ds.nodes[i].vol_log,
        ds_.nodes == ds.nodes.update(i, AbsNodeState { vol_log: ds.nodes[i].vol_log.push(entry), ..ds.nodes[i] }),
        ds_.term_log == ds.term_log.insert(t, ds.nodes[i].vol_log.push(entry)),
        ds_.term_leader == ds.term_leader,
        ds_.term_quorum == ds.term_quorum,
        ds_.leader_durable_max == ds.leader_durable_max,
        ds_.vote_cand_log == ds.vote_cand_log,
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
            &&& (forall|t_m: nat| t_c < t_m <= ds_.nodes[p].pers_term
                && #[trigger] ds_.term_log.contains_key(t_m) ==>
                    term_contains_prefix(ds_.term_log, t_m, t_c, idx))
                ==> idx <= ds_.nodes[p].pers_log.len()
                    && ds_.nodes[p].pers_log.take(idx as int) =~= ds_.term_log[t_c].take(idx as int)
            &&& (forall|t_m: nat| t_c < t_m <= ds_.nodes[p].vol_term
                && #[trigger] ds_.term_log.contains_key(t_m) ==>
                    term_contains_prefix(ds_.term_log, t_m, t_c, idx))
                ==> idx <= ds_.nodes[p].vol_log.len()
                    && ds_.nodes[p].vol_log.take(idx as int) =~= ds_.term_log[t_c].take(idx as int)
        } by {
            assert(durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p));
            lemma_durably_acked_has_term(ds, t_c, idx, p);
            assert(is_prefix(ds.term_log[t_c], ds_.term_log[t_c]));
            assert(ds_.term_log[t_c].take(idx as int) =~= ds.term_log[t_c].take(idx as int));
            if forall|t_m: nat| t_c < t_m <= ds_.nodes[p].pers_term && #[trigger] ds_.term_log.contains_key(t_m) ==>
                term_contains_prefix(ds_.term_log, t_m, t_c, idx)
            {
                assert forall|t_m: nat| t_c < t_m <= ds.nodes[p].pers_term && #[trigger] ds.term_log.contains_key(t_m)
                implies term_contains_prefix(ds.term_log, t_m, t_c, idx) by {
                    assert(ds_.term_log.contains_key(t_m));
                    lemma_propose_term_prefix_back(ds, ds_, t, entry, t_m, t_c, idx, p);
                }
            }
            if forall|t_m: nat| t_c < t_m <= ds_.nodes[p].vol_term && #[trigger] ds_.term_log.contains_key(t_m) ==>
                term_contains_prefix(ds_.term_log, t_m, t_c, idx)
            {
                assert forall|t_m: nat| t_c < t_m <= ds.nodes[p].vol_term && #[trigger] ds.term_log.contains_key(t_m)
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
            && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, v)
            && (forall|t_m: nat| t_c < t_m < t_hi && #[trigger] ds_.term_log.contains_key(t_m) ==>
                term_contains_prefix(ds_.term_log, t_m, t_c, idx))
            && (ds_.term_log.contains_key(t_hi) && !ds_.term_quorum[t_hi].contains(v) ==>
                term_contains_prefix(ds_.term_log, t_hi, t_c, idx))
        implies log_at_least_as_up_to_date(
            ds_.vote_cand_log[(v, t_hi)].0,
            ds_.vote_cand_log[(v, t_hi)].1,
            t_c,
            idx,
        ) by {
            assert(durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, v));
            assert forall|t_m: nat| t_c < t_m < t_hi && #[trigger] ds.term_log.contains_key(t_m)
            implies term_contains_prefix(ds.term_log, t_m, t_c, idx) by {
                assert(ds_.term_log.contains_key(t_m));
                lemma_propose_term_prefix_back(ds, ds_, t, entry, t_m, t_c, idx, v);
            }
            if ds.term_log.contains_key(t_hi) && !ds.term_quorum[t_hi].contains(v) {
                assert(ds_.term_log.contains_key(t_hi));
                lemma_propose_term_prefix_back(ds, ds_, t, entry, t_hi, t_c, idx, v);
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
        &&& (forall|p: int| #[trigger] q.contains(p) ==> durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, c_idx, p))
        &&& (forall|t_hi: nat| t_hi > t_c && #[trigger] ds_.term_log.contains_key(t_hi) ==>
            term_contains_prefix(ds_.term_log, t_hi, t_c, c_idx))
    } by {
        let q = ds.commit_quorums[(t_c, c_idx)];
        assert(is_prefix(ds.term_log[t_c], ds_.term_log[t_c]));
        assert(ds_.term_log[t_c][(c_idx - 1) as int] == ds.term_log[t_c][(c_idx - 1) as int]);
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
        ds_.net == ds.net.union(new_pkts),
        ds_.nodes == ds.nodes.update(i, AbsNodeState { vol_log: ds.nodes[i].vol_log.push(entry), ..ds.nodes[i] }),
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
        _ => true,
    } by {
        if ds.net.contains(p) {
            match p.msg {
                AbsMsg::AppendReq { term: mt, leader_commit, .. } => {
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
    lemma_propose_inv_net_pkts(cfg, ds, ds_, i, t, entry, sent, new_pkts);
    assert(ds.net.subset_of(ds_.net));
    lemma_propose_inv_committed(cfg, ds, ds_, t, entry);
    lemma_propose_inv_acked(cfg, ds, ds_, i, t, entry);
    lemma_propose_inv_nodes(cfg, ds, ds_, i, t, entry);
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
    assert(ds_.nodes =~= ds.nodes);
    assert forall|p: AbsPkt| #[trigger] new_pkts.contains(p) implies !(p.msg is AppendResp) by {
        let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == p.msg;
        assert(k_idx == 0);
    }
    lemma_frame_net_no_append_resp(cfg, ds, ds_, new_pkts);
    assert(inv_net_pkts(cfg, ds_)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(inv_net_pkts);
        assert forall|p: AbsPkt| #[trigger] new_pkts.contains(p) implies p.msg == sent[0] by {
            let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == p.msg;
            assert(k_idx == 0);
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
            &&& (forall|t_m: nat| t_c < t_m <= ds_.nodes[p].pers_term
                && #[trigger] ds_.term_log.contains_key(t_m) ==>
                    term_contains_prefix(ds_.term_log, t_m, t_c, idx))
                ==> idx <= ds_.nodes[p].pers_log.len()
                    && ds_.nodes[p].pers_log.take(idx as int) =~= ds_.term_log[t_c].take(idx as int)
            &&& (forall|t_m: nat| t_c < t_m <= ds_.nodes[p].vol_term
                && #[trigger] ds_.term_log.contains_key(t_m) ==>
                    term_contains_prefix(ds_.term_log, t_m, t_c, idx))
                ==> idx <= ds_.nodes[p].vol_log.len()
                    && ds_.nodes[p].vol_log.take(idx as int) =~= ds_.term_log[t_c].take(idx as int)
        } by {
            if durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, p) {
                if p == i {
                    if forall|t_m: nat| t_c < t_m <= s_.pers_term && #[trigger] ds.term_log.contains_key(t_m) ==>
                        term_contains_prefix(ds.term_log, t_m, t_c, idx)
                    {
                        assert(s_.pers_term == s.pers_term);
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
            && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, v)
            && (forall|t_m: nat| t_c < t_m < t_hi && #[trigger] ds_.term_log.contains_key(t_m) ==>
                term_contains_prefix(ds_.term_log, t_m, t_c, idx))
            && (ds_.term_log.contains_key(t_hi) && !ds_.term_quorum[t_hi].contains(v) ==>
                term_contains_prefix(ds_.term_log, t_hi, t_c, idx))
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
            assert forall|k: int| 0 <= k < s_.commit_index && k < s_.pers_log.len()
            implies ds_.committed.contains(((k + 1) as nat, s_.pers_log[k]))
                && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.pers_log[k]) by {
                assert(s_.pers_log[k] == s.vol_log[k]);
            }
            assert forall|t0: nat, v: int| #[trigger] s_.pending_hs_reqs.contains((t0, v)) && v != -1
            implies staged_vote_fresh(ds_, i, t0, v) by {
                assert(staged_vote_fresh(ds, i, t0, v));
                assert forall|t_c: nat, idx: nat|
                    #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, i)]
                    t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, i)
                implies durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, i) by {
                    assert(t_c < t0 <= t);
                }
            }
        } else {
            assert forall|t0: nat, v: int| #[trigger] ds_.nodes[j].pending_hs_reqs.contains((t0, v)) && v != -1
            implies staged_vote_fresh(ds_, j, t0, v) by {
                assert(staged_vote_fresh(ds, j, t0, v));
                assert forall|t_c: nat, idx: nat|
                    #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)]
                    t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)
                implies durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, j) by {
                    assert(j != i);
                }
            }
            if ds_.nodes[j].role == AbsRole::Candidate {
                let t0 = ds_.nodes[j].vol_term;
                assert(staged_vote_fresh(ds_, j, t0, j)) by {
                    assert(staged_vote_fresh(ds, j, t0, j));
                    assert forall|t_c: nat, idx: nat|
                        #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)]
                        t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, idx, j)
                    implies durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, idx, j) by {
                        assert(j != i);
                    }
                }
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
            let base_log = if term > s.vol_term { s.pers_log } else { s.vol_log };
            let idx = prev_idx + 1;
            let already_matches = idx <= base_log.len() && base_log[(idx - 1) as int].term == entry.term;
            &&& (already_matches ==> ds_.nodes[i].vol_log == base_log)
            &&& (!already_matches ==> ds_.nodes[i].vol_log == ds.term_log[term].take(idx as int))
        }),
    ensures
        inv_acked_persistence(cfg, ds_),
{
    let s = ds.nodes[i];
    let stepped_down = term > s.vol_term;
    let base_log = if stepped_down { s.pers_log } else { s.vol_log };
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
        && (forall|t_m: nat| t_c < t_m <= ds_.nodes[p].vol_term
            && #[trigger] ds_.term_log.contains_key(t_m) ==>
                term_contains_prefix(ds_.term_log, t_m, t_c, a_idx))
    implies a_idx <= ds_.nodes[p].vol_log.len()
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
                        assert(t_c < term <= ds_.nodes[i].vol_term);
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
        forall|j: int| 0 <= j < leader_commit && j < ds.term_log[term].len() ==>
            ds.committed.contains(((j + 1) as nat, ds.term_log[term][j]))
            && committed_at_or_before(ds.commit_quorums, ds.term_log, term, (j + 1) as nat, ds.term_log[term][j]),
        unanime_action_holds(
            UnanimeLabel::RecvAppendReq { from, term, prev_idx, prev_term, entry, leader_commit },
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
        ({
            let s = ds.nodes[i];
            let base_log = if term > s.vol_term { s.pers_log } else { s.vol_log };
            prev_idx == 0 || (prev_idx <= base_log.len() && base_log[(prev_idx - 1) as int].term == prev_term)
        }),
        s_.vol_log.take((prev_idx + 1) as int) =~= ds.term_log[term].take((prev_idx + 1) as int),
        log_refines_term_logs(s_.vol_log, ds.term_log),
        log_last_term(s_.vol_log) <= term,
    ensures
        inv_node_basic(cfg, ds_, i),
{
    let s = ds.nodes[i];
    let stepped_down = term > s.vol_term;
    let base_log = if stepped_down { s.pers_log } else { s.vol_log };
    let tlog = ds.term_log[term];
    let idx = prev_idx + 1;
    let already_matches = idx <= base_log.len() && base_log[(idx - 1) as int].term == entry.term;
    let new_log = s_.vol_log;
    assert(inv_node_basic(cfg, ds, i));
    reveal(inv_node_basic);
    assert forall|j: int| 0 <= j < s_.commit_index implies
        ds_.committed.contains(((j + 1) as nat, new_log[j]))
        && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (j + 1) as nat, new_log[j]) by {
        assert(j < s.commit_index && j < base_log.len());
        assert(committed_at_or_before(ds.commit_quorums, ds.term_log, s.vol_term, (j + 1) as nat, base_log[j]));
        if !already_matches && j == prev_idx {
            lemma_committed_at_or_before_matches_term_log(cfg, ds, s.vol_term, term, (j + 1) as nat, base_log[j]);
            assert(tlog[j] == base_log[j]);
            assert(base_log[j].term == entry.term);
            assert(already_matches);
        } else {
            assert(new_log[j] == base_log[j]);
            lemma_committed_at_or_before_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                s.vol_term, s_.vol_term, (j + 1) as nat, base_log[j],
            );
        }
    }
    assert forall|j: int| 0 <= j < s_.commit_index && j < s_.pers_log.len() implies
        committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (j + 1) as nat, s_.pers_log[j]) by {
        lemma_committed_at_or_before_mono(
            ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
            s.vol_term, s_.vol_term, (j + 1) as nat, s.pers_log[j],
        );
    }
    assert forall|j: int| 0 <= j < s_.staged_leader_commit implies
        ds_.committed.contains(((j + 1) as nat, new_log[j]))
        && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (j + 1) as nat, new_log[j]) by {
        if j < idx && j < leader_commit {
            assert(new_log.take(idx as int)[j] == tlog.take(idx as int)[j]);
            assert(new_log[j] == tlog[j]);
            assert(ds.committed.contains(((j + 1) as nat, tlog[j])));
        } else {
            assert(j < base_log.len());
            assert(committed_at_or_before(ds.commit_quorums, ds.term_log, s.vol_term, (j + 1) as nat, base_log[j]));
            if !already_matches && j == prev_idx {
                lemma_committed_at_or_before_matches_term_log(cfg, ds, s.vol_term, term, (j + 1) as nat, base_log[j]);
                assert(tlog[j] == base_log[j]);
                assert(base_log[j].term == entry.term);
                assert(already_matches);
            } else {
                assert(new_log[j] == base_log[j]);
                lemma_committed_at_or_before_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    s.vol_term, s_.vol_term, (j + 1) as nat, base_log[j],
                );
            }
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
                if !stepped_down && !already_matches && s.pending_wal_sends.contains(m) {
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
            UnanimeLabel::RecvAppendReq { from, term, prev_idx, prev_term, entry, leader_commit },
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
            UnanimeLabel::RecvAppendReq { from, term, prev_idx, prev_term, entry, leader_commit },
            new_pkts,
        ),
    ensures
        unanime_dinv(cfg, ds_),
{
    lemma_empty_pkts_from_empty_sent(i, new_pkts, sent);
    assert(ds_.net =~= ds.net);
    assert(ds_.net == ds.net);

    let s = ds.nodes[i];
    if term < s.vol_term {
        assert(ds_.nodes =~= ds.nodes);
        assert(ds_ == ds);
        return;
    }

    lemma_frame_node_only(cfg, ds, ds_, i);

    let stepped_down = term > s.vol_term;
    let base_log = if stepped_down { s.pers_log } else { s.vol_log };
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
    assert(log_refines_term_logs(base_log, ds.term_log) && s.pers_term <= s.vol_term && log_last_term(base_log) <= s.vol_term) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
    }

    if prev_ok {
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
        lemma_recv_append_req_prev_ok_node(cfg, ds, ds_, i, s_, from, term, prev_idx, prev_term, entry, leader_commit, sent);
    } else {
        assert(inv_acked_persistence(cfg, ds_)) by {
            reveal(inv_acked_persistence);
        }
        assert(inv_node_basic(cfg, ds_, i)) by {
            assert(inv_node_basic(cfg, ds, i));
            reveal(inv_node_basic);
            assert forall|k: int| 0 <= k < s_.commit_index implies
                committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.vol_log[k]) by {
                lemma_committed_at_or_before_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    s.vol_term, s_.vol_term, (k + 1) as nat, base_log[k],
                );
            }
            assert forall|k: int| 0 <= k < s_.commit_index && k < s_.pers_log.len() implies
                committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.pers_log[k]) by {
                lemma_committed_at_or_before_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    s.vol_term, s_.vol_term, (k + 1) as nat, s.pers_log[k],
                );
            }
            assert forall|k: int| 0 <= k < s_.staged_leader_commit implies
                committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.vol_log[k]) by {
                lemma_committed_at_or_before_mono(
                    ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                    s.vol_term, s_.vol_term, (k + 1) as nat, base_log[k],
                );
            }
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
        log_refines_term_logs(ds.nodes[i].vol_log.take(durable_index as int), ds.term_log),
        forall|t_c: nat, a_idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)]
            durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)
            && (p != i || t_c != ds.nodes[i].pers_term)
            ==> durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, p),
    ensures
        forall|j: int| 0 <= j < cfg.n ==> #[trigger] inv_node_basic(cfg, ds_, j),
{
    let s = ds.nodes[i];
    assert forall|j: int| 0 <= j < cfg.n implies #[trigger] inv_node_basic(cfg, ds_, j) by {
        assert(inv_node_basic(cfg, ds, j));
        reveal(inv_node_basic);
        if j == i {
            if !(s.pers_log.len() > durable_index && logs_agree_upto(s.pers_log, s.vol_log, durable_index)) {
                assert(s_.pers_log == s.vol_log.take(durable_index as int));
                assert(log_refines_term_logs(s_.pers_log, ds_.term_log));
                if durable_index > 0 {
                    assert(s_.pers_log[(durable_index - 1) as int] == s.vol_log[(durable_index - 1) as int]);
                    assert(s.vol_log[(durable_index - 1) as int].term <= s.vol_log[(s.vol_log.len() - 1) as int].term);
                }
                assert(log_last_term(s_.pers_log) <= s_.pers_term);
            }
            assert forall|k: int| 0 <= k < s_.commit_index
            implies ds_.committed.contains(((k + 1) as nat, s_.vol_log[k]))
                && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.vol_log[k]) by {
                assert(k < new_commit <= s.staged_leader_commit);
            }
            assert forall|k: int| 0 <= k < s_.commit_index && k < s_.pers_log.len()
            implies ds_.committed.contains(((k + 1) as nat, s_.pers_log[k]))
                && committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.pers_log[k]) by {
                assert(k < new_commit <= durable_index);
                assert(k < s.staged_leader_commit);
                assert(ds.committed.contains(((k + 1) as nat, s.vol_log[k])));
                if s.pers_log.len() > durable_index && logs_agree_upto(s.pers_log, s.vol_log, durable_index) {
                    assert(s_.pers_log == s.pers_log);
                    assert(s.pers_log[k].term == s.vol_log[k].term);
                    let et = s.pers_log[k].term;
                    assert(s.pers_log.take(k + 1) =~= ds.term_log[et].take(k + 1));
                    assert(s.vol_log.take(k + 1) =~= ds.term_log[et].take(k + 1));
                    assert(s.pers_log.take(k + 1)[k] == ds.term_log[et].take(k + 1)[k]);
                    assert(s.vol_log.take(k + 1)[k] == ds.term_log[et].take(k + 1)[k]);
                    assert(s.pers_log[k] == s.vol_log[k]);
                } else {
                    assert(s_.pers_log == s.vol_log.take(durable_index as int));
                    assert(s_.pers_log[k] == s.vol_log[k]);
                }
            }
            assert forall|t0: nat, v: int| #[trigger] s_.pending_hs_reqs.contains((t0, v)) && v != -1
            implies staged_vote_fresh(ds_, i, t0, v) by {
                assert(staged_vote_fresh(ds, i, t0, v));
                assert forall|t_c: nat, a_idx: nat|
                    #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, i)]
                    t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, i)
                implies durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, i) by {
                    assert(t_c < t0 <= s.vol_term == s.pers_term);
                }
            }
        } else {
            assert forall|t0: nat, v: int| #[trigger] ds_.nodes[j].pending_hs_reqs.contains((t0, v)) && v != -1
            implies staged_vote_fresh(ds_, j, t0, v) by {
                assert(staged_vote_fresh(ds, j, t0, v));
                assert forall|t_c: nat, a_idx: nat|
                    #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, j)]
                    t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, j)
                implies durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, j) by {
                    assert(j != i);
                }
            }
            if ds_.nodes[j].role == AbsRole::Candidate {
                let t0 = ds_.nodes[j].vol_term;
                assert(staged_vote_fresh(ds_, j, t0, j)) by {
                    assert(staged_vote_fresh(ds, j, t0, j));
                    assert forall|t_c: nat, a_idx: nat|
                        #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, j)]
                        t_c < t0 && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, j)
                    implies durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, j) by {
                        assert(j != i);
                    }
                }
            }
        }
    }
}

#[verifier::spinoff_prover]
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
    assert(inv_voted_hist(cfg, ds_)) by { reveal(inv_voted_hist); }
    assert(inv_term_logs(cfg, ds_)) by { reveal(inv_term_logs); }
    assert(inv_cand_req_logs(cfg, ds_)) by { reveal(inv_cand_req_logs); }

    assert(inv_net_pkts(cfg, ds_)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(inv_net_pkts);
        assert forall|p: AbsPkt| #[trigger] new_pkts.contains(p) implies match p.msg {
            AbsMsg::AppendResp { from, to, term, match_idx } =>
                from == p.src && to == p.dst && term == s.pers_term && term >= 1
                && ds.term_leader.contains_key(term) && ds.term_leader[term] == to
                && ds.term_log.contains_key(term)
                && 1 <= match_idx <= ds.term_log[term].len(),
            _ => false,
        } by {
            let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == p.msg;
            assert(s.pending_wal_sends.contains(p.msg));
            assert(msg_dst_matches(p.dst, p.msg));
        }
    }

    assert(inv_acked_persistence(cfg, ds_)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(inv_acked_persistence);
        assert forall|t_c: nat, a_idx: nat, p: int|
            #![trigger durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)]
            0 <= p < cfg.n && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, p)
        implies {
            &&& (forall|t_m: nat| t_c < t_m <= ds_.nodes[p].pers_term
                && #[trigger] ds_.term_log.contains_key(t_m) ==>
                    term_contains_prefix(ds_.term_log, t_m, t_c, a_idx))
                ==> a_idx <= ds_.nodes[p].pers_log.len()
                    && ds_.nodes[p].pers_log.take(a_idx as int) =~= ds_.term_log[t_c].take(a_idx as int)
            &&& (forall|t_m: nat| t_c < t_m <= ds_.nodes[p].vol_term
                && #[trigger] ds_.term_log.contains_key(t_m) ==>
                    term_contains_prefix(ds_.term_log, t_m, t_c, a_idx))
                ==> a_idx <= ds_.nodes[p].vol_log.len()
                    && ds_.nodes[p].vol_log.take(a_idx as int) =~= ds_.term_log[t_c].take(a_idx as int)
        } by {
            if durably_acked(ds.net, ds.term_leader, ds.term_log, ds.leader_durable_max, t_c, a_idx, p) {
                if p == i {
                    if forall|t_m: nat| t_c < t_m <= s_.pers_term && #[trigger] ds.term_log.contains_key(t_m) ==>
                        term_contains_prefix(ds.term_log, t_m, t_c, a_idx)
                    {
                        assert(s_.pers_term == s.pers_term == s.vol_term);
                        assert(a_idx <= s.pers_log.len()
                            && s.pers_log.take(a_idx as int) =~= ds.term_log[t_c].take(a_idx as int));
                        assert(a_idx <= s.vol_log.len()
                            && s.vol_log.take(a_idx as int) =~= ds.term_log[t_c].take(a_idx as int));
                        if durable_index < a_idx {
                            assert(a_idx <= ds.term_log[t_c].len()) by { reveal(durably_acked); }
                            assert(s.pers_log.len() > durable_index);
                            assert(logs_agree_upto(s.pers_log, s.vol_log, durable_index)) by {
                                assert forall|j: int| 0 <= j < durable_index && j < s.pers_log.len() && j < s.vol_log.len()
                                implies s.pers_log[j].term == s.vol_log[j].term by {
                                    assert(s.pers_log.take(a_idx as int)[j] == ds.term_log[t_c].take(a_idx as int)[j]);
                                    assert(s.vol_log.take(a_idx as int)[j] == ds.term_log[t_c].take(a_idx as int)[j]);
                                    assert(s.pers_log[j] == ds.term_log[t_c][j]);
                                    assert(s.vol_log[j] == ds.term_log[t_c][j]);
                                }
                            }
                            assert(s_.pers_log == s.pers_log);
                        } else if !(s.pers_log.len() > durable_index && logs_agree_upto(s.pers_log, s.vol_log, durable_index)) {
                            assert(s_.pers_log == s.vol_log.take(durable_index as int));
                            assert(s_.pers_log.take(a_idx as int) =~= s.vol_log.take(a_idx as int));
                        }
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
                assert(p == i && t_c == s.pers_term);
                let k_idx = choose|k_idx: int| 0 <= k_idx < sent.len() && sent[k_idx] == ap.msg;
                assert(s.pending_wal_sends.contains(ap.msg));
                assert(1 <= m <= s_.pers_log.len());
                assert(s_.pers_log.take(m as int) =~= s_.vol_log.take(m as int));
                assert(a_idx <= m <= s.vol_log.len());
                assert(s.vol_log.take(m as int) =~= ds.term_log[t_c].take(m as int));
                assert(s.vol_log.take(a_idx as int) =~= ds.term_log[t_c].take(a_idx as int));
                assert(s_.pers_log.take(a_idx as int) =~= s_.vol_log.take(a_idx as int));
                assert(s_.pers_log.take(a_idx as int) =~= ds.term_log[t_c].take(a_idx as int));
            }
        }
    }

    assert(inv_vote_preserves_acked(cfg, ds_)) by {
        assert(inv_node_basic(cfg, ds, i));
        reveal(inv_node_basic);
        reveal(inv_vote_preserves_acked);
        reveal(inv_voted_hist);
        assert forall|v: int, t_hi: nat, t_c: nat, a_idx: nat|
            #![trigger ds_.vote_cand_log.contains_key((v, t_hi)), durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, v)]
            0 <= v < cfg.n && t_c < t_hi
            && ds_.vote_cand_log.contains_key((v, t_hi))
            && durably_acked(ds_.net, ds_.term_leader, ds_.term_log, ds_.leader_durable_max, t_c, a_idx, v)
            && (forall|t_m: nat| t_c < t_m < t_hi && #[trigger] ds_.term_log.contains_key(t_m) ==>
                term_contains_prefix(ds_.term_log, t_m, t_c, a_idx))
            && (ds_.term_log.contains_key(t_hi) && !ds_.term_quorum[t_hi].contains(v) ==>
                term_contains_prefix(ds_.term_log, t_hi, t_c, a_idx))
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
        assert forall|k: int| 0 <= k < s_.commit_index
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
        assert forall|k: int| 0 <= k < s_.staged_leader_commit
        implies committed_at_or_before(ds_.commit_quorums, ds_.term_log, s_.vol_term, (k + 1) as nat, s_.vol_log[k]) by {
            lemma_committed_at_or_before_mono(
                ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                ds.nodes[i].vol_term, s_.vol_term, (k + 1) as nat, s_.vol_log[k],
            );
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
    sent: Seq<AbsMsg>,
    new_pkts: Set<AbsPkt>,
)
    requires
        unanime_dinv(cfg, ds),
        0 <= i < cfg.n,
        unanime_action_holds(
            UnanimeLabel::AdvanceCommit { new_commit, quorum },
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
            UnanimeLabel::AdvanceCommit { new_commit, quorum },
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
    assert(inv_voted_hist(cfg, ds_)) by { reveal(inv_voted_hist); }
    assert(inv_term_logs(cfg, ds_)) by { reveal(inv_term_logs); }
    assert(inv_net_pkts(cfg, ds_)) by {
        reveal(inv_net_pkts);
        assert forall|p: AbsPkt| #[trigger] ds_.net.contains(p) implies match p.msg {
            AbsMsg::AppendReq { term: mt, leader_commit, .. } =>
                leader_commit <= ds_.term_log[mt].len()
                && (forall|j: int| 0 <= j < leader_commit && j < ds_.term_log[mt].len() ==>
                    ds_.committed.contains(((j + 1) as nat, ds_.term_log[mt][j]))
                    && committed_at_or_before(ds_.commit_quorums, ds_.term_log, mt, (j + 1) as nat, ds_.term_log[mt][j])),
            _ => true,
        } by {
            match p.msg {
                AbsMsg::AppendReq { term: mt, leader_commit, .. } => {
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
    assert(inv_acked_persistence(cfg, ds_)) by { reveal(inv_acked_persistence); }
    assert(inv_vote_preserves_acked(cfg, ds_)) by { reveal(inv_vote_preserves_acked); }

    assert(inv_committed(cfg, ds_)) by {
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
    }

    assert forall|j: int| 0 <= j < cfg.n implies #[trigger] inv_node_basic(cfg, ds_, j) by {
        assert(inv_node_basic(cfg, ds, j));
        reveal(inv_node_basic);
        if j == i {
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
            assert forall|k: int| 0 <= k < s_.staged_leader_commit implies
                committed_at_or_before(ds_.commit_quorums, ds_.term_log, t, (k + 1) as nat, s.vol_log[k]) by {
                if k < new_commit {
                    lemma_committed_at_or_before_intro(
                        ds_.commit_quorums, ds_.term_log, t, new_commit, t, (k + 1) as nat, s.vol_log[k],
                    );
                } else {
                    lemma_committed_at_or_before_mono(
                        ds.commit_quorums, ds_.commit_quorums, ds.term_log, ds_.term_log,
                        t, t, (k + 1) as nat, s.vol_log[k],
                    );
                }
            }
        } else {
            assert forall|k: int| 0 <= k < ds_.nodes[j].commit_index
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
            assert forall|k: int| 0 <= k < ds_.nodes[j].staged_leader_commit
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
