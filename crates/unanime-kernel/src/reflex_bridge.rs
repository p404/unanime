//! ReFlex Ghost-Log Refinement Bridge & Phase 7 End-to-End Theorems for `unanime-kernel`.
//!
//! Connects the concrete `#![no_std]` exec state machine in [`crate::machine`] to the
//! verified abstract protocol [`crate::reflex_spec::UnanimeProto`] via
//! `reflex_ghost_log` handles:
//!
//! 1. **Obligation 1 (Protected ghost state):** `GLog<UnanimeProto>`, `IoRec<AbsPkt>`,
//!    and a dedicated-submodule [`persist_book::PersistBook`] (`guarded_resource!`) hold
//!    all mutable ghost state behind verified handle invariants. Zero bare mutable
//!    `Ghost<...>` history fields exist.
//! 2. **Obligation 2 & 3 (Complete IOMatch & wrapped wire boundary):**
//!    [`VerifiedKernelNode::emit_wire_sends`] and [`VerifiedKernelNode::accept_wire_recv`]
//!    are the ONLY two `IoRec::cross` call sites in the entire crate; every outbound wire
//!    effect in `StepEffects` is crossed through `emit_wire_sends` ONLY after it is
//!    recorded as `Entry::Send` in the certified ghost log.
//! 3. **Obligation 4 (Sequential sans-IO core):** `unanime-kernel` is a pure synchronous
//!    state machine (`&mut NodeState -> StepEffects`); calls never interleave, so every
//!    call opens and closes complete segments before returning (`fully_closed(glog@@)`).
//! 4. **Obligation 5 (Permission-first stepwise recording):** [`record_action_segment`]
//!    proves `unanime_action_holds` BEFORE calling `GLog::open_with`, records all 15
//!    field writes via `GLog::set_next`, records each wire packet via `GLog::send`, and
//!    closes via `GLog::close_done`.
//! 5. **Obligation 6 (Composition to distributed / crash safety):**
//!    [`theorem_exec_unanime`] and [`theorem_crash_unanime`] (`!UnanimeBridge.at_close()`)
//!    compose verified per-node runs into distributed behaviors satisfying all six
//!    [`crate::reflex_spec::unanime_safety`] invariants.

#![cfg(verus_keep_ghost)]

use vstd::prelude::*;

use crate::log_window::LogWindow;
use crate::machine::{
    NodeState, PendingSend, PersistedState, begin_wal_write, crash_recover, handle_net_append_req,
    handle_net_append_resp, handle_net_vote_req, handle_net_vote_resp,
    handle_persist_ack_hardstate, handle_persist_ack_wal, handle_propose, handle_tick,
    next_owned_term, spec_at_most_one_net_send, spec_drop_sends_exact, spec_effect_is_net_send,
    spec_pending_send_effect, spec_pers_entries_from, spec_preserves_non_wal_sends, spec_wal_kept,
    spec_wal_stage_ok, spec_wal_stage_with_pid, start_real_election,
};
use crate::messages::{Effect, NetMsg, StepEffects};
use crate::reflex_spec::{
    AbsEntry, AbsMsg, AbsNodeState, AbsPkt, AbsRole, UnanimeBridge, UnanimeCfg, UnanimeConsts,
    UnanimeField, UnanimeLabel, UnanimeMark, UnanimeProto, UnanimeValue, follower_wal_pers_log,
    hs_flush_valid, init_node_state, is_quorum, lease_read_allowed,
    lemma_follower_wal_pers_log_basic, log_last_idx, log_last_term, logs_agree_upto,
    msg_dst_matches, msg_term, prior_term_deferral_met, servers, theorem_spec_safety,
    unanime_action_holds, unanime_dinv, unanime_safety, wal_flush_valid, wal_msg_durable,
};
use crate::types::{
    ClientId, ClockInterval, ClockMode, Digest, EntryKind, EntryMeta, KernelConfig, KeyId,
    LogIndex, MAX_LOG_WINDOW, MAX_PEERS, MAX_PENDING_SENDS, MAX_PENDING_WAL, Membership, NodeId,
    NodeSet, PersistId, ReadAuth, Role, SeqNo, Term,
};

use reflex_ghost_log::ghost_log_compose::{
    behavior_of, causal, certs_ok, count, node_cert_from, nsegs, sched_ok,
};
use reflex_ghost_log::ghost_log_core::{
    Entry, LogProtocol, fully_closed, is_close, is_mark, is_opener, last_boundary,
    lemma_boundaries_basic, lemma_is_boundary_push, lemma_last_boundary_is_boundary,
    lemma_log_grows_keeps, lemma_replay_from_push_passive, lemma_replay_from_push_set, mark_entry,
    replay_from, sends_between,
};
use reflex_ghost_log::ghost_log_crash::{
    CrashRun, all_pos, cexec_ok, cfinals, cnode_ok, kept_ok, lemma_kept_all, theorem_crash_run,
};
use reflex_ghost_log::ghost_log_exec::{
    ExecBridge, NodeRun, exec_ok, finals, grows, lemma_grows_concat, lemma_grows_push,
    lemma_grows_refl, lemma_grows_trans, recvs_read, sends_recorded, theorem_exec_run,
};
use reflex_ghost_log::ghost_log_handle::{GLog, apply_all};
use reflex_ghost_log::ghost_log_io::{IoRec, recvd_gains, recvd_same, sent_gains, sent_same};
use reflex_ghost_log::ghost_log_local::{
    LocalInv, lemma_routed_empty, lemma_routed_push_close, lemma_routed_push_non_close, routed,
    seg_dsts_ok, seg_sends,
};
use reflex_ghost_log::ghost_log_node::{Perm, next_send};
use reflex_ghost_log::ghost_log_run::RunProtocol;

// ===========================================================================
// 0. Dedicated submodule for Obligation 1 (`guarded_resource!`)
// ===========================================================================

/// Protected ghost bookkeeping of in-flight persistence barrier IDs (`PersistHardState`
/// vs `PersistWalEntry`). Lives in its own submodule so its private field cannot be
/// mutated directly outside `PersistBook::{new, update, reset}`.
pub mod persist_book {
    use super::*;

    verus! {
        /// Ghost state mirroring in-flight persistence requests and barrier ID domains.
        pub struct PersistBookState {
            /// In-flight `(term, voted_for)` HardState persist requests (matches `AbsNodeState::pending_hs_reqs`).
            pub hs_reqs: Set<(nat, int)>,
            /// Active HardState `PersistId -> (term, voted_for)` mapping.
            pub hs_pids: Map<PersistId, (nat, int)>,
            /// Active WAL `PersistId -> (entry.index, entry.term)` mapping (strictly disjoint from `hs_pids.dom()`).
            pub wal_pids: Map<PersistId, (nat, nat)>,
        }

        impl PersistBookState {
            pub open spec fn empty() -> Self {
                PersistBookState {
                    hs_reqs: Set::empty(),
                    hs_pids: Map::empty(),
                    wal_pids: Map::empty(),
                }
            }
        }

        /// Invariant on `PersistBookState`: HardState and WAL persist IDs are non-zero,
        /// strictly disjoint, every tracked HS pid corresponds to a recorded HS request,
        /// and every WAL pid maps to a positive log index `>= 1`.
        pub open spec fn book_ok(b: PersistBookState) -> bool {
            &&& !b.hs_pids.contains_key(0u64)
            &&& !b.wal_pids.contains_key(0u64)
            &&& forall|p: PersistId| b.hs_pids.contains_key(p) ==> !b.wal_pids.contains_key(p)
            &&& forall|p: PersistId| b.wal_pids.contains_key(p) ==> !b.hs_pids.contains_key(p)
            &&& forall|p: PersistId| b.hs_pids.contains_key(p) ==> b.hs_reqs.contains(b.hs_pids[p])
            &&& forall|p: PersistId| b.wal_pids.contains_key(p) ==> b.wal_pids[p].0 >= 1
        }

        /// Allowed transitions of `PersistBookState` (enforces `book_ok` pre & post and
        /// monotonic HardState request history within an incarnation; only `reset` clears
        /// across `CrashAndRestart`).
        pub open spec fn book_step(
            pre: PersistBookState,
            post: PersistBookState,
            next_pid: PersistId,
        ) -> bool {
            &&& book_ok(pre)
            &&& book_ok(post)
            &&& pre.hs_reqs.subset_of(post.hs_reqs)
            &&& forall|p: PersistId| post.hs_pids.contains_key(p) ==> (p as int) < (next_pid as int)
            &&& forall|p: PersistId| post.wal_pids.contains_key(p) ==> (p as int) < (next_pid as int)
        }

        /// Rollback is disabled (only trivial identity checkpoint allowed).
        pub open spec fn book_before(a: PersistBookState, b: PersistBookState) -> bool {
            a == b
        }
    }

    reflex_ghost_log::guarded_resource!(
        PersistBook,
        PersistBookPoint,
        PersistBookState,
        PersistId,
        book_ok,
        book_step,
        book_before
    );
}

use persist_book::{PersistBook, PersistBookState, book_ok, book_step};

verus! {

// ===========================================================================
// 1. StateMatch views & helper lemmas
// ===========================================================================

/// Static Wave 1 bitmask for voters `1..=n` (`1 <= n <= 7`).
pub open spec fn spec_static_voters_bits(n: int) -> u16 {
    NodeSet::spec_static_voters_bits(n)
}

/// Exact static Wave 1 membership (`voters_old = voters`, non-joint, no learners).
pub open spec fn spec_static_membership(voters: NodeSet) -> Membership {
    Membership {
        voters_old: voters,
        voters_new: NodeSet::spec_empty(),
        learners: NodeSet::spec_empty(),
        outgoing_learners: NodeSet::spec_empty(),
    }
}

/// Properties of a static Wave 1 voter set `1..=n`.
#[verifier::spinoff_prover]
pub proof fn lemma_static_voters_props(voters: NodeSet, n: int)
    requires
        1 <= n <= 7,
        voters.spec_bits() == spec_static_voters_bits(n),
    ensures
        voters.spec_len() == n,
        forall|id: NodeId| voters.spec_contains(id) <==> (1 <= id as int <= n),
        voters.spec_set(n) == servers(n),
        spec_static_membership(voters).spec_all_voters() == voters,
        spec_static_membership(voters).spec_all_members() == voters,
{
    let b = voters.spec_bits();
    let nu: u16 = n as u16;
    assert((b & !b) == 0u16) by (bit_vector);
    voters.lemma_masked_len_eq_set_len(n);
    assert forall|id: NodeId| voters.spec_contains(id) <==> (1 <= id as int <= n) by {
        if 1 <= id && id <= 7 {
            let bit: u16 = 1u16 << ((id - 1u16) as u16);
            assert(
                (nu == 1u16 ==> ((b & bit) != 0u16 <==> id == 1u16))
                && (nu == 2u16 ==> ((b & bit) != 0u16 <==> (1u16 <= id && id <= 2u16)))
                && (nu == 3u16 ==> ((b & bit) != 0u16 <==> (1u16 <= id && id <= 3u16)))
                && (nu == 4u16 ==> ((b & bit) != 0u16 <==> (1u16 <= id && id <= 4u16)))
                && (nu == 5u16 ==> ((b & bit) != 0u16 <==> (1u16 <= id && id <= 5u16)))
                && (nu == 6u16 ==> ((b & bit) != 0u16 <==> (1u16 <= id && id <= 6u16)))
                && (nu == 7u16 ==> ((b & bit) != 0u16 <==> (1u16 <= id && id <= 7u16)))
            ) by (bit_vector)
                requires
                    1u16 <= nu <= 7u16,
                    1u16 <= id && id <= 7u16,
                    bit == (1u16 << ((id - 1u16) as u16)),
                    (nu == 1u16 ==> b == 0x01u16)
                    && (nu == 2u16 ==> b == 0x03u16)
                    && (nu == 3u16 ==> b == 0x07u16)
                    && (nu == 4u16 ==> b == 0x0fu16)
                    && (nu == 5u16 ==> b == 0x1fu16)
                    && (nu == 6u16 ==> b == 0x3fu16)
                    && (nu == 7u16 ==> b == 0x7fu16);
        }
    }
    crate::reflex_spec::lemma_servers_props(n);
    assert(voters.spec_set(n) =~= servers(n)) by {
        assert forall|i: int| voters.spec_set(n).contains(i) <==> servers(n).contains(i) by {
            voters.lemma_prefix_set_contains(n, i);
            if 0 <= i < n {
                let id = (i + 1) as NodeId;
                assert(voters.spec_contains(id));
                let sh = i as u16;
                assert((b & (1u16 << sh)) != 0u16) by (bit_vector)
                    requires
                        1u16 <= nu <= 7u16,
                        sh < 7u16,
                        (nu == 1u16 ==> b == 0x01u16 && sh < 1u16)
                        && (nu == 2u16 ==> b == 0x03u16 && sh < 2u16)
                        && (nu == 3u16 ==> b == 0x07u16 && sh < 3u16)
                        && (nu == 4u16 ==> b == 0x0fu16 && sh < 4u16)
                        && (nu == 5u16 ==> b == 0x1fu16 && sh < 5u16)
                        && (nu == 6u16 ==> b == 0x3fu16 && sh < 6u16)
                        && (nu == 7u16 ==> b == 0x7fu16 && sh < 7u16);
            }
        }
    }
    assert(voters.spec_len() == n);
    let m = spec_static_membership(voters);
    assert(b <= 0x7fu16 && (b | 0u16) == b && ((b | 0u16) | 0u16) == b) by (bit_vector)
        requires
            1u16 <= nu <= 7u16,
            (nu == 1u16 ==> b == 0x01u16)
            && (nu == 2u16 ==> b == 0x03u16)
            && (nu == 3u16 ==> b == 0x07u16)
            && (nu == 4u16 ==> b == 0x0fu16)
            && (nu == 5u16 ==> b == 0x1fu16)
            && (nu == 6u16 ==> b == 0x3fu16)
            && (nu == 7u16 ==> b == 0x7fu16);
    NodeSet::lemma_empty_bits();
    NodeSet::lemma_from_bits_bits(b);
    assert(m.spec_all_voters() == NodeSet::spec_from_bits(b));
    assert(m.spec_all_members() == NodeSet::spec_from_bits(b));
    NodeSet::lemma_eq_by_bits(m.spec_all_voters(), voters);
    NodeSet::lemma_eq_by_bits(m.spec_all_members(), voters);
}

/// Maps a 1-based `NodeId` to the 0-based abstract server id (`-1` for `None`/0).
pub open spec fn view_opt_node(id: NodeId) -> int {
    if id == 0 {
        -1
    } else {
        (id as int) - 1
    }
}

/// Maps the concrete five-role lattice onto the Wave 1 three-role lattice.
pub open spec fn view_role(r: Role) -> AbsRole {
    match r {
        Role::Follower => AbsRole::Follower,
        Role::RecoveringHead => AbsRole::Follower,
        Role::PreCandidate => AbsRole::Follower,
        Role::Candidate => AbsRole::Candidate,
        Role::Leader => AbsRole::Leader,
    }
}

/// Maps a concrete `EntryMeta` onto the abstract `[term, key, val, ts]` entry.
/// Definitionally equal to `LogWindow::spec_abs_entry(e)`.
pub open spec fn view_entry_meta(e: EntryMeta) -> AbsEntry {
    LogWindow::spec_abs_entry(e)
}

/// Maps a concrete `NetMsg` onto the abstract Wave 1 message, or `None` for
/// every non-Wave-1 variant (PreVote, Handoff, Snapshot, CTRL repair, ...).
pub open spec fn view_net_msg(src_id: NodeId, dst_id: NodeId, msg: NetMsg) -> Option<AbsMsg> {
    match msg {
        NetMsg::VoteReq { term, last_log_idx, last_log_term, .. } => Some(AbsMsg::VoteReq {
            from: (src_id - 1) as int,
            term: term as nat,
            last_log_term: last_log_term as nat,
            last_log_idx: last_log_idx as nat,
        }),
        NetMsg::VoteResp { term, granted, .. } => Some(AbsMsg::VoteResp {
            from: (src_id - 1) as int,
            to: (dst_id - 1) as int,
            term: term as nat,
            granted,
        }),
        NetMsg::AppendReq { term, prev_idx, prev_term, entry: Some(e), leader_commit, .. } =>
            Some(AbsMsg::AppendReq {
                from: (src_id - 1) as int,
                term: term as nat,
                prev_idx: prev_idx as nat,
                prev_term: prev_term as nat,
                idx: e.index as nat,
                entry: view_entry_meta(e),
                leader_commit: leader_commit as nat,
            }),
        NetMsg::AppendReq { term, prev_idx, prev_term, entry: None, leader_commit, .. } =>
            Some(AbsMsg::Heartbeat {
                from: (src_id - 1) as int,
                term: term as nat,
                prev_idx: prev_idx as nat,
                prev_term: prev_term as nat,
                leader_commit: leader_commit as nat,
            }),
        NetMsg::AppendResp { term, success: true, match_idx, .. } if match_idx >= 1 =>
            Some(AbsMsg::AppendResp {
                from: (src_id - 1) as int,
                to: (dst_id - 1) as int,
                term: term as nat,
                match_idx: match_idx as nat,
            }),
        NetMsg::AppendResp { term, .. } => Some(AbsMsg::AppendReject {
            from: (src_id - 1) as int,
            to: (dst_id - 1) as int,
            term: term as nat,
        }),
        _ => None,
    }
}

/// Maps a single outbound `Effect` to its abstract packet (only `NetSendControl`
/// and `NetSendData` are wire effects).
pub open spec fn view_effect_pkt(self_id: NodeId, eff: Effect) -> Option<AbsPkt> {
    match eff {
        Effect::NetSendControl { to, msg } => match view_net_msg(self_id, to, msg) {
            Some(m) => Some(AbsPkt {
                src: (self_id - 1) as int,
                dst: (to - 1) as int,
                msg: m,
            }),
            None => None,
        },
        Effect::NetSendData { to, msg } => match view_net_msg(self_id, to, msg) {
            Some(m) => Some(AbsPkt {
                src: (self_id - 1) as int,
                dst: (to - 1) as int,
                msg: m,
            }),
            None => None,
        },
        _ => None,
    }
}

/// Tail-recursive filter-map used by [`view_effects_pkts`].
pub open spec fn view_effects_pkts_from(self_id: NodeId, effs: Seq<Effect>, k: int) -> Seq<AbsPkt>
    decreases effs.len() - k,
{
    if k < 0 || k >= effs.len() {
        Seq::empty()
    } else {
        let rest = view_effects_pkts_from(self_id, effs, k + 1);
        match view_effect_pkt(self_id, effs[k]) {
            Some(p) => seq![p] + rest,
            None => rest,
        }
    }
}

/// Maps a sequence of outbound effects onto the abstract packets in exact
/// emission order (non-wire effects are filtered out; zero wire effects are dropped).
pub open spec fn view_effects_pkts(self_id: NodeId, effs: Seq<Effect>) -> Seq<AbsPkt> {
    view_effects_pkts_from(self_id, effs, 0)
}

/// Converts a sequence of abstract packets into `(dst, msg)` send pairs for [`record_action_segment`].
pub open spec fn pkts_to_sends(pkts: Seq<AbsPkt>) -> Seq<(int, AbsMsg)> {
    Seq::new(pkts.len(), |k: int| (pkts[k].dst, pkts[k].msg))
}

/// Every packet in `view_effects_pkts` comes from some effect in `effs`.
pub proof fn lemma_view_effects_pkts_from_mem(
    self_id: NodeId,
    effs: Seq<Effect>,
    k: int,
)
    requires
        0 <= k <= effs.len(),
    ensures
        forall|j: int| 0 <= j < view_effects_pkts_from(self_id, effs, k).len() ==>
            exists|i: int| k <= i < effs.len()
                && view_effect_pkt(self_id, effs[i]) == Some(#[trigger] view_effects_pkts_from(self_id, effs, k)[j]),
    decreases effs.len() - k,
{
    if k < effs.len() {
        lemma_view_effects_pkts_from_mem(self_id, effs, k + 1);
        let rest = view_effects_pkts_from(self_id, effs, k + 1);
        let cur = view_effects_pkts_from(self_id, effs, k);
        match view_effect_pkt(self_id, effs[k]) {
            Some(p) => {
                assert forall|j: int| 0 <= j < cur.len() implies
                    exists|i: int| k <= i < effs.len()
                        && view_effect_pkt(self_id, effs[i]) == Some(#[trigger] cur[j]) by {
                    if j == 0 {
                        assert(cur[0] == p);
                        assert(view_effect_pkt(self_id, effs[k]) == Some(cur[0]));
                    } else {
                        assert(cur[j] == rest[j - 1]);
                        let i = choose|i: int| k + 1 <= i < effs.len()
                            && view_effect_pkt(self_id, effs[i]) == Some(rest[j - 1]);
                        assert(view_effect_pkt(self_id, effs[i]) == Some(cur[j]));
                    }
                }
            }
            None => {}
        }
    }
}

/// Convenience wrapper over [`lemma_view_effects_pkts_from_mem`] at `k = 0`.
pub proof fn lemma_view_effects_pkts_mem(
    self_id: NodeId,
    effs: Seq<Effect>,
)
    ensures
        forall|j: int| 0 <= j < view_effects_pkts(self_id, effs).len() ==>
            exists|i: int| 0 <= i < effs.len()
                && view_effect_pkt(self_id, effs[i]) == Some(#[trigger] view_effects_pkts(self_id, effs)[j]),
{
    lemma_view_effects_pkts_from_mem(self_id, effs, 0);
}

/// If `effs` contains no wire effects (`view_effect_pkt == None`), `view_effects_pkts` is empty.
pub proof fn lemma_view_effects_pkts_empty(self_id: NodeId, effs: Seq<Effect>)
    requires
        forall|i: int| 0 <= i < effs.len() ==> view_effect_pkt(self_id, #[trigger] effs[i]) is None,
    ensures
        view_effects_pkts(self_id, effs) == Seq::<AbsPkt>::empty(),
{
    lemma_view_effects_pkts_from_mem(self_id, effs, 0);
    if view_effects_pkts(self_id, effs).len() > 0 {
        let i = choose|i: int| 0 <= i < effs.len()
            && view_effect_pkt(self_id, #[trigger] effs[i]) == Some(view_effects_pkts(self_id, effs)[0]);
        assert(view_effect_pkt(self_id, effs[i]) is None);
    }
    assert(view_effects_pkts(self_id, effs) =~= Seq::<AbsPkt>::empty());
}

/// Recursive builder for the sparse positive `match_index` map over `0..k`.
pub open(crate) spec fn view_match_index_upto(st: &NodeState, k: int) -> Map<int, nat>
    decreases k,
{
    if k <= 0 {
        Map::empty()
    } else {
        let prev = view_match_index_upto(st, k - 1);
        let m = st.volatile.peers[k - 1].match_index;
        if m > 0 {
            prev.insert(k - 1, m as nat)
        } else {
            prev
        }
    }
}

/// Abstract `match_index` map: sparse map of all peers `p in 0..n` with positive `match_index`.
/// Aligns 1-to-1 with `reflex_spec.rs` across `init_node_state`, `become_leader`,
/// `become_follower` (which leaves `peers` unchanged), `PersistLeaderWal`, `RecvAppendResp`,
/// `AdvanceCommit`, and `CrashAndRestart`.
pub open(crate) spec fn view_match_index(st: &NodeState, n: int) -> Map<int, nat> {
    view_match_index_upto(st, n)
}

/// Pointwise characterization of `view_match_index_upto`.
pub(crate) proof fn lemma_view_match_index_upto_props(st: &NodeState, k: int)
    requires
        0 <= k <= MAX_PEERS as int,
    ensures
        forall|p: int| view_match_index_upto(st, k).contains_key(p) <==>
            (0 <= p < k && st.volatile.peers[p].match_index > 0),
        forall|p: int| 0 <= p < k && st.volatile.peers[p].match_index > 0 ==>
            view_match_index_upto(st, k)[p] == st.volatile.peers[p].match_index as nat,
    decreases k,
{
    if k > 0 {
        lemma_view_match_index_upto_props(st, k - 1);
        let prev = view_match_index_upto(st, k - 1);
        let cur = view_match_index_upto(st, k);
        assert forall|p: int| cur.contains_key(p) <==> (0 <= p < k && st.volatile.peers[p].match_index > 0) by {
            if p == k - 1 {
                assert(!prev.contains_key(k - 1));
            } else {
                assert(cur.contains_key(p) <==> prev.contains_key(p));
            }
        }
        assert forall|p: int| 0 <= p < k && st.volatile.peers[p].match_index > 0 implies
            cur[p] == st.volatile.peers[p].match_index as nat by {
            if p == k - 1 {
                assert(cur[k - 1] == st.volatile.peers[k - 1].match_index as nat);
            } else {
                assert(prev.contains_key(p));
                assert(cur[p] == prev[p]);
            }
        }
    }
}

/// `match_of(view_match_index(st, n), p)` is always `st.volatile.peers[p].match_index as nat`.
pub(crate) proof fn lemma_view_match_of(st: &NodeState, n: int, p: int)
    requires
        0 <= p < n,
        n <= MAX_PEERS as int,
    ensures
        crate::reflex_spec::match_of(view_match_index(st, n), p) == st.volatile.peers[p].match_index as nat,
{
    lemma_view_match_index_upto_props(st, n);
}

/// Recursive pending-send partition between HardState-gated (`hs == true`) and WAL-gated (`hs == false`).
pub open spec fn view_pending_sends_upto(
    st: &NodeState,
    pending_hs_pids: Map<PersistId, (nat, int)>,
    k: int,
    hs: bool,
) -> Set<AbsMsg>
    decreases k,
{
    if k <= 0 {
        Set::empty()
    } else {
        let acc = view_pending_sends_upto(st, pending_hs_pids, k - 1, hs);
        if k - 1 < st.volatile.spec_pending_sends_len() {
            let ps = st.volatile.spec_pending_sends()[k - 1];
            let keep = if hs {
                ps.persist_id == 0 || pending_hs_pids.contains_key(ps.persist_id)
            } else {
                ps.persist_id != 0 && !pending_hs_pids.contains_key(ps.persist_id)
            };
            if keep {
                match view_net_msg(st.cfg.self_id, ps.to, ps.msg) {
                    Some(m) => acc.insert(m),
                    None => acc,
                }
            } else {
                acc
            }
        } else {
            acc
        }
    }
}

/// `PendingSend`s whose barrier is the HardState superblock (Rule P1).
pub open spec fn view_pending_hs_sends(
    st: &NodeState,
    pending_hs_pids: Map<PersistId, (nat, int)>,
) -> Set<AbsMsg> {
    view_pending_sends_upto(st, pending_hs_pids, st.volatile.spec_pending_sends_len(), true)
}

/// `PendingSend`s whose barrier is the WAL (Rule P3 / follower AppendResp).
pub open spec fn view_pending_wal_sends(
    st: &NodeState,
    pending_hs_pids: Map<PersistId, (nat, int)>,
) -> Set<AbsMsg> {
    view_pending_sends_upto(st, pending_hs_pids, st.volatile.spec_pending_sends_len(), false)
}

/// Membership characterization of `view_pending_sends_upto`.
pub proof fn lemma_view_pending_sends_upto_mem(
    st: &NodeState,
    pending_hs_pids: Map<PersistId, (nat, int)>,
    k: int,
    hs: bool,
)
    requires
        0 <= k <= st.volatile.spec_pending_sends_len(),
    ensures
        forall|m: AbsMsg| view_pending_sends_upto(st, pending_hs_pids, k, hs).contains(m) <==>
            exists|j: int| 0 <= j < k && {
                let ps = #[trigger] st.volatile.spec_pending_sends()[j];
                let keep = if hs {
                    ps.persist_id == 0 || pending_hs_pids.contains_key(ps.persist_id)
                } else {
                    ps.persist_id != 0 && !pending_hs_pids.contains_key(ps.persist_id)
                };
                keep && view_net_msg(st.cfg.self_id, ps.to, ps.msg) == Some(m)
            },
    decreases k,
{
    if k > 0 {
        lemma_view_pending_sends_upto_mem(st, pending_hs_pids, k - 1, hs);
        let acc = view_pending_sends_upto(st, pending_hs_pids, k - 1, hs);
        let res = view_pending_sends_upto(st, pending_hs_pids, k, hs);
        let ps_last = st.volatile.spec_pending_sends()[k - 1];
        let keep_last = if hs {
            ps_last.persist_id == 0 || pending_hs_pids.contains_key(ps_last.persist_id)
        } else {
            ps_last.persist_id != 0 && !pending_hs_pids.contains_key(ps_last.persist_id)
        };
        assert forall|m: AbsMsg| res.contains(m) <==>
            exists|j: int| 0 <= j < k && {
                let ps = #[trigger] st.volatile.spec_pending_sends()[j];
                let keep = if hs {
                    ps.persist_id == 0 || pending_hs_pids.contains_key(ps.persist_id)
                } else {
                    ps.persist_id != 0 && !pending_hs_pids.contains_key(ps.persist_id)
                };
                keep && view_net_msg(st.cfg.self_id, ps.to, ps.msg) == Some(m)
            } by {
            if res.contains(m) {
                if acc.contains(m) {
                    let j = choose|j: int| 0 <= j < k - 1 && {
                        let ps = #[trigger] st.volatile.spec_pending_sends()[j];
                        let keep = if hs {
                            ps.persist_id == 0 || pending_hs_pids.contains_key(ps.persist_id)
                        } else {
                            ps.persist_id != 0 && !pending_hs_pids.contains_key(ps.persist_id)
                        };
                        keep && view_net_msg(st.cfg.self_id, ps.to, ps.msg) == Some(m)
                    };
                    assert(0 <= j < k);
                } else {
                    assert(keep_last && view_net_msg(st.cfg.self_id, ps_last.to, ps_last.msg) == Some(m));
                    let j = k - 1;
                    assert(st.volatile.spec_pending_sends()[j] == ps_last);
                }
            }
            if exists|j: int| 0 <= j < k && {
                let ps = #[trigger] st.volatile.spec_pending_sends()[j];
                let keep = if hs {
                    ps.persist_id == 0 || pending_hs_pids.contains_key(ps.persist_id)
                } else {
                    ps.persist_id != 0 && !pending_hs_pids.contains_key(ps.persist_id)
                };
                keep && view_net_msg(st.cfg.self_id, ps.to, ps.msg) == Some(m)
            } {
                let j = choose|j: int| 0 <= j < k && {
                    let ps = #[trigger] st.volatile.spec_pending_sends()[j];
                    let keep = if hs {
                        ps.persist_id == 0 || pending_hs_pids.contains_key(ps.persist_id)
                    } else {
                        ps.persist_id != 0 && !pending_hs_pids.contains_key(ps.persist_id)
                    };
                    keep && view_net_msg(st.cfg.self_id, ps.to, ps.msg) == Some(m)
                };
                if j < k - 1 {
                    assert(acc.contains(m));
                } else {
                    assert(j == k - 1);
                    assert(keep_last && view_net_msg(st.cfg.self_id, ps_last.to, ps_last.msg) == Some(m));
                }
            }
        }
    }
}

/// Per-element `PendingSend` payload & barrier coherence predicate.
pub open(crate) spec fn pending_send_item_wf(
    ps: PendingSend,
    self_id: NodeId,
    staged_term: Term,
    staged_voted_for: NodeId,
    bk: PersistBookState,
    n: int,
) -> bool {
    &&& 1 <= ps.to as int <= n
    &&& ps.to != self_id
    &&& view_net_msg(self_id, ps.to, ps.msg) is Some
    &&& ps.min_persisted_term as nat == msg_term(view_net_msg(self_id, ps.to, ps.msg).unwrap())
    &&& (ps.persist_id == 0 || bk.hs_pids.contains_key(ps.persist_id) || bk.wal_pids.contains_key(ps.persist_id))
    &&& match ps.msg {
        NetMsg::VoteReq { term, .. } =>
            bk.hs_pids.contains_key(ps.persist_id)
            && term == staged_term
            && bk.hs_pids[ps.persist_id] == (term as nat, (self_id - 1) as int)
            && staged_voted_for == self_id,
        NetMsg::VoteResp { term, granted, .. } =>
            bk.hs_pids.contains_key(ps.persist_id)
            && term == staged_term
            && (granted ==> bk.hs_pids[ps.persist_id] == (term as nat, (ps.to - 1) as int)
                && staged_voted_for == ps.to),
        NetMsg::AppendResp { term, success: true, match_idx, .. } if match_idx >= 1 =>
            term == staged_term
            && (bk.wal_pids.contains_key(ps.persist_id) ==> bk.wal_pids[ps.persist_id].0 == match_idx as nat),
        NetMsg::AppendResp { term, .. } =>
            !bk.wal_pids.contains_key(ps.persist_id)
            && term == staged_term,
        _ => false,
    }
}

/// Per-`PendingSend` payload & barrier coherence invariant (kept `#[verifier::opaque]`
/// so Z3 does not unfold nested `NetMsg` match quantifiers outside queue-update proofs).
#[verifier::opaque]
pub open(crate) spec fn pending_sends_wf(
    st: &NodeState,
    bk: PersistBookState,
    n: int,
) -> bool {
    forall|k: int| 0 <= k < st.volatile.spec_pending_sends_len() ==>
        pending_send_item_wf(
            #[trigger] st.volatile.spec_pending_sends()[k],
            st.cfg.self_id,
            st.volatile.staged_term,
            st.volatile.staged_voted_for,
            bk,
            n,
        )
}

/// Monotonicity of [`pending_send_item_wf`] when `bk` maps are extended without mutating `ps.persist_id`,
/// and `staged_voted_for` either stays unchanged or transitions from `0` (unset) to a voter.
proof fn lemma_pending_send_item_wf_mono(
    ps: PendingSend,
    self_id: NodeId,
    staged_term: Term,
    old_voted_for: NodeId,
    new_voted_for: NodeId,
    old_bk: PersistBookState,
    new_bk: PersistBookState,
    n: int,
)
    requires
        pending_send_item_wf(ps, self_id, staged_term, old_voted_for, old_bk, n),
        1 <= self_id as int <= n,
        old_voted_for == 0 || old_voted_for == new_voted_for,
        old_bk.hs_pids.contains_key(ps.persist_id) ==>
            new_bk.hs_pids.contains_key(ps.persist_id) && new_bk.hs_pids[ps.persist_id] == old_bk.hs_pids[ps.persist_id],
        old_bk.wal_pids.contains_key(ps.persist_id) ==>
            new_bk.wal_pids.contains_key(ps.persist_id) && new_bk.wal_pids[ps.persist_id] == old_bk.wal_pids[ps.persist_id],
        !old_bk.wal_pids.contains_key(ps.persist_id) ==> !new_bk.wal_pids.contains_key(ps.persist_id),
    ensures
        pending_send_item_wf(ps, self_id, staged_term, new_voted_for, new_bk, n),
{
}

/// Preserves [`pending_sends_wf`] when `new_st`'s pending sends are a subset of `old_st`'s
/// and `staged_term`, `staged_voted_for`, `self_id`, and `bk` are unchanged (or extended
/// without modifying existing pids).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_pending_sends_wf_subset(
    old_st: &NodeState,
    new_st: &NodeState,
    old_bk: PersistBookState,
    new_bk: PersistBookState,
    n: int,
)
    requires
        pending_sends_wf(old_st, old_bk, n),
        1 <= old_st.cfg.self_id as int <= n,
        old_st.cfg.self_id == new_st.cfg.self_id,
        old_st.volatile.staged_term == new_st.volatile.staged_term,
        old_st.volatile.staged_voted_for == 0 || old_st.volatile.staged_voted_for == new_st.volatile.staged_voted_for,
        forall|k: int| 0 <= k < new_st.volatile.spec_pending_sends_len() ==>
            old_st.volatile.spec_pending_sends().contains(#[trigger] new_st.volatile.spec_pending_sends()[k]),
        forall|p: PersistId| #[trigger] old_bk.hs_pids.contains_key(p) ==>
            new_bk.hs_pids.contains_key(p) && new_bk.hs_pids[p] == old_bk.hs_pids[p],
        forall|p: PersistId| #[trigger] old_bk.wal_pids.contains_key(p) ==>
            new_bk.wal_pids.contains_key(p) && new_bk.wal_pids[p] == old_bk.wal_pids[p],
        forall|k: int| 0 <= k < old_st.volatile.spec_pending_sends_len() ==> {
            let pid = (#[trigger] old_st.volatile.spec_pending_sends()[k]).persist_id;
            !old_bk.wal_pids.contains_key(pid) ==> !new_bk.wal_pids.contains_key(pid)
        },
    ensures
        pending_sends_wf(new_st, new_bk, n),
{
    reveal(pending_sends_wf);
    assert forall|k: int| 0 <= k < new_st.volatile.spec_pending_sends_len() implies
        pending_send_item_wf(
            #[trigger] new_st.volatile.spec_pending_sends()[k],
            new_st.cfg.self_id,
            new_st.volatile.staged_term,
            new_st.volatile.staged_voted_for,
            new_bk,
            n,
        ) by {
        let ps = new_st.volatile.spec_pending_sends()[k];
        assert(old_st.volatile.spec_pending_sends().contains(ps));
        let j = choose|j: int| 0 <= j < old_st.volatile.spec_pending_sends().len()
            && old_st.volatile.spec_pending_sends()[j] == ps;
        assert(0 <= j < old_st.volatile.spec_pending_sends_len());
        assert(old_st.volatile.spec_pending_sends()[j] == ps);
        lemma_pending_send_item_wf_mono(
            ps,
            old_st.cfg.self_id,
            old_st.volatile.staged_term,
            old_st.volatile.staged_voted_for,
            new_st.volatile.staged_voted_for,
            old_bk,
            new_bk,
            n,
        );
    }
}

/// Preserves [`pending_sends_wf`] when every element of `new_st`'s pending sends is either
/// in `old_st` (when `!cleared`) or satisfies `pending_send_item_wf` directly.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_pending_sends_wf_plus_one(
    old_st: &NodeState,
    new_st: &NodeState,
    old_bk: PersistBookState,
    new_bk: PersistBookState,
    n: int,
    cleared: bool,
)
    requires
        pending_sends_wf(old_st, old_bk, n),
        1 <= new_st.cfg.self_id as int <= n,
        old_st.cfg.self_id == new_st.cfg.self_id,
        !cleared ==> (
            old_st.volatile.staged_term == new_st.volatile.staged_term
            && (old_st.volatile.staged_voted_for == 0
                || old_st.volatile.staged_voted_for == new_st.volatile.staged_voted_for)
            && (forall|p: PersistId| #[trigger] old_bk.hs_pids.contains_key(p) ==>
                new_bk.hs_pids.contains_key(p) && new_bk.hs_pids[p] == old_bk.hs_pids[p])
            && (forall|p: PersistId| #[trigger] old_bk.wal_pids.contains_key(p) ==>
                new_bk.wal_pids.contains_key(p) && new_bk.wal_pids[p] == old_bk.wal_pids[p])
            && (forall|k: int| 0 <= k < old_st.volatile.spec_pending_sends_len() ==> {
                let pid = (#[trigger] old_st.volatile.spec_pending_sends()[k]).persist_id;
                !old_bk.wal_pids.contains_key(pid) ==> !new_bk.wal_pids.contains_key(pid)
            })
        ),
        forall|k: int| 0 <= k < new_st.volatile.spec_pending_sends_len() ==> {
            let ps = #[trigger] new_st.volatile.spec_pending_sends()[k];
            (!cleared && old_st.volatile.spec_pending_sends().contains(ps))
            || pending_send_item_wf(
                ps,
                new_st.cfg.self_id,
                new_st.volatile.staged_term,
                new_st.volatile.staged_voted_for,
                new_bk,
                n,
            )
        },
    ensures
        pending_sends_wf(new_st, new_bk, n),
{
    reveal(pending_sends_wf);
    assert forall|k: int| 0 <= k < new_st.volatile.spec_pending_sends_len() implies
        pending_send_item_wf(
            #[trigger] new_st.volatile.spec_pending_sends()[k],
            new_st.cfg.self_id,
            new_st.volatile.staged_term,
            new_st.volatile.staged_voted_for,
            new_bk,
            n,
        ) by {
        let ps = new_st.volatile.spec_pending_sends()[k];
        if !cleared && old_st.volatile.spec_pending_sends().contains(ps) {
            let j = choose|j: int| 0 <= j < old_st.volatile.spec_pending_sends().len()
                && old_st.volatile.spec_pending_sends()[j] == ps;
            assert(0 <= j < old_st.volatile.spec_pending_sends_len());
            assert(old_st.volatile.spec_pending_sends()[j] == ps);
            lemma_pending_send_item_wf_mono(
                ps,
                old_st.cfg.self_id,
                old_st.volatile.staged_term,
                old_st.volatile.staged_voted_for,
                new_st.volatile.staged_voted_for,
                old_bk,
                new_bk,
                n,
            );
        }
    }
}

/// Helper: if `effs[k..]` has no wire effects, `view_effects_pkts_from(self_id, effs, k)` is empty.
proof fn lemma_view_effects_pkts_from_empty_tail(
    self_id: NodeId,
    effs: Seq<Effect>,
    k: int,
)
    requires
        0 <= k <= effs.len(),
        forall|i: int| k <= i < effs.len() ==> view_effect_pkt(self_id, #[trigger] effs[i]) is None,
    ensures
        view_effects_pkts_from(self_id, effs, k) == Seq::<AbsPkt>::empty(),
    decreases effs.len() - k,
{
    if k < effs.len() {
        lemma_view_effects_pkts_from_empty_tail(self_id, effs, k + 1);
        assert(view_effect_pkt(self_id, effs[k]) is None);
    }
}

/// Helper: if `effs[k..]` contains at most one `NetSend`, `view_effects_pkts_from` has length <= 1.
proof fn lemma_view_effects_pkts_from_at_most_one(
    self_id: NodeId,
    effs: Seq<Effect>,
    k: int,
)
    requires
        0 <= k <= effs.len(),
        spec_at_most_one_net_send(effs, k, effs.len() as int),
    ensures
        view_effects_pkts_from(self_id, effs, k).len() <= 1,
    decreases effs.len() - k,
{
    if k < effs.len() {
        if view_effect_pkt(self_id, effs[k]) is Some {
            assert(spec_effect_is_net_send(effs[k]));
            assert forall|i: int| k + 1 <= i < effs.len() implies view_effect_pkt(self_id, #[trigger] effs[i]) is None by {
                assert(!spec_effect_is_net_send(effs[i]));
            }
            lemma_view_effects_pkts_from_empty_tail(self_id, effs, k + 1);
            assert(view_effects_pkts_from(self_id, effs, k + 1) == Seq::<AbsPkt>::empty());
        } else {
            lemma_view_effects_pkts_from_at_most_one(self_id, effs, k + 1);
        }
    }
}

/// If `effs` contains at most one `NetSendControl`/`NetSendData`, then
/// `view_effects_pkts(self_id, effs).len() <= 1`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_view_effects_pkts_at_most_one(
    self_id: NodeId,
    effs: Seq<Effect>,
)
    requires
        spec_at_most_one_net_send(effs, 0, effs.len() as int),
    ensures
        view_effects_pkts(self_id, effs).len() <= 1,
{
    lemma_view_effects_pkts_from_at_most_one(self_id, effs, 0);
}

/// Proves `view_pending_hs_sends` is preserved when `spec_preserves_non_wal_sends` holds,
/// every `old_pww` entry uses a `wal_pids` key (disjoint from `hs_pids` and `0`), and
/// every new `PendingSend` in `new_st` is non-HS (WAL-gated).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_view_pending_hs_sends_eq_non_wal(
    old_st: &NodeState,
    new_st: &NodeState,
    old_bk: PersistBookState,
    new_bk: PersistBookState,
)
    requires
        old_st.cfg.self_id == new_st.cfg.self_id,
        book_ok(old_bk),
        book_ok(new_bk),
        old_st.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        new_st.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        spec_preserves_non_wal_sends(
            old_st.volatile.spec_pending_sends(),
            old_st.volatile.spec_pending_wal_writes(),
            new_st.volatile.spec_pending_sends(),
        ),
        forall|w: int| 0 <= w < old_st.volatile.spec_pending_wal_writes_len() ==>
            old_bk.wal_pids.contains_key(#[trigger] old_st.volatile.spec_pending_wal_writes()[w].persist_id),
        forall|k: int| 0 <= k < old_st.volatile.spec_pending_sends_len() ==> {
            let pid = (#[trigger] old_st.volatile.spec_pending_sends()[k]).persist_id;
            old_bk.hs_pids.contains_key(pid) <==> new_bk.hs_pids.contains_key(pid)
        },
        forall|k: int| 0 <= k < new_st.volatile.spec_pending_sends_len() ==> {
            let ps = #[trigger] new_st.volatile.spec_pending_sends()[k];
            old_st.volatile.spec_pending_sends().contains(ps)
            || (ps.persist_id != 0 && !new_bk.hs_pids.contains_key(ps.persist_id))
        },
    ensures
        view_pending_hs_sends(new_st, new_bk.hs_pids) == view_pending_hs_sends(old_st, old_bk.hs_pids),
{
    lemma_view_pending_sends_upto_mem(old_st, old_bk.hs_pids, old_st.volatile.spec_pending_sends_len(), true);
    lemma_view_pending_sends_upto_mem(new_st, new_bk.hs_pids, new_st.volatile.spec_pending_sends_len(), true);
    assert(view_pending_hs_sends(new_st, new_bk.hs_pids) =~= view_pending_hs_sends(old_st, old_bk.hs_pids)) by {
        assert forall|m: AbsMsg| view_pending_hs_sends(new_st, new_bk.hs_pids).contains(m)
            <==> view_pending_hs_sends(old_st, old_bk.hs_pids).contains(m) by {
            if view_pending_hs_sends(new_st, new_bk.hs_pids).contains(m) {
                let k = choose|k: int| 0 <= k < new_st.volatile.spec_pending_sends_len() && {
                    let ps = #[trigger] new_st.volatile.spec_pending_sends()[k];
                    (ps.persist_id == 0 || new_bk.hs_pids.contains_key(ps.persist_id))
                        && view_net_msg(new_st.cfg.self_id, ps.to, ps.msg) == Some(m)
                };
                let ps = new_st.volatile.spec_pending_sends()[k];
                assert(old_st.volatile.spec_pending_sends().contains(ps));
                let j = choose|j: int| 0 <= j < old_st.volatile.spec_pending_sends().len()
                    && old_st.volatile.spec_pending_sends()[j] == ps;
                assert(0 <= j < old_st.volatile.spec_pending_sends_len());
                assert(old_st.volatile.spec_pending_sends()[j] == ps);
                assert(ps.persist_id == 0 || old_bk.hs_pids.contains_key(ps.persist_id));
            }
            if view_pending_hs_sends(old_st, old_bk.hs_pids).contains(m) {
                let j = choose|j: int| 0 <= j < old_st.volatile.spec_pending_sends_len() && {
                    let ps = #[trigger] old_st.volatile.spec_pending_sends()[j];
                    (ps.persist_id == 0 || old_bk.hs_pids.contains_key(ps.persist_id))
                        && view_net_msg(old_st.cfg.self_id, ps.to, ps.msg) == Some(m)
                };
                let ps = old_st.volatile.spec_pending_sends()[j];
                assert(old_st.volatile.spec_pending_sends().contains(ps));
                assert forall|w: int| 0 <= w < old_st.volatile.spec_pending_wal_writes().len() implies
                    old_st.volatile.spec_pending_wal_writes()[w].persist_id == 0
                    || old_st.volatile.spec_pending_wal_writes()[w].persist_id != ps.persist_id by {
                    let pid = old_st.volatile.spec_pending_wal_writes()[w].persist_id;
                    assert(old_bk.wal_pids.contains_key(pid));
                }
                assert(new_st.volatile.spec_pending_sends().contains(ps));
                let k = choose|k: int| 0 <= k < new_st.volatile.spec_pending_sends().len()
                    && new_st.volatile.spec_pending_sends()[k] == ps;
                assert(0 <= k < new_st.volatile.spec_pending_sends_len());
                assert(new_st.volatile.spec_pending_sends()[k] == ps);
                assert(ps.persist_id == 0 || new_bk.hs_pids.contains_key(ps.persist_id));
            }
        }
    }
}

/// Maps all 15 concrete `NodeState` fields + protected `PersistBookState` onto `AbsNodeState`.
pub open(crate) spec fn view_node_state(
    st: &NodeState,
    book: PersistBookState,
    n: int,
) -> AbsNodeState {
    AbsNodeState {
        pers_term: st.persisted.term as nat,
        pers_voted_for: view_opt_node(st.persisted.voted_for),
        pers_log: st.persisted.log.spec_abs_log(),
        vol_term: st.volatile.staged_term as nat,
        vol_voted_for: view_opt_node(st.volatile.staged_voted_for),
        vol_log: st.volatile.vol_log.spec_abs_log(),
        role: view_role(st.volatile.role),
        commit_index: st.volatile.commit_index as nat,
        staged_leader_commit: st.volatile.spec_staged_leader_commit() as nat,
        match_index: view_match_index(st, n),
        votes_granted: st.volatile.votes_granted.spec_set(n),
        pending_hs_reqs: book.hs_reqs,
        pending_hs_sends: view_pending_hs_sends(st, book.hs_pids),
        pending_wal_sends: view_pending_wal_sends(st, book.hs_pids),
        clock: st.volatile.observed_max_clock as nat,
    }
}

// ===========================================================================
// 2. Handle-protected node (`VerifiedKernelNode`) and invariants
// ===========================================================================

/// Concrete `machine.rs` replica paired with its protected ReFlex handles:
/// - `glog`: linear `GLog<UnanimeProto>` (only initialized in [`VerifiedKernelNode::new`])
/// - `sent`, `recvd`: linear `IoRec<AbsPkt>` (crossed ONLY in `emit_wire_sends` / `accept_wire_recv`)
/// - `book`: dedicated-submodule `PersistBook` (`guarded_resource!`)
/// - immutable cluster configuration witnesses `n`, `voters`, `lease_delta`
pub struct VerifiedKernelNode {
    /// Concrete sans-IO kernel state.
    pub state: NodeState,
    /// Linear per-node ghost log handle.
    glog: Tracked<GLog<UnanimeProto>>,
    /// Outbound wire I/O record (crossed ONLY by [`Self::emit_wire_sends`]).
    sent: Tracked<IoRec<AbsPkt>>,
    /// Inbound wire I/O record (crossed ONLY by [`Self::accept_wire_recv`]).
    recvd: Tracked<IoRec<AbsPkt>>,
    /// Protected persistence-barrier bookkeeping (`guarded_resource!`).
    book: Tracked<PersistBook>,
    /// Immutable Wave 1 cluster size (`1..=7`).
    n: Ghost<int>,
    /// Immutable Wave 1 static voter set (`1..=n`).
    voters: Ghost<NodeSet>,
    /// Immutable LeaseGuard delta (`== state.cfg.lease_delta`).
    lease_delta: Ghost<nat>,
}

/// Derive `spec_pending_sends_len()` equality from `spec_pending_sends()` equality.
proof fn lemma_pending_sends_len_eq(a: &crate::machine::VolatileState, b: &crate::machine::VolatileState)
    requires
        a.spec_pending_sends() == b.spec_pending_sends(),
    ensures
        a.spec_pending_sends_len() == b.spec_pending_sends_len(),
{
    assert(a.spec_pending_sends().len() == a.spec_pending_sends_len());
    assert(b.spec_pending_sends().len() == b.spec_pending_sends_len());
}

/// Derive `spec_pending_wal_writes_len()` equality from `spec_pending_wal_writes()` equality.
proof fn lemma_pending_wal_writes_len_eq(a: &crate::machine::VolatileState, b: &crate::machine::VolatileState)
    requires
        a.spec_pending_wal_writes() == b.spec_pending_wal_writes(),
    ensures
        a.spec_pending_wal_writes_len() == b.spec_pending_wal_writes_len(),
{
    assert(a.spec_pending_wal_writes().len() == a.spec_pending_wal_writes_len());
    assert(b.spec_pending_wal_writes().len() == b.spec_pending_wal_writes_len());
}

/// Derive `spec_pending_wal_writes_len() == 0` from empty `spec_pending_wal_writes()`.
proof fn lemma_pending_wal_writes_len_empty(a: &crate::machine::VolatileState)
    requires
        a.spec_pending_wal_writes() == Seq::<crate::machine::PendingWalWrite>::empty(),
    ensures
        a.spec_pending_wal_writes_len() == 0,
{
    assert(a.spec_pending_wal_writes().len() == 0);
}

/// Label-compatibility witness for `RecvVoteResp`.
proof fn lemma_label_compatible_recv_vote_resp(from: int, to: int, term: nat, granted: bool)
    ensures
        UnanimeProto::label_compatible(
            UnanimeLabel::RecvVoteResp { from, term, granted },
            Some(Entry::<UnanimeProto>::Recv(from, AbsMsg::VoteResp { from, to, term, granted })),
        ),
{}

/// Label-compatibility witness for `RecvAppendResp`.
proof fn lemma_label_compatible_recv_append_resp(from: int, to: int, term: nat, match_idx: nat)
    ensures
        UnanimeProto::label_compatible(
            UnanimeLabel::RecvAppendResp { from, term, match_idx },
            Some(Entry::<UnanimeProto>::Recv(from, AbsMsg::AppendResp { from, to, term, match_idx })),
        ),
{}

/// Label-compatibility witness for `RecvAppendReject`.
proof fn lemma_label_compatible_recv_append_reject(from: int, to: int, term: nat)
    ensures
        UnanimeProto::label_compatible(
            UnanimeLabel::RecvAppendReject { from, term },
            Some(Entry::<UnanimeProto>::Recv(from, AbsMsg::AppendReject { from, to, term })),
        ),
{}

/// Shared pure helper proving `pending_hs_sends` and `pending_wal_sends` set bounds
/// for `RecvVoteReq`, `RecvHeartbeat`, and `RecvAppendReq` Cases (a)/(c) in an isolated Z3 context.
#[verifier::spinoff_prover]
proof fn lemma_recv_hs_and_wal_sets(
    old_st: &NodeState,
    new_st: &NodeState,
    old_bk: PersistBookState,
    new_bk: PersistBookState,
    n: int,
    term_changed: bool,
    hs_needed: bool,
    hs_pid: PersistId,
    exp_resp: AbsMsg,
)
    requires
        1 <= n <= 7,
        old_st.cfg.self_id == new_st.cfg.self_id,
        book_ok(old_bk),
        book_ok(new_bk),
        pending_sends_wf(old_st, old_bk, n),
        old_st.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        new_st.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        forall|p: PersistId| old_bk.hs_pids.contains_key(p) ==> p < old_st.volatile.next_persist_id,
        forall|p: PersistId| old_bk.wal_pids.contains_key(p) ==> p < old_st.volatile.next_persist_id,
        hs_needed ==> (
            hs_pid == old_st.volatile.next_persist_id
            && new_bk.hs_pids.contains_key(hs_pid)
            && (forall|p: PersistId| p != hs_pid ==> (new_bk.hs_pids.contains_key(p) <==> old_bk.hs_pids.contains_key(p)))
        ),
        !hs_needed ==> (
            !term_changed
            && new_bk == old_bk
            && spec_preserves_non_wal_sends(
                old_st.volatile.spec_pending_sends(),
                old_st.volatile.spec_pending_wal_writes(),
                new_st.volatile.spec_pending_sends(),
            )
            && (forall|w: int| 0 <= w < old_st.volatile.spec_pending_wal_writes_len() ==>
                old_bk.wal_pids.contains_key(#[trigger] old_st.volatile.spec_pending_wal_writes()[w].persist_id))
        ),
        forall|k: int| 0 <= k < new_st.volatile.spec_pending_sends_len() ==> {
            let ps = #[trigger] new_st.volatile.spec_pending_sends()[k];
            (!term_changed && old_st.volatile.spec_pending_sends().contains(ps))
            || (hs_needed && ps.persist_id == hs_pid && view_net_msg(new_st.cfg.self_id, ps.to, ps.msg) == Some(exp_resp))
        },
    ensures
        ({
            let base_hs = if term_changed { Set::<AbsMsg>::empty() } else { view_pending_hs_sends(old_st, old_bk.hs_pids) };
            let base_wal = if term_changed { Set::<AbsMsg>::empty() } else { view_pending_wal_sends(old_st, old_bk.hs_pids) };
            &&& view_pending_wal_sends(new_st, new_bk.hs_pids).subset_of(base_wal)
            &&& if hs_needed {
                view_pending_hs_sends(new_st, new_bk.hs_pids).subset_of(base_hs.insert(exp_resp))
            } else {
                view_pending_hs_sends(new_st, new_bk.hs_pids) == base_hs
            }
        }),
{
    let base_hs = if term_changed { Set::<AbsMsg>::empty() } else { view_pending_hs_sends(old_st, old_bk.hs_pids) };
    let base_wal = if term_changed { Set::<AbsMsg>::empty() } else { view_pending_wal_sends(old_st, old_bk.hs_pids) };
    lemma_view_pending_sends_upto_mem(old_st, old_bk.hs_pids, old_st.volatile.spec_pending_sends_len(), false);
    lemma_view_pending_sends_upto_mem(new_st, new_bk.hs_pids, new_st.volatile.spec_pending_sends_len(), false);
    assert(view_pending_wal_sends(new_st, new_bk.hs_pids).subset_of(base_wal)) by {
        assert forall|m: AbsMsg| view_pending_wal_sends(new_st, new_bk.hs_pids).contains(m) implies
            base_wal.contains(m) by {
            let k = choose|k: int| 0 <= k < new_st.volatile.spec_pending_sends_len() && {
                let ps = #[trigger] new_st.volatile.spec_pending_sends()[k];
                ps.persist_id != 0 && !new_bk.hs_pids.contains_key(ps.persist_id)
                    && view_net_msg(new_st.cfg.self_id, ps.to, ps.msg) == Some(m)
            };
            let ps = new_st.volatile.spec_pending_sends()[k];
            assert(!hs_needed || ps.persist_id != hs_pid);
            assert(!term_changed && old_st.volatile.spec_pending_sends().contains(ps));
            let j = choose|j: int| 0 <= j < old_st.volatile.spec_pending_sends().len()
                && old_st.volatile.spec_pending_sends()[j] == ps;
            assert(0 <= j < old_st.volatile.spec_pending_sends_len());
            assert(old_st.volatile.spec_pending_sends()[j] == ps);
            assert(!old_bk.hs_pids.contains_key(ps.persist_id));
        }
    }
    if hs_needed {
        lemma_view_pending_sends_upto_mem(old_st, old_bk.hs_pids, old_st.volatile.spec_pending_sends_len(), true);
        lemma_view_pending_sends_upto_mem(new_st, new_bk.hs_pids, new_st.volatile.spec_pending_sends_len(), true);
        assert(view_pending_hs_sends(new_st, new_bk.hs_pids).subset_of(base_hs.insert(exp_resp))) by {
            assert forall|m: AbsMsg| view_pending_hs_sends(new_st, new_bk.hs_pids).contains(m) implies
                base_hs.insert(exp_resp).contains(m) by {
                let k = choose|k: int| 0 <= k < new_st.volatile.spec_pending_sends_len() && {
                    let ps = #[trigger] new_st.volatile.spec_pending_sends()[k];
                    (ps.persist_id == 0 || new_bk.hs_pids.contains_key(ps.persist_id))
                        && view_net_msg(new_st.cfg.self_id, ps.to, ps.msg) == Some(m)
                };
                let ps = new_st.volatile.spec_pending_sends()[k];
                if !term_changed && old_st.volatile.spec_pending_sends().contains(ps) {
                    let j = choose|j: int| 0 <= j < old_st.volatile.spec_pending_sends().len()
                        && old_st.volatile.spec_pending_sends()[j] == ps;
                    assert(0 <= j < old_st.volatile.spec_pending_sends_len());
                    assert(old_st.volatile.spec_pending_sends()[j] == ps);
                    reveal(pending_sends_wf);
                    assert(ps.persist_id != hs_pid);
                    assert(ps.persist_id == 0 || old_bk.hs_pids.contains_key(ps.persist_id));
                } else {
                    assert(m == exp_resp);
                }
            }
        }
    } else {
        lemma_view_pending_hs_sends_eq_non_wal(old_st, new_st, old_bk, new_bk);
    }
}

impl VerifiedKernelNode {
    /// Concrete state projection (closed outside `reflex_bridge`).
    pub closed spec fn spec_state(&self) -> NodeState {
        self.state
    }

    /// Underlying ghost log handle (closed outside `reflex_bridge`).
    pub closed spec fn glog_handle(&self) -> GLog<UnanimeProto> {
        self.glog@
    }

    /// Underlying ghost log sequence.
    pub closed spec fn glog_seq(&self) -> Seq<Entry<UnanimeProto>> {
        self.glog@@
    }

    /// Outbound wire I/O sequence.
    pub closed spec fn sent_seq(&self) -> Seq<AbsPkt> {
        self.sent@@
    }

    /// Inbound wire I/O sequence.
    pub closed spec fn recvd_seq(&self) -> Seq<AbsPkt> {
        self.recvd@@
    }

    /// Protected persistence-book state.
    pub closed spec fn book_state(&self) -> PersistBookState {
        self.book@@
    }

    /// Cluster size (`1..=7`).
    pub closed spec fn cluster_n(&self) -> int {
        self.n@
    }

    /// Static voter set (`1..=n`).
    pub closed spec fn cluster_voters(&self) -> NodeSet {
        self.voters@
    }

    /// LeaseGuard lease delta.
    pub closed spec fn cluster_lease_delta(&self) -> nat {
        self.lease_delta@
    }

    /// Abstract node state projected by `StateMatch`.
    pub open(crate) spec fn view_state(&self) -> AbsNodeState {
        view_node_state(&self.spec_state(), self.book_state(), self.cluster_n())
    }

    /// Cluster configuration bound into this node's ghost log.
    pub open spec fn cfg(&self) -> UnanimeCfg {
        UnanimeCfg { n: self.cluster_n(), lease_delta: self.cluster_lease_delta() }
    }

    /// Per-node constants bound into this node's ghost log.
    pub open spec fn consts(&self) -> UnanimeConsts {
        UnanimeConsts {
            id: (self.spec_state().cfg.self_id - 1) as int,
            n: self.cluster_n(),
            lease_delta: self.cluster_lease_delta(),
        }
    }

    /// 0-based abstract node ID.
    pub open spec fn node_id(&self) -> int {
        (self.spec_state().cfg.self_id - 1) as int
    }

    /// Core refinement coupling (`Couple`): concrete abstract projection equals
    /// the replay of the certified ghost log from `init_node_state()`.
    pub open(crate) spec fn node_couple(&self) -> bool {
        self.view_state() == replay_from::<UnanimeProto>(init_node_state(), self.glog_seq())
    }

    /// Wave 1 concrete well-formedness & persistence-book coherence invariant.
    pub open(crate) spec fn node_wave1_wf(&self) -> bool {
        let st = &self.spec_state();
        let n = self.cluster_n();
        let voters = self.cluster_voters();
        let bk = self.book_state();
        &&& 1 <= n <= 7
        &&& 1 <= st.cfg.self_id as int <= n
        &&& st.cfg.clock_mode == ClockMode::BoundedUncertainty
        &&& st.cfg.lease_delta as nat == self.cluster_lease_delta()
        &&& voters.spec_bits() == spec_static_voters_bits(n)
        &&& st.persisted.log.spec_wf()
        &&& st.persisted.log.spec_wave1_clean()
        &&& st.volatile.vol_log.spec_wf()
        &&& st.volatile.vol_log.spec_wave1_clean()
        &&& st.volatile.vol_log.spec_anchor() == st.persisted.log.spec_anchor()
        &&& st.persisted.log.spec_anchor().membership == spec_static_membership(voters)
        &&& st.persisted.log.spec_anchor().dedup_ring.spec_wf()
        &&& st.volatile.role != Role::RecoveringHead
        &&& st.volatile.role != Role::PreCandidate
        &&& st.volatile.halted is None
        &&& !st.volatile.removal_latch
        &&& st.volatile.end_lease_proposed_term == 0
        &&& st.volatile.end_lease_committed_term == 0
        &&& st.volatile.ctrl_query.target_index == 0
        &&& st.volatile.spec_notified_departures() == NodeSet::spec_empty()
        &&& (forall|k: int| 0 <= k < MAX_PEERS as int ==> st.volatile.pending_departed_commit[k] == 0u64)
        &&& st.volatile.dedup.spec_wf()
        &&& st.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int
        &&& st.volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int
        &&& 1 <= st.volatile.next_persist_id
        &&& (forall|k: int| 0 <= k < st.volatile.spec_pending_wal_writes_len() ==> {
            let pw = #[trigger] st.volatile.spec_pending_wal_writes()[k];
            pw.entry.index <= MAX_LOG_WINDOW as u64
            && 1 <= pw.persist_id < st.volatile.next_persist_id
            && bk.wal_pids.contains_key(pw.persist_id)
            && bk.wal_pids[pw.persist_id] == (pw.entry.index as nat, pw.entry.term as nat)
        })
        &&& (forall|j: int|
            0 <= j < st.persisted.log.spec_len()
            && j < st.volatile.vol_log.spec_len()
            && st.persisted.log.spec_entries()[j].term == st.volatile.vol_log.spec_entries()[j].term
            ==> st.persisted.log.spec_entries()[j].entry_hash == st.volatile.vol_log.spec_entries()[j].entry_hash)
        &&& st.persisted.term <= st.volatile.staged_term
        &&& (st.persisted.term == st.volatile.staged_term && st.persisted.voted_for != 0 ==>
            st.persisted.voted_for == st.volatile.staged_voted_for)
        &&& st.volatile.commit_index <= MAX_LOG_WINDOW as u64
        &&& (st.volatile.role == Role::Leader ==> (
            st.persisted.term == st.volatile.staged_term
            && st.persisted.log.spec_len() <= st.volatile.vol_log.spec_len()
            && (forall|j: int| 0 <= j < st.persisted.log.spec_len() ==>
                st.persisted.log.spec_entries()[j] == st.volatile.vol_log.spec_entries()[j])
            && st.volatile.peers[(st.cfg.self_id - 1) as int].match_index == st.persisted.log.spec_last_index()
            && st.volatile.spec_pending_wal_writes_len() == 0
        ))
        &&& (st.volatile.role != Role::Follower ==> (
            forall|k: int| 0 <= k < st.volatile.spec_pending_sends_len() ==>
                !bk.wal_pids.contains_key(#[trigger] st.volatile.spec_pending_sends()[k].persist_id)
        ))
        &&& (forall|j: int| 0 <= j < st.persisted.log.spec_len() ==>
            st.persisted.log.spec_entries()[j].ts.earliest <= st.persisted.log.spec_entries()[j].ts.latest)
        &&& (forall|j: int| 0 <= j < st.volatile.vol_log.spec_len() ==>
            st.volatile.vol_log.spec_entries()[j].ts.earliest <= st.volatile.vol_log.spec_entries()[j].ts.latest)
        &&& book_ok(bk)
        &&& (forall|t: nat, v: int| bk.hs_reqs.contains((t, v)) ==> t <= st.volatile.staged_term as nat)
        &&& (forall|v: int| bk.hs_reqs.contains((st.volatile.staged_term as nat, v)) && v != -1 ==>
            v == view_opt_node(st.volatile.staged_voted_for))
        &&& (forall|p: PersistId| bk.hs_pids.contains_key(p) ==>
            p < st.volatile.next_persist_id && bk.hs_pids[p].0 <= st.volatile.staged_term as nat)
        &&& (forall|p: PersistId| bk.wal_pids.contains_key(p) ==> p < st.volatile.next_persist_id)
        &&& pending_sends_wf(st, bk, n)
    }

    /// Full per-node ReFlex invariant maintained across every verified call boundary.
    pub open(crate) spec fn node_inv(&self) -> bool {
        &&& self.node_wave1_wf()
        &&& self.node_couple()
        &&& self.glog_handle().start() == init_node_state()
        &&& self.glog_handle().consts() == self.consts()
        &&& fully_closed::<UnanimeProto>(self.glog_seq())
        &&& self.glog_handle().perm() is None
        &&& routed::<UnanimeProto>(self.glog_seq())
        &&& UnanimeProto::node_scope(self.cfg(), self.node_id(), self.glog_seq())
        &&& sends_recorded::<UnanimeProto, UnanimeBridge>(
            UnanimeBridge,
            self.cfg(),
            self.node_id(),
            self.glog_seq(),
            self.sent_seq(),
        )
        &&& recvs_read::<UnanimeProto, UnanimeBridge>(
            UnanimeBridge,
            self.cfg(),
            self.node_id(),
            self.glog_seq(),
            self.recvd_seq(),
        )
    }

    /// Certifies that any `VerifiedKernelNode` satisfying `node_inv` yields a valid
    /// `node_cert_from` certificate for `theorem_exec_run` / `theorem_crash_run`.
    pub proof fn lemma_node_cert(tracked &self)
        requires
            self.node_inv(),
        ensures
            node_cert_from::<UnanimeProto>(init_node_state(), self.glog_seq(), self.consts()),
    {
        self.glog.borrow().lemma_ok();
    }

    /// Proof helper establishing `node_inv()` for a freshly bootstrapped `VerifiedKernelNode`.
    #[verifier::spinoff_prover]
    proof fn lemma_bootstrap_node_inv(&self)
        requires
            1 <= self.cluster_n() <= 7,
            1 <= self.spec_state().cfg.self_id as int <= self.cluster_n(),
            self.spec_state().cfg.clock_mode == ClockMode::BoundedUncertainty,
            self.spec_state().cfg.lease_delta as nat == self.cluster_lease_delta(),
            self.cluster_voters().spec_bits() == spec_static_voters_bits(self.cluster_n()),
            self.spec_state().persisted.term == 0,
            self.spec_state().persisted.voted_for == 0,
            self.spec_state().persisted.log.spec_wf(),
            self.spec_state().persisted.log.spec_wave1_clean(),
            self.spec_state().persisted.log.spec_len() == 0,
            self.spec_state().persisted.log.spec_abs_log() == Seq::<AbsEntry>::empty(),
            self.spec_state().persisted.log.spec_anchor().membership == spec_static_membership(self.cluster_voters()),
            self.spec_state().persisted.log.spec_anchor().dedup_ring.spec_wf(),
            self.spec_state().volatile.vol_log == self.spec_state().persisted.log,
            self.spec_state().volatile.role == Role::Follower,
            self.spec_state().volatile.staged_term == 0,
            self.spec_state().volatile.staged_voted_for == 0,
            self.spec_state().volatile.commit_index == 0,
            self.spec_state().volatile.spec_staged_leader_commit() == 0,
            self.spec_state().volatile.spec_pending_sends_len() == 0,
            self.spec_state().volatile.spec_pending_wal_writes_len() == 0,
            self.spec_state().volatile.next_persist_id == 1,
            self.spec_state().volatile.votes_granted == NodeSet::spec_empty(),
            self.spec_state().volatile.end_lease_proposed_term == 0,
            self.spec_state().volatile.end_lease_committed_term == 0,
            self.spec_state().volatile.ctrl_query.target_index == 0,
            self.spec_state().volatile.spec_notified_departures() == NodeSet::spec_empty(),
            forall|k: int| 0 <= k < MAX_PEERS as int ==> self.spec_state().volatile.spec_pending_departed_commit()[k] == 0u64,
            forall|k: int| 0 <= k < MAX_PEERS as int ==> self.spec_state().volatile.spec_peers()[k].match_index == 0u64,
            self.spec_state().volatile.observed_max_clock == 0,
            self.spec_state().volatile.halted is None,
            !self.spec_state().volatile.removal_latch,
            self.spec_state().volatile.dedup.spec_wf(),
            self.book_state() == PersistBookState::empty(),
            self.glog_handle().start() == init_node_state(),
            self.glog_handle().consts() == self.consts(),
            self.glog_handle().perm() is None,
            self.glog_seq() == Seq::<Entry<UnanimeProto>>::empty(),
            self.sent_seq() == Seq::<AbsPkt>::empty(),
            self.recvd_seq() == Seq::<AbsPkt>::empty(),
        ensures
            self.node_inv(),
    {
        let n = self.cluster_n();
        let st = &self.spec_state();
        lemma_static_voters_props(self.cluster_voters(), n);
        lemma_routed_empty::<UnanimeProto>();
        NodeSet::lemma_empty_set(n);
        assert forall|k: int| 0 <= k < MAX_PEERS as int implies st.volatile.pending_departed_commit[k] == 0u64 by {
            assert(st.volatile.spec_pending_departed_commit()[k] == st.volatile.pending_departed_commit[k]);
        }
        assert(view_match_index(st, n) =~= Map::<int, nat>::empty()) by {
            lemma_view_match_index_upto_props(st, n);
            assert forall|p: int| 0 <= p < n implies st.volatile.peers[p].match_index == 0u64 by {
                assert(st.volatile.spec_peers()[p] == st.volatile.peers[p]);
            }
        }
        assert(view_pending_hs_sends(st, self.book_state().hs_pids) == Set::<AbsMsg>::empty());
        assert(view_pending_wal_sends(st, self.book_state().hs_pids) == Set::<AbsMsg>::empty());
        assert(self.view_state() == init_node_state());
        assert(replay_from::<UnanimeProto>(init_node_state(), Seq::empty()) == init_node_state());
        assert(pending_sends_wf(st, self.book_state(), n)) by { reveal(pending_sends_wf); }
        assert(self.node_wave1_wf());
        assert(self.node_couple());
    }

    /// **THE SINGLE `GLog::new` CALL SITE IN THE ENTIRE CRATE.**
    ///
    /// Bootstraps a fresh replica via concrete exec [`PersistedState::bootstrap`] +
    /// [`crash_recover`], initializes linear `GLog`, `IoRec`, and `PersistBook` handles,
    /// and establishes `node_inv()`.
    #[verifier::spinoff_prover]
    pub fn new(
        cfg: KernelConfig,
        voters: NodeSet,
        boot_now: ClockInterval,
    ) -> (node: Self)
        requires
            1 <= voters.spec_len() <= 7,
            voters.spec_bits() == spec_static_voters_bits(voters.spec_len() as int),
            1 <= cfg.self_id as int <= voters.spec_len() as int,
            cfg.clock_mode == ClockMode::BoundedUncertainty,
            boot_now.earliest == 0 && boot_now.latest == 0,
        ensures
            node.node_inv(),
            node.cluster_n() == voters.spec_len() as int,
            node.cluster_voters() == voters,
            node.cluster_lease_delta() == cfg.lease_delta as nat,
            node.glog_seq() == Seq::<Entry<UnanimeProto>>::empty(),
            node.sent_seq() == Seq::<AbsPkt>::empty(),
            node.recvd_seq() == Seq::<AbsPkt>::empty(),
            node.spec_state().cfg == cfg,
    {
        let persisted = PersistedState::bootstrap(voters);
        let state = crash_recover(cfg, persisted, boot_now);
        let ghost n: int = voters.spec_len() as int;
        let ghost lease_delta: nat = cfg.lease_delta as nat;
        let ghost c = UnanimeConsts {
            id: (cfg.self_id - 1) as int,
            n,
            lease_delta,
        };
        let tracked glog = GLog::<UnanimeProto>::new(c);
        let tracked sent = IoRec::<AbsPkt>::new();
        let tracked recvd = IoRec::<AbsPkt>::new();
        let tracked book = PersistBook::new(PersistBookState::empty());
        let node = VerifiedKernelNode {
            state,
            glog: Tracked(glog),
            sent: Tracked(sent),
            recvd: Tracked(recvd),
            book: Tracked(book),
            n: Ghost(n),
            voters: Ghost(voters),
            lease_delta: Ghost(lease_delta),
        };
        proof {
            GLog::<UnanimeProto>::lemma_spec_of(Seq::<Entry<UnanimeProto>>::empty(), c);
            lemma_static_voters_props(voters, n);
            assert(persisted.log.spec_anchor().membership.spec_all_members().spec_contains(cfg.self_id));
            assert(!node.state.volatile.removal_latch);
            node.lemma_bootstrap_node_inv();
        }
        node
    }
}

// ===========================================================================
// 3. Declared Wire I/O Wrappers (THE ONLY TWO `IoRec::cross` CALL SITES)
// ===========================================================================

impl VerifiedKernelNode {
    /// **THE SINGLE OUTBOUND WIRE-BOUNDARY WRAPPER (`IoRec::cross` site 1 of 2).**
    ///
    /// Crosses ALL wire packets present in `out` (`view_effects_pkts(self_id, out)`)
    /// onto `self.sent`, requiring EVERY packet to already be recorded as `Entry::Send`
    /// in the certified ghost log (`UnanimeBridge.recorded`). Zero wire effects can
    /// leave unrecorded.
    #[verifier::spinoff_prover]
    pub fn emit_wire_sends(&mut self, out: &StepEffects)
        requires
            old(self).node_inv(),
            out.spec_wf(),
            forall|k: int| 0 <= k < view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects()).len() ==>
                UnanimeBridge.recorded(
                    old(self).cfg(),
                    old(self).node_id(),
                    old(self).glog_seq(),
                    #[trigger] view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects())[k],
                ),
        ensures
            final(self).node_inv(),
            final(self).spec_state() == old(self).spec_state(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            final(self).book_state() == old(self).book_state(),
            final(self).glog_seq() == old(self).glog_seq(),
            final(self).recvd_seq() == old(self).recvd_seq(),
            sent_gains(
                old(self).sent_seq(),
                final(self).sent_seq(),
                view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects()),
            ),
            grows(old(self).sent_seq(), final(self).sent_seq()),
    {
        proof {
            let old_sent = self.sent@@;
            let pkts = view_effects_pkts(self.state.cfg.self_id, out.spec_effects());
            self.sent.borrow_mut().cross(pkts);
            lemma_grows_concat(old_sent, pkts);
            assert forall|u: int| 0 <= u < self.sent_seq().len() implies
                UnanimeBridge.recorded(self.cfg(), self.node_id(), self.glog_seq(), #[trigger] self.sent_seq()[u]) by {
                if u < old_sent.len() {
                    assert(self.sent_seq()[u] == old_sent[u]);
                } else {
                    assert(self.sent_seq()[u] == pkts[u - old_sent.len()]);
                }
            }
        }
    }

    /// **THE SINGLE INBOUND WIRE-BOUNDARY WRAPPER (`IoRec::cross` site 2 of 2).**
    ///
    /// Crosses one concrete inbound wire message `(from, msg)` onto `self.recvd` at
    /// receive entry before the handler runs and records its `Entry::Recv` segment.
    #[verifier::spinoff_prover]
    pub fn accept_wire_recv(&mut self, from: NodeId, msg: NetMsg)
        requires
            old(self).node_inv(),
            1 <= from as int <= old(self).cluster_n(),
            view_net_msg(from, old(self).spec_state().cfg.self_id, msg) is Some,
        ensures
            final(self).node_inv(),
            final(self).spec_state() == old(self).spec_state(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            final(self).book_state() == old(self).book_state(),
            final(self).glog_seq() == old(self).glog_seq(),
            final(self).sent_seq() == old(self).sent_seq(),
            ({
                let pkt = AbsPkt {
                    src: (from - 1) as int,
                    dst: old(self).node_id(),
                    msg: view_net_msg(from, old(self).spec_state().cfg.self_id, msg).unwrap(),
                };
                &&& recvd_gains(old(self).recvd_seq(), final(self).recvd_seq(), seq![pkt])
                &&& grows(old(self).recvd_seq(), final(self).recvd_seq())
                &&& final(self).recvd_seq().contains(pkt)
            }),
    {
        proof {
            let old_recvd = self.recvd@@;
            let pkt = AbsPkt {
                src: (from - 1) as int,
                dst: self.node_id(),
                msg: view_net_msg(from, self.state.cfg.self_id, msg).unwrap(),
            };
            self.recvd.borrow_mut().cross(seq![pkt]);
            lemma_grows_concat(old_recvd, seq![pkt]);
            assert(self.recvd_seq()[old_recvd.len() as int] == pkt);
            assert forall|q: int| 0 <= q < self.glog_seq().len()
                && UnanimeBridge.is_rcv(#[trigger] self.glog_seq()[q]) implies
                exists|t: int| 0 <= t < self.recvd_seq().len()
                    && UnanimeBridge.reads(self.cfg(), self.node_id(), self.glog_seq()[q], #[trigger] self.recvd_seq()[t]) by {
                let t = choose|t: int| 0 <= t < old_recvd.len()
                    && UnanimeBridge.reads(self.cfg(), self.node_id(), self.glog_seq()[q], #[trigger] old_recvd[t]);
                assert(self.recvd_seq()[t] == old_recvd[t]);
            }
        }
    }
}

// ===========================================================================
// 4. Permission-first stepwise segment recording (Obligation 5)
// ===========================================================================

/// All 15 `AbsNodeState` fields paired with their post-state values in fixed order.
pub open spec fn full_state_writes(s_: AbsNodeState) -> Seq<(UnanimeField, UnanimeValue)> {
    seq![
        (UnanimeField::PersTerm, UnanimeValue::Nat(s_.pers_term)),
        (UnanimeField::PersVotedFor, UnanimeValue::OptNode(s_.pers_voted_for)),
        (UnanimeField::PersLog, UnanimeValue::Log(s_.pers_log)),
        (UnanimeField::VolTerm, UnanimeValue::Nat(s_.vol_term)),
        (UnanimeField::VolVotedFor, UnanimeValue::OptNode(s_.vol_voted_for)),
        (UnanimeField::VolLog, UnanimeValue::Log(s_.vol_log)),
        (UnanimeField::Role, UnanimeValue::Role(s_.role)),
        (UnanimeField::CommitIndex, UnanimeValue::Nat(s_.commit_index)),
        (UnanimeField::StagedLeaderCommit, UnanimeValue::Nat(s_.staged_leader_commit)),
        (UnanimeField::MatchIndex, UnanimeValue::MatchMap(s_.match_index)),
        (UnanimeField::VotesGranted, UnanimeValue::NodeSet(s_.votes_granted)),
        (UnanimeField::PendingHsReqs, UnanimeValue::HsReqSet(s_.pending_hs_reqs)),
        (UnanimeField::PendingHsSends, UnanimeValue::MsgSet(s_.pending_hs_sends)),
        (UnanimeField::PendingWalSends, UnanimeValue::MsgSet(s_.pending_wal_sends)),
        (UnanimeField::Clock, UnanimeValue::Nat(s_.clock)),
    ]
}

/// Applying all 15 field writes from `full_state_writes(s_)` to any state `s` yields `s_`.
#[verifier::spinoff_prover]
pub proof fn lemma_apply_full_state_writes(s: AbsNodeState, s_: AbsNodeState)
    ensures
        apply_all::<UnanimeProto>(s, full_state_writes(s_)) == s_,
{
    let w0 = full_state_writes(s_);
    let w1 = w0.drop_first();
    let w2 = w1.drop_first();
    let w3 = w2.drop_first();
    let w4 = w3.drop_first();
    let w5 = w4.drop_first();
    let w6 = w5.drop_first();
    let w7 = w6.drop_first();
    let w8 = w7.drop_first();
    let w9 = w8.drop_first();
    let w10 = w9.drop_first();
    let w11 = w10.drop_first();
    let w12 = w11.drop_first();
    let w13 = w12.drop_first();
    let w14 = w13.drop_first();
    let w15 = w14.drop_first();
    assert(w15 =~= Seq::<(UnanimeField, UnanimeValue)>::empty());
    let s1 = UnanimeProto::apply(s, w0[0].0, w0[0].1);
    let s2 = UnanimeProto::apply(s1, w1[0].0, w1[0].1);
    let s3 = UnanimeProto::apply(s2, w2[0].0, w2[0].1);
    let s4 = UnanimeProto::apply(s3, w3[0].0, w3[0].1);
    let s5 = UnanimeProto::apply(s4, w4[0].0, w4[0].1);
    let s6 = UnanimeProto::apply(s5, w5[0].0, w5[0].1);
    let s7 = UnanimeProto::apply(s6, w6[0].0, w6[0].1);
    let s8 = UnanimeProto::apply(s7, w7[0].0, w7[0].1);
    let s9 = UnanimeProto::apply(s8, w8[0].0, w8[0].1);
    let s10 = UnanimeProto::apply(s9, w9[0].0, w9[0].1);
    let s11 = UnanimeProto::apply(s10, w10[0].0, w10[0].1);
    let s12 = UnanimeProto::apply(s11, w11[0].0, w11[0].1);
    let s13 = UnanimeProto::apply(s12, w12[0].0, w12[0].1);
    let s14 = UnanimeProto::apply(s13, w13[0].0, w13[0].1);
    let s15 = UnanimeProto::apply(s14, w14[0].0, w14[0].1);
    assert(s15 == s_);
    assert(apply_all::<UnanimeProto>(s15, w15) == s15);
    assert(apply_all::<UnanimeProto>(s14, w14) == s_);
    assert(apply_all::<UnanimeProto>(s13, w13) == s_);
    assert(apply_all::<UnanimeProto>(s12, w12) == s_);
    assert(apply_all::<UnanimeProto>(s11, w11) == s_);
    assert(apply_all::<UnanimeProto>(s10, w10) == s_);
    assert(apply_all::<UnanimeProto>(s9, w9) == s_);
    assert(apply_all::<UnanimeProto>(s8, w8) == s_);
    assert(apply_all::<UnanimeProto>(s7, w7) == s_);
    assert(apply_all::<UnanimeProto>(s6, w6) == s_);
    assert(apply_all::<UnanimeProto>(s5, w5) == s_);
    assert(apply_all::<UnanimeProto>(s4, w4) == s_);
    assert(apply_all::<UnanimeProto>(s3, w3) == s_);
    assert(apply_all::<UnanimeProto>(s2, w2) == s_);
    assert(apply_all::<UnanimeProto>(s1, w1) == s_);
    assert(apply_all::<UnanimeProto>(s, w0) == s_);
}

/// Recursively records host-boundary marks on a closed `GLog`, preserving replay,
/// `fully_closed`, `routed`, `node_scope`, and `grows`.
proof fn emit_marks_rec(
    tracked glog: &mut GLog<UnanimeProto>,
    marks: Seq<UnanimeMark>,
)
    requires
        fully_closed::<UnanimeProto>(old(glog)@),
        old(glog).perm() is None,
        old(glog).start() == init_node_state(),
        routed::<UnanimeProto>(old(glog)@),
        UnanimeProto::node_scope(
            UnanimeCfg { n: old(glog).consts().n, lease_delta: old(glog).consts().lease_delta },
            old(glog).consts().id,
            old(glog)@,
        ),
    ensures
        fully_closed::<UnanimeProto>(final(glog)@),
        final(glog).perm() is None,
        final(glog).start() == old(glog).start(),
        final(glog).consts() == old(glog).consts(),
        routed::<UnanimeProto>(final(glog)@),
        UnanimeProto::node_scope(
            UnanimeCfg { n: final(glog).consts().n, lease_delta: final(glog).consts().lease_delta },
            final(glog).consts().id,
            final(glog)@,
        ),
        replay_from::<UnanimeProto>(init_node_state(), final(glog)@)
            == replay_from::<UnanimeProto>(init_node_state(), old(glog)@),
        grows(old(glog)@, final(glog)@),
        forall|q: int| old(glog)@.len() <= q < final(glog)@.len() ==> is_mark::<UnanimeProto>(#[trigger] final(glog)@[q]),
    decreases marks.len(),
{
    if marks.len() == 0 {
        lemma_grows_refl(glog@);
    } else {
        let l0 = glog@;
        let e = mark_entry::<UnanimeProto>(marks[0]);
        glog.mark(marks[0]);
        lemma_routed_push_non_close::<UnanimeProto>(l0, e);
        lemma_replay_from_push_passive::<UnanimeProto>(init_node_state(), l0, e);
        lemma_grows_push(l0, e);
        let l1 = glog@;
        assert(l1 == l0.push(e));
        assert(fully_closed::<UnanimeProto>(l1)) by {
            assert(l1.drop_last() =~= l0);
        }
        emit_marks_rec(glog, marks.drop_first());
        lemma_grows_trans(l0, l1, glog@);
        assert forall|q: int| l0.len() <= q < glog@.len() implies is_mark::<UnanimeProto>(#[trigger] glog@[q]) by {
            if q == l0.len() {
                assert(glog@.take(l1.len() as int) == l1);
                assert(glog@[q] == l1[q]);
            }
        }
    }
}

/// Recursively records all owed `Entry::Set` writes of an open certified segment.
proof fn apply_sets_rec(
    tracked glog: &mut GLog<UnanimeProto>,
    sets: Seq<(UnanimeField, UnanimeValue)>,
)
    requires
        old(glog).start() == init_node_state(),
        old(glog).perm() is Some,
        old(glog).owed() == Some(sets),
        routed::<UnanimeProto>(old(glog)@),
        seg_sends::<UnanimeProto>(old(glog)@) == Seq::<AbsMsg>::empty(),
        last_boundary::<UnanimeProto>(old(glog)@) < old(glog)@.len(),
        UnanimeProto::node_scope(
            UnanimeCfg { n: old(glog).consts().n, lease_delta: old(glog).consts().lease_delta },
            old(glog).consts().id,
            old(glog)@,
        ),
    ensures
        final(glog).start() == old(glog).start(),
        final(glog).consts() == old(glog).consts(),
        final(glog).perm() == old(glog).perm(),
        final(glog).owed() == Some(Seq::<(UnanimeField, UnanimeValue)>::empty()),
        routed::<UnanimeProto>(final(glog)@),
        seg_sends::<UnanimeProto>(final(glog)@) == Seq::<AbsMsg>::empty(),
        last_boundary::<UnanimeProto>(final(glog)@) == last_boundary::<UnanimeProto>(old(glog)@),
        UnanimeProto::node_scope(
            UnanimeCfg { n: final(glog).consts().n, lease_delta: final(glog).consts().lease_delta },
            final(glog).consts().id,
            final(glog)@,
        ),
        replay_from::<UnanimeProto>(init_node_state(), final(glog)@)
            == apply_all::<UnanimeProto>(replay_from::<UnanimeProto>(init_node_state(), old(glog)@), sets),
        grows(old(glog)@, final(glog)@),
        forall|q: int| old(glog)@.len() <= q < final(glog)@.len() ==> (#[trigger] final(glog)@[q]) is Set,
    decreases sets.len(),
{
    if sets.len() == 0 {
        lemma_grows_refl(glog@);
    } else {
        let l0 = glog@;
        lemma_boundaries_basic::<UnanimeProto>(l0);
        let b = last_boundary::<UnanimeProto>(l0);
        let f = sets[0].0;
        let v = sets[0].1;
        let e = Entry::<UnanimeProto>::Set(f, v);
        glog.set_next(f, v);
        let l1 = glog@;
        lemma_routed_push_non_close::<UnanimeProto>(l0, e);
        lemma_replay_from_push_set::<UnanimeProto>(init_node_state(), l0, f, v);
        lemma_grows_push(l0, e);
        assert(l1.drop_last() =~= l0);
        assert(last_boundary::<UnanimeProto>(l1) == b);
        assert(sends_between::<UnanimeProto>(l1, b, l1.len() as int)
            =~= sends_between::<UnanimeProto>(l0, b, l0.len() as int)) by {
            assert(sends_between::<UnanimeProto>(l1, b, l0.len() as int)
                == sends_between::<UnanimeProto>(l0, b, l0.len() as int)) by {
                lemma_sends_between_push_eq(l0, e, b, l0.len() as int);
            }
        }
        apply_sets_rec(glog, sets.drop_first());
        lemma_grows_trans(l0, l1, glog@);
        assert forall|q: int| l0.len() <= q < glog@.len() implies (#[trigger] glog@[q]) is Set by {
            if q == l0.len() {
                assert(glog@.take(l1.len() as int) == l1);
                assert(glog@[q] == l1[q]);
            }
        }
    }
}

/// Helper: pushing an entry preserves `sends_between` on the strict prefix.
proof fn lemma_sends_between_push_eq(
    l: Seq<Entry<UnanimeProto>>,
    e: Entry<UnanimeProto>,
    lo: int,
    hi: int,
)
    requires
        0 <= lo <= hi <= l.len(),
    ensures
        sends_between::<UnanimeProto>(l.push(e), lo, hi)
            == sends_between::<UnanimeProto>(l, lo, hi),
    decreases hi - lo,
{
    if lo < hi {
        assert(l.push(e)[hi - 1] == l[hi - 1]);
        lemma_sends_between_push_eq(l, e, lo, hi - 1);
    }
}

/// Recursively records `sends[idx..]` as `Entry::Send` entries inside an open certified segment.
proof fn emit_sends_rec(
    tracked glog: &mut GLog<UnanimeProto>,
    sends: Seq<(int, AbsMsg)>,
    idx: int,
)
    requires
        0 <= idx <= sends.len(),
        old(glog).start() == init_node_state(),
        old(glog).perm() is Some,
        old(glog).perm().unwrap().sends == Seq::new(sends.len(), |k: int| sends[k].1),
        old(glog).owed() == Some(Seq::<(UnanimeField, UnanimeValue)>::empty()),
        routed::<UnanimeProto>(old(glog)@),
        last_boundary::<UnanimeProto>(old(glog)@) < old(glog)@.len(),
        seg_sends::<UnanimeProto>(old(glog)@) == Seq::new(idx as nat, |k: int| sends[k].1),
        UnanimeProto::node_scope(
            UnanimeCfg { n: old(glog).consts().n, lease_delta: old(glog).consts().lease_delta },
            old(glog).consts().id,
            old(glog)@,
        ),
        forall|k: int| idx <= k < sends.len() ==> {
            let (dst, m) = #[trigger] sends[k];
            0 <= dst < old(glog).consts().n && msg_dst_matches(dst, m)
        },
    ensures
        final(glog).start() == old(glog).start(),
        final(glog).consts() == old(glog).consts(),
        final(glog).perm() == old(glog).perm(),
        final(glog).owed() == Some(Seq::<(UnanimeField, UnanimeValue)>::empty()),
        routed::<UnanimeProto>(final(glog)@),
        last_boundary::<UnanimeProto>(final(glog)@) == last_boundary::<UnanimeProto>(old(glog)@),
        seg_sends::<UnanimeProto>(final(glog)@) == final(glog).perm().unwrap().sends,
        replay_from::<UnanimeProto>(init_node_state(), final(glog)@)
            == replay_from::<UnanimeProto>(init_node_state(), old(glog)@),
        UnanimeProto::node_scope(
            UnanimeCfg { n: final(glog).consts().n, lease_delta: final(glog).consts().lease_delta },
            final(glog).consts().id,
            final(glog)@,
        ),
        grows(old(glog)@, final(glog)@),
        forall|k: int| idx <= k < sends.len() ==>
            exists|t: int| old(glog)@.len() <= t < final(glog)@.len()
                && final(glog)@[t] == Entry::<UnanimeProto>::Send((#[trigger] sends[k]).0, sends[k].1),
        forall|q: int| old(glog)@.len() <= q < final(glog)@.len() ==>
            exists|k: int| idx <= k < sends.len()
                && (#[trigger] final(glog)@[q]) == Entry::<UnanimeProto>::Send(sends[k].0, sends[k].1),
    decreases sends.len() - idx,
{
    if idx == sends.len() {
        lemma_grows_refl(glog@);
        assert(Seq::new(idx as nat, |k: int| sends[k].1) =~= glog.perm().unwrap().sends);
    } else {
        let l0 = glog@;
        lemma_boundaries_basic::<UnanimeProto>(l0);
        let b = last_boundary::<UnanimeProto>(l0);
        let dst = sends[idx].0;
        let m = sends[idx].1;
        let e = Entry::<UnanimeProto>::Send(dst, m);
        assert(glog.perm().unwrap().sends.take(idx) =~= seg_sends::<UnanimeProto>(l0));
        assert(next_send::<UnanimeProto>(l0, glog.perm().unwrap(), m));
        glog.send(dst, m);
        let l1 = glog@;
        lemma_routed_push_non_close::<UnanimeProto>(l0, e);
        lemma_replay_from_push_passive::<UnanimeProto>(init_node_state(), l0, e);
        lemma_grows_push(l0, e);
        assert(l1.drop_last() =~= l0);
        assert(last_boundary::<UnanimeProto>(l1) == b);
        assert(seg_sends::<UnanimeProto>(l1) =~= Seq::new((idx + 1) as nat, |k: int| sends[k].1)) by {
            lemma_sends_between_push_eq(l0, e, b, l0.len() as int);
            assert(seg_sends::<UnanimeProto>(l1) == seg_sends::<UnanimeProto>(l0).push(m));
        }
        emit_sends_rec(glog, sends, idx + 1);
        lemma_grows_trans(l0, l1, glog@);
        assert forall|k: int| idx <= k < sends.len() implies
            exists|t: int| l0.len() <= t < glog@.len()
                && glog@[t] == Entry::<UnanimeProto>::Send((#[trigger] sends[k]).0, sends[k].1) by {
            if k == idx {
                assert(glog@.take(l1.len() as int) == l1);
                assert(glog@[l0.len() as int] == l1[l0.len() as int]);
                assert(glog@[l0.len() as int] == e);
            } else {
                let sk = sends[k];
                let t = choose|t: int| l1.len() <= t < glog@.len()
                    && glog@[t] == Entry::<UnanimeProto>::Send(sk.0, sk.1);
                assert(l0.len() <= t < glog@.len());
                assert(glog@[t] == Entry::<UnanimeProto>::Send(sends[k].0, sends[k].1));
            }
        }
        assert forall|q: int| l0.len() <= q < glog@.len() implies
            exists|k: int| idx <= k < sends.len()
                && (#[trigger] glog@[q]) == Entry::<UnanimeProto>::Send(sends[k].0, sends[k].1) by {
            if q == l0.len() {
                assert(glog@.take(l1.len() as int) == l1);
                assert(glog@[q] == e);
                let k = idx;
                assert(glog@[q] == Entry::<UnanimeProto>::Send(sends[k].0, sends[k].1));
            }
        }
    }
}

/// Inner helper: opens one permission-first segment, records all 15 writes & all sends, and closes.
#[verifier::spinoff_prover]
proof fn record_one_closed_segment(
    tracked glog: &mut GLog<UnanimeProto>,
    opener: Entry<UnanimeProto>,
    label: UnanimeLabel,
    s_: AbsNodeState,
    sends: Seq<(int, AbsMsg)>,
)
    requires
        fully_closed::<UnanimeProto>(old(glog)@),
        old(glog).perm() is None,
        old(glog).start() == init_node_state(),
        routed::<UnanimeProto>(old(glog)@),
        is_opener::<UnanimeProto>(opener),
        UnanimeProto::node_scope(
            UnanimeCfg { n: old(glog).consts().n, lease_delta: old(glog).consts().lease_delta },
            old(glog).consts().id,
            old(glog)@,
        ),
        unanime_action_holds(
            label,
            replay_from::<UnanimeProto>(init_node_state(), old(glog)@),
            s_,
            old(glog).consts(),
            Seq::new(sends.len(), |k: int| sends[k].1),
        ),
        UnanimeProto::label_compatible(label, Some(opener)),
        forall|k: int| 0 <= k < sends.len() ==> {
            let (dst, m) = #[trigger] sends[k];
            &&& 0 <= dst < old(glog).consts().n
            &&& msg_dst_matches(dst, m)
            &&& UnanimeProto::dst_ok(label, Some(opener), dst)
        },
    ensures
        fully_closed::<UnanimeProto>(final(glog)@),
        final(glog).perm() is None,
        final(glog).start() == init_node_state(),
        final(glog).consts() == old(glog).consts(),
        routed::<UnanimeProto>(final(glog)@),
        replay_from::<UnanimeProto>(init_node_state(), final(glog)@) == s_,
        grows(old(glog)@, final(glog)@),
        UnanimeProto::node_scope(
            UnanimeCfg { n: final(glog).consts().n, lease_delta: final(glog).consts().lease_delta },
            final(glog).consts().id,
            final(glog)@,
        ),
        forall|k: int| 0 <= k < sends.len() ==> {
            let (dst, m) = #[trigger] sends[k];
            UnanimeBridge.recorded(
                UnanimeCfg { n: final(glog).consts().n, lease_delta: final(glog).consts().lease_delta },
                final(glog).consts().id,
                final(glog)@,
                AbsPkt { src: final(glog).consts().id, dst, msg: m },
            )
        },
        forall|q: int| old(glog)@.len() <= q < final(glog)@.len() && UnanimeBridge.is_rcv(#[trigger] final(glog)@[q]) ==>
            final(glog)@[q] == opener,
{
    let c = glog.consts();
    let id = c.id;
    let cfg = UnanimeCfg { n: c.n, lease_delta: c.lease_delta };
    let l_pre = glog@;

    let msg_seq = Seq::new(sends.len(), |k: int| sends[k].1);
    let perm = Perm::<UnanimeProto> {
        label,
        post: s_,
        sends: msg_seq,
    };
    let s_pre = replay_from::<UnanimeProto>(init_node_state(), l_pre);
    lemma_apply_full_state_writes(s_pre, s_);
    glog.open_with(opener, perm, full_state_writes(s_));
    let l_open = glog@;
    lemma_routed_push_non_close::<UnanimeProto>(l_pre, opener);
    lemma_replay_from_push_passive::<UnanimeProto>(init_node_state(), l_pre, opener);
    lemma_grows_push(l_pre, opener);
    lemma_last_boundary_is_boundary::<UnanimeProto>(l_pre);
    assert(l_open.drop_last() =~= l_pre);
    assert(last_boundary::<UnanimeProto>(l_open) == l_pre.len() as int);
    assert(!(opener is Send));
    assert(sends_between::<UnanimeProto>(l_open, l_pre.len() as int, l_pre.len() as int)
        == Seq::<AbsMsg>::empty());
    assert(seg_sends::<UnanimeProto>(l_open) =~= Seq::<AbsMsg>::empty());

    apply_sets_rec(glog, full_state_writes(s_));
    let l_sets = glog@;
    assert(replay_from::<UnanimeProto>(init_node_state(), l_sets) == s_);
    assert(seg_sends::<UnanimeProto>(l_sets) =~= Seq::new(0nat, |k: int| sends[k].1));

    emit_sends_rec(glog, sends, 0);
    let l_sends = glog@;

    assert(seg_dsts_ok::<UnanimeProto>(l_sends, label)) by {
        assert(last_boundary::<UnanimeProto>(l_sends) == l_pre.len() as int);
        assert forall|t: int| l_pre.len() <= t < l_sends.len() && (#[trigger] l_sends[t]) is Send implies
            UnanimeProto::dst_ok(
                label,
                reflex_ghost_log::ghost_log_core::group_trigger::<UnanimeProto>(l_sends, l_sends.len() as int),
                l_sends[t]->Send_0,
            ) by {
            assert(t >= l_sets.len()) by {
                if t == l_pre.len() {
                    assert(l_sends.take(l_open.len() as int) == l_open);
                    assert(l_sends[t] == opener);
                } else if t < l_sets.len() {
                    assert(l_sends.take(l_sets.len() as int) == l_sets);
                    assert(l_sends[t] == l_sets[t]);
                }
            }
            let k = choose|k: int| 0 <= k < sends.len()
                && l_sends[t] == Entry::<UnanimeProto>::Send(sends[k].0, sends[k].1);
            assert(UnanimeProto::dst_ok(label, Some(opener), sends[k].0));
            assert(l_sends[t]->Send_0 == sends[k].0);
        }
    }
    glog.close_done();
    let l_close = glog@;
    lemma_routed_push_close::<UnanimeProto>(l_sends, label);
    lemma_replay_from_push_passive::<UnanimeProto>(init_node_state(), l_sends, Entry::Close(label));
    lemma_grows_push(l_sends, Entry::Close(label));

    lemma_grows_trans(l_pre, l_open, l_sets);
    lemma_grows_trans(l_pre, l_sets, l_sends);
    lemma_grows_trans(l_pre, l_sends, l_close);
    lemma_grows_trans(l_open, l_sets, l_sends);
    lemma_grows_trans(l_open, l_sends, l_close);
    lemma_grows_trans(l_sets, l_sends, l_close);

    assert forall|k: int| 0 <= k < sends.len() implies
        UnanimeBridge.recorded(cfg, id, l_close, AbsPkt { src: id, dst: (#[trigger] sends[k]).0, msg: sends[k].1 }) by {
        let t = choose|t: int| l_sets.len() <= t < l_sends.len()
            && l_sends[t] == Entry::<UnanimeProto>::Send(sends[k].0, sends[k].1);
        assert(l_close.take(l_sends.len() as int) == l_sends);
        assert(l_close[t] == l_sends[t]);
    }
    assert forall|q: int| l_pre.len() <= q < l_close.len() && UnanimeBridge.is_rcv(#[trigger] l_close[q]) implies
        l_close[q] == opener by {
        if q == l_pre.len() {
            assert(l_close.take(l_open.len() as int) == l_open);
            assert(l_close[q] == l_open[q]);
            assert(l_open[q] == opener);
        } else if q < l_sets.len() {
            assert(l_close.take(l_sets.len() as int) == l_sets);
            assert(l_close[q] == l_sets[q]);
        } else if q < l_sends.len() {
            assert(l_close.take(l_sends.len() as int) == l_sends);
            assert(l_close[q] == l_sends[q]);
        } else {
            assert(q == l_sends.len());
            assert(l_close[q] == Entry::<UnanimeProto>::Close(label));
        }
    }
}

/// Records one complete permission-first action segment on `glog`:
/// `pre_marks` -> `record_one_closed_segment` (`open_with`, 15 `set_next`, `send`s, `close_done`) -> `post_marks`.
///
/// Proves `unanime_action_holds` BEFORE opening, and preserves `fully_closed`, `routed`,
/// `node_scope`, `UnanimeBridge.recorded`, and `recvs_read`.
#[verifier::spinoff_prover]
pub proof fn record_action_segment(
    tracked glog: &mut GLog<UnanimeProto>,
    opener: Entry<UnanimeProto>,
    label: UnanimeLabel,
    s_: AbsNodeState,
    sends: Seq<(int, AbsMsg)>,
    pre_marks: Seq<UnanimeMark>,
    post_marks: Seq<UnanimeMark>,
)
    requires
        fully_closed::<UnanimeProto>(old(glog)@),
        old(glog).perm() is None,
        old(glog).start() == init_node_state(),
        routed::<UnanimeProto>(old(glog)@),
        is_opener::<UnanimeProto>(opener),
        UnanimeProto::node_scope(
            UnanimeCfg { n: old(glog).consts().n, lease_delta: old(glog).consts().lease_delta },
            old(glog).consts().id,
            old(glog)@,
        ),
        // Permission-first: action legality proved BEFORE opening!
        unanime_action_holds(
            label,
            replay_from::<UnanimeProto>(init_node_state(), old(glog)@),
            s_,
            old(glog).consts(),
            Seq::new(sends.len(), |k: int| sends[k].1),
        ),
        UnanimeProto::label_compatible(label, Some(opener)),
        // Routing & scope check for every emitted message.
        forall|k: int| 0 <= k < sends.len() ==> {
            let (dst, m) = #[trigger] sends[k];
            &&& 0 <= dst < old(glog).consts().n
            &&& msg_dst_matches(dst, m)
            &&& UnanimeProto::dst_ok(label, Some(opener), dst)
        },
    ensures
        fully_closed::<UnanimeProto>(final(glog)@),
        final(glog).perm() is None,
        final(glog).start() == init_node_state(),
        final(glog).consts() == old(glog).consts(),
        routed::<UnanimeProto>(final(glog)@),
        replay_from::<UnanimeProto>(init_node_state(), final(glog)@) == s_,
        grows(old(glog)@, final(glog)@),
        UnanimeProto::node_scope(
            UnanimeCfg { n: final(glog).consts().n, lease_delta: final(glog).consts().lease_delta },
            final(glog).consts().id,
            final(glog)@,
        ),
        // Every previously recorded send stays recorded.
        forall|p: AbsPkt|
            #[trigger] UnanimeBridge.recorded(
                UnanimeCfg { n: old(glog).consts().n, lease_delta: old(glog).consts().lease_delta },
                old(glog).consts().id,
                old(glog)@,
                p,
            ) ==> UnanimeBridge.recorded(
                UnanimeCfg { n: final(glog).consts().n, lease_delta: final(glog).consts().lease_delta },
                final(glog).consts().id,
                final(glog)@,
                p,
            ),
        // Every send in this segment is now recorded in `final(glog)@`.
        forall|k: int| 0 <= k < sends.len() ==> {
            let (dst, m) = #[trigger] sends[k];
            UnanimeBridge.recorded(
                UnanimeCfg { n: final(glog).consts().n, lease_delta: final(glog).consts().lease_delta },
                final(glog).consts().id,
                final(glog)@,
                AbsPkt { src: final(glog).consts().id, dst, msg: m },
            )
        },
        // `recvs_read` preservation: every new `Recv` entry is the `opener` itself.
        forall|q: int| old(glog)@.len() <= q < final(glog)@.len() && UnanimeBridge.is_rcv(#[trigger] final(glog)@[q]) ==>
            final(glog)@[q] == opener,
{
    let c = glog.consts();
    let id = c.id;
    let cfg = UnanimeCfg { n: c.n, lease_delta: c.lease_delta };
    let l0 = glog@;

    emit_marks_rec(glog, pre_marks);
    let l_pre = glog@;

    record_one_closed_segment(glog, opener, label, s_, sends);
    let l_close = glog@;

    emit_marks_rec(glog, post_marks);
    let l_end = glog@;

    lemma_grows_trans(l0, l_pre, l_close);
    lemma_grows_trans(l0, l_close, l_end);

    assert forall|p: AbsPkt|
        #[trigger] UnanimeBridge.recorded(cfg, id, l0, p) implies
        UnanimeBridge.recorded(cfg, id, l_end, p) by {
        let t = choose|t: int| 0 <= t < l0.len() && l0[t] == Entry::<UnanimeProto>::Send(p.dst, p.msg);
        assert(l_end.take(l0.len() as int) == l0);
        assert(l_end[t] == l0[t]);
    }
    assert forall|k: int| 0 <= k < sends.len() implies
        UnanimeBridge.recorded(cfg, id, l_end, AbsPkt { src: id, dst: (#[trigger] sends[k]).0, msg: sends[k].1 }) by {
        let p = AbsPkt { src: id, dst: sends[k].0, msg: sends[k].1 };
        let t = choose|t: int| 0 <= t < l_close.len() && l_close[t] == Entry::<UnanimeProto>::Send(p.dst, p.msg);
        assert(l_end.take(l_close.len() as int) == l_close);
        assert(l_end[t] == l_close[t]);
    }
    assert forall|q: int| l0.len() <= q < l_end.len() && UnanimeBridge.is_rcv(#[trigger] l_end[q]) implies
        l_end[q] == opener by {
        if q < l_pre.len() {
            assert(l_end.take(l_pre.len() as int) == l_pre);
            assert(l_end[q] == l_pre[q]);
        } else if q < l_close.len() {
            assert(l_end.take(l_close.len() as int) == l_close);
            assert(l_end[q] == l_close[q]);
        } else {
            assert(is_mark::<UnanimeProto>(l_end[q]));
        }
    }
}

/// Helper: proves `recvs_read` holds on the extended log `l_new` after `record_action_segment`
/// whenever every new `Recv` entry equals `opener` and `opener` (if `Recv`) is in `recvd`.
pub proof fn lemma_recvs_read_after_segment(
    cfg: UnanimeCfg,
    id: int,
    l_old: Seq<Entry<UnanimeProto>>,
    l_new: Seq<Entry<UnanimeProto>>,
    opener: Entry<UnanimeProto>,
    recvd: Seq<AbsPkt>,
)
    requires
        grows(l_old, l_new),
        recvs_read::<UnanimeProto, UnanimeBridge>(UnanimeBridge, cfg, id, l_old, recvd),
        forall|q: int| l_old.len() <= q < l_new.len() && UnanimeBridge.is_rcv(#[trigger] l_new[q]) ==>
            l_new[q] == opener,
        opener is Recv ==> recvd.contains(AbsPkt { src: opener->Recv_0, dst: id, msg: opener->Recv_1 }),
    ensures
        recvs_read::<UnanimeProto, UnanimeBridge>(UnanimeBridge, cfg, id, l_new, recvd),
{
    assert forall|q: int| 0 <= q < l_new.len() && UnanimeBridge.is_rcv(#[trigger] l_new[q]) implies
        exists|t: int| 0 <= t < recvd.len()
            && UnanimeBridge.reads(cfg, id, l_new[q], #[trigger] recvd[t]) by {
        if q < l_old.len() {
            assert(l_new.take(l_old.len() as int) == l_old);
            assert(l_new[q] == l_old[q]);
            let t = choose|t: int| 0 <= t < recvd.len()
                && UnanimeBridge.reads(cfg, id, l_old[q], #[trigger] recvd[t]);
            assert(UnanimeBridge.reads(cfg, id, l_new[q], recvd[t]));
        } else {
            assert(l_new[q] == opener);
            let pkt = AbsPkt { src: opener->Recv_0, dst: id, msg: opener->Recv_1 };
            let t = choose|t: int| 0 <= t < recvd.len() && recvd[t] == pkt;
            assert(UnanimeBridge.reads(cfg, id, l_new[q], recvd[t]));
        }
    }
}

// ===========================================================================
// 4b. Reusable StateMatch & Quorum Helpers for Wave 1 Exec Methods
// ===========================================================================

/// Concrete `Membership::spec_is_quorum` on static Wave 1 voters implies `reflex_spec::is_quorum`.
#[verifier::spinoff_prover]
pub proof fn lemma_nodeset_quorum(voters: NodeSet, rep: NodeSet, n: int)
    requires
        1 <= n <= 7,
        voters.spec_bits() == spec_static_voters_bits(n),
        spec_static_membership(voters).spec_is_quorum(rep),
    ensures
        is_quorum(rep.spec_set(n), n),
        forall|p: int| rep.spec_set(n).contains(p) ==> 0 <= p < n && rep.spec_contains((p + 1) as NodeId),
{
    NodeSet::lemma_empty_bits();
    assert(spec_static_membership(voters).voters_new.spec_bits() == 0u16);
    assert(rep.spec_is_majority_of(voters));
    rep.lemma_static_quorum_iff(voters, n);
    assert forall|p: int| rep.spec_set(n).contains(p) implies 0 <= p < n && rep.spec_contains((p + 1) as NodeId) by {
        rep.lemma_prefix_set_contains(n, p);
        let id = (p + 1) as NodeId;
        assert(1 <= id && id <= 7);
    }
}

/// If two `NodeState`s agree on `peers[0..n].match_index`, their `view_match_index` maps are equal.
pub(crate) proof fn lemma_view_match_index_eq(st1: &NodeState, st2: &NodeState, n: int)
    requires
        0 <= n <= MAX_PEERS as int,
        forall|p: int| 0 <= p < n ==> st1.volatile.peers[p].match_index == st2.volatile.peers[p].match_index,
    ensures
        view_match_index(st1, n) == view_match_index(st2, n),
{
    lemma_view_match_index_upto_props(st1, n);
    lemma_view_match_index_upto_props(st2, n);
    assert(view_match_index(st1, n) =~= view_match_index(st2, n));
}

/// If `st2`'s pending sends are a subset of `st1`'s pending sends and `hp1`/`hp2` classify
/// every retained `persist_id` identically, then `view_pending_sends` on `st2` is a subset of `st1`.
pub(crate) proof fn lemma_view_pending_sends_subset(
    st1: &NodeState,
    st2: &NodeState,
    hp1: Map<PersistId, (nat, int)>,
    hp2: Map<PersistId, (nat, int)>,
    hs: bool,
)
    requires
        st1.cfg.self_id == st2.cfg.self_id,
        st1.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        st2.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        forall|k: int| 0 <= k < st2.volatile.spec_pending_sends_len() ==>
            st1.volatile.spec_pending_sends().contains(#[trigger] st2.volatile.spec_pending_sends()[k]),
        forall|k: int| 0 <= k < st2.volatile.spec_pending_sends_len() ==> {
            let pid = (#[trigger] st2.volatile.spec_pending_sends()[k]).persist_id;
            hp2.contains_key(pid) <==> hp1.contains_key(pid)
        },
    ensures
        view_pending_sends_upto(st2, hp2, st2.volatile.spec_pending_sends_len(), hs)
            .subset_of(view_pending_sends_upto(st1, hp1, st1.volatile.spec_pending_sends_len(), hs)),
{
    lemma_view_pending_sends_upto_mem(st1, hp1, st1.volatile.spec_pending_sends_len(), hs);
    lemma_view_pending_sends_upto_mem(st2, hp2, st2.volatile.spec_pending_sends_len(), hs);
    let s1 = view_pending_sends_upto(st1, hp1, st1.volatile.spec_pending_sends_len(), hs);
    let s2 = view_pending_sends_upto(st2, hp2, st2.volatile.spec_pending_sends_len(), hs);
    assert forall|m: AbsMsg| s2.contains(m) implies s1.contains(m) by {
        let j2 = choose|j: int| 0 <= j < st2.volatile.spec_pending_sends_len() && {
            let ps = #[trigger] st2.volatile.spec_pending_sends()[j];
            let keep = if hs {
                ps.persist_id == 0 || hp2.contains_key(ps.persist_id)
            } else {
                ps.persist_id != 0 && !hp2.contains_key(ps.persist_id)
            };
            keep && view_net_msg(st2.cfg.self_id, ps.to, ps.msg) == Some(m)
        };
        let ps = st2.volatile.spec_pending_sends()[j2];
        assert(st1.volatile.spec_pending_sends().contains(ps));
        let j1 = choose|j: int| 0 <= j < st1.volatile.spec_pending_sends_len()
            && st1.volatile.spec_pending_sends()[j] == ps;
        assert(st1.volatile.spec_pending_sends()[j1] == ps);
    }
}

/// If `st1` and `st2` have identical pending sends and identical `hp` classification on them,
/// their `view_pending_sends` sets are equal.
pub(crate) proof fn lemma_view_pending_sends_eq(
    st1: &NodeState,
    st2: &NodeState,
    hp1: Map<PersistId, (nat, int)>,
    hp2: Map<PersistId, (nat, int)>,
    hs: bool,
)
    requires
        st1.cfg.self_id == st2.cfg.self_id,
        st1.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        st2.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        st1.volatile.spec_pending_sends_len() == st2.volatile.spec_pending_sends_len(),
        st1.volatile.spec_pending_sends() == st2.volatile.spec_pending_sends(),
        forall|k: int| 0 <= k < st1.volatile.spec_pending_sends_len() ==> {
            let pid = (#[trigger] st1.volatile.spec_pending_sends()[k]).persist_id;
            hp1.contains_key(pid) <==> hp2.contains_key(pid)
        },
    ensures
        view_pending_sends_upto(st1, hp1, st1.volatile.spec_pending_sends_len(), hs)
            == view_pending_sends_upto(st2, hp2, st2.volatile.spec_pending_sends_len(), hs),
{
    assert forall|k: int| 0 <= k < st2.volatile.spec_pending_sends_len() implies
        st1.volatile.spec_pending_sends().contains(#[trigger] st2.volatile.spec_pending_sends()[k]) by {
        assert(st1.volatile.spec_pending_sends()[k] == st2.volatile.spec_pending_sends()[k]);
    }
    assert forall|k: int| 0 <= k < st1.volatile.spec_pending_sends_len() implies
        st2.volatile.spec_pending_sends().contains(#[trigger] st1.volatile.spec_pending_sends()[k]) by {
        assert(st2.volatile.spec_pending_sends()[k] == st1.volatile.spec_pending_sends()[k]);
    }
    lemma_view_pending_sends_subset(st1, st2, hp1, hp2, hs);
    lemma_view_pending_sends_subset(st2, st1, hp2, hp1, hs);
    assert(view_pending_sends_upto(st1, hp1, st1.volatile.spec_pending_sends_len(), hs)
        =~= view_pending_sends_upto(st2, hp2, st2.volatile.spec_pending_sends_len(), hs));
}

/// Convenience wrapper around [`record_action_segment`] for zero-send actions (`sent == Seq::empty()`).
#[verifier::spinoff_prover]
pub proof fn record_zero_send_segment(
    tracked glog: &mut GLog<UnanimeProto>,
    opener: Entry<UnanimeProto>,
    label: UnanimeLabel,
    s_: AbsNodeState,
    pre_marks: Seq<UnanimeMark>,
    post_marks: Seq<UnanimeMark>,
)
    requires
        fully_closed::<UnanimeProto>(old(glog)@),
        old(glog).perm() is None,
        old(glog).start() == init_node_state(),
        routed::<UnanimeProto>(old(glog)@),
        is_opener::<UnanimeProto>(opener),
        UnanimeProto::node_scope(
            UnanimeCfg { n: old(glog).consts().n, lease_delta: old(glog).consts().lease_delta },
            old(glog).consts().id,
            old(glog)@,
        ),
        unanime_action_holds(
            label,
            replay_from::<UnanimeProto>(init_node_state(), old(glog)@),
            s_,
            old(glog).consts(),
            Seq::<AbsMsg>::empty(),
        ),
        UnanimeProto::label_compatible(label, Some(opener)),
    ensures
        fully_closed::<UnanimeProto>(final(glog)@),
        final(glog).perm() is None,
        final(glog).start() == init_node_state(),
        final(glog).consts() == old(glog).consts(),
        routed::<UnanimeProto>(final(glog)@),
        replay_from::<UnanimeProto>(init_node_state(), final(glog)@) == s_,
        grows(old(glog)@, final(glog)@),
        UnanimeProto::node_scope(
            UnanimeCfg { n: final(glog).consts().n, lease_delta: final(glog).consts().lease_delta },
            final(glog).consts().id,
            final(glog)@,
        ),
        forall|p: AbsPkt|
            #[trigger] UnanimeBridge.recorded(
                UnanimeCfg { n: old(glog).consts().n, lease_delta: old(glog).consts().lease_delta },
                old(glog).consts().id,
                old(glog)@,
                p,
            ) ==> UnanimeBridge.recorded(
                UnanimeCfg { n: final(glog).consts().n, lease_delta: final(glog).consts().lease_delta },
                final(glog).consts().id,
                final(glog)@,
                p,
            ),
        forall|q: int| old(glog)@.len() <= q < final(glog)@.len() && UnanimeBridge.is_rcv(#[trigger] final(glog)@[q]) ==>
            final(glog)@[q] == opener,
{
    let empty_s = Seq::<(int, AbsMsg)>::empty();
    assert(Seq::new(empty_s.len(), |k: int| empty_s[k].1) =~= Seq::<AbsMsg>::empty());
    record_action_segment(glog, opener, label, s_, empty_s, pre_marks, post_marks);
}

/// Helper: records `pkts[idx..]` as individual `UnanimeLabel::ReplicateExisting` segments on a Leader,
/// keeping `AbsNodeState` unchanged while certifying every packet as `UnanimeBridge.recorded`.
#[verifier::spinoff_prover]
proof fn record_leader_replications_rec(
    tracked glog: &mut GLog<UnanimeProto>,
    pkts: Seq<AbsPkt>,
    idx: int,
)
    requires
        0 <= idx <= pkts.len(),
        fully_closed::<UnanimeProto>(old(glog)@),
        old(glog).perm() is None,
        old(glog).start() == init_node_state(),
        routed::<UnanimeProto>(old(glog)@),
        UnanimeProto::node_scope(
            UnanimeCfg { n: old(glog).consts().n, lease_delta: old(glog).consts().lease_delta },
            old(glog).consts().id,
            old(glog)@,
        ),
        ({
            let s = replay_from::<UnanimeProto>(init_node_state(), old(glog)@);
            let c = old(glog).consts();
            &&& s.role == AbsRole::Leader
            &&& s.pers_term == s.vol_term
            &&& forall|k: int| idx <= k < pkts.len() ==> {
                let p = #[trigger] pkts[k];
                &&& p.src == c.id
                &&& 0 <= p.dst < c.n
                &&& p.dst != c.id
                &&& match p.msg {
                    AbsMsg::Heartbeat { from, term, prev_idx, prev_term, leader_commit } =>
                        from == c.id
                        && term == s.vol_term
                        && prev_idx == s.vol_log.len()
                        && prev_term == log_last_term(s.vol_log)
                        && leader_commit == s.commit_index,
                    AbsMsg::AppendReq { from, term, prev_idx, prev_term, idx: e_idx, entry, leader_commit } =>
                        from == c.id
                        && term == s.vol_term
                        && 1 <= e_idx <= s.vol_log.len()
                        && prev_idx == (e_idx - 1) as nat
                        && prev_term == (if prev_idx == 0 { 0nat } else { s.vol_log[(prev_idx - 1) as int].term })
                        && entry == s.vol_log[(e_idx - 1) as int]
                        && leader_commit == s.commit_index,
                    _ => false,
                }
            }
        }),
    ensures
        fully_closed::<UnanimeProto>(final(glog)@),
        final(glog).perm() is None,
        final(glog).start() == init_node_state(),
        final(glog).consts() == old(glog).consts(),
        routed::<UnanimeProto>(final(glog)@),
        replay_from::<UnanimeProto>(init_node_state(), final(glog)@)
            == replay_from::<UnanimeProto>(init_node_state(), old(glog)@),
        grows(old(glog)@, final(glog)@),
        UnanimeProto::node_scope(
            UnanimeCfg { n: final(glog).consts().n, lease_delta: final(glog).consts().lease_delta },
            final(glog).consts().id,
            final(glog)@,
        ),
        forall|p: AbsPkt|
            #[trigger] UnanimeBridge.recorded(
                UnanimeCfg { n: old(glog).consts().n, lease_delta: old(glog).consts().lease_delta },
                old(glog).consts().id,
                old(glog)@,
                p,
            ) ==> UnanimeBridge.recorded(
                UnanimeCfg { n: final(glog).consts().n, lease_delta: final(glog).consts().lease_delta },
                final(glog).consts().id,
                final(glog)@,
                p,
            ),
        forall|k: int| idx <= k < pkts.len() ==>
            UnanimeBridge.recorded(
                UnanimeCfg { n: final(glog).consts().n, lease_delta: final(glog).consts().lease_delta },
                final(glog).consts().id,
                final(glog)@,
                #[trigger] pkts[k],
            ),
        forall|q: int| old(glog)@.len() <= q < final(glog)@.len() ==> !UnanimeBridge.is_rcv(#[trigger] final(glog)@[q]),
    decreases pkts.len() - idx,
{
    if idx == pkts.len() {
        lemma_grows_refl(glog@);
    } else {
        let l0 = glog@;
        let c = glog.consts();
        let cfg = UnanimeCfg { n: c.n, lease_delta: c.lease_delta };
        let s = replay_from::<UnanimeProto>(init_node_state(), l0);
        let p = pkts[idx];
        let rep_idx: nat = match p.msg {
            AbsMsg::Heartbeat { .. } => 0nat,
            AbsMsg::AppendReq { idx: e_idx, .. } => e_idx,
            _ => 0nat,
        };
        let label = UnanimeLabel::ReplicateExisting { idx: rep_idx, dst: p.dst };
        let sends = seq![(p.dst, p.msg)];
        assert(Seq::new(sends.len(), |k: int| sends[k].1) =~= seq![p.msg]);
        assert(unanime_action_holds(label, s, s, c, Seq::new(sends.len(), |k: int| sends[k].1)));
        record_action_segment(
            glog,
            Entry::<UnanimeProto>::Tick,
            label,
            s,
            sends,
            Seq::empty(),
            Seq::empty(),
        );
        let l1 = glog@;
        assert(UnanimeBridge.recorded(cfg, c.id, l1, p)) by {
            assert(sends[0] == (p.dst, p.msg));
            assert(AbsPkt { src: c.id, dst: sends[0].0, msg: sends[0].1 } == p);
        }
        record_leader_replications_rec(glog, pkts, idx + 1);
        let l2 = glog@;
        lemma_grows_trans(l0, l1, l2);
        assert forall|k: int| idx <= k < pkts.len() implies
            UnanimeBridge.recorded(cfg, c.id, l2, #[trigger] pkts[k]) by {
            if k == idx {
                assert(pkts[k] == p);
                assert(UnanimeBridge.recorded(cfg, c.id, l1, p));
            }
        }
        assert forall|q: int| l0.len() <= q < l2.len() implies !UnanimeBridge.is_rcv(#[trigger] l2[q]) by {
            if q < l1.len() {
                assert(l2.take(l1.len() as int) == l1);
                assert(l2[q] == l1[q]);
            }
        }
    }
}

/// Helper: proves `sends_recorded` is preserved whenever every previously recorded packet
/// remains recorded in the extended log `l_new`.
pub proof fn lemma_sends_recorded_mono(
    cfg: UnanimeCfg,
    id: int,
    l_old: Seq<Entry<UnanimeProto>>,
    l_new: Seq<Entry<UnanimeProto>>,
    sent: Seq<AbsPkt>,
)
    requires
        sends_recorded::<UnanimeProto, UnanimeBridge>(UnanimeBridge, cfg, id, l_old, sent),
        forall|p: AbsPkt|
            #[trigger] UnanimeBridge.recorded(cfg, id, l_old, p)
                ==> UnanimeBridge.recorded(cfg, id, l_new, p),
    ensures
        sends_recorded::<UnanimeProto, UnanimeBridge>(UnanimeBridge, cfg, id, l_new, sent),
{
    assert forall|u: int| 0 <= u < sent.len() implies
        UnanimeBridge.recorded(cfg, id, l_new, #[trigger] sent[u]) by {
        assert(UnanimeBridge.recorded(cfg, id, l_old, sent[u]));
    }
}

// ===========================================================================
// 4c. Verified Wave 1 Exec Entry Points on `VerifiedKernelNode` (Batch 1)
// ===========================================================================

impl VerifiedKernelNode {
    /// **Wave 1 Entry Point 1 (`StartElection` — Rule P1 barrier):**
    /// Advances to this node's next disjoint owned term, stages self-vote and `VoteReq`s
    /// strictly behind `Effect::PersistHardState` (zero wire sends emitted!).
    #[verifier::spinoff_prover]
    pub fn start_election(&mut self, force_transfer: bool) -> (out: StepEffects)
        requires
            old(self).node_inv(),
            (old(self).spec_state().volatile.spec_staged_term() as int) + (MAX_PEERS as int) <= u64::MAX as int,
            old(self).spec_state().volatile.spec_next_persist_id() < u64::MAX,
        ensures
            final(self).node_inv(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            grows(old(self).glog_seq(), final(self).glog_seq()),
            sent_same(old(self).sent_seq(), final(self).sent_seq()),
            recvd_same(old(self).recvd_seq(), final(self).recvd_seq()),
            out.spec_wf(),
            view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects()) == Seq::<AbsPkt>::empty(),
    {
        let ghost old_st = self.state;
        let ghost old_bk = self.book@@;
        let ghost old_view = self.view_state();
        let ghost old_log = self.glog@@;
        let ghost n = self.n@;
        let ghost voters = self.voters@;
        let ghost id = self.node_id();
        let ghost old_pid = self.state.volatile.next_persist_id;

        let target_term = next_owned_term(self.state.cfg.self_id, self.state.volatile.staged_term, 0);
        let mut out = StepEffects::new();
        proof {
            lemma_static_voters_props(voters, n);
        }
        start_real_election(&mut self.state, target_term, force_transfer, &mut out);

        proof {
            lemma_static_voters_props(voters, n);
            let new_bk = PersistBookState {
                hs_reqs: old_bk.hs_reqs.insert((target_term as nat, id)),
                hs_pids: old_bk.hs_pids.insert(old_pid, (target_term as nat, id)),
                wal_pids: old_bk.wal_pids,
            };
            assert(book_step(old_bk, new_bk, self.state.volatile.next_persist_id));
            self.book.borrow_mut().update(new_bk, self.state.volatile.next_persist_id);
            assert(pending_sends_wf(&self.state, new_bk, n)) by { reveal(pending_sends_wf); }

            NodeSet::lemma_empty_set(n);
            NodeSet::lemma_insert_set(NodeSet::spec_empty(), old_st.cfg.self_id, n);
            lemma_view_match_index_eq(&old_st, &self.state, n);

            let vreq = AbsMsg::VoteReq {
                from: id,
                term: target_term as nat,
                last_log_term: log_last_term(old_view.pers_log),
                last_log_idx: log_last_idx(old_view.pers_log),
            };
            lemma_view_pending_sends_upto_mem(&self.state, new_bk.hs_pids, self.state.volatile.spec_pending_sends_len(), true);
            lemma_view_pending_sends_upto_mem(&self.state, new_bk.hs_pids, self.state.volatile.spec_pending_sends_len(), false);
            assert(view_pending_hs_sends(&self.state, new_bk.hs_pids).subset_of(Set::empty().insert(vreq))) by {
                assert forall|m: AbsMsg| view_pending_hs_sends(&self.state, new_bk.hs_pids).contains(m) implies
                    Set::empty().insert(vreq).contains(m) by {
                    let j = choose|j: int| 0 <= j < self.state.volatile.spec_pending_sends_len() && {
                        let ps = #[trigger] self.state.volatile.spec_pending_sends()[j];
                        (ps.persist_id == 0 || new_bk.hs_pids.contains_key(ps.persist_id))
                            && view_net_msg(self.state.cfg.self_id, ps.to, ps.msg) == Some(m)
                    };
                    let ps = self.state.volatile.spec_pending_sends()[j];
                    assert(ps.msg == (NetMsg::VoteReq {
                        term: target_term,
                        last_log_term: old_st.persisted.log.spec_last_term(),
                        last_log_idx: old_st.persisted.log.spec_last_index(),
                        force_transfer,
                    }));
                    assert(m == vreq);
                }
            }
            assert(view_pending_wal_sends(&self.state, new_bk.hs_pids) =~= Set::<AbsMsg>::empty()) by {
                assert forall|m: AbsMsg| !view_pending_wal_sends(&self.state, new_bk.hs_pids).contains(m) by {
                    if view_pending_wal_sends(&self.state, new_bk.hs_pids).contains(m) {
                        let j = choose|j: int| 0 <= j < self.state.volatile.spec_pending_sends_len() && {
                            let ps = #[trigger] self.state.volatile.spec_pending_sends()[j];
                            ps.persist_id != 0 && !new_bk.hs_pids.contains_key(ps.persist_id)
                                && view_net_msg(self.state.cfg.self_id, ps.to, ps.msg) == Some(m)
                        };
                        let ps = self.state.volatile.spec_pending_sends()[j];
                        assert(ps.persist_id == old_pid);
                        assert(new_bk.hs_pids.contains_key(old_pid));
                    }
                }
            }
            let s_ = self.view_state();
            let label = UnanimeLabel::StartElection { next_term: target_term as nat };
            assert(unanime_action_holds(label, old_view, s_, self.consts(), Seq::empty()));
            record_zero_send_segment(
                self.glog.borrow_mut(),
                Entry::<UnanimeProto>::Tick,
                label,
                s_,
                Seq::empty(),
                seq![UnanimeMark::ExposeHardState(target_term as nat, id)],
            );
            lemma_sends_recorded_mono(self.cfg(), id, old_log, self.glog@@, self.sent@@);
            lemma_recvs_read_after_segment(
                self.cfg(),
                id,
                old_log,
                self.glog@@,
                Entry::<UnanimeProto>::Tick,
                self.recvd@@,
            );
            lemma_view_effects_pkts_empty(old_st.cfg.self_id, out.spec_effects());
        }
        out
    }

    /// **Wave 1 Entry Point 2 (`ProposeAndForward` — Rule P2 forward-before-leader-sync):**
    /// Appends a leader entry to `vol_log`, emits `PersistWalEntry` and concurrent peer
    /// `AppendReq`s WITHOUT advancing `match_index[self]`, records `ProposeAndForward`,
    /// and crosses all emitted wire packets through `emit_wire_sends`.
    #[allow(clippy::too_many_arguments)]
    #[verifier::spinoff_prover]
    pub fn propose(
        &mut self,
        client_id: ClientId,
        seq_no: SeqNo,
        key_hint: KeyId,
        payload_digest: u128,
        payload_bytes: u32,
        kind: EntryKind,
        now: ClockInterval,
    ) -> (out: StepEffects)
        requires
            old(self).node_inv(),
            matches!(kind, EntryKind::Data | EntryKind::NoOp),
            now.earliest <= now.latest,
            old(self).spec_state().volatile.spec_next_persist_id() < u64::MAX,
        ensures
            final(self).node_inv(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            grows(old(self).glog_seq(), final(self).glog_seq()),
            sent_gains(
                old(self).sent_seq(),
                final(self).sent_seq(),
                view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects()),
            ),
            grows(old(self).sent_seq(), final(self).sent_seq()),
            recvd_same(old(self).recvd_seq(), final(self).recvd_seq()),
            out.spec_wf(),
    {
        let ghost old_st = self.state;
        let ghost old_bk = self.book@@;
        let ghost old_view = self.view_state();
        let ghost old_log = self.glog@@;
        let ghost n = self.n@;
        let ghost voters = self.voters@;
        let ghost id = self.node_id();
        let ghost old_pid = self.state.volatile.next_persist_id;
        let old_wlen = self.state.volatile.vol_log.window_len();

        let mut out = StepEffects::new();
        handle_propose(
            &mut self.state,
            client_id,
            seq_no,
            key_hint,
            payload_digest,
            payload_bytes,
            kind,
            now,
            &mut out,
        );

        let new_wlen = self.state.volatile.vol_log.window_len();
        if new_wlen != old_wlen {
            proof {
                lemma_static_voters_props(voters, n);
                let old_len = old_st.volatile.vol_log.spec_len();
                let e = self.state.volatile.vol_log.spec_entries()[old_len];
                let new_bk = PersistBookState {
                    hs_reqs: old_bk.hs_reqs,
                    hs_pids: old_bk.hs_pids,
                    wal_pids: old_bk.wal_pids.insert(old_pid, (e.index as nat, e.term as nat)),
                };
                assert(book_step(old_bk, new_bk, self.state.volatile.next_persist_id));
                self.book.borrow_mut().update(new_bk, self.state.volatile.next_persist_id);
                assert forall|k: int| 0 <= k < old_st.volatile.spec_pending_sends_len() implies
                    old_st.volatile.spec_pending_sends()[k].persist_id != old_pid by {
                    reveal(pending_sends_wf);
                    let pid = old_st.volatile.spec_pending_sends()[k].persist_id;
                    assert(pid == 0 || old_bk.hs_pids.contains_key(pid) || old_bk.wal_pids.contains_key(pid));
                }
                assert forall|k: int| 0 <= k < self.state.volatile.spec_pending_sends_len() implies
                    old_st.volatile.spec_pending_sends().contains(#[trigger] self.state.volatile.spec_pending_sends()[k]) by {
                    assert(old_st.volatile.spec_pending_sends()[k] == self.state.volatile.spec_pending_sends()[k]);
                }
                lemma_pending_sends_wf_subset(&old_st, &self.state, old_bk, new_bk, n);

                lemma_view_match_index_eq(&old_st, &self.state, n);
                lemma_view_pending_sends_eq(&old_st, &self.state, old_bk.hs_pids, new_bk.hs_pids, true);
                lemma_view_pending_sends_eq(&old_st, &self.state, old_bk.hs_pids, new_bk.hs_pids, false);

                let pkts = view_effects_pkts(old_st.cfg.self_id, out.spec_effects());
                let sends = pkts_to_sends(pkts);
                let req = AbsMsg::AppendReq {
                    from: id,
                    term: old_view.vol_term,
                    prev_idx: old_view.vol_log.len(),
                    prev_term: log_last_term(old_view.vol_log),
                    idx: old_view.vol_log.len() + 1,
                    entry: view_entry_meta(e),
                    leader_commit: old_view.commit_index,
                };
                lemma_view_effects_pkts_from_mem(old_st.cfg.self_id, out.spec_effects(), 0);
                assert forall|k: int| 0 <= k < sends.len() implies ({
                    let (dst, m) = #[trigger] sends[k];
                    0 <= dst < n && msg_dst_matches(dst, m) && m == req && pkts[k].src == id
                }) by {
                    let p = pkts[k];
                    let i = choose|i: int| 0 <= i < out.spec_effects().len()
                        && view_effect_pkt(old_st.cfg.self_id, out.spec_effects()[i]) == Some(p);
                    match out.spec_effects()[i] {
                        Effect::NetSendData { to, msg } => {
                            assert(voters.spec_contains(to));
                            assert(1 <= to as int <= n);
                            assert(p.src == id && p.dst == (to - 1) as int && p.msg == req);
                        }
                        _ => { assert(false); }
                    }
                }
                let s_ = self.view_state();
                let label = UnanimeLabel::ProposeAndForward { entry: view_entry_meta(e) };
                assert(unanime_action_holds(
                    label,
                    old_view,
                    s_,
                    self.consts(),
                    Seq::new(sends.len(), |k: int| sends[k].1),
                ));
                record_action_segment(
                    self.glog.borrow_mut(),
                    Entry::<UnanimeProto>::Tick,
                    label,
                    s_,
                    sends,
                    seq![UnanimeMark::ExposeWal(e.index as nat)],
                    Seq::empty(),
                );
                lemma_sends_recorded_mono(self.cfg(), id, old_log, self.glog@@, self.sent@@);
                lemma_recvs_read_after_segment(
                    self.cfg(),
                    id,
                    old_log,
                    self.glog@@,
                    Entry::<UnanimeProto>::Tick,
                    self.recvd@@,
                );
                assert forall|k: int| 0 <= k < pkts.len() implies
                    UnanimeBridge.recorded(self.cfg(), id, self.glog@@, #[trigger] pkts[k]) by {
                    assert(AbsPkt { src: id, dst: sends[k].0, msg: sends[k].1 } == pkts[k]);
                }
            }
            self.emit_wire_sends(&out);
        } else {
            proof {
                lemma_view_effects_pkts_empty(old_st.cfg.self_id, out.spec_effects());
                lemma_grows_refl(self.glog@@);
                lemma_grows_refl(self.sent@@);
                assert(self.sent@@ + Seq::<AbsPkt>::empty() =~= self.sent@@);
            }
        }
        out
    }

    /// **Wave 1 Entry Point 3 (`LeaseGuardRead` — Mode A & Mode B linearizable local read):**
    /// Invokes concrete `machine::authorize_read` and records `LeaseGuardRead` whenever
    /// `ReadAuth::LocalImmediate` is returned (zero wire I/O).
    #[verifier::spinoff_prover]
    pub fn authorize_read(&mut self, key: KeyId, now: ClockInterval) -> (auth: ReadAuth)
        requires
            old(self).node_inv(),
        ensures
            final(self).node_inv(),
            final(self).spec_state() == old(self).spec_state(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            grows(old(self).glog_seq(), final(self).glog_seq()),
            sent_same(old(self).sent_seq(), final(self).sent_seq()),
            recvd_same(old(self).recvd_seq(), final(self).recvd_seq()),
            matches!(auth, ReadAuth::LocalImmediate { .. }) ==> exists|mode_b: bool|
                lease_read_allowed(
                    old(self).view_state(),
                    old(self).cluster_lease_delta(),
                    key as nat,
                    now.latest as nat,
                    mode_b,
                ),
    {
        let ghost old_log = self.glog@@;
        let ghost id = self.node_id();
        let auth = crate::machine::authorize_read(&self.state, key, now);
        proof {
            if matches!(auth, ReadAuth::LocalImmediate { .. }) {
                let s = self.view_state();
                let ci = self.state.volatile.commit_index as int;
                let mode_b = self.state.volatile.vol_log.spec_entries()[ci - 1].term
                    == self.state.volatile.staged_term;
                assert(lease_read_allowed(s, self.lease_delta@, key as nat, now.latest as nat, mode_b));
                let label = UnanimeLabel::LeaseGuardRead {
                    key: key as nat,
                    now: now.latest as nat,
                    mode_b,
                };
                assert(unanime_action_holds(label, s, s, self.consts(), Seq::empty()));
                record_zero_send_segment(
                    self.glog.borrow_mut(),
                    Entry::<UnanimeProto>::Tick,
                    label,
                    s,
                    Seq::empty(),
                    Seq::empty(),
                );
                lemma_sends_recorded_mono(self.cfg(), id, old_log, self.glog@@, self.sent@@);
                lemma_recvs_read_after_segment(
                    self.cfg(),
                    id,
                    old_log,
                    self.glog@@,
                    Entry::<UnanimeProto>::Tick,
                    self.recvd@@,
                );
            } else {
                lemma_grows_refl(self.glog@@);
            }
        }
        auth
    }

    /// **Wave 1 Entry Point 4 (`CrashAndRestart`):**
    /// Reconstructs volatile replica state purely from durable `PersistedState` via
    /// `crash_recover`, resets `PersistBook`, and records `CrashAndRestart` (zero wire I/O).
    #[verifier::spinoff_prover]
    pub fn crash_and_restart(&mut self, boot_now: ClockInterval)
        requires
            old(self).node_inv(),
        ensures
            final(self).node_inv(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            grows(old(self).glog_seq(), final(self).glog_seq()),
            sent_same(old(self).sent_seq(), final(self).sent_seq()),
            recvd_same(old(self).recvd_seq(), final(self).recvd_seq()),
    {
        let ghost old_view = self.view_state();
        let ghost old_log = self.glog@@;
        let ghost n = self.n@;
        let ghost voters = self.voters@;
        let ghost id = self.node_id();
        let cfg = self.state.cfg;
        let persisted = self.state.persisted;
        self.state = crash_recover(cfg, persisted, boot_now);

        proof {
            lemma_static_voters_props(voters, n);
            self.book.borrow_mut().reset(PersistBookState::empty());
            NodeSet::lemma_empty_set(n);
            assert forall|k: int| 0 <= k < MAX_PEERS as int implies self.state.volatile.pending_departed_commit[k] == 0u64 by {
                assert(self.state.volatile.spec_pending_departed_commit()[k] == self.state.volatile.pending_departed_commit[k]);
            }
            assert(view_match_index(&self.state, n) =~= Map::<int, nat>::empty()) by {
                lemma_view_match_index_upto_props(&self.state, n);
                assert forall|p: int| 0 <= p < n implies self.state.volatile.peers[p].match_index == 0u64 by {
                    assert(self.state.volatile.spec_peers()[p] == self.state.volatile.peers[p]);
                }
            }
            assert(view_pending_hs_sends(&self.state, self.book@@.hs_pids) == Set::<AbsMsg>::empty());
            assert(view_pending_wal_sends(&self.state, self.book@@.hs_pids) == Set::<AbsMsg>::empty());
            assert(pending_sends_wf(&self.state, self.book@@, n)) by { reveal(pending_sends_wf); }
            assert(!self.state.volatile.removal_latch);

            let s_ = self.view_state();
            assert(unanime_action_holds(UnanimeLabel::CrashAndRestart, old_view, s_, self.consts(), Seq::empty()));
            record_zero_send_segment(
                self.glog.borrow_mut(),
                Entry::<UnanimeProto>::Tick,
                UnanimeLabel::CrashAndRestart,
                s_,
                Seq::empty(),
                Seq::empty(),
            );
            lemma_sends_recorded_mono(self.cfg(), id, old_log, self.glog@@, self.sent@@);
            lemma_recvs_read_after_segment(
                self.cfg(),
                id,
                old_log,
                self.glog@@,
                Entry::<UnanimeProto>::Tick,
                self.recvd@@,
            );
        }
    }

    /// **Host takes a WAL write (`BeginFollowerWal`):**
    /// Calls `begin_wal_write` for a write that `vol_log` still holds, and records
    /// `BeginFollowerWal` if it replaces durable entries (zero wire I/O).
    #[verifier::spinoff_prover]
    pub fn begin_wal(&mut self, entry: EntryMeta)
        requires
            old(self).node_inv(),
            1 <= entry.index as int <= old(self).spec_state().volatile.spec_vol_log().spec_len(),
            old(self).spec_state().volatile.spec_vol_log().spec_entries()[entry.index as int - 1] == entry,
        ensures
            final(self).node_inv(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            grows(old(self).glog_seq(), final(self).glog_seq()),
            sent_same(old(self).sent_seq(), final(self).sent_seq()),
            recvd_same(old(self).recvd_seq(), final(self).recvd_seq()),
    {
        let ghost old_view = self.view_state();
        let ghost old_st = self.state;
        let ghost old_log = self.glog@@;
        let ghost n = self.n@;
        let ghost id = self.node_id();
        let ghost keep = entry.index as int - 1;
        let ghost replaces = keep < old_st.persisted.log.spec_len()
            && old_st.persisted.log.spec_entries()[keep].term != entry.term;
        begin_wal_write(&mut self.state, entry);

        proof {
            if replaces {
                let old_pers = old_st.persisted.log;
                let pers = self.state.persisted.log;
                assert(old_st.volatile.role != Role::Leader);
                assert(self.state.volatile == old_st.volatile);
                assert forall|j: int| 0 <= j < pers.spec_len() implies
                    #[trigger] pers.spec_entries()[j] == old_pers.spec_entries()[j] by {}
                lemma_view_match_index_eq(&old_st, &self.state, n);
                lemma_view_pending_sends_eq(&old_st, &self.state, self.book@@.hs_pids, self.book@@.hs_pids, true);
                lemma_view_pending_sends_eq(&old_st, &self.state, self.book@@.hs_pids, self.book@@.hs_pids, false);
                assert(pending_sends_wf(&self.state, self.book@@, n)) by { reveal(pending_sends_wf); }

                let s_ = self.view_state();
                assert(old_view.pers_log[keep] == LogWindow::spec_abs_entry(old_pers.spec_entries()[keep]));
                assert(old_view.vol_log[keep] == LogWindow::spec_abs_entry(entry));
                assert(s_ == AbsNodeState { pers_log: old_view.pers_log.take(keep), ..old_view });
                let label = UnanimeLabel::BeginFollowerWal { keep: keep as nat };
                assert(unanime_action_holds(label, old_view, s_, self.consts(), Seq::empty()));
                record_zero_send_segment(
                    self.glog.borrow_mut(),
                    Entry::<UnanimeProto>::Tick,
                    label,
                    s_,
                    Seq::empty(),
                    Seq::empty(),
                );
                lemma_sends_recorded_mono(self.cfg(), id, old_log, self.glog@@, self.sent@@);
                lemma_recvs_read_after_segment(
                    self.cfg(),
                    id,
                    old_log,
                    self.glog@@,
                    Entry::<UnanimeProto>::Tick,
                    self.recvd@@,
                );
            } else {
                assert(self.state == old_st);
                lemma_grows_refl(self.glog@@);
            }
        }
    }

    /// Proof helper for [`Self::tick_leader`]: CheckQuorum failure -> `CheckQuorumStepDown`.
    #[verifier::spinoff_prover]
    proof fn lemma_tick_leader_step_down(
        tracked &mut self,
        old_st: NodeState,
        old_view: AbsNodeState,
        out: &StepEffects,
    )
        requires
            old(self).node_wave1_wf(),
            old(self).glog_handle().start() == init_node_state(),
            old(self).glog_handle().consts() == old(self).consts(),
            fully_closed::<UnanimeProto>(old(self).glog_seq()),
            old(self).glog_handle().perm() is None,
            routed::<UnanimeProto>(old(self).glog_seq()),
            UnanimeProto::node_scope(old(self).cfg(), old(self).node_id(), old(self).glog_seq()),
            sends_recorded::<UnanimeProto, UnanimeBridge>(
                UnanimeBridge,
                old(self).cfg(),
                old(self).node_id(),
                old(self).glog_seq(),
                old(self).sent_seq(),
            ),
            recvs_read::<UnanimeProto, UnanimeBridge>(
                UnanimeBridge,
                old(self).cfg(),
                old(self).node_id(),
                old(self).glog_seq(),
                old(self).recvd_seq(),
            ),
            old_view == replay_from::<UnanimeProto>(init_node_state(), old(self).glog_seq()),
            old_view == view_node_state(&old_st, old(self).book_state(), old(self).cluster_n()),
            old_st.cfg == old(self).spec_state().cfg,
            old_st.persisted == old(self).spec_state().persisted,
            old_st.volatile.role == Role::Leader,
            old_st.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
            forall|k: int| 0 <= k < old_st.volatile.spec_pending_sends_len() ==>
                !old(self).book_state().wal_pids.contains_key(#[trigger] old_st.volatile.spec_pending_sends()[k].persist_id),
            old(self).spec_state().volatile.role == Role::Follower,
            old(self).spec_state().volatile.vol_log == old_st.persisted.log,
            old(self).spec_state().volatile.staged_term == old_st.volatile.staged_term,
            old(self).spec_state().volatile.staged_voted_for == old_st.volatile.staged_voted_for,
            old(self).spec_state().volatile.commit_index == old_st.volatile.commit_index,
            old(self).spec_state().volatile.spec_staged_leader_commit() == old_st.volatile.commit_index,
            old(self).spec_state().volatile.votes_granted == NodeSet::spec_empty(),
            old(self).spec_state().volatile.observed_max_clock == old_st.volatile.observed_max_clock,
            forall|k: int| 0 <= k < MAX_PEERS as int ==>
                old(self).spec_state().volatile.peers[k].match_index == old_st.volatile.peers[k].match_index,
            forall|k: int| 0 <= k < old(self).spec_state().volatile.spec_pending_sends_len() ==>
                old_st.volatile.spec_pending_sends().contains(old(self).spec_state().volatile.spec_pending_sends()[k]),
            out.spec_wf(),
            forall|k: int| 0 <= k < out.spec_effects().len() ==>
                (#[trigger] out.spec_effects()[k]) is PersistWalEntry
                || out.spec_effects()[k] is ApplyCommitted,
        ensures
            final(self).node_inv(),
            final(self).spec_state() == old(self).spec_state(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            final(self).sent_seq() == old(self).sent_seq(),
            final(self).recvd_seq() == old(self).recvd_seq(),
            grows(old(self).glog_seq(), final(self).glog_seq()),
            view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects()) == Seq::<AbsPkt>::empty(),
    {
        let n = self.n@;
        let id = self.node_id();
        let bk = self.book@@;
        let old_log = self.glog@@;
        lemma_view_match_index_eq(&old_st, &self.state, n);
        NodeSet::lemma_empty_set(n);
        lemma_view_pending_sends_subset(&old_st, &self.state, bk.hs_pids, bk.hs_pids, true);
        lemma_view_pending_sends_upto_mem(&self.state, bk.hs_pids, self.state.volatile.spec_pending_sends_len(), false);
        assert(view_pending_wal_sends(&self.state, bk.hs_pids) =~= Set::<AbsMsg>::empty()) by {
            assert forall|m: AbsMsg| !view_pending_wal_sends(&self.state, bk.hs_pids).contains(m) by {
                if view_pending_wal_sends(&self.state, bk.hs_pids).contains(m) {
                    let j = choose|j: int| 0 <= j < self.state.volatile.spec_pending_sends_len() && {
                        let ps = #[trigger] self.state.volatile.spec_pending_sends()[j];
                        ps.persist_id != 0 && !bk.hs_pids.contains_key(ps.persist_id)
                            && view_net_msg(self.state.cfg.self_id, ps.to, ps.msg) == Some(m)
                    };
                    let ps = self.state.volatile.spec_pending_sends()[j];
                    assert(old_st.volatile.spec_pending_sends().contains(ps));
                    let j0 = choose|j0: int| 0 <= j0 < old_st.volatile.spec_pending_sends_len()
                        && old_st.volatile.spec_pending_sends()[j0] == ps;
                    assert(!bk.wal_pids.contains_key(old_st.volatile.spec_pending_sends()[j0].persist_id));
                    reveal(pending_sends_wf);
                }
            }
        }
        let s_ = self.view_state();
        assert(unanime_action_holds(
            UnanimeLabel::CheckQuorumStepDown,
            old_view,
            s_,
            self.consts(),
            Seq::empty(),
        ));
        record_zero_send_segment(
            self.glog.borrow_mut(),
            Entry::<UnanimeProto>::Tick,
            UnanimeLabel::CheckQuorumStepDown,
            s_,
            Seq::empty(),
            Seq::empty(),
        );
        lemma_sends_recorded_mono(self.cfg(), id, old_log, self.glog@@, self.sent@@);
        lemma_recvs_read_after_segment(
            self.cfg(),
            id,
            old_log,
            self.glog@@,
            Entry::<UnanimeProto>::Tick,
            self.recvd@@,
        );
        lemma_view_effects_pkts_empty(old_st.cfg.self_id, out.spec_effects());
    }

    /// Proof helper for [`Self::tick_leader`]: Leader stays Leader -> optional `AdvanceCommit` + `ReplicateExisting`s.
    #[verifier::spinoff_prover]
    proof fn lemma_tick_leader_commit_and_rep(
        tracked &mut self,
        old_st: NodeState,
        old_view: AbsNodeState,
        now: ClockInterval,
        out: &StepEffects,
    )
        requires
            old(self).node_wave1_wf(),
            old(self).glog_handle().start() == init_node_state(),
            old(self).glog_handle().consts() == old(self).consts(),
            fully_closed::<UnanimeProto>(old(self).glog_seq()),
            old(self).glog_handle().perm() is None,
            routed::<UnanimeProto>(old(self).glog_seq()),
            UnanimeProto::node_scope(old(self).cfg(), old(self).node_id(), old(self).glog_seq()),
            sends_recorded::<UnanimeProto, UnanimeBridge>(
                UnanimeBridge,
                old(self).cfg(),
                old(self).node_id(),
                old(self).glog_seq(),
                old(self).sent_seq(),
            ),
            recvs_read::<UnanimeProto, UnanimeBridge>(
                UnanimeBridge,
                old(self).cfg(),
                old(self).node_id(),
                old(self).glog_seq(),
                old(self).recvd_seq(),
            ),
            old_view == replay_from::<UnanimeProto>(init_node_state(), old(self).glog_seq()),
            old_view == view_node_state(&old_st, old(self).book_state(), old(self).cluster_n()),
            old_st.cfg == old(self).spec_state().cfg,
            old_st.persisted == old(self).spec_state().persisted,
            old_st.volatile.role == Role::Leader,
            old_st.volatile.vol_log == old(self).spec_state().volatile.vol_log,
            old_st.volatile.staged_term == old(self).spec_state().volatile.staged_term,
            old_st.volatile.staged_voted_for == old(self).spec_state().volatile.staged_voted_for,
            old_st.volatile.spec_staged_leader_commit() == old(self).spec_state().volatile.spec_staged_leader_commit(),
            old_st.volatile.votes_granted == old(self).spec_state().volatile.votes_granted,
            old_st.volatile.observed_max_clock == old(self).spec_state().volatile.observed_max_clock,
            old_st.volatile.spec_pending_sends() == old(self).spec_state().volatile.spec_pending_sends(),
            old_st.volatile.spec_pending_sends_len() == old(self).spec_state().volatile.spec_pending_sends_len(),
            forall|k: int| 0 <= k < MAX_PEERS as int ==>
                old(self).spec_state().volatile.peers[k].match_index == old_st.volatile.peers[k].match_index,
            old(self).spec_state().volatile.role == Role::Leader,
            old(self).spec_state().volatile.commit_index >= old_st.volatile.commit_index,
            old(self).spec_state().volatile.commit_index > old_st.volatile.commit_index ==> ({
                let nc = old(self).spec_state().volatile.commit_index;
                let voters = old(self).cluster_voters();
                &&& 1 <= nc as int <= old_st.volatile.vol_log.spec_len()
                &&& old_st.volatile.vol_log.spec_entries()[nc as int - 1].term == old_st.volatile.staged_term
                &&& (exists|rep: NodeSet|
                    old_st.volatile.vol_log.spec_anchor().membership.spec_is_quorum(rep)
                    && (forall|pid: NodeId| #[trigger] rep.spec_contains(pid) ==>
                        voters.spec_contains(pid) && old_st.volatile.peers[(pid - 1) as int].match_index >= nc))
                &&& (forall|k: int| 0 <= k < old_st.volatile.vol_log.spec_len()
                    && old_st.volatile.vol_log.spec_entries()[k].term < old_st.volatile.staged_term ==>
                        (old_st.volatile.vol_log.spec_entries()[k].ts.latest as int) + (old_st.cfg.lease_delta as int) < now.earliest as int)
            }),
            out.spec_wf(),
            forall|k: int| 0 <= k < out.spec_effects().len() ==> match #[trigger] out.spec_effects()[k] {
                Effect::PersistWalEntry { .. } | Effect::ApplyCommitted { .. } => true,
                Effect::NetSendData { to, msg } =>
                    to != old_st.cfg.self_id
                    && old_st.volatile.vol_log.spec_anchor().membership.spec_all_members().spec_contains(to)
                    && match msg {
                        NetMsg::AppendReq { term, prev_idx, prev_term, prev_hash, entry: Some(e), leader_commit } =>
                            term == old_st.volatile.staged_term
                            && 1 <= e.index as int <= old_st.volatile.vol_log.spec_len()
                            && e == old_st.volatile.vol_log.spec_entries()[e.index as int - 1]
                            && prev_idx == (e.index - 1) as u64
                            && old_st.volatile.vol_log.spec_term_of(prev_idx) == Some(prev_term)
                            && old_st.volatile.vol_log.spec_hash_of(prev_idx) == Some(prev_hash)
                            && leader_commit == old(self).spec_state().volatile.commit_index,
                        _ => false,
                    },
                Effect::NetSendControl { to, msg } =>
                    to != old_st.cfg.self_id
                    && old_st.volatile.vol_log.spec_anchor().membership.spec_all_members().spec_contains(to)
                    && msg == (NetMsg::AppendReq {
                        term: old_st.volatile.staged_term,
                        prev_idx: old_st.volatile.vol_log.spec_last_index(),
                        prev_term: old_st.volatile.vol_log.spec_last_term(),
                        prev_hash: old_st.volatile.vol_log.spec_last_hash(),
                        entry: None,
                        leader_commit: old(self).spec_state().volatile.commit_index,
                    }),
                _ => false,
            },
        ensures
            final(self).node_inv(),
            final(self).spec_state() == old(self).spec_state(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            final(self).sent_seq() == old(self).sent_seq(),
            final(self).recvd_seq() == old(self).recvd_seq(),
            grows(old(self).glog_seq(), final(self).glog_seq()),
            forall|k: int| 0 <= k < view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects()).len() ==>
                UnanimeBridge.recorded(
                    final(self).cfg(),
                    final(self).node_id(),
                    final(self).glog_seq(),
                    #[trigger] view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects())[k],
                ),
    {
        let n = self.n@;
        let voters = self.voters@;
        let id = self.node_id();
        let bk = self.book@@;
        let old_log = self.glog@@;
        lemma_static_voters_props(voters, n);
        lemma_view_match_index_eq(&old_st, &self.state, n);
        lemma_view_pending_sends_eq(&old_st, &self.state, bk.hs_pids, bk.hs_pids, true);
        lemma_view_pending_sends_eq(&old_st, &self.state, bk.hs_pids, bk.hs_pids, false);
        let s_ = self.view_state();

        if self.state.volatile.commit_index > old_st.volatile.commit_index {
            let nc = self.state.volatile.commit_index;
            let rep = choose|rep: NodeSet|
                old_st.volatile.vol_log.spec_anchor().membership.spec_is_quorum(rep)
                && (forall|pid: NodeId| #[trigger] rep.spec_contains(pid) ==>
                    voters.spec_contains(pid) && old_st.volatile.peers[(pid - 1) as int].match_index >= nc);
            lemma_nodeset_quorum(voters, rep, n);
            let quorum = rep.spec_set(n);
            assert forall|p: int| quorum.contains(p) implies
                crate::reflex_spec::match_of(old_view.match_index, p) >= nc as nat by {
                lemma_view_match_of(&old_st, n, p);
                assert(rep.spec_contains((p + 1) as NodeId));
            }
            assert(prior_term_deferral_met(
                old_view.vol_log,
                old_view.vol_term,
                self.lease_delta@,
                now.earliest as nat,
            )) by {
                assert forall|j: int| 0 <= j < old_view.vol_log.len()
                    && old_view.vol_log[j].term < old_view.vol_term implies
                    old_view.vol_log[j].ts + self.lease_delta@ < now.earliest as nat by {
                    assert(old_st.volatile.vol_log.spec_entries()[j].ts.earliest
                        <= old_st.volatile.vol_log.spec_entries()[j].ts.latest);
                }
            }
            let label = UnanimeLabel::AdvanceCommit {
                new_commit: nc as nat,
                quorum,
                now: now.earliest as nat,
            };
            assert(unanime_action_holds(label, old_view, s_, self.consts(), Seq::empty()));
            record_zero_send_segment(
                self.glog.borrow_mut(),
                Entry::<UnanimeProto>::Tick,
                label,
                s_,
                Seq::empty(),
                Seq::empty(),
            );
            lemma_sends_recorded_mono(self.cfg(), id, old_log, self.glog@@, self.sent@@);
            lemma_recvs_read_after_segment(
                self.cfg(),
                id,
                old_log,
                self.glog@@,
                Entry::<UnanimeProto>::Tick,
                self.recvd@@,
            );
        } else {
            assert(s_ == old_view);
            lemma_grows_refl(self.glog@@);
        }

        let l_mid = self.glog@@;
        let pkts = view_effects_pkts(old_st.cfg.self_id, out.spec_effects());
        lemma_view_effects_pkts_from_mem(old_st.cfg.self_id, out.spec_effects(), 0);
        assert forall|k: int| 0 <= k < pkts.len() implies ({
            let p = #[trigger] pkts[k];
            &&& p.src == id
            &&& 0 <= p.dst < n
            &&& p.dst != id
            &&& match p.msg {
                AbsMsg::Heartbeat { from, term, prev_idx, prev_term, leader_commit } =>
                    from == id
                    && term == s_.vol_term
                    && prev_idx == s_.vol_log.len()
                    && prev_term == log_last_term(s_.vol_log)
                    && leader_commit == s_.commit_index,
                AbsMsg::AppendReq { from, term, prev_idx, prev_term, idx: e_idx, entry, leader_commit } =>
                    from == id
                    && term == s_.vol_term
                    && 1 <= e_idx <= s_.vol_log.len()
                    && prev_idx == (e_idx - 1) as nat
                    && prev_term == (if prev_idx == 0 { 0nat } else { s_.vol_log[(prev_idx - 1) as int].term })
                    && entry == s_.vol_log[(e_idx - 1) as int]
                    && leader_commit == s_.commit_index,
                _ => false,
            }
        }) by {
            let p = pkts[k];
            let i = choose|i: int| 0 <= i < out.spec_effects().len()
                && view_effect_pkt(old_st.cfg.self_id, out.spec_effects()[i]) == Some(p);
            match out.spec_effects()[i] {
                Effect::NetSendData { to, msg } => {
                    assert(voters.spec_contains(to));
                    assert(1 <= to as int <= n);
                    assert(p.src == id && p.dst == (to - 1) as int && p.dst != id);
                    match msg {
                        NetMsg::AppendReq { prev_idx, prev_term, entry: Some(_e), .. } => {
                            assert(old_st.volatile.vol_log.spec_term_of(prev_idx) == Some(prev_term));
                            if prev_idx == 0 {
                                assert(prev_term == 0);
                            } else {
                                assert(prev_term == old_st.volatile.vol_log.spec_entries()[prev_idx as int - 1].term);
                            }
                        }
                        _ => { assert(false); }
                    }
                }
                Effect::NetSendControl { to, msg } => {
                    assert(voters.spec_contains(to));
                    assert(1 <= to as int <= n);
                    assert(p.src == id && p.dst == (to - 1) as int && p.dst != id);
                }
                _ => { assert(false); }
            }
        }
        record_leader_replications_rec(self.glog.borrow_mut(), pkts, 0);
        lemma_grows_trans(old_log, l_mid, self.glog@@);
        lemma_sends_recorded_mono(self.cfg(), id, l_mid, self.glog@@, self.sent@@);
        lemma_recvs_read_after_segment(
            self.cfg(),
            id,
            l_mid,
            self.glog@@,
            Entry::<UnanimeProto>::Tick,
            self.recvd@@,
        );
    }

    /// **Wave 1 Entry Point 5 (`tick_leader` — `CheckQuorumStepDown` / `AdvanceCommit` / `ReplicateExisting`):**
    /// Runs `handle_tick` on a Leader, records either `CheckQuorumStepDown` (on CheckQuorum failure)
    /// or optional `AdvanceCommit` followed by per-packet `ReplicateExisting` segments, and crosses
    /// all outbound wire packets through `emit_wire_sends`.
    #[verifier::spinoff_prover]
    pub fn tick_leader(&mut self, now: ClockInterval, retry_jitter: u64) -> (out: StepEffects)
        requires
            old(self).node_inv(),
            old(self).spec_state().volatile.spec_role() == Role::Leader,
        ensures
            final(self).node_inv(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            grows(old(self).glog_seq(), final(self).glog_seq()),
            sent_gains(
                old(self).sent_seq(),
                final(self).sent_seq(),
                view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects()),
            ),
            grows(old(self).sent_seq(), final(self).sent_seq()),
            recvd_same(old(self).recvd_seq(), final(self).recvd_seq()),
            out.spec_wf(),
    {
        let ghost old_st = self.state;
        let ghost old_view = self.view_state();
        let ghost n = self.n@;
        let ghost voters = self.voters@;

        let mut out = StepEffects::new();
        proof {
            lemma_static_voters_props(voters, n);
            NodeSet::lemma_empty_bits();
        }
        handle_tick(&mut self.state, now, retry_jitter, &mut out);

        proof {
            lemma_pending_sends_wf_subset(&old_st, &self.state, self.book@@, self.book@@, n);
            if self.state.volatile.role == Role::Follower {
                self.lemma_tick_leader_step_down(old_st, old_view, &out);
            } else {
                self.lemma_tick_leader_commit_and_rep(old_st, old_view, now, &out);
            }
        }
        self.emit_wire_sends(&out);
        out
    }
}

// ===========================================================================
// 4d. Verified Wave 1 Exec Entry Points — Persistence Barriers (Batch 2a)
// ===========================================================================

/// Element characterization of `spec_wal_kept`.
pub proof fn lemma_spec_wal_kept_props(
    sends: Seq<PendingSend>,
    acked_id: PersistId,
    pers_term: Term,
)
    ensures
        forall|k: int| 0 <= k < spec_wal_kept(sends, acked_id, pers_term).len() ==> {
            let ps = #[trigger] spec_wal_kept(sends, acked_id, pers_term)[k];
            (sends.contains(ps) && ps.persist_id != acked_id)
            || exists|j: int| 0 <= j < sends.len() && {
                let orig = #[trigger] sends[j];
                orig.persist_id == acked_id
                && pers_term < orig.min_persisted_term
                && ps == PendingSend { persist_id: 0, ..orig }
            }
        },
        (forall|k: int| 0 <= k < sends.len() ==> (#[trigger] sends[k]).persist_id != acked_id) ==>
            spec_wal_kept(sends, acked_id, pers_term) == sends,
    decreases sends.len(),
{
    if sends.len() == 0 {
        assert(spec_wal_kept(sends, acked_id, pers_term) =~= sends);
    } else {
        let pre = sends.drop_last();
        lemma_spec_wal_kept_props(pre, acked_id, pers_term);
        let kept_pre = spec_wal_kept(pre, acked_id, pers_term);
        let kept = spec_wal_kept(sends, acked_id, pers_term);
        let last = sends.last();
        assert forall|k: int| 0 <= k < kept.len() implies ({
            let ps = #[trigger] kept[k];
            (sends.contains(ps) && ps.persist_id != acked_id)
            || exists|j: int| 0 <= j < sends.len() && {
                let orig = #[trigger] sends[j];
                orig.persist_id == acked_id
                && pers_term < orig.min_persisted_term
                && ps == PendingSend { persist_id: 0, ..orig }
            }
        }) by {
            if k < kept_pre.len() {
                let ps = kept_pre[k];
                assert(kept[k] == ps);
                if pre.contains(ps) && ps.persist_id != acked_id {
                    let j = choose|j: int| 0 <= j < pre.len() && pre[j] == ps;
                    assert(sends[j] == ps);
                } else {
                    let j = choose|j: int| 0 <= j < pre.len() && {
                        let orig = #[trigger] pre[j];
                        orig.persist_id == acked_id
                        && pers_term < orig.min_persisted_term
                        && ps == PendingSend { persist_id: 0, ..orig }
                    };
                    assert(sends[j] == pre[j]);
                }
            } else {
                let ps = kept[k];
                if last.persist_id == acked_id {
                    assert(pers_term < last.min_persisted_term);
                    let j = sends.len() - 1;
                    assert(sends[j] == last);
                } else {
                    assert(ps == last);
                    assert(sends[sends.len() - 1] == last);
                }
            }
        }
        if forall|k: int| 0 <= k < sends.len() ==> (#[trigger] sends[k]).persist_id != acked_id {
            assert forall|k: int| 0 <= k < pre.len() implies (#[trigger] pre[k]).persist_id != acked_id by {
                assert(pre[k] == sends[k]);
            }
            assert(kept_pre == pre);
            assert(last == sends[sends.len() - 1]);
            assert(last.persist_id != acked_id);
            assert(kept =~= sends);
        }
    }
}

/// Element characterization of `spec_drop_sends_exact`.
pub proof fn lemma_spec_drop_sends_exact_props(
    sends: Seq<PendingSend>,
    stale_id: PersistId,
)
    ensures
        forall|k: int| 0 <= k < spec_drop_sends_exact(sends, stale_id).len() ==> {
            let ps = #[trigger] spec_drop_sends_exact(sends, stale_id)[k];
            sends.contains(ps) && ps.persist_id != stale_id
        },
        forall|k: int| 0 <= k < sends.len() && (#[trigger] sends[k]).persist_id != stale_id ==>
            spec_drop_sends_exact(sends, stale_id).contains(sends[k]),
    decreases sends.len(),
{
    if sends.len() > 0 {
        let pre = sends.drop_last();
        lemma_spec_drop_sends_exact_props(pre, stale_id);
        let res_pre = spec_drop_sends_exact(pre, stale_id);
        let res = spec_drop_sends_exact(sends, stale_id);
        let last = sends.last();
        assert forall|k: int| 0 <= k < res.len() implies ({
            let ps = #[trigger] res[k];
            sends.contains(ps) && ps.persist_id != stale_id
        }) by {
            if k < res_pre.len() {
                let ps = res_pre[k];
                assert(res[k] == ps);
                let j = choose|j: int| 0 <= j < pre.len() && pre[j] == ps;
                assert(sends[j] == ps);
            } else {
                assert(res[k] == last && last.persist_id != stale_id);
                assert(sends[sends.len() - 1] == last);
            }
        }
        assert forall|k: int| 0 <= k < sends.len() && (#[trigger] sends[k]).persist_id != stale_id implies
            res.contains(sends[k]) by {
            if k < pre.len() {
                assert(pre[k] == sends[k]);
                assert(res_pre.contains(pre[k]));
                let j = choose|j: int| 0 <= j < res_pre.len() && res_pre[j] == pre[k];
                assert(res[j] == res_pre[j]);
            } else {
                assert(sends[k] == last);
                assert(res[res.len() - 1] == last);
            }
        }
    }
}

/// Pure helper proving `hs_flush_valid` and wire-send routing for `PersistAck(HardState)`.
#[verifier::spinoff_prover]
proof fn lemma_hs_flush_valid(
    old_st: &NodeState,
    new_st: &NodeState,
    bk: PersistBookState,
    n: int,
    voters: NodeSet,
    persist_id: PersistId,
    term: Term,
    voted_for: NodeId,
    promote_c: bool,
    out: &StepEffects,
)
    requires
        1 <= n <= 7,
        1 <= old_st.cfg.self_id as int <= n,
        voters.spec_bits() == spec_static_voters_bits(n),
        old_st.cfg == new_st.cfg,
        old_st.persisted.log.spec_wf(),
        old_st.persisted.log.spec_wave1_clean(),
        old_st.persisted.log.spec_anchor().membership == spec_static_membership(voters),
        old_st.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        pending_sends_wf(old_st, bk, n),
        book_ok(bk),
        bk.hs_pids.contains_key(persist_id) ==> bk.hs_pids[persist_id] == (term as nat, view_opt_node(voted_for)),
        !bk.wal_pids.contains_key(persist_id),
        voted_for == 0 || (1 <= voted_for as int <= n),
        old_st.persisted.term == old_st.volatile.staged_term && old_st.persisted.voted_for != 0 ==>
            old_st.persisted.voted_for == old_st.volatile.staged_voted_for,
        new_st.persisted.term == (if term > old_st.persisted.term { term } else { old_st.persisted.term }),
        new_st.persisted.voted_for == (if term > old_st.persisted.term {
            voted_for
        } else if term == old_st.persisted.term && old_st.persisted.voted_for == 0 && voted_for != 0 {
            voted_for
        } else {
            old_st.persisted.voted_for
        }),
        new_st.volatile.staged_term == old_st.volatile.staged_term,
        new_st.persisted.term == new_st.volatile.staged_term && new_st.persisted.voted_for != 0 ==>
            new_st.persisted.voted_for == old_st.volatile.staged_voted_for,
        out.spec_wf(),
        forall|k: int| 0 <= k < out.spec_effects().len() ==> {
            let eff = #[trigger] out.spec_effects()[k];
            eff is PersistWalEntry
            || (exists|j: int| 0 <= j < old_st.volatile.spec_pending_sends_len() && {
                let ps = #[trigger] old_st.volatile.spec_pending_sends()[j];
                (ps.persist_id == persist_id || ps.persist_id == 0)
                && new_st.persisted.term >= ps.min_persisted_term
                && eff == spec_pending_send_effect(ps)
            })
            || (promote_c && match eff {
                Effect::NetSendControl { to, msg: m } =>
                    to != old_st.cfg.self_id
                    && old_st.persisted.log.spec_anchor().membership.spec_all_members().spec_contains(to)
                    && m == (NetMsg::AppendReq {
                        term: old_st.volatile.staged_term,
                        prev_idx: old_st.persisted.log.spec_last_index(),
                        prev_term: old_st.persisted.log.spec_last_term(),
                        prev_hash: old_st.persisted.log.spec_last_hash(),
                        entry: None,
                        leader_commit: old_st.volatile.commit_index,
                    }),
                _ => false,
            })
        },
    ensures
        ({
            let id = (old_st.cfg.self_id - 1) as int;
            let pkts = view_effects_pkts(old_st.cfg.self_id, out.spec_effects());
            let sends = pkts_to_sends(pkts);
            let msg_seq = Seq::new(sends.len(), |k: int| sends[k].1);
            let old_v = view_node_state(old_st, bk, n);
            let new_v = view_node_state(new_st, bk, n);
            &&& (forall|k: int| 0 <= k < sends.len() ==> {
                let (dst, m) = #[trigger] sends[k];
                0 <= dst < n && msg_dst_matches(dst, m) && pkts[k].src == id
            })
            &&& hs_flush_valid(id, old_v.pending_hs_sends, old_v, new_v, promote_c, msg_seq)
        }),
{
    reveal(pending_sends_wf);
    reveal(hs_flush_valid);
    lemma_static_voters_props(voters, n);
    let id = (old_st.cfg.self_id - 1) as int;
    let new_pt = new_st.persisted.term;
    let new_pv = new_st.persisted.voted_for;
    let pkts = view_effects_pkts(old_st.cfg.self_id, out.spec_effects());
    let sends = pkts_to_sends(pkts);
    let msg_seq = Seq::new(sends.len(), |k: int| sends[k].1);
    let old_v = view_node_state(old_st, bk, n);
    let new_v = view_node_state(new_st, bk, n);
    lemma_view_effects_pkts_from_mem(old_st.cfg.self_id, out.spec_effects(), 0);
    lemma_view_pending_sends_upto_mem(old_st, bk.hs_pids, old_st.volatile.spec_pending_sends_len(), true);

    assert forall|k: int| 0 <= k < sends.len() implies ({
        let (dst, m) = #[trigger] sends[k];
        0 <= dst < n && msg_dst_matches(dst, m) && pkts[k].src == id
    }) by {
        let p = pkts[k];
        let i = choose|i: int| 0 <= i < out.spec_effects().len()
            && view_effect_pkt(old_st.cfg.self_id, out.spec_effects()[i]) == Some(p);
        let eff = out.spec_effects()[i];
        if exists|j: int| 0 <= j < old_st.volatile.spec_pending_sends_len() && {
            let ps = #[trigger] old_st.volatile.spec_pending_sends()[j];
            (ps.persist_id == persist_id || ps.persist_id == 0)
            && new_pt >= ps.min_persisted_term
            && eff == spec_pending_send_effect(ps)
        } {
            let j = choose|j: int| 0 <= j < old_st.volatile.spec_pending_sends_len() && {
                let ps = #[trigger] old_st.volatile.spec_pending_sends()[j];
                (ps.persist_id == persist_id || ps.persist_id == 0)
                && new_pt >= ps.min_persisted_term
                && eff == spec_pending_send_effect(ps)
            };
            let ps = old_st.volatile.spec_pending_sends()[j];
            assert(1 <= ps.to as int <= n);
            assert(p.dst == (ps.to - 1) as int && p.src == id);
        } else {
            assert(promote_c);
            match eff {
                Effect::NetSendControl { to, .. } => {
                    assert(voters.spec_contains(to));
                    assert(1 <= to as int <= n);
                }
                _ => { assert(false); }
            }
        }
    }

    assert forall|k: int| 0 <= k < msg_seq.len() implies ({
        let m = #[trigger] msg_seq[k];
        if promote_c && m is Heartbeat {
            m == AbsMsg::Heartbeat {
                from: id,
                term: new_v.vol_term,
                prev_idx: old_v.pers_log.len(),
                prev_term: log_last_term(old_v.pers_log),
                leader_commit: old_v.commit_index,
            }
        } else {
            &&& old_v.pending_hs_sends.contains(m)
            &&& crate::reflex_spec::msg_src(m) == id
            &&& new_v.pers_term >= msg_term(m)
            &&& match m {
                AbsMsg::VoteReq { from, term: mt, .. } =>
                    from == id && (new_v.pers_term > mt || new_v.pers_voted_for == id),
                AbsMsg::VoteResp { from, to, term: mt, granted } =>
                    from == id && (granted ==> (new_v.pers_term > mt || new_v.pers_voted_for == to)),
                AbsMsg::AppendResp { from, .. } => from == id,
                AbsMsg::AppendReject { from, .. } => from == id,
                _ => false,
            }
        }
    }) by {
        let p = pkts[k];
        assert(msg_seq[k] == p.msg);
        let i = choose|i: int| 0 <= i < out.spec_effects().len()
            && view_effect_pkt(old_st.cfg.self_id, out.spec_effects()[i]) == Some(p);
        let eff = out.spec_effects()[i];
        if exists|j: int| 0 <= j < old_st.volatile.spec_pending_sends_len() && {
            let ps = #[trigger] old_st.volatile.spec_pending_sends()[j];
            (ps.persist_id == persist_id || ps.persist_id == 0)
            && new_pt >= ps.min_persisted_term
            && eff == spec_pending_send_effect(ps)
        } {
            let j = choose|j: int| 0 <= j < old_st.volatile.spec_pending_sends_len() && {
                let ps = #[trigger] old_st.volatile.spec_pending_sends()[j];
                (ps.persist_id == persist_id || ps.persist_id == 0)
                && new_pt >= ps.min_persisted_term
                && eff == spec_pending_send_effect(ps)
            };
            let ps = old_st.volatile.spec_pending_sends()[j];
            assert(!bk.wal_pids.contains_key(ps.persist_id));
            assert(ps.persist_id == 0 || bk.hs_pids.contains_key(ps.persist_id));
            assert(old_v.pending_hs_sends.contains(p.msg));
            match ps.msg {
                NetMsg::VoteReq { term: mt, .. } => {
                    assert(ps.persist_id == persist_id);
                    assert(bk.hs_pids[persist_id] == (mt as nat, id));
                    assert(term == mt && voted_for == old_st.cfg.self_id);
                    if new_pt == mt {
                        assert(new_pv == old_st.cfg.self_id);
                    }
                }
                NetMsg::VoteResp { term: mt, granted, .. } => {
                    if granted {
                        assert(ps.persist_id == persist_id);
                        assert(bk.hs_pids[persist_id] == (mt as nat, (ps.to - 1) as int));
                        assert(term == mt && voted_for == ps.to);
                        if new_pt == mt {
                            assert(new_pv == ps.to);
                        }
                    }
                }
                _ => {}
            }
        } else {
            assert(promote_c);
            assert(p.msg is Heartbeat);
        }
    }
}

/// Reusable helper: records a Leader `AdvanceCommit` segment when `commit_index` advanced.
#[verifier::spinoff_prover]
proof fn lemma_record_advance_commit(
    tracked glog: &mut GLog<UnanimeProto>,
    st_after: &NodeState,
    bk: PersistBookState,
    n: int,
    voters: NodeSet,
    lease_delta: nat,
    old_commit: crate::types::LogIndex,
    now: ClockInterval,
)
    requires
        1 <= n <= 7,
        1 <= st_after.cfg.self_id as int <= n,
        voters.spec_bits() == spec_static_voters_bits(n),
        st_after.cfg.lease_delta as nat == lease_delta,
        st_after.volatile.vol_log.spec_wf(),
        st_after.volatile.vol_log.spec_wave1_clean(),
        st_after.volatile.vol_log.spec_anchor().membership == spec_static_membership(voters),
        st_after.volatile.role == Role::Leader,
        st_after.persisted.term == st_after.volatile.staged_term,
        forall|j: int| 0 <= j < st_after.volatile.vol_log.spec_len() ==>
            st_after.volatile.vol_log.spec_entries()[j].ts.earliest <= st_after.volatile.vol_log.spec_entries()[j].ts.latest,
        st_after.volatile.commit_index > old_commit,
        ({
            let nc = st_after.volatile.commit_index;
            &&& 1 <= nc as int <= st_after.volatile.vol_log.spec_len()
            &&& st_after.volatile.vol_log.spec_entries()[nc as int - 1].term == st_after.volatile.staged_term
            &&& (exists|rep: NodeSet|
                st_after.volatile.vol_log.spec_anchor().membership.spec_is_quorum(rep)
                && (forall|pid: NodeId| #[trigger] rep.spec_contains(pid) ==>
                    voters.spec_contains(pid) && st_after.volatile.peers[(pid - 1) as int].match_index >= nc))
            &&& (forall|k: int| 0 <= k < st_after.volatile.vol_log.spec_len()
                && st_after.volatile.vol_log.spec_entries()[k].term < st_after.volatile.staged_term ==>
                    (st_after.volatile.vol_log.spec_entries()[k].ts.latest as int) + (st_after.cfg.lease_delta as int) < now.earliest as int)
        }),
        fully_closed::<UnanimeProto>(old(glog)@),
        old(glog).perm() is None,
        old(glog).start() == init_node_state(),
        old(glog).consts() == (UnanimeConsts { id: (st_after.cfg.self_id - 1) as int, n, lease_delta }),
        routed::<UnanimeProto>(old(glog)@),
        UnanimeProto::node_scope(UnanimeCfg { n, lease_delta }, (st_after.cfg.self_id - 1) as int, old(glog)@),
        replay_from::<UnanimeProto>(init_node_state(), old(glog)@) == (AbsNodeState {
            commit_index: old_commit as nat,
            ..view_node_state(st_after, bk, n)
        }),
    ensures
        fully_closed::<UnanimeProto>(final(glog)@),
        final(glog).perm() is None,
        final(glog).start() == init_node_state(),
        final(glog).consts() == old(glog).consts(),
        routed::<UnanimeProto>(final(glog)@),
        replay_from::<UnanimeProto>(init_node_state(), final(glog)@) == view_node_state(st_after, bk, n),
        grows(old(glog)@, final(glog)@),
        UnanimeProto::node_scope(UnanimeCfg { n, lease_delta }, (st_after.cfg.self_id - 1) as int, final(glog)@),
        forall|p: AbsPkt|
            #[trigger] UnanimeBridge.recorded(UnanimeCfg { n, lease_delta }, (st_after.cfg.self_id - 1) as int, old(glog)@, p)
                ==> UnanimeBridge.recorded(UnanimeCfg { n, lease_delta }, (st_after.cfg.self_id - 1) as int, final(glog)@, p),
        forall|q: int| old(glog)@.len() <= q < final(glog)@.len() ==> !UnanimeBridge.is_rcv(#[trigger] final(glog)@[q]),
{
    let s_ = view_node_state(st_after, bk, n);
    let s_pre = AbsNodeState { commit_index: old_commit as nat, ..s_ };
    let nc = st_after.volatile.commit_index;
    let rep = choose|rep: NodeSet|
        st_after.volatile.vol_log.spec_anchor().membership.spec_is_quorum(rep)
        && (forall|pid: NodeId| #[trigger] rep.spec_contains(pid) ==>
            voters.spec_contains(pid) && st_after.volatile.peers[(pid - 1) as int].match_index >= nc);
    lemma_nodeset_quorum(voters, rep, n);
    let quorum = rep.spec_set(n);
    assert forall|p: int| quorum.contains(p) implies
        crate::reflex_spec::match_of(s_pre.match_index, p) >= nc as nat by {
        lemma_view_match_of(st_after, n, p);
        assert(rep.spec_contains((p + 1) as NodeId));
    }
    assert(prior_term_deferral_met(s_pre.vol_log, s_pre.vol_term, lease_delta, now.earliest as nat)) by {
        assert forall|j: int| 0 <= j < s_pre.vol_log.len() && s_pre.vol_log[j].term < s_pre.vol_term implies
            s_pre.vol_log[j].ts + lease_delta < now.earliest as nat by {
            assert(st_after.volatile.vol_log.spec_entries()[j].ts.earliest
                <= st_after.volatile.vol_log.spec_entries()[j].ts.latest);
        }
    }
    let label = UnanimeLabel::AdvanceCommit {
        new_commit: nc as nat,
        quorum,
        now: now.earliest as nat,
    };
    assert(unanime_action_holds(label, s_pre, s_, glog.consts(), Seq::empty()));
    record_zero_send_segment(
        glog,
        Entry::<UnanimeProto>::Tick,
        label,
        s_,
        Seq::empty(),
        Seq::empty(),
    );
}

/// Single-element promotion helper for [`lemma_persist_wal_pending_sends_wf`].
proof fn lemma_pending_send_item_wal_promoted(
    orig: PendingSend,
    ps: PendingSend,
    self_id: NodeId,
    staged_term: Term,
    staged_voted_for: NodeId,
    bk: PersistBookState,
    n: int,
)
    requires
        pending_send_item_wf(orig, self_id, staged_term, staged_voted_for, bk, n),
        book_ok(bk),
        orig.persist_id != 0,
        !bk.hs_pids.contains_key(orig.persist_id),
        ps == (PendingSend { persist_id: 0, ..orig }),
    ensures
        pending_send_item_wf(ps, self_id, staged_term, staged_voted_for, bk, n),
{
    assert(bk.wal_pids.contains_key(orig.persist_id));
    assert(!bk.wal_pids.contains_key(0u64));
}

/// Pure helper proving `pending_sends_wf` preservation across `PersistAck(Wal)`.
#[verifier::spinoff_prover]
proof fn lemma_persist_wal_pending_sends_wf(
    old_st: &NodeState,
    new_st: &NodeState,
    bk: PersistBookState,
    n: int,
    persist_id: PersistId,
    stale: bool,
)
    requires
        pending_sends_wf(old_st, bk, n),
        book_ok(bk),
        persist_id != 0,
        !bk.hs_pids.contains_key(persist_id),
        old_st.cfg.self_id == new_st.cfg.self_id,
        old_st.volatile.staged_term == new_st.volatile.staged_term,
        old_st.volatile.staged_voted_for == new_st.volatile.staged_voted_for,
        old_st.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        new_st.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        stale ==> new_st.volatile.spec_pending_sends() == spec_drop_sends_exact(
            old_st.volatile.spec_pending_sends(),
            persist_id,
        ),
        !stale ==> new_st.volatile.spec_pending_sends() == spec_wal_kept(
            old_st.volatile.spec_pending_sends(),
            persist_id,
            old_st.persisted.term,
        ),
    ensures
        pending_sends_wf(new_st, bk, n),
        old_st.volatile.role != Role::Follower && (forall|k: int| 0 <= k < old_st.volatile.spec_pending_sends_len() ==>
            !bk.wal_pids.contains_key(#[trigger] old_st.volatile.spec_pending_sends()[k].persist_id)) ==>
            (forall|k: int| 0 <= k < new_st.volatile.spec_pending_sends_len() ==>
                !bk.wal_pids.contains_key(#[trigger] new_st.volatile.spec_pending_sends()[k].persist_id)),
{
    reveal(pending_sends_wf);
    if stale {
        lemma_spec_drop_sends_exact_props(old_st.volatile.spec_pending_sends(), persist_id);
    } else {
        lemma_spec_wal_kept_props(old_st.volatile.spec_pending_sends(), persist_id, old_st.persisted.term);
    }
    assert forall|k: int| 0 <= k < new_st.volatile.spec_pending_sends_len() implies
        pending_send_item_wf(
            #[trigger] new_st.volatile.spec_pending_sends()[k],
            new_st.cfg.self_id,
            new_st.volatile.staged_term,
            new_st.volatile.staged_voted_for,
            bk,
            n,
        ) by {
        let ps = new_st.volatile.spec_pending_sends()[k];
        if old_st.volatile.spec_pending_sends().contains(ps) {
            let j = choose|j: int| 0 <= j < old_st.volatile.spec_pending_sends().len()
                && old_st.volatile.spec_pending_sends()[j] == ps;
            assert(0 <= j < old_st.volatile.spec_pending_sends_len());
            assert(old_st.volatile.spec_pending_sends()[j] == ps);
        } else {
            assert(!stale);
            let j = choose|j: int| 0 <= j < old_st.volatile.spec_pending_sends_len() && {
                let orig = #[trigger] old_st.volatile.spec_pending_sends()[j];
                orig.persist_id == persist_id
                && old_st.persisted.term < orig.min_persisted_term
                && ps == (PendingSend { persist_id: 0, ..orig })
            };
            let orig = old_st.volatile.spec_pending_sends()[j];
            lemma_pending_send_item_wal_promoted(
                orig,
                ps,
                old_st.cfg.self_id,
                old_st.volatile.staged_term,
                old_st.volatile.staged_voted_for,
                bk,
                n,
            );
        }
    }
    if old_st.volatile.role != Role::Follower && (forall|k: int| 0 <= k < old_st.volatile.spec_pending_sends_len() ==>
        !bk.wal_pids.contains_key(#[trigger] old_st.volatile.spec_pending_sends()[k].persist_id))
    {
        assert forall|k: int| 0 <= k < new_st.volatile.spec_pending_sends_len() implies
            !bk.wal_pids.contains_key(#[trigger] new_st.volatile.spec_pending_sends()[k].persist_id) by {
            let ps = new_st.volatile.spec_pending_sends()[k];
            if old_st.volatile.spec_pending_sends().contains(ps) {
                let j = choose|j: int| 0 <= j < old_st.volatile.spec_pending_sends().len()
                    && old_st.volatile.spec_pending_sends()[j] == ps;
                assert(0 <= j < old_st.volatile.spec_pending_sends_len());
                assert(old_st.volatile.spec_pending_sends()[j] == ps);
            } else {
                assert(ps.persist_id == 0);
            }
        }
    }
}

/// Pure helper proving `wal_flush_valid`, `pending_hs_sends` promotion, and `pending_wal_sends` subset
/// for Follower `PersistAck(Wal)`.
#[verifier::spinoff_prover]
proof fn lemma_wal_follower_flush_valid(
    old_st: &NodeState,
    new_st: &NodeState,
    bk: PersistBookState,
    n: int,
    persist_id: PersistId,
    durable_index: crate::types::LogIndex,
    durable_term: Term,
    out: &StepEffects,
)
    requires
        1 <= n <= 7,
        1 <= old_st.cfg.self_id as int <= n,
        old_st.cfg == new_st.cfg,
        old_st.persisted.term == new_st.persisted.term,
        old_st.volatile.staged_term == new_st.volatile.staged_term,
        old_st.volatile.vol_log == new_st.volatile.vol_log,
        old_st.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        new_st.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
        pending_sends_wf(old_st, bk, n),
        book_ok(bk),
        persist_id != 0,
        !bk.hs_pids.contains_key(persist_id),
        bk.wal_pids.contains_key(persist_id) ==> bk.wal_pids[persist_id] == (durable_index as nat, durable_term as nat),
        1 <= durable_index as int <= old_st.volatile.vol_log.spec_len(),
        new_st.persisted.log.spec_abs_log() == follower_wal_pers_log(
            old_st.persisted.log.spec_abs_log(),
            old_st.volatile.vol_log.spec_abs_log(),
            durable_index as nat,
        ),
        new_st.volatile.spec_pending_sends() == spec_wal_kept(
            old_st.volatile.spec_pending_sends(),
            persist_id,
            old_st.persisted.term,
        ),
        out.spec_wf(),
        forall|k: int| 0 <= k < out.spec_effects().len() ==> {
            let eff = #[trigger] out.spec_effects()[k];
            eff is ApplyCommitted
            || exists|j: int| 0 <= j < old_st.volatile.spec_pending_sends_len() && {
                let ps = #[trigger] old_st.volatile.spec_pending_sends()[j];
                ps.persist_id == persist_id
                && old_st.persisted.term >= ps.min_persisted_term
                && eff == spec_pending_send_effect(ps)
            }
        },
    ensures
        ({
            let id = (old_st.cfg.self_id - 1) as int;
            let pkts = view_effects_pkts(old_st.cfg.self_id, out.spec_effects());
            let sends = pkts_to_sends(pkts);
            let msg_seq = Seq::new(sends.len(), |k: int| sends[k].1);
            let old_v = view_node_state(old_st, bk, n);
            let new_v = view_node_state(new_st, bk, n);
            &&& new_v.pending_wal_sends.subset_of(old_v.pending_wal_sends)
            &&& (forall|m: AbsMsg| #[trigger] new_v.pending_hs_sends.contains(m) ==>
                old_v.pending_hs_sends.contains(m)
                || (old_v.pending_wal_sends.contains(m) && wal_msg_durable(id, new_v, m)))
            &&& (forall|k: int| 0 <= k < sends.len() ==> {
                let (dst, m) = #[trigger] sends[k];
                0 <= dst < n && msg_dst_matches(dst, m) && pkts[k].src == id
            })
            &&& wal_flush_valid(id, old_v.pending_wal_sends, new_v, msg_seq)
        }),
{
    reveal(pending_sends_wf);
    let id = (old_st.cfg.self_id - 1) as int;
    let old_v = view_node_state(old_st, bk, n);
    let new_v = view_node_state(new_st, bk, n);
    lemma_follower_wal_pers_log_basic(old_v.pers_log, old_v.vol_log, durable_index as nat);
    lemma_spec_wal_kept_props(old_st.volatile.spec_pending_sends(), persist_id, old_st.persisted.term);
    lemma_view_pending_sends_upto_mem(old_st, bk.hs_pids, old_st.volatile.spec_pending_sends_len(), true);
    lemma_view_pending_sends_upto_mem(old_st, bk.hs_pids, old_st.volatile.spec_pending_sends_len(), false);
    lemma_view_pending_sends_upto_mem(new_st, bk.hs_pids, new_st.volatile.spec_pending_sends_len(), true);
    lemma_view_pending_sends_upto_mem(new_st, bk.hs_pids, new_st.volatile.spec_pending_sends_len(), false);

    assert(new_v.pending_wal_sends.subset_of(old_v.pending_wal_sends)) by {
        assert forall|m: AbsMsg| new_v.pending_wal_sends.contains(m) implies
            old_v.pending_wal_sends.contains(m) by {
            let j = choose|j: int| 0 <= j < new_st.volatile.spec_pending_sends_len() && {
                let ps = #[trigger] new_st.volatile.spec_pending_sends()[j];
                ps.persist_id != 0 && !bk.hs_pids.contains_key(ps.persist_id)
                    && view_net_msg(new_st.cfg.self_id, ps.to, ps.msg) == Some(m)
            };
            let ps = new_st.volatile.spec_pending_sends()[j];
            assert(old_st.volatile.spec_pending_sends().contains(ps));
            let j0 = choose|j0: int| 0 <= j0 < old_st.volatile.spec_pending_sends_len()
                && old_st.volatile.spec_pending_sends()[j0] == ps;
            assert(old_st.volatile.spec_pending_sends()[j0] == ps);
        }
    }
    assert forall|m: AbsMsg| #[trigger] new_v.pending_hs_sends.contains(m) implies
        old_v.pending_hs_sends.contains(m)
        || (old_v.pending_wal_sends.contains(m) && wal_msg_durable(id, new_v, m)) by {
        let j = choose|j: int| 0 <= j < new_st.volatile.spec_pending_sends_len() && {
            let ps = #[trigger] new_st.volatile.spec_pending_sends()[j];
            (ps.persist_id == 0 || bk.hs_pids.contains_key(ps.persist_id))
                && view_net_msg(new_st.cfg.self_id, ps.to, ps.msg) == Some(m)
        };
        let ps = new_st.volatile.spec_pending_sends()[j];
        if old_st.volatile.spec_pending_sends().contains(ps) {
            let j0 = choose|j0: int| 0 <= j0 < old_st.volatile.spec_pending_sends_len()
                && old_st.volatile.spec_pending_sends()[j0] == ps;
            assert(old_st.volatile.spec_pending_sends()[j0] == ps);
        } else {
            let j0 = choose|j0: int| 0 <= j0 < old_st.volatile.spec_pending_sends_len() && {
                let orig = #[trigger] old_st.volatile.spec_pending_sends()[j0];
                orig.persist_id == persist_id
                && old_st.persisted.term < orig.min_persisted_term
                && ps == PendingSend { persist_id: 0, ..orig }
            };
            let orig = old_st.volatile.spec_pending_sends()[j0];
            assert(bk.wal_pids.contains_key(orig.persist_id));
            assert(old_v.pending_wal_sends.contains(m));
            assert(wal_msg_durable(id, new_v, m)) by {
                reveal(wal_msg_durable);
                assert(logs_agree_upto(new_v.pers_log, new_v.vol_log, durable_index as nat));
            }
        }
    }

    let pkts = view_effects_pkts(old_st.cfg.self_id, out.spec_effects());
    let sends = pkts_to_sends(pkts);
    let msg_seq = Seq::new(sends.len(), |k: int| sends[k].1);
    lemma_view_effects_pkts_from_mem(old_st.cfg.self_id, out.spec_effects(), 0);
    assert forall|k: int| 0 <= k < sends.len() implies ({
        let (dst, m) = #[trigger] sends[k];
        0 <= dst < n && msg_dst_matches(dst, m) && pkts[k].src == id
            && old_v.pending_wal_sends.contains(m)
            && wal_msg_durable(id, new_v, m)
            && new_v.pers_term >= msg_term(m)
    }) by {
        let p = pkts[k];
        let i = choose|i: int| 0 <= i < out.spec_effects().len()
            && view_effect_pkt(old_st.cfg.self_id, out.spec_effects()[i]) == Some(p);
        let eff = out.spec_effects()[i];
        let j = choose|j: int| 0 <= j < old_st.volatile.spec_pending_sends_len() && {
            let ps = #[trigger] old_st.volatile.spec_pending_sends()[j];
            ps.persist_id == persist_id
            && old_st.persisted.term >= ps.min_persisted_term
            && eff == spec_pending_send_effect(ps)
        };
        let ps = old_st.volatile.spec_pending_sends()[j];
        assert(bk.wal_pids.contains_key(ps.persist_id));
        assert(1 <= ps.to as int <= n);
        assert(p.dst == (ps.to - 1) as int && p.src == id);
        assert(old_v.pending_wal_sends.contains(p.msg));
        assert(wal_msg_durable(id, new_v, p.msg)) by {
            reveal(wal_msg_durable);
            assert(logs_agree_upto(new_v.pers_log, new_v.vol_log, durable_index as nat));
        }
    }
    assert(wal_flush_valid(id, old_v.pending_wal_sends, new_v, msg_seq)) by {
        reveal(wal_flush_valid);
        assert forall|k: int| 0 <= k < msg_seq.len() implies ({
            let m = #[trigger] msg_seq[k];
            old_v.pending_wal_sends.contains(m)
            && wal_msg_durable(id, new_v, m)
            && new_v.pers_term >= msg_term(m)
        }) by {
            assert(msg_seq[k] == sends[k].1);
        }
    }
}

impl VerifiedKernelNode {
    /// Proof helper for [`Self::persist_hardstate`]: proves `hs_flush_valid`, `node_wave1_wf`,
    /// and records `UnanimeLabel::PersistHardState` with `ConfirmHardState` mark.
    #[verifier::spinoff_prover]
    proof fn lemma_persist_hardstate_proof(
        tracked &mut self,
        old_st: NodeState,
        old_view: AbsNodeState,
        persist_id: PersistId,
        term: Term,
        voted_for: NodeId,
        out: &StepEffects,
    )
        requires
            old(self).glog_handle().start() == init_node_state(),
            old(self).glog_handle().consts() == old(self).consts(),
            fully_closed::<UnanimeProto>(old(self).glog_seq()),
            old(self).glog_handle().perm() is None,
            routed::<UnanimeProto>(old(self).glog_seq()),
            UnanimeProto::node_scope(old(self).cfg(), old(self).node_id(), old(self).glog_seq()),
            sends_recorded::<UnanimeProto, UnanimeBridge>(
                UnanimeBridge,
                old(self).cfg(),
                old(self).node_id(),
                old(self).glog_seq(),
                old(self).sent_seq(),
            ),
            recvs_read::<UnanimeProto, UnanimeBridge>(
                UnanimeBridge,
                old(self).cfg(),
                old(self).node_id(),
                old(self).glog_seq(),
                old(self).recvd_seq(),
            ),
            old_view == replay_from::<UnanimeProto>(init_node_state(), old(self).glog_seq()),
            old_view == view_node_state(&old_st, old(self).book_state(), old(self).cluster_n()),
            1 <= old(self).cluster_n() <= 7,
            1 <= old_st.cfg.self_id as int <= old(self).cluster_n(),
            old_st.cfg == old(self).spec_state().cfg,
            old_st.cfg.clock_mode == ClockMode::BoundedUncertainty,
            old_st.cfg.lease_delta as nat == old(self).cluster_lease_delta(),
            old(self).cluster_voters().spec_bits() == spec_static_voters_bits(old(self).cluster_n()),
            old_st.persisted.log.spec_wf(),
            old_st.persisted.log.spec_wave1_clean(),
            old_st.volatile.vol_log.spec_wf(),
            old_st.volatile.vol_log.spec_wave1_clean(),
            old_st.volatile.vol_log.spec_anchor() == old_st.persisted.log.spec_anchor(),
            old_st.persisted.log.spec_anchor().membership == spec_static_membership(old(self).cluster_voters()),
            old_st.persisted.log.spec_anchor().dedup_ring.spec_wf(),
            old_st.volatile.role != Role::RecoveringHead,
            old_st.volatile.role != Role::PreCandidate,
            old_st.volatile.halted is None,
            !old_st.volatile.removal_latch,
            old_st.volatile.end_lease_proposed_term == 0,
            old_st.volatile.end_lease_committed_term == 0,
            old_st.volatile.ctrl_query.target_index == 0,
            old_st.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
            old_st.volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
            1 <= old_st.volatile.next_persist_id,
            old_st.persisted.term <= old_st.volatile.staged_term,
            old_st.persisted.term == old_st.volatile.staged_term && old_st.persisted.voted_for != 0 ==>
                old_st.persisted.voted_for == old_st.volatile.staged_voted_for,
            old_st.volatile.commit_index <= MAX_LOG_WINDOW as u64,
            old_st.volatile.role == Role::Leader ==> (
                old_st.persisted.term == old_st.volatile.staged_term
                && old_st.persisted.log.spec_len() <= old_st.volatile.vol_log.spec_len()
                && (forall|j: int| 0 <= j < old_st.persisted.log.spec_len() ==>
                    old_st.persisted.log.spec_entries()[j] == old_st.volatile.vol_log.spec_entries()[j])
                && old_st.volatile.peers[(old_st.cfg.self_id - 1) as int].match_index == old_st.persisted.log.spec_last_index()
                && old_st.volatile.spec_pending_wal_writes_len() == 0
            ),
            old_st.volatile.role != Role::Follower ==> (
                forall|k: int| 0 <= k < old_st.volatile.spec_pending_sends_len() ==>
                    !old(self).book_state().wal_pids.contains_key(#[trigger] old_st.volatile.spec_pending_sends()[k].persist_id)
            ),
            forall|k: int| 0 <= k < old_st.volatile.spec_pending_wal_writes_len() ==> {
                let pw = #[trigger] old_st.volatile.spec_pending_wal_writes()[k];
                pw.entry.index <= MAX_LOG_WINDOW as u64
                && 1 <= pw.persist_id < old_st.volatile.next_persist_id
                && old(self).book_state().wal_pids.contains_key(pw.persist_id)
                && old(self).book_state().wal_pids[pw.persist_id] == (pw.entry.index as nat, pw.entry.term as nat)
            },
            forall|j: int| 0 <= j < old_st.persisted.log.spec_len() && j < old_st.volatile.vol_log.spec_len()
                && old_st.persisted.log.spec_entries()[j].term == old_st.volatile.vol_log.spec_entries()[j].term
                ==> old_st.persisted.log.spec_entries()[j].entry_hash == old_st.volatile.vol_log.spec_entries()[j].entry_hash,
            forall|j: int| 0 <= j < old_st.persisted.log.spec_len() ==>
                old_st.persisted.log.spec_entries()[j].ts.earliest <= old_st.persisted.log.spec_entries()[j].ts.latest,
            forall|j: int| 0 <= j < old_st.volatile.vol_log.spec_len() ==>
                old_st.volatile.vol_log.spec_entries()[j].ts.earliest <= old_st.volatile.vol_log.spec_entries()[j].ts.latest,
            book_ok(old(self).book_state()),
            forall|t: nat, v: int| old(self).book_state().hs_reqs.contains((t, v)) ==> t <= old_st.volatile.staged_term as nat,
            forall|v: int| old(self).book_state().hs_reqs.contains((old_st.volatile.staged_term as nat, v)) && v != -1 ==>
                v == view_opt_node(old_st.volatile.staged_voted_for),
            forall|p: PersistId| old(self).book_state().hs_pids.contains_key(p) ==>
                p < old_st.volatile.next_persist_id && old(self).book_state().hs_pids[p].0 <= old_st.volatile.staged_term as nat,
            forall|p: PersistId| old(self).book_state().wal_pids.contains_key(p) ==> p < old_st.volatile.next_persist_id,
            pending_sends_wf(&old_st, old(self).book_state(), old(self).cluster_n()),
            old(self).book_state().hs_reqs.contains((term as nat, view_opt_node(voted_for))),
            old(self).book_state().hs_pids.contains_key(persist_id) ==>
                old(self).book_state().hs_pids[persist_id] == (term as nat, view_opt_node(voted_for)),
            !old(self).book_state().wal_pids.contains_key(persist_id),
            voted_for == 0 || (1 <= voted_for as int <= old(self).cluster_n()),
            old(self).spec_state().persisted.log == old_st.persisted.log,
            old(self).spec_state().volatile.vol_log.spec_wave1_clean(),
            old(self).spec_state().volatile.vol_log.spec_anchor() == old_st.volatile.vol_log.spec_anchor(),
            old(self).spec_state().volatile.role != Role::RecoveringHead,
            old(self).spec_state().volatile.role != Role::PreCandidate,
            old(self).spec_state().volatile.staged_term == old_st.volatile.staged_term,
            old(self).spec_state().volatile.staged_voted_for == old_st.volatile.staged_voted_for,
            old(self).spec_state().volatile.votes_granted == old_st.volatile.votes_granted,
            old(self).spec_state().volatile.commit_index == old_st.volatile.commit_index,
            old(self).spec_state().volatile.halted == old_st.volatile.halted,
            old(self).spec_state().volatile.removal_latch == old_st.volatile.removal_latch,
            old(self).spec_state().volatile.end_lease_proposed_term == old_st.volatile.end_lease_proposed_term,
            old(self).spec_state().volatile.end_lease_committed_term == old_st.volatile.end_lease_committed_term,
            old(self).spec_state().volatile.next_persist_id == old_st.volatile.next_persist_id,
            old(self).spec_state().volatile.observed_max_clock == old_st.volatile.observed_max_clock,
            old(self).spec_state().volatile.ctrl_query == old_st.volatile.ctrl_query,
            old(self).spec_state().volatile.spec_notified_departures() == NodeSet::spec_empty(),
            forall|k: int| 0 <= k < MAX_PEERS as int ==> old(self).spec_state().volatile.pending_departed_commit[k] == 0u64,
            old(self).spec_state().volatile.dedup.spec_wf(),
            old(self).spec_state().volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
            old(self).spec_state().volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
            forall|k: int| 0 <= k < old(self).spec_state().volatile.spec_pending_sends_len() ==>
                old_st.volatile.spec_pending_sends().contains(old(self).spec_state().volatile.spec_pending_sends()[k]),
            forall|k: int| 0 <= k < old(self).spec_state().volatile.spec_pending_wal_writes_len() ==>
                old_st.volatile.spec_pending_wal_writes().contains(old(self).spec_state().volatile.spec_pending_wal_writes()[k]),
            out.spec_wf(),
            ({
                let new_pt = if term > old_st.persisted.term { term } else { old_st.persisted.term };
                let new_pv = if term > old_st.persisted.term {
                    voted_for
                } else if term == old_st.persisted.term && old_st.persisted.voted_for == 0 && voted_for != 0 {
                    voted_for
                } else {
                    old_st.persisted.voted_for
                };
                let promote = old_st.volatile.role == Role::Candidate
                    && new_pt == old_st.volatile.staged_term
                    && old_st.volatile.vol_log.spec_anchor().membership.spec_is_quorum(old_st.volatile.votes_granted);
                &&& old(self).spec_state().persisted.term == new_pt
                &&& old(self).spec_state().persisted.voted_for == new_pv
                &&& (!promote ==> (
                    old(self).spec_state().volatile.role == old_st.volatile.role
                    && old(self).spec_state().volatile.vol_log == old_st.volatile.vol_log
                    && old(self).spec_state().volatile.spec_staged_leader_commit() == old_st.volatile.spec_staged_leader_commit()
                    && (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                        old(self).spec_state().volatile.peers[k].match_index == old_st.volatile.peers[k].match_index)
                    && (forall|k: int| 0 <= k < out.spec_effects().len() ==> {
                        let eff = #[trigger] out.spec_effects()[k];
                        eff is PersistWalEntry
                        || exists|j: int| 0 <= j < old_st.volatile.spec_pending_sends_len() && {
                            let ps = #[trigger] old_st.volatile.spec_pending_sends()[j];
                            (ps.persist_id == persist_id || ps.persist_id == 0)
                            && new_pt >= ps.min_persisted_term
                            && eff == spec_pending_send_effect(ps)
                        }
                    })
                ))
                &&& (promote ==> (
                    old(self).spec_state().volatile.role == Role::Leader
                    && old(self).spec_state().volatile.vol_log == old_st.persisted.log
                    && old(self).spec_state().volatile.spec_staged_leader_commit() == old_st.volatile.commit_index
                    && old(self).spec_state().volatile.spec_pending_wal_writes_len() == 0
                    && (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                        old(self).spec_state().volatile.peers[k].match_index == (if k + 1 == old_st.cfg.self_id as int {
                            old_st.persisted.log.spec_last_index()
                        } else {
                            0u64
                        }))
                    && (forall|k: int| 0 <= k < out.spec_effects().len() ==> {
                        let eff = #[trigger] out.spec_effects()[k];
                        eff is PersistWalEntry
                        || (exists|j: int| 0 <= j < old_st.volatile.spec_pending_sends_len() && {
                            let ps = #[trigger] old_st.volatile.spec_pending_sends()[j];
                            (ps.persist_id == persist_id || ps.persist_id == 0)
                            && new_pt >= ps.min_persisted_term
                            && eff == spec_pending_send_effect(ps)
                        })
                        || match eff {
                            Effect::NetSendControl { to, msg: m } =>
                                to != old_st.cfg.self_id
                                && old_st.persisted.log.spec_anchor().membership.spec_all_members().spec_contains(to)
                                && m == (NetMsg::AppendReq {
                                    term: old_st.volatile.staged_term,
                                    prev_idx: old_st.persisted.log.spec_last_index(),
                                    prev_term: old_st.persisted.log.spec_last_term(),
                                    prev_hash: old_st.persisted.log.spec_last_hash(),
                                    entry: None,
                                    leader_commit: old_st.volatile.commit_index,
                                }),
                            _ => false,
                        }
                    })
                ))
            }),
        ensures
            final(self).node_inv(),
            final(self).spec_state() == old(self).spec_state(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            final(self).sent_seq() == old(self).sent_seq(),
            final(self).recvd_seq() == old(self).recvd_seq(),
            grows(old(self).glog_seq(), final(self).glog_seq()),
            forall|k: int| 0 <= k < view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects()).len() ==>
                UnanimeBridge.recorded(
                    final(self).cfg(),
                    final(self).node_id(),
                    final(self).glog_seq(),
                    #[trigger] view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects())[k],
                ),
    {
        let n = self.n@;
        let voters = self.voters@;
        let id = self.node_id();
        let bk = self.book@@;
        let old_log = self.glog@@;
        lemma_static_voters_props(voters, n);
        NodeSet::lemma_empty_bits();

        let new_pt = self.state.persisted.term;
        let new_pv = self.state.persisted.voted_for;
        assert(new_pt <= self.state.volatile.staged_term);
        assert(new_pt == self.state.volatile.staged_term && new_pv != 0 ==> new_pv == self.state.volatile.staged_voted_for) by {
            if new_pt == self.state.volatile.staged_term && new_pv != 0 {
                if term > old_st.persisted.term {
                    assert(view_opt_node(voted_for) != -1);
                    assert(view_opt_node(voted_for) == view_opt_node(self.state.volatile.staged_voted_for));
                } else if term == old_st.persisted.term && old_st.persisted.voted_for == 0 && voted_for != 0 {
                    assert(view_opt_node(voted_for) == view_opt_node(self.state.volatile.staged_voted_for));
                }
            }
        }

        old_st.volatile.votes_granted.lemma_static_quorum_iff(voters, n);
        let promote_c = old_st.volatile.role == Role::Candidate
            && new_pt == old_st.volatile.staged_term
            && old_st.volatile.vol_log.spec_anchor().membership.spec_is_quorum(old_st.volatile.votes_granted);
        let promote_a = old_view.role == AbsRole::Candidate
            && new_pt as nat == old_view.vol_term
            && is_quorum(old_view.votes_granted, n);
        assert(promote_c == promote_a);

        if promote_c {
            lemma_view_match_index_upto_props(&self.state, n);
            let exp_m = if old_view.pers_log.len() > 0 {
                Map::<int, nat>::empty().insert(id, old_view.pers_log.len())
            } else {
                Map::<int, nat>::empty()
            };
            assert(view_match_index(&self.state, n) =~= exp_m);
            lemma_view_pending_sends_upto_mem(&self.state, bk.hs_pids, self.state.volatile.spec_pending_sends_len(), false);
            assert(view_pending_wal_sends(&self.state, bk.hs_pids) =~= Set::<AbsMsg>::empty()) by {
                assert forall|m: AbsMsg| !view_pending_wal_sends(&self.state, bk.hs_pids).contains(m) by {
                    if view_pending_wal_sends(&self.state, bk.hs_pids).contains(m) {
                        let j = choose|j: int| 0 <= j < self.state.volatile.spec_pending_sends_len() && {
                            let ps = #[trigger] self.state.volatile.spec_pending_sends()[j];
                            ps.persist_id != 0 && !bk.hs_pids.contains_key(ps.persist_id)
                                && view_net_msg(self.state.cfg.self_id, ps.to, ps.msg) == Some(m)
                        };
                        let ps = self.state.volatile.spec_pending_sends()[j];
                        let j0 = choose|j0: int| 0 <= j0 < old_st.volatile.spec_pending_sends_len()
                            && old_st.volatile.spec_pending_sends()[j0] == ps;
                        assert(!bk.wal_pids.contains_key(old_st.volatile.spec_pending_sends()[j0].persist_id));
                        reveal(pending_sends_wf);
                    }
                }
            }
        } else {
            lemma_view_match_index_eq(&old_st, &self.state, n);
            lemma_view_pending_sends_subset(&old_st, &self.state, bk.hs_pids, bk.hs_pids, false);
        }
        lemma_view_pending_sends_subset(&old_st, &self.state, bk.hs_pids, bk.hs_pids, true);
        lemma_pending_sends_wf_subset(&old_st, &self.state, bk, bk, n);

        assert(self.node_wave1_wf()) by {
            assert(bk.hs_reqs.contains((term as nat, view_opt_node(voted_for))));
            assert(term <= old_st.volatile.staged_term);
            assert(self.state.persisted.term <= self.state.volatile.staged_term);
            if self.state.persisted.term == self.state.volatile.staged_term && self.state.persisted.voted_for != 0 {
                if term == self.state.volatile.staged_term && self.state.persisted.voted_for == voted_for {
                    assert(view_opt_node(voted_for) != -1);
                    assert(view_opt_node(voted_for) == view_opt_node(self.state.volatile.staged_voted_for));
                }
            }
            if promote_c {
                assert(self.state.volatile.vol_log == old_st.persisted.log);
                assert(self.state.persisted.log == old_st.persisted.log);
            } else if self.state.volatile.role == Role::Leader {
                if self.state.volatile.spec_pending_wal_writes_len() > 0 {
                    assert(old_st.volatile.spec_pending_wal_writes().contains(self.state.volatile.spec_pending_wal_writes()[0]));
                }
            }
            assert forall|k: int| 0 <= k < self.state.volatile.spec_pending_wal_writes_len() implies ({
                let pw = #[trigger] self.state.volatile.spec_pending_wal_writes()[k];
                pw.entry.index <= MAX_LOG_WINDOW as u64
                && 1 <= pw.persist_id < self.state.volatile.next_persist_id
                && bk.wal_pids.contains_key(pw.persist_id)
                && bk.wal_pids[pw.persist_id] == (pw.entry.index as nat, pw.entry.term as nat)
            }) by {
                let pw = self.state.volatile.spec_pending_wal_writes()[k];
                let j = choose|j: int| 0 <= j < old_st.volatile.spec_pending_wal_writes().len()
                    && old_st.volatile.spec_pending_wal_writes()[j] == pw;
                assert(0 <= j < old_st.volatile.spec_pending_wal_writes_len());
                assert(old_st.volatile.spec_pending_wal_writes()[j] == pw);
            }
            if self.state.volatile.role != Role::Follower {
                assert(old_st.volatile.role != Role::Follower);
                assert forall|k: int| 0 <= k < self.state.volatile.spec_pending_sends_len() implies
                    !bk.wal_pids.contains_key(#[trigger] self.state.volatile.spec_pending_sends()[k].persist_id) by {
                    let ps = self.state.volatile.spec_pending_sends()[k];
                    let j = choose|j: int| 0 <= j < old_st.volatile.spec_pending_sends().len()
                        && old_st.volatile.spec_pending_sends()[j] == ps;
                    assert(0 <= j < old_st.volatile.spec_pending_sends_len());
                    assert(old_st.volatile.spec_pending_sends()[j] == ps);
                }
            }
        }

        lemma_hs_flush_valid(&old_st, &self.state, bk, n, voters, persist_id, term, voted_for, promote_c, out);
        let s_ = self.view_state();
        let pkts = view_effects_pkts(old_st.cfg.self_id, out.spec_effects());
        let sends = pkts_to_sends(pkts);
        let msg_seq = Seq::new(sends.len(), |k: int| sends[k].1);
        let label = UnanimeLabel::PersistHardState {
            term: term as nat,
            voted_for: view_opt_node(voted_for),
        };
        assert(unanime_action_holds(label, old_view, s_, self.consts(), msg_seq));
        record_action_segment(
            self.glog.borrow_mut(),
            Entry::<UnanimeProto>::Tick,
            label,
            s_,
            sends,
            seq![UnanimeMark::ConfirmHardState(term as nat, view_opt_node(voted_for))],
            Seq::empty(),
        );
        lemma_sends_recorded_mono(self.cfg(), id, old_log, self.glog@@, self.sent@@);
        lemma_recvs_read_after_segment(
            self.cfg(),
            id,
            old_log,
            self.glog@@,
            Entry::<UnanimeProto>::Tick,
            self.recvd@@,
        );
        assert forall|k: int| 0 <= k < pkts.len() implies
            UnanimeBridge.recorded(self.cfg(), id, self.glog@@, #[trigger] pkts[k]) by {
            assert(AbsPkt { src: id, dst: sends[k].0, msg: sends[k].1 } == pkts[k]);
        }
    }

    /// **Wave 1 Entry Point 6 (`PersistHardState` — Rule P1 barrier completion):**
    /// Completes superblock `PersistAck(HardState)`, updates durable `(pers_term, pers_voted_for)`,
    /// releases held Rule P1 sends (and promotes Candidate -> Leader with initial Heartbeats if
    /// quorum is met), records `PersistHardState`, and crosses all emitted wire sends.
    #[verifier::spinoff_prover]
    pub fn persist_hardstate(
        &mut self,
        persist_id: PersistId,
        term: Term,
        voted_for: NodeId,
        now: ClockInterval,
    ) -> (out: StepEffects)
        requires
            old(self).node_inv(),
            old(self).book_state().hs_reqs.contains((term as nat, view_opt_node(voted_for))),
            old(self).book_state().hs_pids.contains_key(persist_id) ==>
                old(self).book_state().hs_pids[persist_id] == (term as nat, view_opt_node(voted_for)),
            !old(self).book_state().wal_pids.contains_key(persist_id),
            voted_for == 0 || (1 <= voted_for as int <= old(self).cluster_n()),
        ensures
            final(self).node_inv(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            grows(old(self).glog_seq(), final(self).glog_seq()),
            sent_gains(
                old(self).sent_seq(),
                final(self).sent_seq(),
                view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects()),
            ),
            grows(old(self).sent_seq(), final(self).sent_seq()),
            recvd_same(old(self).recvd_seq(), final(self).recvd_seq()),
            out.spec_wf(),
    {
        let ghost old_st = self.state;
        let ghost old_view = self.view_state();
        let ghost n = self.n@;
        let ghost voters = self.voters@;

        let mut out = StepEffects::new();
        proof {
            lemma_static_voters_props(voters, n);
            NodeSet::lemma_empty_bits();
        }
        handle_persist_ack_hardstate(
            &mut self.state,
            persist_id,
            term,
            voted_for,
            now,
            &mut out,
        );
        proof {
            self.lemma_persist_hardstate_proof(old_st, old_view, persist_id, term, voted_for, &out);
        }
        self.emit_wire_sends(&out);
        out
    }

    /// Proof helper for [`Self::persist_wal`]: stale WAL ack (`DropStaleWal`, P1-4).
    #[verifier::spinoff_prover]
    proof fn lemma_persist_wal_stale(
        tracked &mut self,
        old_st: NodeState,
        old_view: AbsNodeState,
        persist_id: PersistId,
        out: &StepEffects,
    )
        requires
            old(self).glog_handle().start() == init_node_state(),
            old(self).glog_handle().consts() == old(self).consts(),
            fully_closed::<UnanimeProto>(old(self).glog_seq()),
            old(self).glog_handle().perm() is None,
            routed::<UnanimeProto>(old(self).glog_seq()),
            UnanimeProto::node_scope(old(self).cfg(), old(self).node_id(), old(self).glog_seq()),
            sends_recorded::<UnanimeProto, UnanimeBridge>(
                UnanimeBridge,
                old(self).cfg(),
                old(self).node_id(),
                old(self).glog_seq(),
                old(self).sent_seq(),
            ),
            recvs_read::<UnanimeProto, UnanimeBridge>(
                UnanimeBridge,
                old(self).cfg(),
                old(self).node_id(),
                old(self).glog_seq(),
                old(self).recvd_seq(),
            ),
            old_view == replay_from::<UnanimeProto>(init_node_state(), old(self).glog_seq()),
            old_view == view_node_state(&old_st, old(self).book_state(), old(self).cluster_n()),
            persist_id != 0,
            !old(self).book_state().hs_pids.contains_key(persist_id),
            1 <= old(self).cluster_n() <= 7,
            1 <= old_st.cfg.self_id as int <= old(self).cluster_n(),
            old_st.cfg == old(self).spec_state().cfg,
            old_st.persisted == old(self).spec_state().persisted,
            old_st.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
            old(self).spec_state().volatile.spec_same_except_pending_sends(old_st.volatile),
            old(self).spec_state().volatile.spec_pending_sends() == spec_drop_sends_exact(
                old_st.volatile.spec_pending_sends(),
                persist_id,
            ),
            old(self).spec_state().volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
            old(self).node_wave1_wf(),
            out.spec_wf(),
            out.spec_effects() == Seq::<Effect>::empty(),
        ensures
            final(self).node_inv(),
            final(self).spec_state() == old(self).spec_state(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            final(self).sent_seq() == old(self).sent_seq(),
            final(self).recvd_seq() == old(self).recvd_seq(),
            grows(old(self).glog_seq(), final(self).glog_seq()),
            view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects()) == Seq::<AbsPkt>::empty(),
    {
        let n = self.n@;
        let id = self.node_id();
        let bk = self.book@@;
        let old_log = self.glog@@;
        lemma_spec_drop_sends_exact_props(old_st.volatile.spec_pending_sends(), persist_id);
        lemma_view_match_index_eq(&old_st, &self.state, n);
        lemma_view_pending_sends_subset(&old_st, &self.state, bk.hs_pids, bk.hs_pids, false);
        lemma_view_pending_sends_upto_mem(&old_st, bk.hs_pids, old_st.volatile.spec_pending_sends_len(), true);
        lemma_view_pending_sends_upto_mem(&self.state, bk.hs_pids, self.state.volatile.spec_pending_sends_len(), true);
        assert(view_pending_hs_sends(&self.state, bk.hs_pids) =~= view_pending_hs_sends(&old_st, bk.hs_pids)) by {
            assert forall|m: AbsMsg| view_pending_hs_sends(&self.state, bk.hs_pids).contains(m)
                <==> view_pending_hs_sends(&old_st, bk.hs_pids).contains(m) by {
                if view_pending_hs_sends(&self.state, bk.hs_pids).contains(m) {
                    let j = choose|j: int| 0 <= j < self.state.volatile.spec_pending_sends_len() && {
                        let ps = #[trigger] self.state.volatile.spec_pending_sends()[j];
                        (ps.persist_id == 0 || bk.hs_pids.contains_key(ps.persist_id))
                            && view_net_msg(self.state.cfg.self_id, ps.to, ps.msg) == Some(m)
                    };
                    let ps = self.state.volatile.spec_pending_sends()[j];
                    assert(old_st.volatile.spec_pending_sends().contains(ps));
                    let j0 = choose|j0: int| 0 <= j0 < old_st.volatile.spec_pending_sends_len()
                        && old_st.volatile.spec_pending_sends()[j0] == ps;
                    assert(old_st.volatile.spec_pending_sends()[j0] == ps);
                }
                if view_pending_hs_sends(&old_st, bk.hs_pids).contains(m) {
                    let j0 = choose|j0: int| 0 <= j0 < old_st.volatile.spec_pending_sends_len() && {
                        let ps = #[trigger] old_st.volatile.spec_pending_sends()[j0];
                        (ps.persist_id == 0 || bk.hs_pids.contains_key(ps.persist_id))
                            && view_net_msg(old_st.cfg.self_id, ps.to, ps.msg) == Some(m)
                    };
                    let ps = old_st.volatile.spec_pending_sends()[j0];
                    assert(ps.persist_id != persist_id);
                    assert(self.state.volatile.spec_pending_sends().contains(ps));
                    let j = choose|j: int| 0 <= j < self.state.volatile.spec_pending_sends_len()
                        && self.state.volatile.spec_pending_sends()[j] == ps;
                    assert(self.state.volatile.spec_pending_sends()[j] == ps);
                }
            }
        }
        let s_ = self.view_state();
        assert(unanime_action_holds(UnanimeLabel::DropStaleWal, old_view, s_, self.consts(), Seq::empty()));
        record_zero_send_segment(
            self.glog.borrow_mut(),
            Entry::<UnanimeProto>::Tick,
            UnanimeLabel::DropStaleWal,
            s_,
            Seq::empty(),
            Seq::empty(),
        );
        lemma_sends_recorded_mono(self.cfg(), id, old_log, self.glog@@, self.sent@@);
        lemma_recvs_read_after_segment(
            self.cfg(),
            id,
            old_log,
            self.glog@@,
            Entry::<UnanimeProto>::Tick,
            self.recvd@@,
        );
        lemma_view_effects_pkts_empty(old_st.cfg.self_id, out.spec_effects());
    }

    /// Proof helper for [`Self::persist_wal`]: Leader WAL completion -> optional `PersistLeaderWal`
    /// + optional `AdvanceCommit` (zero wire sends).
    #[verifier::spinoff_prover]
    proof fn lemma_persist_wal_leader(
        tracked &mut self,
        old_st: NodeState,
        old_view: AbsNodeState,
        persist_id: PersistId,
        durable_index: crate::types::LogIndex,
        now: ClockInterval,
        out: &StepEffects,
    )
        requires
            old(self).node_wave1_wf(),
            old(self).glog_handle().start() == init_node_state(),
            old(self).glog_handle().consts() == old(self).consts(),
            fully_closed::<UnanimeProto>(old(self).glog_seq()),
            old(self).glog_handle().perm() is None,
            routed::<UnanimeProto>(old(self).glog_seq()),
            UnanimeProto::node_scope(old(self).cfg(), old(self).node_id(), old(self).glog_seq()),
            sends_recorded::<UnanimeProto, UnanimeBridge>(
                UnanimeBridge,
                old(self).cfg(),
                old(self).node_id(),
                old(self).glog_seq(),
                old(self).sent_seq(),
            ),
            recvs_read::<UnanimeProto, UnanimeBridge>(
                UnanimeBridge,
                old(self).cfg(),
                old(self).node_id(),
                old(self).glog_seq(),
                old(self).recvd_seq(),
            ),
            old_view == replay_from::<UnanimeProto>(init_node_state(), old(self).glog_seq()),
            old_view == view_node_state(&old_st, old(self).book_state(), old(self).cluster_n()),
            persist_id != 0,
            !old(self).book_state().hs_pids.contains_key(persist_id),
            1 <= durable_index as int <= old_st.volatile.vol_log.spec_len(),
            old_st.cfg == old(self).spec_state().cfg,
            old_st.persisted.term == old(self).spec_state().persisted.term,
            old_st.persisted.voted_for == old(self).spec_state().persisted.voted_for,
            old_st.persisted.log.spec_wf(),
            old_st.persisted.log.spec_wave1_clean(),
            old_st.volatile.vol_log.spec_wf(),
            old_st.volatile.vol_log.spec_wave1_clean(),
            old_st.volatile.role == Role::Leader,
            old_st.persisted.term == old_st.volatile.staged_term,
            old_st.persisted.log.spec_len() <= old_st.volatile.vol_log.spec_len(),
            forall|j: int| 0 <= j < old_st.persisted.log.spec_len() ==>
                old_st.persisted.log.spec_entries()[j] == old_st.volatile.vol_log.spec_entries()[j],
            old_st.volatile.peers[(old_st.cfg.self_id - 1) as int].match_index == old_st.persisted.log.spec_last_index(),
            old_st.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
            forall|k: int| 0 <= k < old_st.volatile.spec_pending_sends_len() ==>
                old_st.volatile.spec_pending_sends()[k].persist_id != persist_id,
            old(self).spec_state().persisted.log.spec_abs_log() == follower_wal_pers_log(
                old_st.persisted.log.spec_abs_log(),
                old_st.volatile.vol_log.spec_abs_log(),
                durable_index as nat,
            ),
            old(self).spec_state().volatile.role == Role::Leader,
            old(self).spec_state().volatile.vol_log == old_st.volatile.vol_log,
            old(self).spec_state().volatile.staged_term == old_st.volatile.staged_term,
            old(self).spec_state().volatile.staged_voted_for == old_st.volatile.staged_voted_for,
            old(self).spec_state().volatile.spec_staged_leader_commit() == old_st.volatile.spec_staged_leader_commit(),
            old(self).spec_state().volatile.votes_granted == old_st.volatile.votes_granted,
            old(self).spec_state().volatile.observed_max_clock == old_st.volatile.observed_max_clock,
            old(self).spec_state().volatile.spec_pending_sends() == spec_wal_kept(
                old_st.volatile.spec_pending_sends(),
                persist_id,
                old_st.persisted.term,
            ),
            ({
                let si = (old_st.cfg.self_id - 1) as int;
                let dur_last = old(self).spec_state().persisted.log.spec_last_index();
                let new_self_m = if dur_last > old_st.volatile.peers[si].match_index {
                    dur_last
                } else {
                    old_st.volatile.peers[si].match_index
                };
                &&& old(self).spec_state().volatile.peers[si].match_index == new_self_m
                &&& (forall|k: int| 0 <= k < MAX_PEERS as int && k != si ==>
                    old(self).spec_state().volatile.peers[k].match_index == old_st.volatile.peers[k].match_index)
                &&& old(self).spec_state().volatile.commit_index >= old_st.volatile.commit_index
                &&& (old(self).spec_state().volatile.commit_index > old_st.volatile.commit_index ==> ({
                    let nc = old(self).spec_state().volatile.commit_index;
                    let voters = old(self).cluster_voters();
                    &&& 1 <= nc as int <= old_st.volatile.vol_log.spec_len()
                    &&& old_st.volatile.vol_log.spec_entries()[nc as int - 1].term == old_st.volatile.staged_term
                    &&& (exists|rep: NodeSet|
                        old_st.volatile.vol_log.spec_anchor().membership.spec_is_quorum(rep)
                        && (forall|pid: NodeId| #[trigger] rep.spec_contains(pid) ==>
                            voters.spec_contains(pid) && old(self).spec_state().volatile.peers[(pid - 1) as int].match_index >= nc))
                    &&& (forall|k: int| 0 <= k < old_st.volatile.vol_log.spec_len()
                        && old_st.volatile.vol_log.spec_entries()[k].term < old_st.volatile.staged_term ==>
                            (old_st.volatile.vol_log.spec_entries()[k].ts.latest as int) + (old_st.cfg.lease_delta as int) < now.earliest as int)
                }))
            }),
            out.spec_wf(),
            forall|k: int| 0 <= k < out.spec_effects().len() ==> {
                let eff = #[trigger] out.spec_effects()[k];
                eff is ApplyCommitted
                || exists|j: int| 0 <= j < old_st.volatile.spec_pending_sends_len() && {
                    let ps = #[trigger] old_st.volatile.spec_pending_sends()[j];
                    ps.persist_id == persist_id
                    && old_st.persisted.term >= ps.min_persisted_term
                    && eff == spec_pending_send_effect(ps)
                }
            },
        ensures
            final(self).node_inv(),
            final(self).spec_state() == old(self).spec_state(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            final(self).sent_seq() == old(self).sent_seq(),
            final(self).recvd_seq() == old(self).recvd_seq(),
            grows(old(self).glog_seq(), final(self).glog_seq()),
            view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects()) == Seq::<AbsPkt>::empty(),
    {
        let n = self.n@;
        let voters = self.voters@;
        let id = self.node_id();
        let bk = self.book@@;
        let old_log = self.glog@@;
        lemma_static_voters_props(voters, n);

        lemma_spec_wal_kept_props(old_st.volatile.spec_pending_sends(), persist_id, old_st.persisted.term);
        assert(self.state.volatile.spec_pending_sends() == old_st.volatile.spec_pending_sends());
        assert(self.state.volatile.spec_pending_sends_len() == old_st.volatile.spec_pending_sends_len());
        lemma_view_pending_sends_eq(&old_st, &self.state, bk.hs_pids, bk.hs_pids, true);
        lemma_view_pending_sends_eq(&old_st, &self.state, bk.hs_pids, bk.hs_pids, false);

        assert(old_view.vol_log.take(old_view.pers_log.len() as int) =~= old_view.pers_log) by {
            assert forall|j: int| 0 <= j < old_view.pers_log.len() implies
                old_view.vol_log[j] == old_view.pers_log[j] by {
                assert(old_st.persisted.log.spec_entries()[j] == old_st.volatile.vol_log.spec_entries()[j]);
            }
        }
        lemma_follower_wal_pers_log_basic(old_view.pers_log, old_view.vol_log, durable_index as nat);

        let advanced_wal = (durable_index as nat) > old_view.pers_log.len();
        lemma_view_match_index_upto_props(&old_st, n);
        lemma_view_match_index_upto_props(&self.state, n);
        if advanced_wal {
            assert(self.state.persisted.log.spec_abs_log() =~= old_view.vol_log.take(durable_index as int));
            assert(self.state.persisted.log.spec_last_index() == durable_index);
            assert(self.state.volatile.peers[id].match_index == durable_index);
            assert(view_match_index(&self.state, n) =~= old_view.match_index.insert(id, durable_index as nat));
            let s_mid = AbsNodeState {
                pers_log: old_view.vol_log.take(durable_index as int),
                match_index: old_view.match_index.insert(id, durable_index as nat),
                ..old_view
            };
            let label = UnanimeLabel::PersistLeaderWal { durable_index: durable_index as nat };
            assert(unanime_action_holds(label, old_view, s_mid, self.consts(), Seq::empty()));
            record_zero_send_segment(
                self.glog.borrow_mut(),
                Entry::<UnanimeProto>::Tick,
                label,
                s_mid,
                seq![UnanimeMark::ConfirmWal(durable_index as nat)],
                Seq::empty(),
            );
            lemma_sends_recorded_mono(self.cfg(), id, old_log, self.glog@@, self.sent@@);
            lemma_recvs_read_after_segment(
                self.cfg(),
                id,
                old_log,
                self.glog@@,
                Entry::<UnanimeProto>::Tick,
                self.recvd@@,
            );
        } else {
            assert(self.state.persisted.log.spec_abs_log() =~= old_view.pers_log);
            assert(self.state.persisted.log.spec_last_index() == old_st.persisted.log.spec_last_index());
            assert(view_match_index(&self.state, n) =~= old_view.match_index);
            lemma_grows_refl(self.glog@@);
        }

        let l_mid = self.glog@@;
        let s_mid = replay_from::<UnanimeProto>(init_node_state(), l_mid);
        let s_ = self.view_state();
        if self.state.volatile.commit_index > old_st.volatile.commit_index {
            assert(s_mid == AbsNodeState { commit_index: old_st.volatile.commit_index as nat, ..s_ });
            lemma_record_advance_commit(
                self.glog.borrow_mut(),
                &self.state,
                bk,
                n,
                voters,
                self.lease_delta@,
                old_st.volatile.commit_index,
                now,
            );
            lemma_grows_trans(old_log, l_mid, self.glog@@);
            lemma_sends_recorded_mono(self.cfg(), id, l_mid, self.glog@@, self.sent@@);
            lemma_recvs_read_after_segment(
                self.cfg(),
                id,
                l_mid,
                self.glog@@,
                Entry::<UnanimeProto>::Tick,
                self.recvd@@,
            );
        } else {
            assert(s_ == s_mid);
        }

        assert forall|i: int| 0 <= i < out.spec_effects().len() implies
            view_effect_pkt(old_st.cfg.self_id, #[trigger] out.spec_effects()[i]) is None by {
            let eff = out.spec_effects()[i];
            if !(eff is ApplyCommitted) {
                let j = choose|j: int| 0 <= j < old_st.volatile.spec_pending_sends_len() && {
                    let ps = #[trigger] old_st.volatile.spec_pending_sends()[j];
                    ps.persist_id == persist_id
                    && old_st.persisted.term >= ps.min_persisted_term
                    && eff == spec_pending_send_effect(ps)
                };
                assert(old_st.volatile.spec_pending_sends()[j].persist_id != persist_id);
            }
        }
        lemma_view_effects_pkts_empty(old_st.cfg.self_id, out.spec_effects());
    }

    /// Proof helper for [`Self::persist_wal`]: Follower/Candidate WAL completion ->
    /// `UnanimeLabel::PersistFollowerWal` + `ConfirmWal` mark + flushed/promoted `AppendResp`s.
    #[verifier::spinoff_prover]
    proof fn lemma_persist_wal_follower(
        tracked &mut self,
        old_st: NodeState,
        old_view: AbsNodeState,
        persist_id: PersistId,
        durable_index: crate::types::LogIndex,
        durable_term: Term,
        out: &StepEffects,
    )
        requires
            old(self).node_wave1_wf(),
            old(self).glog_handle().start() == init_node_state(),
            old(self).glog_handle().consts() == old(self).consts(),
            fully_closed::<UnanimeProto>(old(self).glog_seq()),
            old(self).glog_handle().perm() is None,
            routed::<UnanimeProto>(old(self).glog_seq()),
            UnanimeProto::node_scope(old(self).cfg(), old(self).node_id(), old(self).glog_seq()),
            sends_recorded::<UnanimeProto, UnanimeBridge>(
                UnanimeBridge,
                old(self).cfg(),
                old(self).node_id(),
                old(self).glog_seq(),
                old(self).sent_seq(),
            ),
            recvs_read::<UnanimeProto, UnanimeBridge>(
                UnanimeBridge,
                old(self).cfg(),
                old(self).node_id(),
                old(self).glog_seq(),
                old(self).recvd_seq(),
            ),
            old_view == replay_from::<UnanimeProto>(init_node_state(), old(self).glog_seq()),
            old_view == view_node_state(&old_st, old(self).book_state(), old(self).cluster_n()),
            persist_id != 0,
            !old(self).book_state().hs_pids.contains_key(persist_id),
            old(self).book_state().wal_pids.contains_key(persist_id) ==>
                old(self).book_state().wal_pids[persist_id] == (durable_index as nat, durable_term as nat),
            1 <= durable_index as int <= old_st.volatile.vol_log.spec_len(),
            old_st.volatile.vol_log.spec_entries()[durable_index as int - 1].term == durable_term,
            durable_term <= old_st.persisted.term,
            old_st.cfg == old(self).spec_state().cfg,
            old_st.persisted.term == old(self).spec_state().persisted.term,
            old_st.persisted.voted_for == old(self).spec_state().persisted.voted_for,
            old_st.volatile.role != Role::Leader,
            old_st.volatile.role != Role::RecoveringHead,
            old_st.volatile.role != Role::PreCandidate,
            old_st.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
            pending_sends_wf(&old_st, old(self).book_state(), old(self).cluster_n()),
            old(self).spec_state().persisted.log.spec_abs_log() == follower_wal_pers_log(
                old_st.persisted.log.spec_abs_log(),
                old_st.volatile.vol_log.spec_abs_log(),
                durable_index as nat,
            ),
            old(self).spec_state().volatile.role == old_st.volatile.role,
            old(self).spec_state().volatile.vol_log == old_st.volatile.vol_log,
            old(self).spec_state().volatile.staged_term == old_st.volatile.staged_term,
            old(self).spec_state().volatile.staged_voted_for == old_st.volatile.staged_voted_for,
            old(self).spec_state().volatile.spec_staged_leader_commit() == old_st.volatile.spec_staged_leader_commit(),
            old(self).spec_state().volatile.votes_granted == old_st.volatile.votes_granted,
            old(self).spec_state().volatile.observed_max_clock == old_st.volatile.observed_max_clock,
            old(self).spec_state().volatile.spec_pending_sends() == spec_wal_kept(
                old_st.volatile.spec_pending_sends(),
                persist_id,
                old_st.persisted.term,
            ),
            forall|k: int| 0 <= k < MAX_PEERS as int ==>
                old(self).spec_state().volatile.peers[k].match_index == old_st.volatile.peers[k].match_index,
            ({
                let dur_last = old(self).spec_state().persisted.log.spec_last_index();
                let cap = if durable_index < dur_last { durable_index } else { dur_last };
                let sc = old_st.volatile.spec_staged_leader_commit();
                let new_c = if sc > old_st.volatile.commit_index {
                    let cand = if sc < cap { sc } else { cap };
                    if cand > old_st.volatile.commit_index { cand } else { old_st.volatile.commit_index }
                } else {
                    old_st.volatile.commit_index
                };
                old(self).spec_state().volatile.commit_index == new_c
            }),
            out.spec_wf(),
            forall|k: int| 0 <= k < out.spec_effects().len() ==> {
                let eff = #[trigger] out.spec_effects()[k];
                eff is ApplyCommitted
                || exists|j: int| 0 <= j < old_st.volatile.spec_pending_sends_len() && {
                    let ps = #[trigger] old_st.volatile.spec_pending_sends()[j];
                    ps.persist_id == persist_id
                    && old_st.persisted.term >= ps.min_persisted_term
                    && eff == spec_pending_send_effect(ps)
                }
            },
        ensures
            final(self).node_inv(),
            final(self).spec_state() == old(self).spec_state(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            final(self).sent_seq() == old(self).sent_seq(),
            final(self).recvd_seq() == old(self).recvd_seq(),
            grows(old(self).glog_seq(), final(self).glog_seq()),
            forall|k: int| 0 <= k < view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects()).len() ==>
                UnanimeBridge.recorded(
                    final(self).cfg(),
                    final(self).node_id(),
                    final(self).glog_seq(),
                    #[trigger] view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects())[k],
                ),
    {
        let n = self.n@;
        let id = self.node_id();
        let bk = self.book@@;
        let old_log = self.glog@@;
        lemma_view_match_index_eq(&old_st, &self.state, n);
        lemma_wal_follower_flush_valid(&old_st, &self.state, bk, n, persist_id, durable_index, durable_term, out);
        let s_ = self.view_state();
        let pkts = view_effects_pkts(old_st.cfg.self_id, out.spec_effects());
        let sends = pkts_to_sends(pkts);
        let msg_seq = Seq::new(sends.len(), |k: int| sends[k].1);
        let label = UnanimeLabel::PersistFollowerWal {
            durable_index: durable_index as nat,
            new_commit: self.state.volatile.commit_index as nat,
        };
        assert(unanime_action_holds(label, old_view, s_, self.consts(), msg_seq));
        record_action_segment(
            self.glog.borrow_mut(),
            Entry::<UnanimeProto>::Tick,
            label,
            s_,
            sends,
            seq![UnanimeMark::ConfirmWal(durable_index as nat)],
            Seq::empty(),
        );
        lemma_sends_recorded_mono(self.cfg(), id, old_log, self.glog@@, self.sent@@);
        lemma_recvs_read_after_segment(
            self.cfg(),
            id,
            old_log,
            self.glog@@,
            Entry::<UnanimeProto>::Tick,
            self.recvd@@,
        );
        assert forall|k: int| 0 <= k < pkts.len() implies
            UnanimeBridge.recorded(self.cfg(), id, self.glog@@, #[trigger] pkts[k]) by {
            assert(AbsPkt { src: id, dst: sends[k].0, msg: sends[k].1 } == pkts[k]);
        }
    }

    /// Isolated proof helper establishing `node_wave1_wf()` (and Leader WAL prefix / no-WAL-send
    /// preconditions) after `handle_persist_ack(Wal)` so `persist_wal` stays well below rlimit=20.
    #[verifier::spinoff_prover]
    proof fn lemma_persist_wal_wf(
        &self,
        old_st: NodeState,
        old_view: AbsNodeState,
        persist_id: PersistId,
        durable_index: crate::types::LogIndex,
        durable_term: Term,
    )
        requires
            1 <= self.cluster_n() <= 7,
            1 <= old_st.cfg.self_id as int <= self.cluster_n(),
            old_st.cfg.clock_mode == ClockMode::BoundedUncertainty,
            old_st.cfg.lease_delta as nat == self.cluster_lease_delta(),
            self.cluster_voters().spec_bits() == spec_static_voters_bits(self.cluster_n()),
            old_st.persisted.log.spec_wf(),
            old_st.persisted.log.spec_wave1_clean(),
            old_st.volatile.vol_log.spec_wf(),
            old_st.volatile.vol_log.spec_wave1_clean(),
            old_st.volatile.vol_log.spec_anchor() == old_st.persisted.log.spec_anchor(),
            old_st.persisted.log.spec_anchor().membership == spec_static_membership(self.cluster_voters()),
            old_st.persisted.log.spec_anchor().dedup_ring.spec_wf(),
            old_st.volatile.role != Role::RecoveringHead,
            old_st.volatile.role != Role::PreCandidate,
            old_st.volatile.halted is None,
            !old_st.volatile.removal_latch,
            old_st.volatile.end_lease_proposed_term == 0,
            old_st.volatile.end_lease_committed_term == 0,
            old_st.volatile.ctrl_query.target_index == 0,
            old_st.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
            old_st.volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
            1 <= old_st.volatile.next_persist_id,
            forall|k: int| 0 <= k < old_st.volatile.spec_pending_wal_writes_len() ==> {
                let pw = #[trigger] old_st.volatile.spec_pending_wal_writes()[k];
                pw.entry.index <= MAX_LOG_WINDOW as u64
                && 1 <= pw.persist_id < old_st.volatile.next_persist_id
                && self.book_state().wal_pids.contains_key(pw.persist_id)
                && self.book_state().wal_pids[pw.persist_id] == (pw.entry.index as nat, pw.entry.term as nat)
            },
            old_st.persisted.term <= old_st.volatile.staged_term,
            old_st.persisted.term == old_st.volatile.staged_term && old_st.persisted.voted_for != 0 ==>
                old_st.persisted.voted_for == old_st.volatile.staged_voted_for,
            old_st.volatile.commit_index <= MAX_LOG_WINDOW as u64,
            old_st.volatile.role == Role::Leader ==> (
                old_st.persisted.term == old_st.volatile.staged_term
                && old_st.persisted.log.spec_len() <= old_st.volatile.vol_log.spec_len()
                && (forall|j: int| 0 <= j < old_st.persisted.log.spec_len() ==>
                    old_st.persisted.log.spec_entries()[j] == old_st.volatile.vol_log.spec_entries()[j])
                && old_st.volatile.peers[(old_st.cfg.self_id - 1) as int].match_index == old_st.persisted.log.spec_last_index()
                && old_st.volatile.spec_pending_wal_writes_len() == 0
            ),
            old_st.volatile.role != Role::Follower ==> (
                forall|k: int| 0 <= k < old_st.volatile.spec_pending_sends_len() ==>
                    !self.book_state().wal_pids.contains_key(#[trigger] old_st.volatile.spec_pending_sends()[k].persist_id)
            ),
            forall|j: int| 0 <= j < old_st.persisted.log.spec_len() ==>
                old_st.persisted.log.spec_entries()[j].ts.earliest <= old_st.persisted.log.spec_entries()[j].ts.latest,
            forall|j: int| 0 <= j < old_st.volatile.vol_log.spec_len() ==>
                old_st.volatile.vol_log.spec_entries()[j].ts.earliest <= old_st.volatile.vol_log.spec_entries()[j].ts.latest,
            book_ok(self.book_state()),
            forall|t: nat, v: int| self.book_state().hs_reqs.contains((t, v)) ==> t <= old_st.volatile.staged_term as nat,
            forall|v: int| self.book_state().hs_reqs.contains((old_st.volatile.staged_term as nat, v)) && v != -1 ==>
                v == view_opt_node(old_st.volatile.staged_voted_for),
            forall|p: PersistId| self.book_state().hs_pids.contains_key(p) ==>
                p < old_st.volatile.next_persist_id && self.book_state().hs_pids[p].0 <= old_st.volatile.staged_term as nat,
            forall|p: PersistId| self.book_state().wal_pids.contains_key(p) ==> p < old_st.volatile.next_persist_id,
            pending_sends_wf(&old_st, self.book_state(), self.cluster_n()),
            old_view == view_node_state(&old_st, self.book_state(), self.cluster_n()),
            persist_id != 0,
            1 <= durable_index <= MAX_LOG_WINDOW as u64,
            !self.book_state().hs_pids.contains_key(persist_id),
            // Postconditions from `handle_persist_ack(Wal)`:
            self.spec_state().cfg == old_st.cfg,
            self.spec_state().persisted.term == old_st.persisted.term,
            self.spec_state().persisted.voted_for == old_st.persisted.voted_for,
            self.spec_state().persisted.log.spec_wave1_clean(),
            self.spec_state().volatile.vol_log == old_st.volatile.vol_log,
            self.spec_state().persisted.log.spec_anchor() == old_st.persisted.log.spec_anchor(),
            forall|j: int|
                0 <= j < self.spec_state().persisted.log.spec_len()
                && j < self.spec_state().volatile.vol_log.spec_len()
                && self.spec_state().persisted.log.spec_entries()[j].term == self.spec_state().volatile.vol_log.spec_entries()[j].term
                ==> self.spec_state().persisted.log.spec_entries()[j].entry_hash == self.spec_state().volatile.vol_log.spec_entries()[j].entry_hash,
            spec_pers_entries_from(self.spec_state().persisted.log, old_st.persisted.log, old_st.volatile.vol_log),
            self.spec_state().volatile.role == old_st.volatile.role,
            self.spec_state().volatile.staged_term == old_st.volatile.staged_term,
            self.spec_state().volatile.staged_voted_for == old_st.volatile.staged_voted_for,
            self.spec_state().volatile.halted == old_st.volatile.halted,
            self.spec_state().volatile.removal_latch == old_st.volatile.removal_latch,
            self.spec_state().volatile.end_lease_proposed_term == old_st.volatile.end_lease_proposed_term,
            self.spec_state().volatile.end_lease_committed_term == old_st.volatile.end_lease_committed_term,
            self.spec_state().volatile.next_persist_id == old_st.volatile.next_persist_id,
            self.spec_state().volatile.ctrl_query.target_index == 0,
            self.spec_state().volatile.spec_notified_departures() == NodeSet::spec_empty(),
            forall|k: int| 0 <= k < MAX_PEERS as int ==> self.spec_state().volatile.pending_departed_commit[k] == 0u64,
            self.spec_state().volatile.dedup.spec_wf(),
            self.spec_state().volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
            self.spec_state().volatile.spec_pending_wal_writes_len() == old_st.volatile.spec_pending_wal_writes_len(),
            self.spec_state().volatile.spec_pending_wal_writes() == old_st.volatile.spec_pending_wal_writes(),
            ({
                let stale = old_st.volatile.vol_log.spec_term_of(durable_index) != Some(durable_term);
                if stale {
                    self.spec_state().persisted == old_st.persisted
                    && self.spec_state().volatile.commit_index == old_st.volatile.commit_index
                    && self.spec_state().volatile.peers[(old_st.cfg.self_id - 1) as int].match_index
                        == old_st.volatile.peers[(old_st.cfg.self_id - 1) as int].match_index
                    && self.spec_state().volatile.spec_pending_sends() == spec_drop_sends_exact(
                        old_st.volatile.spec_pending_sends(),
                        persist_id,
                    )
                } else {
                    self.spec_state().persisted.log.spec_abs_log() == follower_wal_pers_log(
                        old_st.persisted.log.spec_abs_log(),
                        old_st.volatile.vol_log.spec_abs_log(),
                        durable_index as nat,
                    )
                    && self.spec_state().volatile.spec_pending_sends() == spec_wal_kept(
                        old_st.volatile.spec_pending_sends(),
                        persist_id,
                        old_st.persisted.term,
                    )
                    && (old_st.volatile.role == Role::Leader ==> (
                        self.spec_state().volatile.spec_pending_wal_writes_len() == 0
                        && self.spec_state().volatile.peers[(old_st.cfg.self_id - 1) as int].match_index == (
                            if self.spec_state().persisted.log.spec_last_index() > old_st.volatile.peers[(old_st.cfg.self_id - 1) as int].match_index {
                                self.spec_state().persisted.log.spec_last_index()
                            } else {
                                old_st.volatile.peers[(old_st.cfg.self_id - 1) as int].match_index
                            })
                        && self.spec_state().volatile.commit_index <= MAX_LOG_WINDOW as u64
                    ))
                    && (old_st.volatile.role != Role::Leader ==> (
                        self.spec_state().volatile.commit_index <= MAX_LOG_WINDOW as u64
                    ))
                }
            }),
        ensures
            self.node_wave1_wf(),
            old_st.volatile.role == Role::Leader
                && old_st.volatile.vol_log.spec_term_of(durable_index) == Some(durable_term) ==> (
                forall|k: int| 0 <= k < old_st.volatile.spec_pending_sends_len() ==>
                    old_st.volatile.spec_pending_sends()[k].persist_id != persist_id
            ),
    {
        let n = self.n@;
        let bk = self.book@@;
        let stale = old_st.volatile.vol_log.spec_term_of(durable_index) != Some(durable_term);
        lemma_persist_wal_pending_sends_wf(&old_st, &self.state, bk, n, persist_id, stale);
        assert forall|j: int| 0 <= j < self.state.persisted.log.spec_len() implies
            self.state.persisted.log.spec_entries()[j].ts.earliest
                <= self.state.persisted.log.spec_entries()[j].ts.latest by {
            let e = self.state.persisted.log.spec_entries()[j];
            if j < old_st.persisted.log.spec_len() && e == old_st.persisted.log.spec_entries()[j] {
                assert(old_st.persisted.log.spec_entries()[j].ts.earliest <= old_st.persisted.log.spec_entries()[j].ts.latest);
            } else {
                assert(j < old_st.volatile.vol_log.spec_len() && e == old_st.volatile.vol_log.spec_entries()[j]);
            }
        }
        if !stale && old_st.volatile.role == Role::Leader {
            assert(old_view.vol_log.take(old_view.pers_log.len() as int) =~= old_view.pers_log) by {
                assert forall|j: int| 0 <= j < old_view.pers_log.len() implies
                    old_view.vol_log[j] == old_view.pers_log[j] by {
                    assert(old_st.persisted.log.spec_entries()[j] == old_st.volatile.vol_log.spec_entries()[j]);
                }
            }
            lemma_follower_wal_pers_log_basic(old_view.pers_log, old_view.vol_log, durable_index as nat);
            assert(self.state.persisted.log.spec_len() <= self.state.volatile.vol_log.spec_len());
            assert(self.state.persisted.log.spec_last_index() >= old_st.persisted.log.spec_last_index());
            assert(self.state.volatile.peers[(self.state.cfg.self_id - 1) as int].match_index
                == self.state.persisted.log.spec_last_index());
            assert forall|j: int| 0 <= j < self.state.persisted.log.spec_len() implies
                self.state.persisted.log.spec_entries()[j] == self.state.volatile.vol_log.spec_entries()[j] by {
                let e = self.state.persisted.log.spec_entries()[j];
                if j < old_st.persisted.log.spec_len() && e == old_st.persisted.log.spec_entries()[j] {
                    assert(old_st.persisted.log.spec_entries()[j] == old_st.volatile.vol_log.spec_entries()[j]);
                } else {
                    assert(j < old_st.volatile.vol_log.spec_len() && e == old_st.volatile.vol_log.spec_entries()[j]);
                }
            }
            assert forall|k: int| 0 <= k < old_st.volatile.spec_pending_sends_len() implies
                old_st.volatile.spec_pending_sends()[k].persist_id != persist_id by {
                reveal(pending_sends_wf);
                let pid = old_st.volatile.spec_pending_sends()[k].persist_id;
                assert(pid == 0 || bk.hs_pids.contains_key(pid) || bk.wal_pids.contains_key(pid));
            }
        }
        assert(self.node_wave1_wf());
    }

    /// **Wave 1 Entry Point 7 (`PersistWal` — Rule P2/P3/P5 WAL barrier completion):**
    /// Completes `PersistAck(Wal)` for a Leader (`PersistLeaderWal` + optional `AdvanceCommit`),
    /// Follower (`PersistFollowerWal`), or stale WAL write (`DropStaleWal`, P1-4), and crosses
    /// all released outbound wire packets through `emit_wire_sends`.
    #[verifier::spinoff_prover]
    pub fn persist_wal(
        &mut self,
        persist_id: PersistId,
        durable_index: crate::types::LogIndex,
        durable_term: Term,
        now: ClockInterval,
    ) -> (out: StepEffects)
        requires
            old(self).node_inv(),
            persist_id != 0,
            1 <= durable_index <= MAX_LOG_WINDOW as u64,
            durable_term <= old(self).spec_state().persisted.term,
            !old(self).book_state().hs_pids.contains_key(persist_id),
            old(self).book_state().wal_pids.contains_key(persist_id) ==>
                old(self).book_state().wal_pids[persist_id] == (durable_index as nat, durable_term as nat),
        ensures
            final(self).node_inv(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            grows(old(self).glog_seq(), final(self).glog_seq()),
            sent_gains(
                old(self).sent_seq(),
                final(self).sent_seq(),
                view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects()),
            ),
            grows(old(self).sent_seq(), final(self).sent_seq()),
            recvd_same(old(self).recvd_seq(), final(self).recvd_seq()),
            out.spec_wf(),
    {
        let ghost old_st = self.state;
        let ghost old_view = self.view_state();
        let ghost n = self.n@;
        let ghost voters = self.voters@;

        let mut out = StepEffects::new();
        proof {
            lemma_static_voters_props(voters, n);
            NodeSet::lemma_empty_bits();
        }
        handle_persist_ack_wal(
            &mut self.state,
            persist_id,
            durable_index,
            durable_term,
            now,
            &mut out,
        );

        proof {
            let stale = old_st.volatile.vol_log.spec_term_of(durable_index) != Some(durable_term);
            self.lemma_persist_wal_wf(old_st, old_view, persist_id, durable_index, durable_term);
            if stale {
                self.lemma_persist_wal_stale(old_st, old_view, persist_id, &out);
            } else if old_st.volatile.role == Role::Leader {
                self.lemma_persist_wal_leader(old_st, old_view, persist_id, durable_index, now, &out);
            } else {
                self.lemma_persist_wal_follower(old_st, old_view, persist_id, durable_index, durable_term, &out);
            }
        }
        self.emit_wire_sends(&out);
        out
    }

    // -----------------------------------------------------------------------
    // Wave 1 Entry Point 8: `recv_vote_req`
    // -----------------------------------------------------------------------

    /// Isolated proof helper for [`Self::recv_vote_req`].
    #[verifier::spinoff_prover]
    proof fn lemma_recv_vote_req_proof(
        tracked &mut self,
        old_st: NodeState,
        old_view: AbsNodeState,
        from: NodeId,
        term: Term,
        last_log_term: Term,
        last_log_idx: LogIndex,
        force_transfer: bool,
        now: ClockInterval,
        out: &StepEffects,
    )
        requires
            old(self).glog_handle().start() == init_node_state(),
            old(self).glog_handle().consts() == old(self).consts(),
            fully_closed::<UnanimeProto>(old(self).glog_seq()),
            old(self).glog_handle().perm() is None,
            routed::<UnanimeProto>(old(self).glog_seq()),
            UnanimeProto::node_scope(old(self).cfg(), old(self).node_id(), old(self).glog_seq()),
            sends_recorded::<UnanimeProto, UnanimeBridge>(
                UnanimeBridge,
                old(self).cfg(),
                old(self).node_id(),
                old(self).glog_seq(),
                old(self).sent_seq(),
            ),
            recvs_read::<UnanimeProto, UnanimeBridge>(
                UnanimeBridge,
                old(self).cfg(),
                old(self).node_id(),
                old(self).glog_seq(),
                old(self).recvd_seq(),
            ),
            old_view == replay_from::<UnanimeProto>(init_node_state(), old(self).glog_seq()),
            old_view == view_node_state(&old_st, old(self).book_state(), old(self).cluster_n()),
            1 <= old(self).cluster_n() <= 7,
            1 <= old_st.cfg.self_id as int <= old(self).cluster_n(),
            old_st.cfg == old(self).spec_state().cfg,
            old_st.cfg.clock_mode == ClockMode::BoundedUncertainty,
            old_st.cfg.lease_delta as nat == old(self).cluster_lease_delta(),
            old(self).cluster_voters().spec_bits() == spec_static_voters_bits(old(self).cluster_n()),
            old_st.persisted.log.spec_wf(),
            old_st.persisted.log.spec_wave1_clean(),
            old_st.volatile.vol_log.spec_wf(),
            old_st.volatile.vol_log.spec_wave1_clean(),
            old_st.volatile.vol_log.spec_anchor() == old_st.persisted.log.spec_anchor(),
            old_st.persisted.log.spec_anchor().membership == spec_static_membership(old(self).cluster_voters()),
            old_st.persisted.log.spec_anchor().dedup_ring.spec_wf(),
            old_st.volatile.role != Role::RecoveringHead,
            old_st.volatile.role != Role::PreCandidate,
            old_st.volatile.halted is None,
            !old_st.volatile.removal_latch,
            old_st.volatile.end_lease_proposed_term == 0,
            old_st.volatile.end_lease_committed_term == 0,
            old_st.volatile.ctrl_query.target_index == 0,
            old_st.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
            old_st.volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
            1 <= old_st.volatile.next_persist_id < u64::MAX - 1,
            old_st.persisted.term <= old_st.volatile.staged_term,
            old_st.persisted.term == old_st.volatile.staged_term && old_st.persisted.voted_for != 0 ==>
                old_st.persisted.voted_for == old_st.volatile.staged_voted_for,
            old_st.volatile.commit_index <= MAX_LOG_WINDOW as u64,
            old_st.volatile.role == Role::Leader ==> (
                old_st.persisted.term == old_st.volatile.staged_term
                && old_st.persisted.log.spec_len() <= old_st.volatile.vol_log.spec_len()
                && (forall|j: int| 0 <= j < old_st.persisted.log.spec_len() ==>
                    old_st.persisted.log.spec_entries()[j] == old_st.volatile.vol_log.spec_entries()[j])
                && old_st.volatile.peers[(old_st.cfg.self_id - 1) as int].match_index == old_st.persisted.log.spec_last_index()
                && old_st.volatile.spec_pending_wal_writes_len() == 0
            ),
            old_st.volatile.role != Role::Follower ==> (
                forall|k: int| 0 <= k < old_st.volatile.spec_pending_sends_len() ==>
                    !old(self).book_state().wal_pids.contains_key(#[trigger] old_st.volatile.spec_pending_sends()[k].persist_id)
            ),
            forall|k: int| 0 <= k < old_st.volatile.spec_pending_wal_writes_len() ==> {
                let pw = #[trigger] old_st.volatile.spec_pending_wal_writes()[k];
                pw.entry.index <= MAX_LOG_WINDOW as u64
                && 1 <= pw.persist_id < old_st.volatile.next_persist_id
                && old(self).book_state().wal_pids.contains_key(pw.persist_id)
                && old(self).book_state().wal_pids[pw.persist_id] == (pw.entry.index as nat, pw.entry.term as nat)
            },
            forall|j: int| 0 <= j < old_st.persisted.log.spec_len() && j < old_st.volatile.vol_log.spec_len()
                && old_st.persisted.log.spec_entries()[j].term == old_st.volatile.vol_log.spec_entries()[j].term
                ==> old_st.persisted.log.spec_entries()[j].entry_hash == old_st.volatile.vol_log.spec_entries()[j].entry_hash,
            forall|j: int| 0 <= j < old_st.persisted.log.spec_len() ==>
                old_st.persisted.log.spec_entries()[j].ts.earliest <= old_st.persisted.log.spec_entries()[j].ts.latest,
            forall|j: int| 0 <= j < old_st.volatile.vol_log.spec_len() ==>
                old_st.volatile.vol_log.spec_entries()[j].ts.earliest <= old_st.volatile.vol_log.spec_entries()[j].ts.latest,
            book_ok(old(self).book_state()),
            forall|t: nat, v: int| old(self).book_state().hs_reqs.contains((t, v)) ==> t <= old_st.volatile.staged_term as nat,
            forall|v: int| old(self).book_state().hs_reqs.contains((old_st.volatile.staged_term as nat, v)) && v != -1 ==>
                v == view_opt_node(old_st.volatile.staged_voted_for),
            forall|p: PersistId| old(self).book_state().hs_pids.contains_key(p) ==>
                p < old_st.volatile.next_persist_id && old(self).book_state().hs_pids[p].0 <= old_st.volatile.staged_term as nat,
            forall|p: PersistId| old(self).book_state().wal_pids.contains_key(p) ==> p < old_st.volatile.next_persist_id,
            pending_sends_wf(&old_st, old(self).book_state(), old(self).cluster_n()),
            1 <= from as int <= old(self).cluster_n(),
            from != old_st.cfg.self_id,
            old(self).recvd_seq().contains(AbsPkt {
                src: (from - 1) as int,
                dst: old(self).node_id(),
                msg: AbsMsg::VoteReq {
                    from: (from - 1) as int,
                    term: term as nat,
                    last_log_term: last_log_term as nat,
                    last_log_idx: last_log_idx as nat,
                },
            }),
            // Postconditions from `handle_net_vote_req`:
            old(self).spec_state().persisted == old_st.persisted,
            old(self).spec_state().volatile.vol_log.spec_wave1_clean(),
            old(self).spec_state().volatile.vol_log.spec_anchor() == old_st.volatile.vol_log.spec_anchor(),
            old(self).spec_state().volatile.role != Role::RecoveringHead,
            old(self).spec_state().volatile.role != Role::PreCandidate,
            old(self).spec_state().volatile.removal_latch == old_st.volatile.removal_latch,
            old(self).spec_state().volatile.end_lease_proposed_term == old_st.volatile.end_lease_proposed_term,
            old(self).spec_state().volatile.end_lease_committed_term == old_st.volatile.end_lease_committed_term,
            old(self).spec_state().volatile.observed_max_clock == old_st.volatile.observed_max_clock,
            old(self).spec_state().volatile.ctrl_query.target_index == 0,
            old(self).spec_state().volatile.spec_notified_departures() == NodeSet::spec_empty(),
            forall|k: int| 0 <= k < MAX_PEERS as int ==> old(self).spec_state().volatile.pending_departed_commit[k] == 0u64,
            old(self).spec_state().volatile.dedup.spec_wf(),
            old(self).spec_state().volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
            old(self).spec_state().volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
            out.spec_wf(),
            ({
                let leader_fresh = old_st.volatile.role == Role::Leader
                    || (old_st.volatile.current_leader != 0
                        && old_st.volatile.current_leader != from
                        && (if now.earliest >= old_st.volatile.last_leader_contact_tick {
                            (now.earliest - old_st.volatile.last_leader_contact_tick) as u64
                        } else {
                            0u64
                        }) < old_st.cfg.detect_ticks);
                let early_reject = old_st.volatile.removal_latch
                    || (!force_transfer && leader_fresh)
                    || term < old_st.volatile.staged_term;
                if early_reject {
                    old(self).spec_state() == old_st
                    && out.spec_len() <= 1
                    && (forall|k: int| 0 <= k < out.spec_len() ==>
                        !old_st.volatile.removal_latch
                        && old_st.persisted.term >= term
                        && match #[trigger] out.spec_effects()[k] {
                            Effect::NetSendControl { to, msg: m } =>
                                to == from
                                && m == (NetMsg::VoteResp {
                                    term: old_st.persisted.term,
                                    granted: false,
                                    voter_clock: old_st.volatile.observed_max_clock,
                                }),
                            _ => false,
                        })
                } else {
                    let term_changed = term > old_st.volatile.staged_term;
                    let base_vote: NodeId = if term_changed { 0 } else { old_st.volatile.staged_voted_for };
                    let granted = (base_vote == 0 || base_vote == from)
                        && crate::reflex_spec::log_at_least_as_up_to_date(
                            last_log_term as nat,
                            last_log_idx as nat,
                            old_st.persisted.log.spec_last_term() as nat,
                            old_st.persisted.log.spec_last_index() as nat,
                        );
                    let new_vote: NodeId = if granted { from } else { base_vote };
                    let pid = old_st.volatile.next_persist_id;
                    let resp = NetMsg::VoteResp {
                        term,
                        granted,
                        voter_clock: old_st.volatile.observed_max_clock,
                    };
                    let base_sends = if term_changed { Seq::<PendingSend>::empty() } else { old_st.volatile.spec_pending_sends() };
                    &&& old(self).spec_state().volatile.next_persist_id == old_st.volatile.next_persist_id + 1
                    &&& old(self).spec_state().volatile.spec_pending_wal_writes() == (if term_changed {
                        Seq::<crate::machine::PendingWalWrite>::empty()
                    } else {
                        old_st.volatile.spec_pending_wal_writes()
                    })
                    &&& old(self).spec_state().volatile.role == (if term_changed { Role::Follower } else { old_st.volatile.role })
                    &&& old(self).spec_state().volatile.staged_term == term
                    &&& old(self).spec_state().volatile.staged_voted_for == new_vote
                    &&& old(self).spec_state().volatile.vol_log == (if term_changed { old_st.persisted.log } else { old_st.volatile.vol_log })
                    &&& old(self).spec_state().volatile.commit_index == old_st.volatile.commit_index
                    &&& old(self).spec_state().volatile.spec_staged_leader_commit() == (if term_changed { old_st.volatile.commit_index } else { old_st.volatile.spec_staged_leader_commit() })
                    &&& old(self).spec_state().volatile.votes_granted == (if term_changed { NodeSet::spec_empty() } else { old_st.volatile.votes_granted })
                    &&& old(self).spec_state().volatile.halted == old_st.volatile.halted
                    &&& (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                        old(self).spec_state().volatile.peers[k].match_index == old_st.volatile.peers[k].match_index)
                    &&& (forall|k: int| 0 <= k < old(self).spec_state().volatile.spec_pending_sends_len() ==>
                        base_sends.contains(old(self).spec_state().volatile.spec_pending_sends()[k])
                        || old(self).spec_state().volatile.spec_pending_sends()[k] == (PendingSend {
                            persist_id: pid,
                            min_persisted_term: term,
                            to: from,
                            is_control: true,
                            msg: resp,
                        }))
                    &&& (!term_changed ==> forall|k: int| 0 <= k < old_st.volatile.spec_pending_sends_len() ==>
                        old(self).spec_state().volatile.spec_pending_sends().contains(old_st.volatile.spec_pending_sends()[k]))
                    &&& (forall|k: int| 0 <= k < out.spec_len() ==>
                        (#[trigger] out.spec_effects()[k]) == (Effect::PersistHardState {
                            persist_id: pid,
                            term,
                            voted_for: new_vote,
                        }))
                }
            }),
        ensures
            final(self).node_inv(),
            final(self).spec_state() == old(self).spec_state(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            final(self).sent_seq() == old(self).sent_seq(),
            final(self).recvd_seq() == old(self).recvd_seq(),
            grows(old(self).glog_seq(), final(self).glog_seq()),
            forall|k: int| 0 <= k < view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects()).len() ==>
                UnanimeBridge.recorded(
                    final(self).cfg(),
                    final(self).node_id(),
                    final(self).glog_seq(),
                    #[trigger] view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects())[k],
                ),
    {
        let n = self.n@;
        let id = self.node_id();
        let old_bk = self.book@@;
        let old_log = self.glog@@;
        let from_id = (from - 1) as int;
        let opener = Entry::<UnanimeProto>::Recv(
            from_id,
            AbsMsg::VoteReq {
                from: from_id,
                term: term as nat,
                last_log_term: last_log_term as nat,
                last_log_idx: last_log_idx as nat,
            },
        );
        let leader_fresh = old_st.volatile.role == Role::Leader
            || (old_st.volatile.current_leader != 0
                && old_st.volatile.current_leader != from
                && (if now.earliest >= old_st.volatile.last_leader_contact_tick {
                    (now.earliest - old_st.volatile.last_leader_contact_tick) as u64
                } else {
                    0u64
                }) < old_st.cfg.detect_ticks);
        let early_reject = old_st.volatile.removal_latch
            || (!force_transfer && leader_fresh)
            || term < old_st.volatile.staged_term;

        if early_reject {
            let pkts = view_effects_pkts(old_st.cfg.self_id, out.spec_effects());
            let sends = pkts_to_sends(pkts);
            let msg_seq = Seq::new(sends.len(), |k: int| sends[k].1);
            let rej_msg = AbsMsg::VoteResp {
                from: id,
                to: from_id,
                term: old_st.persisted.term as nat,
                granted: false,
            };
            if out.spec_len() == 0 {
                lemma_view_effects_pkts_empty(old_st.cfg.self_id, out.spec_effects());
                assert(msg_seq =~= Seq::<AbsMsg>::empty());
            } else {
                assert(out.spec_len() == 1);
                let eff0 = out.spec_effects()[0];
                assert(view_effects_pkts_from(old_st.cfg.self_id, out.spec_effects(), 1) == Seq::<AbsPkt>::empty());
                assert(view_effect_pkt(old_st.cfg.self_id, eff0) == Some(AbsPkt { src: id, dst: from_id, msg: rej_msg }));
                assert(pkts =~= seq![AbsPkt { src: id, dst: from_id, msg: rej_msg }]);
                assert(msg_seq =~= seq![rej_msg]);
            }
            let s_ = self.view_state();
            assert(s_ == old_view);
            let label = UnanimeLabel::RecvVoteReq {
                from: from_id,
                term: term as nat,
                last_log_term: last_log_term as nat,
                last_log_idx: last_log_idx as nat,
                grant: false,
                rejected_early: true,
            };
            assert(unanime_action_holds(label, old_view, s_, self.consts(), msg_seq));
            record_action_segment(
                self.glog.borrow_mut(),
                opener,
                label,
                s_,
                sends,
                Seq::empty(),
                Seq::empty(),
            );
            lemma_sends_recorded_mono(self.cfg(), id, old_log, self.glog@@, self.sent@@);
            lemma_recvs_read_after_segment(self.cfg(), id, old_log, self.glog@@, opener, self.recvd@@);
            assert forall|k: int| 0 <= k < pkts.len() implies
                UnanimeBridge.recorded(self.cfg(), id, self.glog@@, #[trigger] pkts[k]) by {
                assert(AbsPkt { src: id, dst: sends[k].0, msg: sends[k].1 } == pkts[k]);
            }
            assert(self.node_wave1_wf());
        } else {
            let term_changed = term > old_st.volatile.staged_term;
            let base_vote: NodeId = if term_changed { 0 } else { old_st.volatile.staged_voted_for };
            let granted = (base_vote == 0 || base_vote == from)
                && crate::reflex_spec::log_at_least_as_up_to_date(
                    last_log_term as nat,
                    last_log_idx as nat,
                    old_st.persisted.log.spec_last_term() as nat,
                    old_st.persisted.log.spec_last_index() as nat,
                );
            let new_vote: NodeId = if granted { from } else { base_vote };
            let pid = old_st.volatile.next_persist_id;
            let new_bk = PersistBookState {
                hs_reqs: old_bk.hs_reqs.insert((term as nat, view_opt_node(new_vote))),
                hs_pids: old_bk.hs_pids.insert(pid, (term as nat, view_opt_node(new_vote))),
                wal_pids: old_bk.wal_pids,
            };
            assert(!old_bk.hs_pids.contains_key(pid) && !old_bk.wal_pids.contains_key(pid));
            assert(book_step(old_bk, new_bk, self.state.volatile.next_persist_id));
            self.book.borrow_mut().update(new_bk, self.state.volatile.next_persist_id);

            lemma_pending_sends_wf_plus_one(&old_st, &self.state, old_bk, new_bk, n, term_changed);
            lemma_view_match_index_eq(&old_st, &self.state, n);
            NodeSet::lemma_empty_set(n);
            let resp_abs = AbsMsg::VoteResp {
                from: id,
                to: from_id,
                term: term as nat,
                granted,
            };
            assert forall|k: int| 0 <= k < self.state.volatile.spec_pending_sends_len() implies {
                let ps = #[trigger] self.state.volatile.spec_pending_sends()[k];
                (!term_changed && old_st.volatile.spec_pending_sends().contains(ps))
                || (ps.persist_id == pid && view_net_msg(self.state.cfg.self_id, ps.to, ps.msg) == Some(resp_abs))
            } by {
                let ps = self.state.volatile.spec_pending_sends()[k];
                if !(!term_changed && old_st.volatile.spec_pending_sends().contains(ps)) {
                    assert(ps.persist_id == pid);
                    assert(view_net_msg(self.state.cfg.self_id, ps.to, ps.msg) == Some(resp_abs));
                }
            }
            lemma_recv_hs_and_wal_sets(
                &old_st,
                &self.state,
                old_bk,
                new_bk,
                n,
                term_changed,
                true,
                pid,
                resp_abs,
            );
            let exp_wal = if term_changed { Set::<AbsMsg>::empty() } else { old_view.pending_wal_sends };
            if !term_changed {
                lemma_view_pending_sends_upto_mem(&old_st, old_bk.hs_pids, old_st.volatile.spec_pending_sends_len(), false);
                lemma_view_pending_sends_upto_mem(&self.state, new_bk.hs_pids, self.state.volatile.spec_pending_sends_len(), false);
                assert(exp_wal.subset_of(view_pending_wal_sends(&self.state, new_bk.hs_pids))) by {
                    assert forall|m: AbsMsg| exp_wal.contains(m) implies
                        view_pending_wal_sends(&self.state, new_bk.hs_pids).contains(m) by {
                        let j = choose|j: int| 0 <= j < old_st.volatile.spec_pending_sends_len() && {
                            let ps = #[trigger] old_st.volatile.spec_pending_sends()[j];
                            ps.persist_id != 0 && !old_bk.hs_pids.contains_key(ps.persist_id)
                                && view_net_msg(old_st.cfg.self_id, ps.to, ps.msg) == Some(m)
                        };
                        let ps = old_st.volatile.spec_pending_sends()[j];
                        reveal(pending_sends_wf);
                        assert(ps.persist_id != pid);
                        assert(self.state.volatile.spec_pending_sends().contains(ps));
                        let k = choose|k: int| 0 <= k < self.state.volatile.spec_pending_sends().len()
                            && self.state.volatile.spec_pending_sends()[k] == ps;
                        assert(0 <= k < self.state.volatile.spec_pending_sends_len());
                        assert(self.state.volatile.spec_pending_sends()[k] == ps);
                        assert(!new_bk.hs_pids.contains_key(ps.persist_id));
                    }
                }
            }
            assert(view_pending_wal_sends(&self.state, new_bk.hs_pids) =~= exp_wal);
            assert(self.node_wave1_wf()) by {
                if term_changed {
                    lemma_pending_wal_writes_len_empty(&self.state.volatile);
                    assert(self.state.volatile.vol_log == old_st.persisted.log);
                } else {
                    lemma_pending_wal_writes_len_eq(&self.state.volatile, &old_st.volatile);
                }
                if !term_changed && self.state.volatile.role != Role::Follower {
                    assert forall|k: int| 0 <= k < self.state.volatile.spec_pending_sends_len() implies
                        !new_bk.wal_pids.contains_key(#[trigger] self.state.volatile.spec_pending_sends()[k].persist_id) by {
                        let ps = self.state.volatile.spec_pending_sends()[k];
                        if old_st.volatile.spec_pending_sends().contains(ps) {
                            let j = choose|j: int| 0 <= j < old_st.volatile.spec_pending_sends().len()
                                && old_st.volatile.spec_pending_sends()[j] == ps;
                            assert(0 <= j < old_st.volatile.spec_pending_sends_len());
                            assert(old_st.volatile.spec_pending_sends()[j] == ps);
                        } else {
                            assert(ps.persist_id == pid);
                        }
                    }
                }
                if !term_changed && self.state.persisted.term == self.state.volatile.staged_term
                    && self.state.persisted.voted_for != 0
                {
                    assert(old_st.volatile.staged_voted_for == old_st.persisted.voted_for);
                    assert(new_vote == old_st.volatile.staged_voted_for);
                }
                assert forall|v: int| new_bk.hs_reqs.contains((self.state.volatile.staged_term as nat, v)) && v != -1 implies
                    v == view_opt_node(self.state.volatile.staged_voted_for) by {
                    if old_bk.hs_reqs.contains((term as nat, v)) {
                        assert(!term_changed);
                        assert(v == view_opt_node(old_st.volatile.staged_voted_for));
                        assert(old_st.volatile.staged_voted_for != 0);
                        assert(new_vote == old_st.volatile.staged_voted_for);
                    }
                }
            }
            lemma_view_effects_pkts_empty(old_st.cfg.self_id, out.spec_effects());
            let s_ = self.view_state();
            let label = UnanimeLabel::RecvVoteReq {
                from: from_id,
                term: term as nat,
                last_log_term: last_log_term as nat,
                last_log_idx: last_log_idx as nat,
                grant: granted,
                rejected_early: false,
            };
            assert(unanime_action_holds(label, old_view, s_, self.consts(), Seq::empty()));
            record_zero_send_segment(
                self.glog.borrow_mut(),
                opener,
                label,
                s_,
                Seq::empty(),
                seq![UnanimeMark::ExposeHardState(term as nat, view_opt_node(new_vote))],
            );
            lemma_sends_recorded_mono(self.cfg(), id, old_log, self.glog@@, self.sent@@);
            lemma_recvs_read_after_segment(self.cfg(), id, old_log, self.glog@@, opener, self.recvd@@);
        }
    }

    /// **Wave 1 Entry Point 8 (`RecvVoteReq` — Rule P1 gated vote handling):**
    /// Accepts an inbound `VoteReq` via `accept_wire_recv`, handles early-reject or
    /// HardState-gated vote staging, records `RecvVoteReq` (+ `ExposeHardState` mark),
    /// and crosses any emitted wire send via `emit_wire_sends`.
    #[verifier::spinoff_prover]
    pub fn recv_vote_req(
        &mut self,
        from: NodeId,
        term: Term,
        last_log_term: Term,
        last_log_idx: LogIndex,
        force_transfer: bool,
        now: ClockInterval,
    ) -> (out: StepEffects)
        requires
            old(self).node_inv(),
            1 <= from as int <= old(self).cluster_n(),
            from != old(self).spec_state().cfg.self_id,
            old(self).spec_state().volatile.spec_next_persist_id() < u64::MAX - 1,
        ensures
            final(self).node_inv(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            grows(old(self).glog_seq(), final(self).glog_seq()),
            sent_gains(
                old(self).sent_seq(),
                final(self).sent_seq(),
                view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects()),
            ),
            grows(old(self).sent_seq(), final(self).sent_seq()),
            recvd_gains(
                old(self).recvd_seq(),
                final(self).recvd_seq(),
                seq![AbsPkt {
                    src: (from - 1) as int,
                    dst: old(self).node_id(),
                    msg: AbsMsg::VoteReq {
                        from: (from - 1) as int,
                        term: term as nat,
                        last_log_term: last_log_term as nat,
                        last_log_idx: last_log_idx as nat,
                    },
                }],
            ),
            grows(old(self).recvd_seq(), final(self).recvd_seq()),
            out.spec_wf(),
    {
        let wire_msg = NetMsg::VoteReq {
            term,
            last_log_idx,
            last_log_term,
            force_transfer,
        };
        self.accept_wire_recv(from, wire_msg);
        let ghost old_st = self.state;
        let ghost old_view = self.view_state();
        let ghost n = self.n@;
        let ghost voters = self.voters@;

        let mut out = StepEffects::new();
        proof {
            lemma_static_voters_props(voters, n);
            NodeSet::lemma_empty_bits();
        }
        handle_net_vote_req(
            &mut self.state,
            from,
            term,
            last_log_term,
            last_log_idx,
            force_transfer,
            now,
            &mut out,
        );
        proof {
            self.lemma_recv_vote_req_proof(
                old_st,
                old_view,
                from,
                term,
                last_log_term,
                last_log_idx,
                force_transfer,
                now,
                &out,
            );
        }
        self.emit_wire_sends(&out);
        out
    }

    // -----------------------------------------------------------------------
    // Wave 1 Entry Point 9: `recv_vote_resp`
    // -----------------------------------------------------------------------

    /// Isolated promotion sub-proof for [`Self::recv_vote_resp`] when Candidate reaches quorum.
    #[verifier::spinoff_prover]
    proof fn lemma_recv_vote_resp_promote(
        tracked &mut self,
        old_st: NodeState,
        old_view: AbsNodeState,
        from: NodeId,
        term: Term,
        out: &StepEffects,
    )
        requires
            old(self).glog_handle().start() == init_node_state(),
            old(self).glog_handle().consts() == old(self).consts(),
            fully_closed::<UnanimeProto>(old(self).glog_seq()),
            old(self).glog_handle().perm() is None,
            routed::<UnanimeProto>(old(self).glog_seq()),
            UnanimeProto::node_scope(old(self).cfg(), old(self).node_id(), old(self).glog_seq()),
            sends_recorded::<UnanimeProto, UnanimeBridge>(
                UnanimeBridge,
                old(self).cfg(),
                old(self).node_id(),
                old(self).glog_seq(),
                old(self).sent_seq(),
            ),
            recvs_read::<UnanimeProto, UnanimeBridge>(
                UnanimeBridge,
                old(self).cfg(),
                old(self).node_id(),
                old(self).glog_seq(),
                old(self).recvd_seq(),
            ),
            old_view == replay_from::<UnanimeProto>(init_node_state(), old(self).glog_seq()),
            old_view == view_node_state(&old_st, old(self).book_state(), old(self).cluster_n()),
            1 <= old(self).cluster_n() <= 7,
            1 <= old_st.cfg.self_id as int <= old(self).cluster_n(),
            old_st.cfg == old(self).spec_state().cfg,
            old_st.cfg.clock_mode == ClockMode::BoundedUncertainty,
            old_st.cfg.lease_delta as nat == old(self).cluster_lease_delta(),
            old(self).cluster_voters().spec_bits() == spec_static_voters_bits(old(self).cluster_n()),
            old_st.persisted.log.spec_wf(),
            old_st.persisted.log.spec_wave1_clean(),
            old_st.volatile.vol_log.spec_wf(),
            old_st.volatile.vol_log.spec_wave1_clean(),
            old_st.volatile.vol_log.spec_anchor() == old_st.persisted.log.spec_anchor(),
            old_st.persisted.log.spec_anchor().membership == spec_static_membership(old(self).cluster_voters()),
            old_st.persisted.log.spec_anchor().dedup_ring.spec_wf(),
            old_st.volatile.role == Role::Candidate,
            old_st.volatile.halted is None,
            !old_st.volatile.removal_latch,
            old_st.volatile.end_lease_proposed_term == 0,
            old_st.volatile.end_lease_committed_term == 0,
            old_st.volatile.ctrl_query.target_index == 0,
            old_st.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
            old_st.volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
            1 <= old_st.volatile.next_persist_id < u64::MAX - 1,
            old_st.persisted.term == old_st.volatile.staged_term,
            old_st.persisted.voted_for != 0 ==> old_st.persisted.voted_for == old_st.volatile.staged_voted_for,
            old_st.volatile.commit_index <= MAX_LOG_WINDOW as u64,
            forall|k: int| 0 <= k < old_st.volatile.spec_pending_sends_len() ==>
                !old(self).book_state().wal_pids.contains_key(#[trigger] old_st.volatile.spec_pending_sends()[k].persist_id),
            forall|k: int| 0 <= k < old_st.volatile.spec_pending_wal_writes_len() ==> {
                let pw = #[trigger] old_st.volatile.spec_pending_wal_writes()[k];
                pw.entry.index <= MAX_LOG_WINDOW as u64
                && 1 <= pw.persist_id < old_st.volatile.next_persist_id
                && old(self).book_state().wal_pids.contains_key(pw.persist_id)
                && old(self).book_state().wal_pids[pw.persist_id] == (pw.entry.index as nat, pw.entry.term as nat)
            },
            forall|j: int| 0 <= j < old_st.persisted.log.spec_len() ==>
                old_st.persisted.log.spec_entries()[j].ts.earliest <= old_st.persisted.log.spec_entries()[j].ts.latest,
            book_ok(old(self).book_state()),
            forall|t: nat, v: int| old(self).book_state().hs_reqs.contains((t, v)) ==> t <= old_st.volatile.staged_term as nat,
            forall|v: int| old(self).book_state().hs_reqs.contains((old_st.volatile.staged_term as nat, v)) && v != -1 ==>
                v == view_opt_node(old_st.volatile.staged_voted_for),
            forall|p: PersistId| old(self).book_state().hs_pids.contains_key(p) ==>
                p < old_st.volatile.next_persist_id && old(self).book_state().hs_pids[p].0 <= old_st.volatile.staged_term as nat,
            forall|p: PersistId| old(self).book_state().wal_pids.contains_key(p) ==> p < old_st.volatile.next_persist_id,
            pending_sends_wf(&old_st, old(self).book_state(), old(self).cluster_n()),
            1 <= from as int <= old(self).cluster_n(),
            term == old_st.volatile.staged_term,
            old_st.volatile.vol_log.spec_anchor().membership.spec_is_quorum(old_st.volatile.votes_granted.spec_insert(from)),
            old(self).recvd_seq().contains(AbsPkt {
                src: (from - 1) as int,
                dst: old(self).node_id(),
                msg: AbsMsg::VoteResp {
                    from: (from - 1) as int,
                    to: old(self).node_id(),
                    term: term as nat,
                    granted: true,
                },
            }),
            old(self).spec_state().persisted == old_st.persisted,
            old(self).spec_state().volatile.vol_log == old_st.persisted.log,
            old(self).spec_state().volatile.role == Role::Leader,
            old(self).spec_state().volatile.staged_term == old_st.volatile.staged_term,
            old(self).spec_state().volatile.staged_voted_for == old_st.volatile.staged_voted_for,
            old(self).spec_state().volatile.votes_granted == old_st.volatile.votes_granted.spec_insert(from),
            old(self).spec_state().volatile.commit_index == old_st.volatile.commit_index,
            old(self).spec_state().volatile.spec_staged_leader_commit() == old_st.volatile.commit_index,
            old(self).spec_state().volatile.halted == old_st.volatile.halted,
            old(self).spec_state().volatile.removal_latch == old_st.volatile.removal_latch,
            old(self).spec_state().volatile.end_lease_proposed_term == old_st.volatile.end_lease_proposed_term,
            old(self).spec_state().volatile.end_lease_committed_term == old_st.volatile.end_lease_committed_term,
            old(self).spec_state().volatile.observed_max_clock >= old_st.volatile.observed_max_clock,
            old(self).spec_state().volatile.ctrl_query.target_index == 0,
            old(self).spec_state().volatile.spec_notified_departures() == NodeSet::spec_empty(),
            forall|k: int| 0 <= k < MAX_PEERS as int ==> old(self).spec_state().volatile.pending_departed_commit[k] == 0u64,
            old(self).spec_state().volatile.dedup.spec_wf(),
            old(self).spec_state().volatile.next_persist_id == old_st.volatile.next_persist_id,
            old(self).spec_state().volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
            old(self).spec_state().volatile.spec_pending_wal_writes_len() == 0,
            forall|k: int| 0 <= k < old(self).spec_state().volatile.spec_pending_sends_len() ==>
                old_st.volatile.spec_pending_sends().contains(old(self).spec_state().volatile.spec_pending_sends()[k]),
            spec_preserves_non_wal_sends(
                old_st.volatile.spec_pending_sends(),
                old_st.volatile.spec_pending_wal_writes(),
                old(self).spec_state().volatile.spec_pending_sends(),
            ),
            forall|k: int| 0 <= k < MAX_PEERS as int ==>
                old(self).spec_state().volatile.peers[k].match_index == (if k + 1 == old_st.cfg.self_id as int {
                    old_st.persisted.log.spec_last_index()
                } else {
                    0u64
                }),
            out.spec_wf(),
            forall|k: int| 0 <= k < out.spec_len() ==> match #[trigger] out.spec_effects()[k] {
                Effect::NetSendControl { to, msg: m } =>
                    to != old_st.cfg.self_id
                    && old_st.persisted.log.spec_anchor().membership.spec_all_members().spec_contains(to)
                    && m == (NetMsg::AppendReq {
                        term: old_st.volatile.staged_term,
                        prev_idx: old_st.persisted.log.spec_last_index(),
                        prev_term: old_st.persisted.log.spec_last_term(),
                        prev_hash: old_st.persisted.log.spec_last_hash(),
                        entry: None,
                        leader_commit: old_st.volatile.commit_index,
                    }),
                _ => false,
            },
        ensures
            final(self).node_inv(),
            final(self).spec_state() == old(self).spec_state(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            final(self).sent_seq() == old(self).sent_seq(),
            final(self).recvd_seq() == old(self).recvd_seq(),
            grows(old(self).glog_seq(), final(self).glog_seq()),
            forall|k: int| 0 <= k < view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects()).len() ==>
                UnanimeBridge.recorded(
                    final(self).cfg(),
                    final(self).node_id(),
                    final(self).glog_seq(),
                    #[trigger] view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects())[k],
                ),
    {
        let n = self.n@;
        let voters = self.voters@;
        let id = self.node_id();
        let old_bk = self.book@@;
        let old_log = self.glog@@;
        let from_id = (from - 1) as int;
        let opener = Entry::<UnanimeProto>::Recv(
            from_id,
            AbsMsg::VoteResp {
                from: from_id,
                to: id,
                term: term as nat,
                granted: true,
            },
        );
        let label = UnanimeLabel::RecvVoteResp {
            from: from_id,
            term: term as nat,
            granted: true,
        };
        lemma_label_compatible_recv_vote_resp(from_id, id, term as nat, true);
        lemma_static_voters_props(voters, n);
        let new_votes = old_st.volatile.votes_granted.spec_insert(from);
        NodeSet::lemma_insert_set(old_st.volatile.votes_granted, from, n);
        new_votes.lemma_static_quorum_iff(voters, n);
        assert(is_quorum(old_view.votes_granted.insert(from_id), n));

        lemma_view_match_index_upto_props(&self.state, n);
        let exp_m = if old_view.pers_log.len() > 0 {
            Map::<int, nat>::empty().insert(id, old_view.pers_log.len())
        } else {
            Map::<int, nat>::empty()
        };
        assert(view_match_index(&self.state, n) =~= exp_m);
        lemma_view_pending_hs_sends_eq_non_wal(&old_st, &self.state, old_bk, old_bk);
        lemma_view_pending_sends_upto_mem(&self.state, old_bk.hs_pids, self.state.volatile.spec_pending_sends_len(), false);
        assert(view_pending_wal_sends(&self.state, old_bk.hs_pids) =~= Set::<AbsMsg>::empty()) by {
            assert forall|m: AbsMsg| !view_pending_wal_sends(&self.state, old_bk.hs_pids).contains(m) by {
                if view_pending_wal_sends(&self.state, old_bk.hs_pids).contains(m) {
                    let k = choose|k: int| 0 <= k < self.state.volatile.spec_pending_sends_len() && {
                        let ps = #[trigger] self.state.volatile.spec_pending_sends()[k];
                        ps.persist_id != 0 && !old_bk.hs_pids.contains_key(ps.persist_id)
                            && view_net_msg(self.state.cfg.self_id, ps.to, ps.msg) == Some(m)
                    };
                    let ps = self.state.volatile.spec_pending_sends()[k];
                    let j = choose|j: int| 0 <= j < old_st.volatile.spec_pending_sends().len()
                        && old_st.volatile.spec_pending_sends()[j] == ps;
                    assert(0 <= j < old_st.volatile.spec_pending_sends_len());
                    assert(!old_bk.wal_pids.contains_key(old_st.volatile.spec_pending_sends()[j].persist_id));
                    reveal(pending_sends_wf);
                }
            }
        }
        lemma_pending_sends_wf_subset(&old_st, &self.state, old_bk, old_bk, n);
        assert(self.node_wave1_wf()) by {
            assert forall|k: int| 0 <= k < self.state.volatile.spec_pending_sends_len() implies
                !old_bk.wal_pids.contains_key(#[trigger] self.state.volatile.spec_pending_sends()[k].persist_id) by {
                let ps = self.state.volatile.spec_pending_sends()[k];
                let j = choose|j: int| 0 <= j < old_st.volatile.spec_pending_sends().len()
                    && old_st.volatile.spec_pending_sends()[j] == ps;
                assert(0 <= j < old_st.volatile.spec_pending_sends_len());
                assert(old_st.volatile.spec_pending_sends()[j] == ps);
            }
        }
        let pkts = view_effects_pkts(old_st.cfg.self_id, out.spec_effects());
        let sends = pkts_to_sends(pkts);
        let msg_seq = Seq::new(sends.len(), |k: int| sends[k].1);
        let hb = AbsMsg::Heartbeat {
            from: id,
            term: old_view.vol_term,
            prev_idx: old_view.pers_log.len(),
            prev_term: log_last_term(old_view.pers_log),
            leader_commit: old_view.commit_index,
        };
        lemma_view_effects_pkts_mem(old_st.cfg.self_id, out.spec_effects());
        assert forall|k: int| 0 <= k < sends.len() implies
            0 <= (#[trigger] sends[k]).0 < n
            && msg_dst_matches(sends[k].0, sends[k].1)
            && sends[k].1 == hb by {
            let p = pkts[k];
            let j = choose|j: int| 0 <= j < out.spec_len()
                && view_effect_pkt(old_st.cfg.self_id, #[trigger] out.spec_effects()[j]) == Some(p);
            assert(view_effect_pkt(old_st.cfg.self_id, out.spec_effects()[j]) == Some(p));
        }
        assert forall|k: int| 0 <= k < msg_seq.len() implies #[trigger] msg_seq[k] == hb by {
            assert(sends[k].1 == hb);
        }
        let s_ = self.view_state();
        assert(s_.votes_granted == old_view.votes_granted.insert(from_id));
        assert(s_.pending_wal_sends.subset_of(Set::empty()));
        assert(unanime_action_holds(label, old_view, s_, self.consts(), msg_seq));
        record_action_segment(
            self.glog.borrow_mut(),
            opener,
            label,
            s_,
            sends,
            Seq::empty(),
            Seq::empty(),
        );
        lemma_sends_recorded_mono(self.cfg(), id, old_log, self.glog@@, self.sent@@);
        lemma_recvs_read_after_segment(self.cfg(), id, old_log, self.glog@@, opener, self.recvd@@);
        assert forall|k: int| 0 <= k < pkts.len() implies
            UnanimeBridge.recorded(self.cfg(), id, self.glog@@, #[trigger] pkts[k]) by {
            assert(AbsPkt { src: id, dst: sends[k].0, msg: sends[k].1 } == pkts[k]);
        }
    }

    /// Isolated proof helper for [`Self::recv_vote_resp`].
    #[verifier::spinoff_prover]
    proof fn lemma_recv_vote_resp_proof(
        tracked &mut self,
        old_st: NodeState,
        old_view: AbsNodeState,
        from: NodeId,
        term: Term,
        granted: bool,
        out: &StepEffects,
    )
        requires
            old(self).glog_handle().start() == init_node_state(),
            old(self).glog_handle().consts() == old(self).consts(),
            fully_closed::<UnanimeProto>(old(self).glog_seq()),
            old(self).glog_handle().perm() is None,
            routed::<UnanimeProto>(old(self).glog_seq()),
            UnanimeProto::node_scope(old(self).cfg(), old(self).node_id(), old(self).glog_seq()),
            sends_recorded::<UnanimeProto, UnanimeBridge>(
                UnanimeBridge,
                old(self).cfg(),
                old(self).node_id(),
                old(self).glog_seq(),
                old(self).sent_seq(),
            ),
            recvs_read::<UnanimeProto, UnanimeBridge>(
                UnanimeBridge,
                old(self).cfg(),
                old(self).node_id(),
                old(self).glog_seq(),
                old(self).recvd_seq(),
            ),
            old_view == replay_from::<UnanimeProto>(init_node_state(), old(self).glog_seq()),
            old_view == view_node_state(&old_st, old(self).book_state(), old(self).cluster_n()),
            1 <= old(self).cluster_n() <= 7,
            1 <= old_st.cfg.self_id as int <= old(self).cluster_n(),
            old_st.cfg == old(self).spec_state().cfg,
            old_st.cfg.clock_mode == ClockMode::BoundedUncertainty,
            old_st.cfg.lease_delta as nat == old(self).cluster_lease_delta(),
            old(self).cluster_voters().spec_bits() == spec_static_voters_bits(old(self).cluster_n()),
            old_st.persisted.log.spec_wf(),
            old_st.persisted.log.spec_wave1_clean(),
            old_st.volatile.vol_log.spec_wf(),
            old_st.volatile.vol_log.spec_wave1_clean(),
            old_st.volatile.vol_log.spec_anchor() == old_st.persisted.log.spec_anchor(),
            old_st.persisted.log.spec_anchor().membership == spec_static_membership(old(self).cluster_voters()),
            old_st.persisted.log.spec_anchor().dedup_ring.spec_wf(),
            old_st.volatile.role != Role::RecoveringHead,
            old_st.volatile.role != Role::PreCandidate,
            old_st.volatile.halted is None,
            !old_st.volatile.removal_latch,
            old_st.volatile.end_lease_proposed_term == 0,
            old_st.volatile.end_lease_committed_term == 0,
            old_st.volatile.ctrl_query.target_index == 0,
            old_st.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
            old_st.volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
            1 <= old_st.volatile.next_persist_id < u64::MAX - 1,
            old_st.persisted.term <= old_st.volatile.staged_term,
            old_st.persisted.term == old_st.volatile.staged_term && old_st.persisted.voted_for != 0 ==>
                old_st.persisted.voted_for == old_st.volatile.staged_voted_for,
            old_st.volatile.commit_index <= MAX_LOG_WINDOW as u64,
            old_st.volatile.role == Role::Leader ==> (
                old_st.persisted.term == old_st.volatile.staged_term
                && old_st.persisted.log.spec_len() <= old_st.volatile.vol_log.spec_len()
                && (forall|j: int| 0 <= j < old_st.persisted.log.spec_len() ==>
                    old_st.persisted.log.spec_entries()[j] == old_st.volatile.vol_log.spec_entries()[j])
                && old_st.volatile.peers[(old_st.cfg.self_id - 1) as int].match_index == old_st.persisted.log.spec_last_index()
                && old_st.volatile.spec_pending_wal_writes_len() == 0
            ),
            old_st.volatile.role != Role::Follower ==> (
                forall|k: int| 0 <= k < old_st.volatile.spec_pending_sends_len() ==>
                    !old(self).book_state().wal_pids.contains_key(#[trigger] old_st.volatile.spec_pending_sends()[k].persist_id)
            ),
            forall|k: int| 0 <= k < old_st.volatile.spec_pending_wal_writes_len() ==> {
                let pw = #[trigger] old_st.volatile.spec_pending_wal_writes()[k];
                pw.entry.index <= MAX_LOG_WINDOW as u64
                && 1 <= pw.persist_id < old_st.volatile.next_persist_id
                && old(self).book_state().wal_pids.contains_key(pw.persist_id)
                && old(self).book_state().wal_pids[pw.persist_id] == (pw.entry.index as nat, pw.entry.term as nat)
            },
            forall|j: int| 0 <= j < old_st.persisted.log.spec_len() && j < old_st.volatile.vol_log.spec_len()
                && old_st.persisted.log.spec_entries()[j].term == old_st.volatile.vol_log.spec_entries()[j].term
                ==> old_st.persisted.log.spec_entries()[j].entry_hash == old_st.volatile.vol_log.spec_entries()[j].entry_hash,
            forall|j: int| 0 <= j < old_st.persisted.log.spec_len() ==>
                old_st.persisted.log.spec_entries()[j].ts.earliest <= old_st.persisted.log.spec_entries()[j].ts.latest,
            forall|j: int| 0 <= j < old_st.volatile.vol_log.spec_len() ==>
                old_st.volatile.vol_log.spec_entries()[j].ts.earliest <= old_st.volatile.vol_log.spec_entries()[j].ts.latest,
            book_ok(old(self).book_state()),
            forall|t: nat, v: int| old(self).book_state().hs_reqs.contains((t, v)) ==> t <= old_st.volatile.staged_term as nat,
            forall|v: int| old(self).book_state().hs_reqs.contains((old_st.volatile.staged_term as nat, v)) && v != -1 ==>
                v == view_opt_node(old_st.volatile.staged_voted_for),
            forall|p: PersistId| old(self).book_state().hs_pids.contains_key(p) ==>
                p < old_st.volatile.next_persist_id && old(self).book_state().hs_pids[p].0 <= old_st.volatile.staged_term as nat,
            forall|p: PersistId| old(self).book_state().wal_pids.contains_key(p) ==> p < old_st.volatile.next_persist_id,
            pending_sends_wf(&old_st, old(self).book_state(), old(self).cluster_n()),
            1 <= from as int <= old(self).cluster_n(),
            old(self).recvd_seq().contains(AbsPkt {
                src: (from - 1) as int,
                dst: old(self).node_id(),
                msg: AbsMsg::VoteResp {
                    from: (from - 1) as int,
                    to: old(self).node_id(),
                    term: term as nat,
                    granted,
                },
            }),
            // Postconditions from `handle_net_vote_resp`:
            old(self).spec_state().persisted == old_st.persisted,
            old(self).spec_state().volatile.vol_log.spec_wave1_clean(),
            old(self).spec_state().volatile.vol_log.spec_anchor() == old_st.volatile.vol_log.spec_anchor(),
            old(self).spec_state().volatile.role != Role::RecoveringHead,
            old(self).spec_state().volatile.role != Role::PreCandidate,
            old(self).spec_state().volatile.removal_latch == old_st.volatile.removal_latch,
            old(self).spec_state().volatile.end_lease_proposed_term == old_st.volatile.end_lease_proposed_term,
            old(self).spec_state().volatile.end_lease_committed_term == old_st.volatile.end_lease_committed_term,
            old(self).spec_state().volatile.observed_max_clock >= old_st.volatile.observed_max_clock,
            old(self).spec_state().volatile.ctrl_query.target_index == 0,
            old(self).spec_state().volatile.spec_notified_departures() == NodeSet::spec_empty(),
            forall|k: int| 0 <= k < MAX_PEERS as int ==> old(self).spec_state().volatile.pending_departed_commit[k] == 0u64,
            old(self).spec_state().volatile.dedup.spec_wf(),
            old(self).spec_state().volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
            old(self).spec_state().volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
            out.spec_wf(),
            if term > old_st.volatile.staged_term {
                let pid = old_st.volatile.next_persist_id;
                &&& old(self).spec_state().volatile.next_persist_id == old_st.volatile.next_persist_id + 1
                &&& old(self).spec_state().volatile.role == Role::Follower
                &&& old(self).spec_state().volatile.staged_term == term
                &&& old(self).spec_state().volatile.staged_voted_for == 0
                &&& old(self).spec_state().volatile.vol_log == old_st.persisted.log
                &&& old(self).spec_state().volatile.commit_index == old_st.volatile.commit_index
                &&& old(self).spec_state().volatile.spec_staged_leader_commit() == old_st.volatile.commit_index
                &&& old(self).spec_state().volatile.votes_granted == NodeSet::spec_empty()
                &&& old(self).spec_state().volatile.spec_pending_sends_len() == 0
                &&& old(self).spec_state().volatile.spec_pending_wal_writes_len() == 0
                &&& old(self).spec_state().volatile.halted == old_st.volatile.halted
                &&& (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                    old(self).spec_state().volatile.peers[k].match_index == old_st.volatile.peers[k].match_index)
                &&& (forall|k: int| 0 <= k < out.spec_len() ==>
                    (#[trigger] out.spec_effects()[k]) == (Effect::PersistHardState {
                        persist_id: pid,
                        term,
                        voted_for: 0,
                    }))
            } else if old_st.volatile.role == Role::Candidate && term == old_st.volatile.staged_term && granted {
                let new_votes = old_st.volatile.votes_granted.spec_insert(from);
                let promote = old_st.volatile.vol_log.spec_anchor().membership.spec_is_quorum(new_votes)
                    && old_st.persisted.term == old_st.volatile.staged_term;
                &&& old(self).spec_state().volatile.next_persist_id == old_st.volatile.next_persist_id
                &&& old(self).spec_state().volatile.staged_term == old_st.volatile.staged_term
                &&& old(self).spec_state().volatile.staged_voted_for == old_st.volatile.staged_voted_for
                &&& old(self).spec_state().volatile.votes_granted == new_votes
                &&& old(self).spec_state().volatile.commit_index == old_st.volatile.commit_index
                &&& old(self).spec_state().volatile.halted == old_st.volatile.halted
                &&& (!promote ==> (
                    old(self).spec_state().volatile.role == Role::Candidate
                    && old(self).spec_state().volatile.vol_log == old_st.volatile.vol_log
                    && old(self).spec_state().volatile.spec_staged_leader_commit() == old_st.volatile.spec_staged_leader_commit()
                    && old(self).spec_state().volatile.spec_pending_sends() == old_st.volatile.spec_pending_sends()
                    && old(self).spec_state().volatile.spec_pending_wal_writes() == old_st.volatile.spec_pending_wal_writes()
                    && (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                        old(self).spec_state().volatile.peers[k].match_index == old_st.volatile.peers[k].match_index)
                    && out.spec_effects() == Seq::<Effect>::empty()
                ))
                &&& (promote ==> (
                    old(self).spec_state().volatile.role == Role::Leader
                    && old(self).spec_state().volatile.vol_log == old_st.persisted.log
                    && old(self).spec_state().volatile.spec_staged_leader_commit() == old_st.volatile.commit_index
                    && old(self).spec_state().volatile.spec_pending_wal_writes_len() == 0
                    && (forall|k: int| 0 <= k < old(self).spec_state().volatile.spec_pending_sends_len() ==>
                        old_st.volatile.spec_pending_sends().contains(old(self).spec_state().volatile.spec_pending_sends()[k]))
                    && spec_preserves_non_wal_sends(
                        old_st.volatile.spec_pending_sends(),
                        old_st.volatile.spec_pending_wal_writes(),
                        old(self).spec_state().volatile.spec_pending_sends(),
                    )
                    && (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                        old(self).spec_state().volatile.peers[k].match_index == (if k + 1 == old_st.cfg.self_id as int {
                            old_st.persisted.log.spec_last_index()
                        } else {
                            0u64
                        }))
                    && (forall|k: int| 0 <= k < out.spec_len() ==> match #[trigger] out.spec_effects()[k] {
                        Effect::NetSendControl { to, msg: m } =>
                            to != old_st.cfg.self_id
                            && old_st.persisted.log.spec_anchor().membership.spec_all_members().spec_contains(to)
                            && m == (NetMsg::AppendReq {
                                term: old_st.volatile.staged_term,
                                prev_idx: old_st.persisted.log.spec_last_index(),
                                prev_term: old_st.persisted.log.spec_last_term(),
                                prev_hash: old_st.persisted.log.spec_last_hash(),
                                entry: None,
                                leader_commit: old_st.volatile.commit_index,
                            }),
                        _ => false,
                    })
                ))
            } else {
                old(self).spec_state().volatile.next_persist_id == old_st.volatile.next_persist_id
                && old(self).spec_state().volatile.role == old_st.volatile.role
                && old(self).spec_state().volatile.staged_term == old_st.volatile.staged_term
                && old(self).spec_state().volatile.staged_voted_for == old_st.volatile.staged_voted_for
                && old(self).spec_state().volatile.vol_log == old_st.volatile.vol_log
                && old(self).spec_state().volatile.commit_index == old_st.volatile.commit_index
                && old(self).spec_state().volatile.spec_staged_leader_commit() == old_st.volatile.spec_staged_leader_commit()
                && old(self).spec_state().volatile.votes_granted == old_st.volatile.votes_granted
                && old(self).spec_state().volatile.spec_pending_sends() == old_st.volatile.spec_pending_sends()
                && old(self).spec_state().volatile.spec_pending_wal_writes() == old_st.volatile.spec_pending_wal_writes()
                && old(self).spec_state().volatile.halted == old_st.volatile.halted
                && (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                    old(self).spec_state().volatile.peers[k].match_index == old_st.volatile.peers[k].match_index)
                && out.spec_effects() == Seq::<Effect>::empty()
            },
        ensures
            final(self).node_inv(),
            final(self).spec_state() == old(self).spec_state(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            final(self).sent_seq() == old(self).sent_seq(),
            final(self).recvd_seq() == old(self).recvd_seq(),
            grows(old(self).glog_seq(), final(self).glog_seq()),
            forall|k: int| 0 <= k < view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects()).len() ==>
                UnanimeBridge.recorded(
                    final(self).cfg(),
                    final(self).node_id(),
                    final(self).glog_seq(),
                    #[trigger] view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects())[k],
                ),
    {
        let n = self.n@;
        let voters = self.voters@;
        let id = self.node_id();
        let old_bk = self.book@@;
        let old_log = self.glog@@;
        let from_id = (from - 1) as int;
        let opener = Entry::<UnanimeProto>::Recv(
            from_id,
            AbsMsg::VoteResp {
                from: from_id,
                to: id,
                term: term as nat,
                granted,
            },
        );
        let label = UnanimeLabel::RecvVoteResp {
            from: from_id,
            term: term as nat,
            granted,
        };
        lemma_label_compatible_recv_vote_resp(from_id, id, term as nat, granted);
        lemma_static_voters_props(voters, n);
        NodeSet::lemma_empty_bits();
        NodeSet::lemma_empty_set(n);

        if term > old_st.volatile.staged_term {
            let pid = old_st.volatile.next_persist_id;
            let new_bk = PersistBookState {
                hs_reqs: old_bk.hs_reqs.insert((term as nat, -1int)),
                hs_pids: old_bk.hs_pids.insert(pid, (term as nat, -1int)),
                wal_pids: old_bk.wal_pids,
            };
            assert(!old_bk.hs_pids.contains_key(pid) && !old_bk.wal_pids.contains_key(pid));
            assert(book_step(old_bk, new_bk, self.state.volatile.next_persist_id));
            self.book.borrow_mut().update(new_bk, self.state.volatile.next_persist_id);
            assert(pending_sends_wf(&self.state, new_bk, n)) by { reveal(pending_sends_wf); }
            lemma_view_match_index_eq(&old_st, &self.state, n);
            lemma_view_effects_pkts_empty(old_st.cfg.self_id, out.spec_effects());
            assert(self.node_wave1_wf());
            let s_ = self.view_state();
            assert(unanime_action_holds(label, old_view, s_, self.consts(), Seq::empty()));
            record_zero_send_segment(
                self.glog.borrow_mut(),
                opener,
                label,
                s_,
                Seq::empty(),
                seq![UnanimeMark::ExposeHardState(term as nat, -1int)],
            );
            lemma_sends_recorded_mono(self.cfg(), id, old_log, self.glog@@, self.sent@@);
            lemma_recvs_read_after_segment(self.cfg(), id, old_log, self.glog@@, opener, self.recvd@@);
        } else if old_st.volatile.role == Role::Candidate && term == old_st.volatile.staged_term && granted {
            let new_votes = old_st.volatile.votes_granted.spec_insert(from);
            NodeSet::lemma_insert_set(old_st.volatile.votes_granted, from, n);
            assert(new_votes.spec_set(n) == old_view.votes_granted.insert(from_id));
            new_votes.lemma_static_quorum_iff(voters, n);
            let promote_c = old_st.volatile.vol_log.spec_anchor().membership.spec_is_quorum(new_votes)
                && old_st.persisted.term == old_st.volatile.staged_term;
            let promote_a = is_quorum(old_view.votes_granted.insert(from_id), n)
                && old_view.pers_term == old_view.vol_term;
            assert(promote_c == promote_a);

            if promote_c {
                self.lemma_recv_vote_resp_promote(old_st, old_view, from, term, out);
            } else {
                lemma_view_match_index_eq(&old_st, &self.state, n);
                lemma_pending_sends_len_eq(&self.state.volatile, &old_st.volatile);
                lemma_pending_wal_writes_len_eq(&self.state.volatile, &old_st.volatile);
                lemma_view_pending_sends_eq(&old_st, &self.state, old_bk.hs_pids, old_bk.hs_pids, true);
                lemma_view_pending_sends_eq(&old_st, &self.state, old_bk.hs_pids, old_bk.hs_pids, false);
                lemma_pending_sends_wf_subset(&old_st, &self.state, old_bk, old_bk, n);
                lemma_view_effects_pkts_empty(old_st.cfg.self_id, out.spec_effects());
                assert(self.node_wave1_wf());
                let s_ = self.view_state();
                assert(unanime_action_holds(label, old_view, s_, self.consts(), Seq::empty()));
                record_zero_send_segment(
                    self.glog.borrow_mut(),
                    opener,
                    label,
                    s_,
                    Seq::empty(),
                    Seq::empty(),
                );
                lemma_sends_recorded_mono(self.cfg(), id, old_log, self.glog@@, self.sent@@);
                lemma_recvs_read_after_segment(self.cfg(), id, old_log, self.glog@@, opener, self.recvd@@);
            }
        } else {
            lemma_view_match_index_eq(&old_st, &self.state, n);
            lemma_pending_sends_len_eq(&self.state.volatile, &old_st.volatile);
            lemma_pending_wal_writes_len_eq(&self.state.volatile, &old_st.volatile);
            lemma_view_pending_sends_eq(&old_st, &self.state, old_bk.hs_pids, old_bk.hs_pids, true);
            lemma_view_pending_sends_eq(&old_st, &self.state, old_bk.hs_pids, old_bk.hs_pids, false);
            lemma_pending_sends_wf_subset(&old_st, &self.state, old_bk, old_bk, n);
            lemma_view_effects_pkts_empty(old_st.cfg.self_id, out.spec_effects());
            assert(self.node_wave1_wf());
            let s_ = self.view_state();
            assert(unanime_action_holds(label, old_view, s_, self.consts(), Seq::empty()));
            record_zero_send_segment(
                self.glog.borrow_mut(),
                opener,
                label,
                s_,
                Seq::empty(),
                Seq::empty(),
            );
            lemma_sends_recorded_mono(self.cfg(), id, old_log, self.glog@@, self.sent@@);
            lemma_recvs_read_after_segment(self.cfg(), id, old_log, self.glog@@, opener, self.recvd@@);
        }
    }

    /// **Wave 1 Entry Point 9 (`RecvVoteResp` — Candidate election & quorum promotion):**
    /// Accepts an inbound `VoteResp` via `accept_wire_recv`, handles higher-term step-down
    /// (`ExposeHardState`) or quorum promotion to Leader (emitting initial Heartbeats only
    /// once `persisted.term == staged_term`), records `RecvVoteResp`, and crosses wire sends.
    #[verifier::spinoff_prover]
    pub fn recv_vote_resp(
        &mut self,
        from: NodeId,
        term: Term,
        granted: bool,
        voter_clock: u64,
        now: ClockInterval,
    ) -> (out: StepEffects)
        requires
            old(self).node_inv(),
            1 <= from as int <= old(self).cluster_n(),
            old(self).spec_state().volatile.spec_next_persist_id() < u64::MAX - 1,
        ensures
            final(self).node_inv(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            grows(old(self).glog_seq(), final(self).glog_seq()),
            sent_gains(
                old(self).sent_seq(),
                final(self).sent_seq(),
                view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects()),
            ),
            grows(old(self).sent_seq(), final(self).sent_seq()),
            recvd_gains(
                old(self).recvd_seq(),
                final(self).recvd_seq(),
                seq![AbsPkt {
                    src: (from - 1) as int,
                    dst: old(self).node_id(),
                    msg: AbsMsg::VoteResp {
                        from: (from - 1) as int,
                        to: old(self).node_id(),
                        term: term as nat,
                        granted,
                    },
                }],
            ),
            grows(old(self).recvd_seq(), final(self).recvd_seq()),
            out.spec_wf(),
    {
        let wire_msg = NetMsg::VoteResp {
            term,
            granted,
            voter_clock,
        };
        self.accept_wire_recv(from, wire_msg);
        let ghost old_st = self.state;
        let ghost old_view = self.view_state();
        let ghost n = self.n@;
        let ghost voters = self.voters@;

        let mut out = StepEffects::new();
        proof {
            lemma_static_voters_props(voters, n);
            NodeSet::lemma_empty_bits();
        }
        handle_net_vote_resp(
            &mut self.state,
            from,
            term,
            granted,
            voter_clock,
            now,
            &mut out,
        );
        proof {
            self.lemma_recv_vote_resp_proof(old_st, old_view, from, term, granted, &out);
        }
        self.emit_wire_sends(&out);
        out
    }

    // -----------------------------------------------------------------------
    // Wave 1 Entry Point 11: `recv_append_resp`
    // -----------------------------------------------------------------------

    /// Isolated proof helper for [`Self::recv_append_resp`].
    #[verifier::spinoff_prover]
    proof fn lemma_recv_append_resp_proof(
        tracked &mut self,
        old_st: NodeState,
        old_view: AbsNodeState,
        from: NodeId,
        term: Term,
        success: bool,
        match_idx: LogIndex,
        now: ClockInterval,
        out: &StepEffects,
    )
        requires
            old(self).glog_handle().start() == init_node_state(),
            old(self).glog_handle().consts() == old(self).consts(),
            fully_closed::<UnanimeProto>(old(self).glog_seq()),
            old(self).glog_handle().perm() is None,
            routed::<UnanimeProto>(old(self).glog_seq()),
            UnanimeProto::node_scope(old(self).cfg(), old(self).node_id(), old(self).glog_seq()),
            sends_recorded::<UnanimeProto, UnanimeBridge>(
                UnanimeBridge,
                old(self).cfg(),
                old(self).node_id(),
                old(self).glog_seq(),
                old(self).sent_seq(),
            ),
            recvs_read::<UnanimeProto, UnanimeBridge>(
                UnanimeBridge,
                old(self).cfg(),
                old(self).node_id(),
                old(self).glog_seq(),
                old(self).recvd_seq(),
            ),
            old_view == replay_from::<UnanimeProto>(init_node_state(), old(self).glog_seq()),
            old_view == view_node_state(&old_st, old(self).book_state(), old(self).cluster_n()),
            1 <= old(self).cluster_n() <= 7,
            1 <= old_st.cfg.self_id as int <= old(self).cluster_n(),
            old_st.cfg == old(self).spec_state().cfg,
            old_st.cfg.clock_mode == ClockMode::BoundedUncertainty,
            old_st.cfg.lease_delta as nat == old(self).cluster_lease_delta(),
            old(self).cluster_voters().spec_bits() == spec_static_voters_bits(old(self).cluster_n()),
            old_st.persisted.log.spec_wf(),
            old_st.persisted.log.spec_wave1_clean(),
            old_st.volatile.vol_log.spec_wf(),
            old_st.volatile.vol_log.spec_wave1_clean(),
            old_st.volatile.vol_log.spec_anchor() == old_st.persisted.log.spec_anchor(),
            old_st.persisted.log.spec_anchor().membership == spec_static_membership(old(self).cluster_voters()),
            old_st.persisted.log.spec_anchor().dedup_ring.spec_wf(),
            old_st.volatile.role != Role::RecoveringHead,
            old_st.volatile.role != Role::PreCandidate,
            old_st.volatile.halted is None,
            !old_st.volatile.removal_latch,
            old_st.volatile.end_lease_proposed_term == 0,
            old_st.volatile.end_lease_committed_term == 0,
            old_st.volatile.ctrl_query.target_index == 0,
            old_st.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
            old_st.volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
            1 <= old_st.volatile.next_persist_id < u64::MAX - 1,
            old_st.persisted.term <= old_st.volatile.staged_term,
            old_st.persisted.term == old_st.volatile.staged_term && old_st.persisted.voted_for != 0 ==>
                old_st.persisted.voted_for == old_st.volatile.staged_voted_for,
            old_st.volatile.commit_index <= MAX_LOG_WINDOW as u64,
            old_st.volatile.role == Role::Leader ==> (
                old_st.persisted.term == old_st.volatile.staged_term
                && old_st.persisted.log.spec_len() <= old_st.volatile.vol_log.spec_len()
                && (forall|j: int| 0 <= j < old_st.persisted.log.spec_len() ==>
                    old_st.persisted.log.spec_entries()[j] == old_st.volatile.vol_log.spec_entries()[j])
                && old_st.volatile.peers[(old_st.cfg.self_id - 1) as int].match_index == old_st.persisted.log.spec_last_index()
                && old_st.volatile.spec_pending_wal_writes_len() == 0
            ),
            old_st.volatile.role != Role::Follower ==> (
                forall|k: int| 0 <= k < old_st.volatile.spec_pending_sends_len() ==>
                    !old(self).book_state().wal_pids.contains_key(#[trigger] old_st.volatile.spec_pending_sends()[k].persist_id)
            ),
            forall|k: int| 0 <= k < old_st.volatile.spec_pending_wal_writes_len() ==> {
                let pw = #[trigger] old_st.volatile.spec_pending_wal_writes()[k];
                pw.entry.index <= MAX_LOG_WINDOW as u64
                && 1 <= pw.persist_id < old_st.volatile.next_persist_id
                && old(self).book_state().wal_pids.contains_key(pw.persist_id)
                && old(self).book_state().wal_pids[pw.persist_id] == (pw.entry.index as nat, pw.entry.term as nat)
            },
            forall|j: int| 0 <= j < old_st.persisted.log.spec_len() && j < old_st.volatile.vol_log.spec_len()
                && old_st.persisted.log.spec_entries()[j].term == old_st.volatile.vol_log.spec_entries()[j].term
                ==> old_st.persisted.log.spec_entries()[j].entry_hash == old_st.volatile.vol_log.spec_entries()[j].entry_hash,
            forall|j: int| 0 <= j < old_st.persisted.log.spec_len() ==>
                old_st.persisted.log.spec_entries()[j].ts.earliest <= old_st.persisted.log.spec_entries()[j].ts.latest,
            forall|j: int| 0 <= j < old_st.volatile.vol_log.spec_len() ==>
                old_st.volatile.vol_log.spec_entries()[j].ts.earliest <= old_st.volatile.vol_log.spec_entries()[j].ts.latest,
            book_ok(old(self).book_state()),
            forall|t: nat, v: int| old(self).book_state().hs_reqs.contains((t, v)) ==> t <= old_st.volatile.staged_term as nat,
            forall|v: int| old(self).book_state().hs_reqs.contains((old_st.volatile.staged_term as nat, v)) && v != -1 ==>
                v == view_opt_node(old_st.volatile.staged_voted_for),
            forall|p: PersistId| old(self).book_state().hs_pids.contains_key(p) ==>
                p < old_st.volatile.next_persist_id && old(self).book_state().hs_pids[p].0 <= old_st.volatile.staged_term as nat,
            forall|p: PersistId| old(self).book_state().wal_pids.contains_key(p) ==> p < old_st.volatile.next_persist_id,
            pending_sends_wf(&old_st, old(self).book_state(), old(self).cluster_n()),
            1 <= from as int <= old(self).cluster_n(),
            from != old_st.cfg.self_id,
            old(self).recvd_seq().contains(AbsPkt {
                src: (from - 1) as int,
                dst: old(self).node_id(),
                msg: if success && match_idx >= 1 {
                    AbsMsg::AppendResp {
                        from: (from - 1) as int,
                        to: old(self).node_id(),
                        term: term as nat,
                        match_idx: match_idx as nat,
                    }
                } else {
                    AbsMsg::AppendReject {
                        from: (from - 1) as int,
                        to: old(self).node_id(),
                        term: term as nat,
                    }
                },
            }),
            // Postconditions from `handle_net_append_resp`:
            old(self).spec_state().persisted == old_st.persisted,
            old(self).spec_state().volatile.vol_log.spec_wave1_clean(),
            old(self).spec_state().volatile.vol_log.spec_anchor() == old_st.volatile.vol_log.spec_anchor(),
            old(self).spec_state().volatile.role != Role::RecoveringHead,
            old(self).spec_state().volatile.role != Role::PreCandidate,
            old(self).spec_state().volatile.removal_latch == old_st.volatile.removal_latch,
            old(self).spec_state().volatile.end_lease_proposed_term == old_st.volatile.end_lease_proposed_term,
            old(self).spec_state().volatile.end_lease_committed_term == old_st.volatile.end_lease_committed_term,
            old(self).spec_state().volatile.observed_max_clock == old_st.volatile.observed_max_clock,
            old(self).spec_state().volatile.ctrl_query.target_index == 0,
            old(self).spec_state().volatile.spec_notified_departures() == NodeSet::spec_empty(),
            forall|k: int| 0 <= k < MAX_PEERS as int ==> old(self).spec_state().volatile.pending_departed_commit[k] == 0u64,
            old(self).spec_state().volatile.dedup.spec_wf(),
            old(self).spec_state().volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
            old(self).spec_state().volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
            out.spec_wf(),
            if term > old_st.volatile.staged_term {
                let pid = old_st.volatile.next_persist_id;
                &&& old(self).spec_state().volatile.next_persist_id == old_st.volatile.next_persist_id + 1
                &&& old(self).spec_state().volatile.role == Role::Follower
                &&& old(self).spec_state().volatile.staged_term == term
                &&& old(self).spec_state().volatile.staged_voted_for == 0
                &&& old(self).spec_state().volatile.vol_log == old_st.persisted.log
                &&& old(self).spec_state().volatile.commit_index == old_st.volatile.commit_index
                &&& old(self).spec_state().volatile.spec_staged_leader_commit() == old_st.volatile.commit_index
                &&& old(self).spec_state().volatile.votes_granted == NodeSet::spec_empty()
                &&& old(self).spec_state().volatile.spec_pending_sends_len() == 0
                &&& old(self).spec_state().volatile.spec_pending_wal_writes_len() == 0
                &&& old(self).spec_state().volatile.halted == old_st.volatile.halted
                &&& (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                    old(self).spec_state().volatile.peers[k].match_index == old_st.volatile.peers[k].match_index)
                &&& (forall|k: int| 0 <= k < out.spec_len() ==>
                    (#[trigger] out.spec_effects()[k]) == (Effect::PersistHardState {
                        persist_id: pid,
                        term,
                        voted_for: 0,
                    }))
            } else if old_st.volatile.role == Role::Leader && term == old_st.volatile.staged_term && success {
                let fi = (from - 1) as int;
                let new_m = if match_idx > old_st.volatile.peers[fi].match_index {
                    match_idx
                } else {
                    old_st.volatile.peers[fi].match_index
                };
                &&& old(self).spec_state().volatile.next_persist_id == old_st.volatile.next_persist_id
                &&& old(self).spec_state().volatile.spec_pending_wal_writes() == old_st.volatile.spec_pending_wal_writes()
                &&& old(self).spec_state().volatile.role == Role::Leader
                &&& old(self).spec_state().volatile.staged_term == old_st.volatile.staged_term
                &&& old(self).spec_state().volatile.staged_voted_for == old_st.volatile.staged_voted_for
                &&& old(self).spec_state().volatile.vol_log == old_st.volatile.vol_log
                &&& old(self).spec_state().volatile.spec_staged_leader_commit() == old_st.volatile.spec_staged_leader_commit()
                &&& old(self).spec_state().volatile.votes_granted == old_st.volatile.votes_granted
                &&& old(self).spec_state().volatile.spec_pending_sends() == old_st.volatile.spec_pending_sends()
                &&& old(self).spec_state().volatile.halted == old_st.volatile.halted
                &&& old(self).spec_state().volatile.peers[fi].match_index == new_m
                &&& (forall|k: int| 0 <= k < MAX_PEERS as int && k != fi ==>
                    old(self).spec_state().volatile.peers[k].match_index == old_st.volatile.peers[k].match_index)
                &&& old(self).spec_state().volatile.commit_index >= old_st.volatile.commit_index
                &&& (old(self).spec_state().volatile.commit_index > old_st.volatile.commit_index ==> ({
                    let nc = old(self).spec_state().volatile.commit_index;
                    let voters = old_st.volatile.vol_log.spec_anchor().membership.voters_old;
                    &&& 1 <= nc as int <= old_st.volatile.vol_log.spec_len()
                    &&& old_st.volatile.vol_log.spec_entries()[nc as int - 1].term == old_st.volatile.staged_term
                    &&& (exists|rep: NodeSet|
                        old_st.volatile.vol_log.spec_anchor().membership.spec_is_quorum(rep)
                        && (forall|pid: NodeId| #[trigger] rep.spec_contains(pid) ==>
                            voters.spec_contains(pid) && old(self).spec_state().volatile.peers[(pid - 1) as int].match_index >= nc))
                    &&& (forall|k: int| 0 <= k < old_st.volatile.vol_log.spec_len()
                        && old_st.volatile.vol_log.spec_entries()[k].term < old_st.volatile.staged_term ==>
                            (old_st.volatile.vol_log.spec_entries()[k].ts.latest as int) + (old_st.cfg.lease_delta as int) < now.earliest as int)
                }))
                &&& (forall|k: int| 0 <= k < out.spec_len() ==>
                    (#[trigger] out.spec_effects()[k]) is ApplyCommitted)
            } else {
                old(self).spec_state().volatile.next_persist_id == old_st.volatile.next_persist_id
                && old(self).spec_state().volatile.spec_pending_wal_writes() == old_st.volatile.spec_pending_wal_writes()
                && old(self).spec_state().volatile.role == old_st.volatile.role
                && old(self).spec_state().volatile.staged_term == old_st.volatile.staged_term
                && old(self).spec_state().volatile.staged_voted_for == old_st.volatile.staged_voted_for
                && old(self).spec_state().volatile.vol_log == old_st.volatile.vol_log
                && old(self).spec_state().volatile.commit_index == old_st.volatile.commit_index
                && old(self).spec_state().volatile.spec_staged_leader_commit() == old_st.volatile.spec_staged_leader_commit()
                && old(self).spec_state().volatile.votes_granted == old_st.volatile.votes_granted
                && old(self).spec_state().volatile.spec_pending_sends() == old_st.volatile.spec_pending_sends()
                && old(self).spec_state().volatile.halted == old_st.volatile.halted
                && (forall|k: int| 0 <= k < MAX_PEERS as int ==>
                    old(self).spec_state().volatile.peers[k].match_index == old_st.volatile.peers[k].match_index)
                && out.spec_effects() == Seq::<Effect>::empty()
            },
        ensures
            final(self).node_inv(),
            final(self).spec_state() == old(self).spec_state(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            final(self).sent_seq() == old(self).sent_seq(),
            final(self).recvd_seq() == old(self).recvd_seq(),
            grows(old(self).glog_seq(), final(self).glog_seq()),
            view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects()) == Seq::<AbsPkt>::empty(),
    {
        let n = self.n@;
        let voters = self.voters@;
        let id = self.node_id();
        let old_bk = self.book@@;
        let old_log = self.glog@@;
        let from_id = (from - 1) as int;
        let is_resp = success && match_idx >= 1;
        let opener = Entry::<UnanimeProto>::Recv(
            from_id,
            if is_resp {
                AbsMsg::AppendResp {
                    from: from_id,
                    to: id,
                    term: term as nat,
                    match_idx: match_idx as nat,
                }
            } else {
                AbsMsg::AppendReject {
                    from: from_id,
                    to: id,
                    term: term as nat,
                }
            },
        );
        let label = if is_resp {
            UnanimeLabel::RecvAppendResp {
                from: from_id,
                term: term as nat,
                match_idx: match_idx as nat,
            }
        } else {
            UnanimeLabel::RecvAppendReject {
                from: from_id,
                term: term as nat,
            }
        };
        if is_resp {
            lemma_label_compatible_recv_append_resp(from_id, id, term as nat, match_idx as nat);
        } else {
            lemma_label_compatible_recv_append_reject(from_id, id, term as nat);
        }
        lemma_view_effects_pkts_empty(old_st.cfg.self_id, out.spec_effects());
        NodeSet::lemma_empty_set(n);

        if term > old_st.volatile.staged_term {
            let pid = old_st.volatile.next_persist_id;
            let new_bk = PersistBookState {
                hs_reqs: old_bk.hs_reqs.insert((term as nat, -1int)),
                hs_pids: old_bk.hs_pids.insert(pid, (term as nat, -1int)),
                wal_pids: old_bk.wal_pids,
            };
            assert(!old_bk.hs_pids.contains_key(pid) && !old_bk.wal_pids.contains_key(pid));
            assert(book_step(old_bk, new_bk, self.state.volatile.next_persist_id));
            self.book.borrow_mut().update(new_bk, self.state.volatile.next_persist_id);
            assert(pending_sends_wf(&self.state, new_bk, n)) by { reveal(pending_sends_wf); }
            lemma_view_match_index_eq(&old_st, &self.state, n);
            assert(self.node_wave1_wf());
            let s_ = self.view_state();
            assert(unanime_action_holds(label, old_view, s_, self.consts(), Seq::empty()));
            record_zero_send_segment(
                self.glog.borrow_mut(),
                opener,
                label,
                s_,
                Seq::empty(),
                seq![UnanimeMark::ExposeHardState(term as nat, -1int)],
            );
            lemma_sends_recorded_mono(self.cfg(), id, old_log, self.glog@@, self.sent@@);
            lemma_recvs_read_after_segment(self.cfg(), id, old_log, self.glog@@, opener, self.recvd@@);
        } else if old_st.volatile.role == Role::Leader && term == old_st.volatile.staged_term && success {
            lemma_pending_sends_len_eq(&self.state.volatile, &old_st.volatile);
            lemma_pending_wal_writes_len_eq(&self.state.volatile, &old_st.volatile);
            lemma_view_pending_sends_eq(&old_st, &self.state, old_bk.hs_pids, old_bk.hs_pids, true);
            lemma_view_pending_sends_eq(&old_st, &self.state, old_bk.hs_pids, old_bk.hs_pids, false);
            lemma_pending_sends_wf_subset(&old_st, &self.state, old_bk, old_bk, n);
            lemma_view_match_index_upto_props(&old_st, n);
            lemma_view_match_index_upto_props(&self.state, n);
            assert(self.node_wave1_wf());
            let old_m = old_st.volatile.peers[from_id].match_index;
            assert(crate::reflex_spec::match_of(old_view.match_index, from_id) == old_m as nat);
            if match_idx > old_m {
                assert(is_resp);
                assert(view_match_index(&self.state, n) =~= old_view.match_index.insert(from_id, match_idx as nat));
            } else {
                assert(view_match_index(&self.state, n) =~= old_view.match_index);
            }
            let mid_view = AbsNodeState {
                commit_index: old_st.volatile.commit_index as nat,
                ..self.view_state()
            };
            assert(unanime_action_holds(label, old_view, mid_view, self.consts(), Seq::empty()));
            record_zero_send_segment(
                self.glog.borrow_mut(),
                opener,
                label,
                mid_view,
                Seq::empty(),
                Seq::empty(),
            );
            let mid_log = self.glog@@;
            lemma_sends_recorded_mono(self.cfg(), id, old_log, mid_log, self.sent@@);
            lemma_recvs_read_after_segment(self.cfg(), id, old_log, mid_log, opener, self.recvd@@);

            if self.state.volatile.commit_index > old_st.volatile.commit_index {
                lemma_record_advance_commit(
                    self.glog.borrow_mut(),
                    &self.state,
                    old_bk,
                    n,
                    voters,
                    self.lease_delta@,
                    old_st.volatile.commit_index,
                    now,
                );
                lemma_grows_trans(old_log, mid_log, self.glog@@);
                lemma_sends_recorded_mono(self.cfg(), id, mid_log, self.glog@@, self.sent@@);
                lemma_recvs_read_after_segment(
                    self.cfg(),
                    id,
                    mid_log,
                    self.glog@@,
                    Entry::<UnanimeProto>::Tick,
                    self.recvd@@,
                );
            } else {
                assert(mid_view == self.view_state());
            }
        } else {
            lemma_view_match_index_eq(&old_st, &self.state, n);
            lemma_pending_sends_len_eq(&self.state.volatile, &old_st.volatile);
            lemma_pending_wal_writes_len_eq(&self.state.volatile, &old_st.volatile);
            lemma_view_pending_sends_eq(&old_st, &self.state, old_bk.hs_pids, old_bk.hs_pids, true);
            lemma_view_pending_sends_eq(&old_st, &self.state, old_bk.hs_pids, old_bk.hs_pids, false);
            lemma_pending_sends_wf_subset(&old_st, &self.state, old_bk, old_bk, n);
            assert(self.node_wave1_wf());
            let s_ = self.view_state();
            assert(unanime_action_holds(label, old_view, s_, self.consts(), Seq::empty()));
            record_zero_send_segment(
                self.glog.borrow_mut(),
                opener,
                label,
                s_,
                Seq::empty(),
                Seq::empty(),
            );
            lemma_sends_recorded_mono(self.cfg(), id, old_log, self.glog@@, self.sent@@);
            lemma_recvs_read_after_segment(self.cfg(), id, old_log, self.glog@@, opener, self.recvd@@);
        }
    }

    /// **Wave 1 Entry Point 11 (`RecvAppendResp` — Leader replication progress & commit advancement):**
    /// Accepts an inbound `AppendResp` via `accept_wire_recv` (mapped to `AppendResp` when
    /// `success && match_idx >= 1`, or `AppendReject` otherwise), updates `match_index` or
    /// steps down (`ExposeHardState`), optionally advances `commit_index` (`AdvanceCommit`),
    /// and emits zero wire packets.
    #[verifier::spinoff_prover]
    pub fn recv_append_resp(
        &mut self,
        from: NodeId,
        term: Term,
        success: bool,
        match_idx: LogIndex,
        conflict_idx: LogIndex,
        conflict_term: Term,
        now: ClockInterval,
    ) -> (out: StepEffects)
        requires
            old(self).node_inv(),
            1 <= from as int <= old(self).cluster_n(),
            old(self).spec_state().volatile.spec_next_persist_id() < u64::MAX - 1,
        ensures
            final(self).node_inv(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            grows(old(self).glog_seq(), final(self).glog_seq()),
            sent_same(old(self).sent_seq(), final(self).sent_seq()),
            recvd_gains(
                old(self).recvd_seq(),
                final(self).recvd_seq(),
                seq![AbsPkt {
                    src: (from - 1) as int,
                    dst: old(self).node_id(),
                    msg: if success && match_idx >= 1 {
                        AbsMsg::AppendResp {
                            from: (from - 1) as int,
                            to: old(self).node_id(),
                            term: term as nat,
                            match_idx: match_idx as nat,
                        }
                    } else {
                        AbsMsg::AppendReject {
                            from: (from - 1) as int,
                            to: old(self).node_id(),
                            term: term as nat,
                        }
                    },
                }],
            ),
            grows(old(self).recvd_seq(), final(self).recvd_seq()),
            view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects()) == Seq::<AbsPkt>::empty(),
            out.spec_wf(),
    {
        let wire_msg = NetMsg::AppendResp {
            term,
            success,
            match_idx,
            conflict_idx,
            conflict_term,
        };
        self.accept_wire_recv(from, wire_msg);
        let ghost old_st = self.state;
        let ghost old_view = self.view_state();
        let ghost n = self.n@;
        let ghost voters = self.voters@;

        let mut out = StepEffects::new();
        proof {
            lemma_static_voters_props(voters, n);
            NodeSet::lemma_empty_bits();
        }
        handle_net_append_resp(
            &mut self.state,
            from,
            term,
            success,
            match_idx,
            conflict_idx,
            conflict_term,
            now,
            &mut out,
        );
        proof {
            if from == old_st.cfg.self_id {
                lemma_grows_refl(self.glog@@);
                lemma_view_effects_pkts_empty(old_st.cfg.self_id, out.spec_effects());
            } else {
                self.lemma_recv_append_resp_proof(
                    old_st,
                    old_view,
                    from,
                    term,
                    success,
                    match_idx,
                    now,
                    &out,
                );
            }
        }
        out
    }

    // -----------------------------------------------------------------------
    // Wave 1 Entry Point 10: `recv_append_req` (Heartbeat & Entry)
    // -----------------------------------------------------------------------

    /// Isolated proof helper for stale-term `AppendReq` (`term < old_st.volatile.staged_term`).
    #[verifier::spinoff_prover]
    proof fn lemma_recv_append_req_stale(
        tracked &mut self,
        old_st: NodeState,
        old_view: AbsNodeState,
        from: NodeId,
        term: Term,
        prev_idx: LogIndex,
        prev_term: Term,
        entry: Option<EntryMeta>,
        leader_commit: LogIndex,
        out: &StepEffects,
    )
        requires
            old(self).node_inv(),
            old(self).spec_state() == old_st,
            old_view == view_node_state(&old_st, old(self).book_state(), old(self).cluster_n()),
            1 <= from as int <= old(self).cluster_n(),
            from != old_st.cfg.self_id,
            term < old_st.volatile.staged_term,
            match entry {
                None => true,
                Some(e) => e.index == prev_idx + 1,
            },
            old(self).recvd_seq().contains(AbsPkt {
                src: (from - 1) as int,
                dst: old(self).node_id(),
                msg: match entry {
                    None => AbsMsg::Heartbeat {
                        from: (from - 1) as int,
                        term: term as nat,
                        prev_idx: prev_idx as nat,
                        prev_term: prev_term as nat,
                        leader_commit: leader_commit as nat,
                    },
                    Some(e) => AbsMsg::AppendReq {
                        from: (from - 1) as int,
                        term: term as nat,
                        prev_idx: prev_idx as nat,
                        prev_term: prev_term as nat,
                        idx: e.index as nat,
                        entry: LogWindow::spec_abs_entry(e),
                        leader_commit: leader_commit as nat,
                    },
                },
            }),
            out.spec_wf(),
            spec_at_most_one_net_send(out.spec_effects(), 0, out.spec_len()),
            forall|k: int| 0 <= k < out.spec_len() ==>
                old_st.persisted.term >= term
                && match #[trigger] out.spec_effects()[k] {
                    Effect::NetSendControl { to, msg: m } =>
                        to == from
                        && m == (NetMsg::AppendResp {
                            term: old_st.persisted.term,
                            success: false,
                            match_idx: 0,
                            conflict_idx: 0,
                            conflict_term: 0,
                        }),
                    _ => false,
                },
        ensures
            final(self).node_inv(),
            final(self).spec_state() == old(self).spec_state(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            final(self).sent_seq() == old(self).sent_seq(),
            final(self).recvd_seq() == old(self).recvd_seq(),
            grows(old(self).glog_seq(), final(self).glog_seq()),
            forall|k: int| 0 <= k < view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects()).len() ==>
                UnanimeBridge.recorded(
                    final(self).cfg(),
                    final(self).node_id(),
                    final(self).glog_seq(),
                    #[trigger] view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects())[k],
                ),
    {
        let id = self.node_id();
        let old_log = self.glog@@;
        let from_id = (from - 1) as int;
        let pkts = view_effects_pkts(old_st.cfg.self_id, out.spec_effects());
        let sends = pkts_to_sends(pkts);
        let msg_seq = Seq::new(sends.len(), |k: int| sends[k].1);
        lemma_view_effects_pkts_at_most_one(old_st.cfg.self_id, out.spec_effects());
        lemma_view_effects_pkts_mem(old_st.cfg.self_id, out.spec_effects());
        let rej_msg = AbsMsg::AppendReject {
            from: id,
            to: from_id,
            term: old_st.persisted.term as nat,
        };
        if pkts.len() == 0 {
            assert(msg_seq =~= Seq::<AbsMsg>::empty());
        } else {
            assert(pkts.len() == 1);
            let p0 = pkts[0];
            let j = choose|j: int| 0 <= j < out.spec_len()
                && view_effect_pkt(old_st.cfg.self_id, #[trigger] out.spec_effects()[j]) == Some(p0);
            assert(view_effect_pkt(old_st.cfg.self_id, out.spec_effects()[j]) == Some(p0));
            assert(old_st.persisted.term >= term);
            assert(p0 == (AbsPkt { src: id, dst: from_id, msg: rej_msg }));
            assert(msg_seq =~= seq![rej_msg]);
        }
        let opener = Entry::<UnanimeProto>::Recv(
            from_id,
            match entry {
                None => AbsMsg::Heartbeat {
                    from: from_id,
                    term: term as nat,
                    prev_idx: prev_idx as nat,
                    prev_term: prev_term as nat,
                    leader_commit: leader_commit as nat,
                },
                Some(e) => AbsMsg::AppendReq {
                    from: from_id,
                    term: term as nat,
                    prev_idx: prev_idx as nat,
                    prev_term: prev_term as nat,
                    idx: e.index as nat,
                    entry: LogWindow::spec_abs_entry(e),
                    leader_commit: leader_commit as nat,
                },
            },
        );
        let label = match entry {
            None => UnanimeLabel::RecvHeartbeat {
                from: from_id,
                term: term as nat,
                prev_idx: prev_idx as nat,
                prev_term: prev_term as nat,
                leader_commit: leader_commit as nat,
            },
            Some(e) => UnanimeLabel::RecvAppendReq {
                from: from_id,
                term: term as nat,
                prev_idx: prev_idx as nat,
                prev_term: prev_term as nat,
                entry: LogWindow::spec_abs_entry(e),
                leader_commit: leader_commit as nat,
                fast_durable: false,
                window_full: false,
            },
        };
        let s_ = self.view_state();
        assert(s_ == old_view);
        assert(unanime_action_holds(label, old_view, s_, self.consts(), msg_seq));
        record_action_segment(
            self.glog.borrow_mut(),
            opener,
            label,
            s_,
            sends,
            Seq::empty(),
            Seq::empty(),
        );
        lemma_sends_recorded_mono(self.cfg(), id, old_log, self.glog@@, self.sent@@);
        lemma_recvs_read_after_segment(self.cfg(), id, old_log, self.glog@@, opener, self.recvd@@);
        assert forall|k: int| 0 <= k < pkts.len() implies
            UnanimeBridge.recorded(self.cfg(), id, self.glog@@, #[trigger] pkts[k]) by {
            assert(AbsPkt { src: id, dst: sends[k].0, msg: sends[k].1 } == pkts[k]);
        }
    }

    /// Isolated proof helper for non-stale `AppendReq { entry: None }` (`RecvHeartbeat`).
    #[verifier::spinoff_prover]
    proof fn lemma_recv_heartbeat_proof(
        tracked &mut self,
        old_st: NodeState,
        old_view: AbsNodeState,
        from: NodeId,
        term: Term,
        prev_idx: LogIndex,
        prev_term: Term,
        prev_hash: Digest,
        leader_commit: LogIndex,
        out: &StepEffects,
    )
        requires
            old(self).glog_handle().start() == init_node_state(),
            old(self).glog_handle().consts() == old(self).consts(),
            fully_closed::<UnanimeProto>(old(self).glog_seq()),
            old(self).glog_handle().perm() is None,
            routed::<UnanimeProto>(old(self).glog_seq()),
            UnanimeProto::node_scope(old(self).cfg(), old(self).node_id(), old(self).glog_seq()),
            sends_recorded::<UnanimeProto, UnanimeBridge>(
                UnanimeBridge,
                old(self).cfg(),
                old(self).node_id(),
                old(self).glog_seq(),
                old(self).sent_seq(),
            ),
            recvs_read::<UnanimeProto, UnanimeBridge>(
                UnanimeBridge,
                old(self).cfg(),
                old(self).node_id(),
                old(self).glog_seq(),
                old(self).recvd_seq(),
            ),
            old_view == replay_from::<UnanimeProto>(init_node_state(), old(self).glog_seq()),
            old_view == view_node_state(&old_st, old(self).book_state(), old(self).cluster_n()),
            1 <= old(self).cluster_n() <= 7,
            1 <= old_st.cfg.self_id as int <= old(self).cluster_n(),
            old_st.cfg == old(self).spec_state().cfg,
            old_st.cfg.clock_mode == ClockMode::BoundedUncertainty,
            old_st.cfg.lease_delta as nat == old(self).cluster_lease_delta(),
            old(self).cluster_voters().spec_bits() == spec_static_voters_bits(old(self).cluster_n()),
            old_st.persisted.log.spec_wf(),
            old_st.persisted.log.spec_wave1_clean(),
            old_st.volatile.vol_log.spec_wf(),
            old_st.volatile.vol_log.spec_wave1_clean(),
            old_st.volatile.vol_log.spec_anchor() == old_st.persisted.log.spec_anchor(),
            old_st.persisted.log.spec_anchor().membership == spec_static_membership(old(self).cluster_voters()),
            old_st.persisted.log.spec_anchor().dedup_ring.spec_wf(),
            old_st.volatile.role != Role::RecoveringHead,
            old_st.volatile.role != Role::PreCandidate,
            old_st.volatile.halted is None,
            !old_st.volatile.removal_latch,
            old_st.volatile.end_lease_proposed_term == 0,
            old_st.volatile.end_lease_committed_term == 0,
            old_st.volatile.ctrl_query.target_index == 0,
            old_st.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
            old_st.volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
            1 <= old_st.volatile.next_persist_id < u64::MAX - 1,
            old_st.persisted.term <= old_st.volatile.staged_term,
            old_st.persisted.term == old_st.volatile.staged_term && old_st.persisted.voted_for != 0 ==>
                old_st.persisted.voted_for == old_st.volatile.staged_voted_for,
            old_st.volatile.commit_index <= MAX_LOG_WINDOW as u64,
            forall|k: int| 0 <= k < old_st.volatile.spec_pending_wal_writes_len() ==> {
                let pw = #[trigger] old_st.volatile.spec_pending_wal_writes()[k];
                pw.entry.index <= MAX_LOG_WINDOW as u64
                && 1 <= pw.persist_id < old_st.volatile.next_persist_id
                && old(self).book_state().wal_pids.contains_key(pw.persist_id)
                && old(self).book_state().wal_pids[pw.persist_id] == (pw.entry.index as nat, pw.entry.term as nat)
            },
            forall|j: int| 0 <= j < old_st.persisted.log.spec_len() && j < old_st.volatile.vol_log.spec_len()
                && old_st.persisted.log.spec_entries()[j].term == old_st.volatile.vol_log.spec_entries()[j].term
                ==> old_st.persisted.log.spec_entries()[j].entry_hash == old_st.volatile.vol_log.spec_entries()[j].entry_hash,
            forall|j: int| 0 <= j < old_st.persisted.log.spec_len() ==>
                old_st.persisted.log.spec_entries()[j].ts.earliest <= old_st.persisted.log.spec_entries()[j].ts.latest,
            forall|j: int| 0 <= j < old_st.volatile.vol_log.spec_len() ==>
                old_st.volatile.vol_log.spec_entries()[j].ts.earliest <= old_st.volatile.vol_log.spec_entries()[j].ts.latest,
            book_ok(old(self).book_state()),
            forall|t: nat, v: int| old(self).book_state().hs_reqs.contains((t, v)) ==> t <= old_st.volatile.staged_term as nat,
            forall|v: int| old(self).book_state().hs_reqs.contains((old_st.volatile.staged_term as nat, v)) && v != -1 ==>
                v == view_opt_node(old_st.volatile.staged_voted_for),
            forall|p: PersistId| old(self).book_state().hs_pids.contains_key(p) ==>
                p < old_st.volatile.next_persist_id && old(self).book_state().hs_pids[p].0 <= old_st.volatile.staged_term as nat,
            forall|p: PersistId| old(self).book_state().wal_pids.contains_key(p) ==> p < old_st.volatile.next_persist_id,
            pending_sends_wf(&old_st, old(self).book_state(), old(self).cluster_n()),
            1 <= from as int <= old(self).cluster_n(),
            from != old_st.cfg.self_id,
            term >= old_st.volatile.staged_term,
            old(self).recvd_seq().contains(AbsPkt {
                src: (from - 1) as int,
                dst: old(self).node_id(),
                msg: AbsMsg::Heartbeat {
                    from: (from - 1) as int,
                    term: term as nat,
                    prev_idx: prev_idx as nat,
                    prev_term: prev_term as nat,
                    leader_commit: leader_commit as nat,
                },
            }),
            // Postconditions from `handle_net_append_req(..., None, ...)`:
            old(self).spec_state().persisted == old_st.persisted,
            old(self).spec_state().volatile.vol_log.spec_wave1_clean(),
            old(self).spec_state().volatile.vol_log.spec_anchor() == old_st.volatile.vol_log.spec_anchor(),
            old(self).spec_state().volatile.role == Role::Follower,
            old(self).spec_state().volatile.staged_term == term,
            old(self).spec_state().volatile.removal_latch == old_st.volatile.removal_latch,
            old(self).spec_state().volatile.end_lease_proposed_term == old_st.volatile.end_lease_proposed_term,
            old(self).spec_state().volatile.end_lease_committed_term == old_st.volatile.end_lease_committed_term,
            old(self).spec_state().volatile.observed_max_clock == old_st.volatile.observed_max_clock,
            old(self).spec_state().volatile.ctrl_query.target_index == 0,
            old(self).spec_state().volatile.spec_notified_departures() == NodeSet::spec_empty(),
            forall|k: int| 0 <= k < MAX_PEERS as int ==> old(self).spec_state().volatile.pending_departed_commit[k] == 0u64,
            old(self).spec_state().volatile.dedup.spec_wf(),
            old(self).spec_state().volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
            old(self).spec_state().volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
            forall|k: int| 0 <= k < MAX_PEERS as int ==>
                old(self).spec_state().volatile.peers[k].match_index == old_st.volatile.peers[k].match_index,
            out.spec_wf(),
            spec_at_most_one_net_send(out.spec_effects(), 0, out.spec_len()),
            ({
                let term_changed = term > old_st.volatile.staged_term;
                let became_f = term_changed || old_st.volatile.role != Role::Follower;
                let base_log = if became_f { old_st.persisted.log } else { old_st.volatile.vol_log };
                let base_vote: NodeId = if term_changed { 0 } else { old_st.volatile.staged_voted_for };
                let base_votes = if became_f { NodeSet::spec_empty() } else { old_st.volatile.votes_granted };
                let base_staged = if became_f { old_st.volatile.commit_index } else { old_st.volatile.spec_staged_leader_commit() };
                let base_sends = if term_changed { Seq::<PendingSend>::empty() } else { old_st.volatile.spec_pending_sends() };
                let base_wal = if became_f { Seq::<crate::machine::PendingWalWrite>::empty() } else { old_st.volatile.spec_pending_wal_writes() };
                let hs_needed = term_changed || old_st.persisted.term < term;
                let hs_pid = if hs_needed { old_st.volatile.next_persist_id } else { 0u64 };
                let mid_next_pid: PersistId = if hs_needed { (old_st.volatile.next_persist_id + 1) as PersistId } else { old_st.volatile.next_persist_id };
                let prev_ok = prev_idx <= old_st.persisted.log.spec_last_index()
                    && old_st.persisted.log.spec_term_of(prev_idx) == Some(prev_term)
                    && old_st.persisted.log.spec_hash_of(prev_idx) == Some(prev_hash);
                let new_c = if prev_ok && leader_commit > old_st.volatile.commit_index {
                    let c_cap = if leader_commit < prev_idx { leader_commit } else { prev_idx };
                    if c_cap > old_st.volatile.commit_index { c_cap } else { old_st.volatile.commit_index }
                } else {
                    old_st.volatile.commit_index
                };
                &&& old(self).spec_state().volatile.staged_voted_for == base_vote
                &&& old(self).spec_state().volatile.votes_granted == base_votes
                &&& old(self).spec_state().volatile.vol_log == base_log
                &&& old(self).spec_state().volatile.commit_index == new_c
                &&& old(self).spec_state().volatile.spec_staged_leader_commit() == base_staged
                &&& old(self).spec_state().volatile.halted == old_st.volatile.halted
                &&& old(self).spec_state().volatile.next_persist_id == mid_next_pid
                &&& old(self).spec_state().volatile.spec_pending_wal_writes() == base_wal
                &&& (!hs_needed ==> spec_preserves_non_wal_sends(
                    base_sends,
                    old_st.volatile.spec_pending_wal_writes(),
                    old(self).spec_state().volatile.spec_pending_sends(),
                ))
                &&& (forall|k: int| 0 <= k < old(self).spec_state().volatile.spec_pending_sends_len() ==>
                    base_sends.contains(old(self).spec_state().volatile.spec_pending_sends()[k])
                    || (hs_needed && {
                        let ps = old(self).spec_state().volatile.spec_pending_sends()[k];
                        ps.persist_id == hs_pid
                        && ps.min_persisted_term == term
                        && ps.to == from
                        && match ps.msg {
                            NetMsg::AppendResp { term: rt, success, match_idx, .. } =>
                                rt == term
                                && success == prev_ok
                                && match_idx == (if prev_ok { prev_idx } else { 0u64 }),
                            _ => false,
                        }
                    }))
                &&& (forall|k: int| 0 <= k < out.spec_len() ==> match #[trigger] out.spec_effects()[k] {
                    Effect::PersistHardState { persist_id, term: ht, voted_for: hv } =>
                        hs_needed && persist_id == hs_pid && ht == term && hv == base_vote,
                    Effect::ApplyCommitted { .. } => true,
                    Effect::NetSendControl { to, msg: m } =>
                        !hs_needed
                        && to == from
                        && match m {
                            NetMsg::AppendResp { term: rt, success, match_idx, .. } =>
                                rt == term
                                && success == prev_ok
                                && match_idx == (if prev_ok { prev_idx } else { 0u64 }),
                            _ => false,
                        },
                    _ => false,
                })
            }),
        ensures
            final(self).node_inv(),
            final(self).spec_state() == old(self).spec_state(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            final(self).sent_seq() == old(self).sent_seq(),
            final(self).recvd_seq() == old(self).recvd_seq(),
            grows(old(self).glog_seq(), final(self).glog_seq()),
            forall|k: int| 0 <= k < view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects()).len() ==>
                UnanimeBridge.recorded(
                    final(self).cfg(),
                    final(self).node_id(),
                    final(self).glog_seq(),
                    #[trigger] view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects())[k],
                ),
    {
        let n = self.n@;
        let id = self.node_id();
        let old_bk = self.book@@;
        let old_log = self.glog@@;
        let from_id = (from - 1) as int;
        let term_changed = term > old_st.volatile.staged_term;
        let base_vote: NodeId = if term_changed { 0 } else { old_st.volatile.staged_voted_for };
        let hs_needed = term_changed || old_st.persisted.term < term;
        let hs_pid = if hs_needed { old_st.volatile.next_persist_id } else { 0u64 };
        let prev_ok = prev_idx <= old_st.persisted.log.spec_last_index()
            && old_st.persisted.log.spec_term_of(prev_idx) == Some(prev_term)
            && old_st.persisted.log.spec_hash_of(prev_idx) == Some(prev_hash);

        let new_bk = if hs_needed {
            PersistBookState {
                hs_reqs: old_bk.hs_reqs.insert((term as nat, view_opt_node(base_vote))),
                hs_pids: old_bk.hs_pids.insert(hs_pid, (term as nat, view_opt_node(base_vote))),
                wal_pids: old_bk.wal_pids,
            }
        } else {
            old_bk
        };
        if hs_needed {
            assert(!old_bk.hs_pids.contains_key(hs_pid) && !old_bk.wal_pids.contains_key(hs_pid));
            assert(book_step(old_bk, new_bk, self.state.volatile.next_persist_id));
            self.book.borrow_mut().update(new_bk, self.state.volatile.next_persist_id);
        }

        lemma_pending_sends_wf_plus_one(&old_st, &self.state, old_bk, new_bk, n, term_changed);
        lemma_view_match_index_eq(&old_st, &self.state, n);
        NodeSet::lemma_empty_set(n);
        let became_f = term_changed || old_st.volatile.role != Role::Follower;
        assert(self.node_wave1_wf()) by {
            if became_f {
                lemma_pending_wal_writes_len_empty(&self.state.volatile);
                assert(self.state.volatile.vol_log == old_st.persisted.log);
            } else {
                lemma_pending_wal_writes_len_eq(&self.state.volatile, &old_st.volatile);
            }
            assert(self.state.volatile.commit_index <= MAX_LOG_WINDOW as u64);
            if !term_changed && self.state.persisted.term == self.state.volatile.staged_term
                && self.state.persisted.voted_for != 0
            {
                assert(self.state.volatile.staged_voted_for == old_st.volatile.staged_voted_for);
            }
            assert forall|v: int| new_bk.hs_reqs.contains((self.state.volatile.staged_term as nat, v)) && v != -1 implies
                v == view_opt_node(self.state.volatile.staged_voted_for) by {
                if old_bk.hs_reqs.contains((term as nat, v)) {
                    assert(!term_changed);
                    assert(v == view_opt_node(old_st.volatile.staged_voted_for));
                }
            }
        }

        let exp_resp = if prev_ok && prev_idx >= 1 {
            AbsMsg::AppendResp {
                from: id,
                to: from_id,
                term: term as nat,
                match_idx: prev_idx as nat,
            }
        } else {
            AbsMsg::AppendReject {
                from: id,
                to: from_id,
                term: term as nat,
            }
        };
        assert forall|k: int| 0 <= k < self.state.volatile.spec_pending_sends_len() implies {
            let ps = #[trigger] self.state.volatile.spec_pending_sends()[k];
            (!term_changed && old_st.volatile.spec_pending_sends().contains(ps))
            || (hs_needed && ps.persist_id == hs_pid && view_net_msg(self.state.cfg.self_id, ps.to, ps.msg) == Some(exp_resp))
        } by {
            let ps = self.state.volatile.spec_pending_sends()[k];
            if !(!term_changed && old_st.volatile.spec_pending_sends().contains(ps)) {
                assert(hs_needed && ps.persist_id == hs_pid);
                assert(view_net_msg(self.state.cfg.self_id, ps.to, ps.msg) == Some(exp_resp));
            }
        }
        lemma_recv_hs_and_wal_sets(
            &old_st,
            &self.state,
            old_bk,
            new_bk,
            n,
            term_changed,
            hs_needed,
            hs_pid,
            exp_resp,
        );

        let pkts = view_effects_pkts(old_st.cfg.self_id, out.spec_effects());
        let sends = pkts_to_sends(pkts);
        let msg_seq = Seq::new(sends.len(), |k: int| sends[k].1);
        if hs_needed {
            lemma_view_effects_pkts_empty(old_st.cfg.self_id, out.spec_effects());
            assert(msg_seq =~= Seq::<AbsMsg>::empty());
        } else {
            lemma_view_effects_pkts_at_most_one(old_st.cfg.self_id, out.spec_effects());
            lemma_view_effects_pkts_mem(old_st.cfg.self_id, out.spec_effects());
            if pkts.len() == 0 {
                assert(msg_seq =~= Seq::<AbsMsg>::empty());
            } else {
                assert(pkts.len() == 1);
                let p0 = pkts[0];
                let j = choose|j: int| 0 <= j < out.spec_len()
                    && view_effect_pkt(old_st.cfg.self_id, #[trigger] out.spec_effects()[j]) == Some(p0);
                assert(view_effect_pkt(old_st.cfg.self_id, out.spec_effects()[j]) == Some(p0));
                assert(p0 == (AbsPkt { src: id, dst: from_id, msg: exp_resp }));
                assert(msg_seq =~= seq![exp_resp]);
            }
        }

        let opener = Entry::<UnanimeProto>::Recv(
            from_id,
            AbsMsg::Heartbeat {
                from: from_id,
                term: term as nat,
                prev_idx: prev_idx as nat,
                prev_term: prev_term as nat,
                leader_commit: leader_commit as nat,
            },
        );
        let label = UnanimeLabel::RecvHeartbeat {
            from: from_id,
            term: term as nat,
            prev_idx: prev_idx as nat,
            prev_term: prev_term as nat,
            leader_commit: leader_commit as nat,
        };
        let s_ = self.view_state();
        assert(unanime_action_holds(label, old_view, s_, self.consts(), msg_seq));
        let post_marks = if hs_needed {
            seq![UnanimeMark::ExposeHardState(term as nat, view_opt_node(base_vote))]
        } else {
            Seq::<UnanimeMark>::empty()
        };
        record_action_segment(
            self.glog.borrow_mut(),
            opener,
            label,
            s_,
            sends,
            Seq::empty(),
            post_marks,
        );
        lemma_sends_recorded_mono(self.cfg(), id, old_log, self.glog@@, self.sent@@);
        lemma_recvs_read_after_segment(self.cfg(), id, old_log, self.glog@@, opener, self.recvd@@);
        assert forall|k: int| 0 <= k < pkts.len() implies
            UnanimeBridge.recorded(self.cfg(), id, self.glog@@, #[trigger] pkts[k]) by {
            assert(AbsPkt { src: id, dst: sends[k].0, msg: sends[k].1 } == pkts[k]);
        }
    }

    /// Isolated proof helper for non-stale `AppendReq { entry: Some(e) }` Cases (a) (fast-durable
    /// duplicate) and (c) (rejected: PrevMismatch / WindowFull / WAL backpressure).
    #[verifier::spinoff_prover]
    proof fn lemma_recv_append_entry_fast_or_rej(
        tracked &mut self,
        old_st: NodeState,
        old_view: AbsNodeState,
        from: NodeId,
        term: Term,
        prev_idx: LogIndex,
        prev_term: Term,
        prev_hash: Digest,
        e: EntryMeta,
        leader_commit: LogIndex,
        fast_durable: bool,
        out: &StepEffects,
    )
        requires
            old(self).glog_handle().start() == init_node_state(),
            old(self).glog_handle().consts() == old(self).consts(),
            fully_closed::<UnanimeProto>(old(self).glog_seq()),
            old(self).glog_handle().perm() is None,
            routed::<UnanimeProto>(old(self).glog_seq()),
            UnanimeProto::node_scope(old(self).cfg(), old(self).node_id(), old(self).glog_seq()),
            sends_recorded::<UnanimeProto, UnanimeBridge>(
                UnanimeBridge,
                old(self).cfg(),
                old(self).node_id(),
                old(self).glog_seq(),
                old(self).sent_seq(),
            ),
            recvs_read::<UnanimeProto, UnanimeBridge>(
                UnanimeBridge,
                old(self).cfg(),
                old(self).node_id(),
                old(self).glog_seq(),
                old(self).recvd_seq(),
            ),
            old_view == replay_from::<UnanimeProto>(init_node_state(), old(self).glog_seq()),
            old_view == view_node_state(&old_st, old(self).book_state(), old(self).cluster_n()),
            1 <= old(self).cluster_n() <= 7,
            1 <= old_st.cfg.self_id as int <= old(self).cluster_n(),
            old_st.cfg == old(self).spec_state().cfg,
            old_st.cfg.clock_mode == ClockMode::BoundedUncertainty,
            old_st.cfg.lease_delta as nat == old(self).cluster_lease_delta(),
            old(self).cluster_voters().spec_bits() == spec_static_voters_bits(old(self).cluster_n()),
            old_st.persisted.log.spec_wf(),
            old_st.persisted.log.spec_wave1_clean(),
            old_st.volatile.vol_log.spec_wf(),
            old_st.volatile.vol_log.spec_wave1_clean(),
            old_st.volatile.vol_log.spec_anchor() == old_st.persisted.log.spec_anchor(),
            old_st.persisted.log.spec_anchor().membership == spec_static_membership(old(self).cluster_voters()),
            old_st.persisted.log.spec_anchor().dedup_ring.spec_wf(),
            old_st.volatile.role != Role::RecoveringHead,
            old_st.volatile.role != Role::PreCandidate,
            old_st.volatile.halted is None,
            !old_st.volatile.removal_latch,
            old_st.volatile.end_lease_proposed_term == 0,
            old_st.volatile.end_lease_committed_term == 0,
            old_st.volatile.ctrl_query.target_index == 0,
            old_st.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
            old_st.volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
            1 <= old_st.volatile.next_persist_id < u64::MAX - 1,
            old_st.persisted.term <= old_st.volatile.staged_term,
            old_st.persisted.term == old_st.volatile.staged_term && old_st.persisted.voted_for != 0 ==>
                old_st.persisted.voted_for == old_st.volatile.staged_voted_for,
            old_st.volatile.commit_index <= MAX_LOG_WINDOW as u64,
            forall|k: int| 0 <= k < old_st.volatile.spec_pending_wal_writes_len() ==> {
                let pw = #[trigger] old_st.volatile.spec_pending_wal_writes()[k];
                pw.entry.index <= MAX_LOG_WINDOW as u64
                && 1 <= pw.persist_id < old_st.volatile.next_persist_id
                && old(self).book_state().wal_pids.contains_key(pw.persist_id)
                && old(self).book_state().wal_pids[pw.persist_id] == (pw.entry.index as nat, pw.entry.term as nat)
            },
            forall|j: int| 0 <= j < old_st.persisted.log.spec_len() && j < old_st.volatile.vol_log.spec_len()
                && old_st.persisted.log.spec_entries()[j].term == old_st.volatile.vol_log.spec_entries()[j].term
                ==> old_st.persisted.log.spec_entries()[j].entry_hash == old_st.volatile.vol_log.spec_entries()[j].entry_hash,
            forall|j: int| 0 <= j < old_st.persisted.log.spec_len() ==>
                old_st.persisted.log.spec_entries()[j].ts.earliest <= old_st.persisted.log.spec_entries()[j].ts.latest,
            forall|j: int| 0 <= j < old_st.volatile.vol_log.spec_len() ==>
                old_st.volatile.vol_log.spec_entries()[j].ts.earliest <= old_st.volatile.vol_log.spec_entries()[j].ts.latest,
            book_ok(old(self).book_state()),
            forall|t: nat, v: int| old(self).book_state().hs_reqs.contains((t, v)) ==> t <= old_st.volatile.staged_term as nat,
            forall|v: int| old(self).book_state().hs_reqs.contains((old_st.volatile.staged_term as nat, v)) && v != -1 ==>
                v == view_opt_node(old_st.volatile.staged_voted_for),
            forall|p: PersistId| old(self).book_state().hs_pids.contains_key(p) ==>
                p < old_st.volatile.next_persist_id && old(self).book_state().hs_pids[p].0 <= old_st.volatile.staged_term as nat,
            forall|p: PersistId| old(self).book_state().wal_pids.contains_key(p) ==> p < old_st.volatile.next_persist_id,
            pending_sends_wf(&old_st, old(self).book_state(), old(self).cluster_n()),
            1 <= from as int <= old(self).cluster_n(),
            from != old_st.cfg.self_id,
            term >= old_st.volatile.staged_term,
            e.index == prev_idx + 1,
            old(self).recvd_seq().contains(AbsPkt {
                src: (from - 1) as int,
                dst: old(self).node_id(),
                msg: AbsMsg::AppendReq {
                    from: (from - 1) as int,
                    term: term as nat,
                    prev_idx: prev_idx as nat,
                    prev_term: prev_term as nat,
                    idx: e.index as nat,
                    entry: LogWindow::spec_abs_entry(e),
                    leader_commit: leader_commit as nat,
                },
            }),
            // Postconditions from `handle_net_append_req` Case (a) or Case (c):
            old(self).spec_state().persisted == old_st.persisted,
            old(self).spec_state().volatile.vol_log.spec_wave1_clean(),
            old(self).spec_state().volatile.vol_log.spec_anchor() == old_st.volatile.vol_log.spec_anchor(),
            old(self).spec_state().volatile.role == Role::Follower,
            old(self).spec_state().volatile.staged_term == term,
            old(self).spec_state().volatile.removal_latch == old_st.volatile.removal_latch,
            old(self).spec_state().volatile.end_lease_proposed_term == old_st.volatile.end_lease_proposed_term,
            old(self).spec_state().volatile.end_lease_committed_term == old_st.volatile.end_lease_committed_term,
            old(self).spec_state().volatile.observed_max_clock == old_st.volatile.observed_max_clock,
            old(self).spec_state().volatile.ctrl_query.target_index == 0,
            old(self).spec_state().volatile.spec_notified_departures() == NodeSet::spec_empty(),
            forall|k: int| 0 <= k < MAX_PEERS as int ==> old(self).spec_state().volatile.pending_departed_commit[k] == 0u64,
            old(self).spec_state().volatile.dedup.spec_wf(),
            old(self).spec_state().volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
            old(self).spec_state().volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
            forall|k: int| 0 <= k < MAX_PEERS as int ==>
                old(self).spec_state().volatile.peers[k].match_index == old_st.volatile.peers[k].match_index,
            out.spec_wf(),
            spec_at_most_one_net_send(out.spec_effects(), 0, out.spec_len()),
            ({
                let term_changed = term > old_st.volatile.staged_term;
                let became_f = term_changed || old_st.volatile.role != Role::Follower;
                let base_log = if became_f { old_st.persisted.log } else { old_st.volatile.vol_log };
                let base_vote: NodeId = if term_changed { 0 } else { old_st.volatile.staged_voted_for };
                let base_votes = if became_f { NodeSet::spec_empty() } else { old_st.volatile.votes_granted };
                let base_staged = if became_f { old_st.volatile.commit_index } else { old_st.volatile.spec_staged_leader_commit() };
                let base_sends = if term_changed { Seq::<PendingSend>::empty() } else { old_st.volatile.spec_pending_sends() };
                let base_wal = if became_f { Seq::<crate::machine::PendingWalWrite>::empty() } else { old_st.volatile.spec_pending_wal_writes() };
                let hs_needed = term_changed || old_st.persisted.term < term;
                let hs_pid = if hs_needed { old_st.volatile.next_persist_id } else { 0u64 };
                let mid_next_pid: PersistId = if hs_needed { (old_st.volatile.next_persist_id + 1) as PersistId } else { old_st.volatile.next_persist_id };
                let prev_ok = e.index == prev_idx + 1
                    && (prev_idx == 0 || (prev_idx as int <= base_log.spec_len() && base_log.spec_entries()[prev_idx as int - 1].term == prev_term));
                let prev_durable = prev_idx <= old_st.persisted.log.spec_last_index()
                    && old_st.persisted.log.spec_term_of(prev_idx) == Some(prev_term);
                let already_matches = e.index == prev_idx + 1
                    && (e.index as int) <= base_log.spec_len()
                    && base_log.spec_entries()[prev_idx as int].term == e.term;
                &&& old(self).spec_state().volatile.staged_voted_for == base_vote
                &&& old(self).spec_state().volatile.votes_granted == base_votes
                &&& old(self).spec_state().volatile.vol_log == base_log
                &&& old(self).spec_state().volatile.spec_staged_leader_commit() == base_staged
                &&& old(self).spec_state().volatile.halted == old_st.volatile.halted
                &&& old(self).spec_state().volatile.next_persist_id == mid_next_pid
                &&& old(self).spec_state().volatile.spec_pending_wal_writes() == base_wal
                &&& (!hs_needed ==> spec_preserves_non_wal_sends(
                    base_sends,
                    old_st.volatile.spec_pending_wal_writes(),
                    old(self).spec_state().volatile.spec_pending_sends(),
                ))
                &&& if fast_durable {
                    prev_ok
                    && already_matches
                    && (e.index as int) <= old_st.persisted.log.spec_len()
                    && old_st.persisted.log.spec_term_of(e.index) == Some(e.term)
                    && old_st.persisted.log.spec_hash_of(e.index) == Some(e.entry_hash)
                    && old(self).spec_state().volatile.commit_index == (if leader_commit > old_st.volatile.commit_index {
                        let nc = if leader_commit < e.index { leader_commit } else { e.index };
                        if nc > old_st.volatile.commit_index { nc } else { old_st.volatile.commit_index }
                    } else {
                        old_st.volatile.commit_index
                    })
                    && (forall|k: int| 0 <= k < old(self).spec_state().volatile.spec_pending_sends_len() ==>
                        base_sends.contains(old(self).spec_state().volatile.spec_pending_sends()[k])
                        || (hs_needed && old(self).spec_state().volatile.spec_pending_sends()[k] == (PendingSend {
                            persist_id: hs_pid,
                            min_persisted_term: term,
                            to: from,
                            is_control: true,
                            msg: NetMsg::AppendResp {
                                term,
                                success: true,
                                match_idx: e.index,
                                conflict_idx: 0,
                                conflict_term: 0,
                            },
                        })))
                    && (forall|k: int| 0 <= k < out.spec_len() ==> match #[trigger] out.spec_effects()[k] {
                        Effect::PersistHardState { persist_id, term: ht, voted_for: hv } =>
                            hs_needed && persist_id == hs_pid && ht == term && hv == base_vote,
                        Effect::ApplyCommitted { .. } => true,
                        Effect::NetSendControl { to, msg: m } =>
                            !hs_needed && to == from && m == (NetMsg::AppendResp {
                                term,
                                success: true,
                                match_idx: e.index,
                                conflict_idx: 0,
                                conflict_term: 0,
                            }),
                        _ => false,
                    })
                } else {
                    (old(self).spec_state().volatile.commit_index == old_st.volatile.commit_index
                        || (leader_commit > old_st.volatile.commit_index
                            && prev_durable
                            && old_st.persisted.log.spec_hash_of(prev_idx) == Some(prev_hash)
                            && old(self).spec_state().volatile.commit_index == (if leader_commit < prev_idx { leader_commit } else { prev_idx })
                            && old(self).spec_state().volatile.commit_index > old_st.volatile.commit_index))
                    && (forall|k: int| 0 <= k < old(self).spec_state().volatile.spec_pending_sends_len() ==>
                        base_sends.contains(old(self).spec_state().volatile.spec_pending_sends()[k])
                        || (hs_needed && {
                            let ps = old(self).spec_state().volatile.spec_pending_sends()[k];
                            ps.persist_id == hs_pid
                            && ps.min_persisted_term == term
                            && ps.to == from
                            && match ps.msg {
                                NetMsg::AppendResp { term: rt, success, match_idx, .. } =>
                                    rt == term && !success && match_idx == 0,
                                _ => false,
                            }
                        }))
                    && (forall|k: int| 0 <= k < out.spec_len() ==> match #[trigger] out.spec_effects()[k] {
                        Effect::PersistHardState { persist_id, term: ht, voted_for: hv } =>
                            hs_needed && persist_id == hs_pid && ht == term && hv == base_vote,
                        Effect::ApplyCommitted { .. } => true,
                        Effect::NetSendControl { to, msg: m } =>
                            !hs_needed && to == from && match m {
                                NetMsg::AppendResp { term: rt, success, match_idx, .. } =>
                                    rt == term && !success && match_idx == 0,
                                _ => false,
                            },
                        _ => false,
                    })
                }
            }),
        ensures
            final(self).node_inv(),
            final(self).spec_state() == old(self).spec_state(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            final(self).sent_seq() == old(self).sent_seq(),
            final(self).recvd_seq() == old(self).recvd_seq(),
            grows(old(self).glog_seq(), final(self).glog_seq()),
            forall|k: int| 0 <= k < view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects()).len() ==>
                UnanimeBridge.recorded(
                    final(self).cfg(),
                    final(self).node_id(),
                    final(self).glog_seq(),
                    #[trigger] view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects())[k],
                ),
    {
        let n = self.n@;
        let id = self.node_id();
        let old_bk = self.book@@;
        let old_log = self.glog@@;
        let from_id = (from - 1) as int;
        let term_changed = term > old_st.volatile.staged_term;
        let base_vote: NodeId = if term_changed { 0 } else { old_st.volatile.staged_voted_for };
        let hs_needed = term_changed || old_st.persisted.term < term;
        let hs_pid = if hs_needed { old_st.volatile.next_persist_id } else { 0u64 };

        let new_bk = if hs_needed {
            PersistBookState {
                hs_reqs: old_bk.hs_reqs.insert((term as nat, view_opt_node(base_vote))),
                hs_pids: old_bk.hs_pids.insert(hs_pid, (term as nat, view_opt_node(base_vote))),
                wal_pids: old_bk.wal_pids,
            }
        } else {
            old_bk
        };
        if hs_needed {
            assert(!old_bk.hs_pids.contains_key(hs_pid) && !old_bk.wal_pids.contains_key(hs_pid));
            assert(book_step(old_bk, new_bk, self.state.volatile.next_persist_id));
            self.book.borrow_mut().update(new_bk, self.state.volatile.next_persist_id);
        }

        lemma_pending_sends_wf_plus_one(&old_st, &self.state, old_bk, new_bk, n, term_changed);
        lemma_view_match_index_eq(&old_st, &self.state, n);
        NodeSet::lemma_empty_set(n);
        let became_f = term_changed || old_st.volatile.role != Role::Follower;
        assert(self.node_wave1_wf()) by {
            if became_f {
                lemma_pending_wal_writes_len_empty(&self.state.volatile);
                assert(self.state.volatile.vol_log == old_st.persisted.log);
            } else {
                lemma_pending_wal_writes_len_eq(&self.state.volatile, &old_st.volatile);
            }
            assert(self.state.volatile.commit_index <= MAX_LOG_WINDOW as u64);
            if !term_changed && self.state.persisted.term == self.state.volatile.staged_term
                && self.state.persisted.voted_for != 0
            {
                assert(self.state.volatile.staged_voted_for == old_st.volatile.staged_voted_for);
            }
            assert forall|v: int| new_bk.hs_reqs.contains((self.state.volatile.staged_term as nat, v)) && v != -1 implies
                v == view_opt_node(self.state.volatile.staged_voted_for) by {
                if old_bk.hs_reqs.contains((term as nat, v)) {
                    assert(!term_changed);
                    assert(v == view_opt_node(old_st.volatile.staged_voted_for));
                }
            }
        }

        let exp_resp = if fast_durable {
            AbsMsg::AppendResp {
                from: id,
                to: from_id,
                term: term as nat,
                match_idx: e.index as nat,
            }
        } else {
            AbsMsg::AppendReject {
                from: id,
                to: from_id,
                term: term as nat,
            }
        };
        assert forall|k: int| 0 <= k < self.state.volatile.spec_pending_sends_len() implies {
            let ps = #[trigger] self.state.volatile.spec_pending_sends()[k];
            (!term_changed && old_st.volatile.spec_pending_sends().contains(ps))
            || (hs_needed && ps.persist_id == hs_pid && view_net_msg(self.state.cfg.self_id, ps.to, ps.msg) == Some(exp_resp))
        } by {
            let ps = self.state.volatile.spec_pending_sends()[k];
            if !(!term_changed && old_st.volatile.spec_pending_sends().contains(ps)) {
                assert(hs_needed && ps.persist_id == hs_pid);
                assert(view_net_msg(self.state.cfg.self_id, ps.to, ps.msg) == Some(exp_resp));
            }
        }
        lemma_recv_hs_and_wal_sets(
            &old_st,
            &self.state,
            old_bk,
            new_bk,
            n,
            term_changed,
            hs_needed,
            hs_pid,
            exp_resp,
        );

        let pkts = view_effects_pkts(old_st.cfg.self_id, out.spec_effects());
        let sends = pkts_to_sends(pkts);
        let msg_seq = Seq::new(sends.len(), |k: int| sends[k].1);
        if hs_needed {
            lemma_view_effects_pkts_empty(old_st.cfg.self_id, out.spec_effects());
            assert(msg_seq =~= Seq::<AbsMsg>::empty());
        } else {
            lemma_view_effects_pkts_at_most_one(old_st.cfg.self_id, out.spec_effects());
            lemma_view_effects_pkts_mem(old_st.cfg.self_id, out.spec_effects());
            if pkts.len() == 0 {
                assert(msg_seq =~= Seq::<AbsMsg>::empty());
            } else {
                assert(pkts.len() == 1);
                let p0 = pkts[0];
                let j = choose|j: int| 0 <= j < out.spec_len()
                    && view_effect_pkt(old_st.cfg.self_id, #[trigger] out.spec_effects()[j]) == Some(p0);
                assert(view_effect_pkt(old_st.cfg.self_id, out.spec_effects()[j]) == Some(p0));
                assert(p0 == (AbsPkt { src: id, dst: from_id, msg: exp_resp }));
                assert(msg_seq =~= seq![exp_resp]);
            }
        }

        let opener = Entry::<UnanimeProto>::Recv(
            from_id,
            AbsMsg::AppendReq {
                from: from_id,
                term: term as nat,
                prev_idx: prev_idx as nat,
                prev_term: prev_term as nat,
                idx: e.index as nat,
                entry: LogWindow::spec_abs_entry(e),
                leader_commit: leader_commit as nat,
            },
        );
        let label = UnanimeLabel::RecvAppendReq {
            from: from_id,
            term: term as nat,
            prev_idx: prev_idx as nat,
            prev_term: prev_term as nat,
            entry: LogWindow::spec_abs_entry(e),
            leader_commit: leader_commit as nat,
            fast_durable,
            window_full: !fast_durable,
        };
        let s_ = self.view_state();
        assert(unanime_action_holds(label, old_view, s_, self.consts(), msg_seq));
        let post_marks = if hs_needed {
            seq![UnanimeMark::ExposeHardState(term as nat, view_opt_node(base_vote))]
        } else {
            Seq::<UnanimeMark>::empty()
        };
        record_action_segment(
            self.glog.borrow_mut(),
            opener,
            label,
            s_,
            sends,
            Seq::empty(),
            post_marks,
        );
        lemma_sends_recorded_mono(self.cfg(), id, old_log, self.glog@@, self.sent@@);
        lemma_recvs_read_after_segment(self.cfg(), id, old_log, self.glog@@, opener, self.recvd@@);
        assert forall|k: int| 0 <= k < pkts.len() implies
            UnanimeBridge.recorded(self.cfg(), id, self.glog@@, #[trigger] pkts[k]) by {
            assert(AbsPkt { src: id, dst: sends[k].0, msg: sends[k].1 } == pkts[k]);
        }
    }

    /// Isolated proof helper for non-stale `AppendReq { entry: Some(e) }` Case (b)
    /// (accepted & staged behind WAL barrier, zero wire sends emitted).
    #[verifier::spinoff_prover]
    proof fn lemma_recv_append_entry_accepted(
        tracked &mut self,
        old_st: NodeState,
        old_view: AbsNodeState,
        from: NodeId,
        term: Term,
        prev_idx: LogIndex,
        prev_term: Term,
        e: EntryMeta,
        leader_commit: LogIndex,
        out: &StepEffects,
    )
        requires
            old(self).glog_handle().start() == init_node_state(),
            old(self).glog_handle().consts() == old(self).consts(),
            fully_closed::<UnanimeProto>(old(self).glog_seq()),
            old(self).glog_handle().perm() is None,
            routed::<UnanimeProto>(old(self).glog_seq()),
            UnanimeProto::node_scope(old(self).cfg(), old(self).node_id(), old(self).glog_seq()),
            sends_recorded::<UnanimeProto, UnanimeBridge>(
                UnanimeBridge,
                old(self).cfg(),
                old(self).node_id(),
                old(self).glog_seq(),
                old(self).sent_seq(),
            ),
            recvs_read::<UnanimeProto, UnanimeBridge>(
                UnanimeBridge,
                old(self).cfg(),
                old(self).node_id(),
                old(self).glog_seq(),
                old(self).recvd_seq(),
            ),
            old_view == replay_from::<UnanimeProto>(init_node_state(), old(self).glog_seq()),
            old_view == view_node_state(&old_st, old(self).book_state(), old(self).cluster_n()),
            1 <= old(self).cluster_n() <= 7,
            1 <= old_st.cfg.self_id as int <= old(self).cluster_n(),
            old_st.cfg == old(self).spec_state().cfg,
            old_st.cfg.clock_mode == ClockMode::BoundedUncertainty,
            old_st.cfg.lease_delta as nat == old(self).cluster_lease_delta(),
            old(self).cluster_voters().spec_bits() == spec_static_voters_bits(old(self).cluster_n()),
            old_st.persisted.log.spec_wf(),
            old_st.persisted.log.spec_wave1_clean(),
            old_st.volatile.vol_log.spec_wf(),
            old_st.volatile.vol_log.spec_wave1_clean(),
            old_st.volatile.vol_log.spec_anchor() == old_st.persisted.log.spec_anchor(),
            old_st.persisted.log.spec_anchor().membership == spec_static_membership(old(self).cluster_voters()),
            old_st.persisted.log.spec_anchor().dedup_ring.spec_wf(),
            old_st.volatile.role != Role::RecoveringHead,
            old_st.volatile.role != Role::PreCandidate,
            old_st.volatile.halted is None,
            !old_st.volatile.removal_latch,
            old_st.volatile.end_lease_proposed_term == 0,
            old_st.volatile.end_lease_committed_term == 0,
            old_st.volatile.ctrl_query.target_index == 0,
            old_st.volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
            old_st.volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
            1 <= old_st.volatile.next_persist_id < u64::MAX - 1,
            old_st.persisted.term <= old_st.volatile.staged_term,
            old_st.persisted.term == old_st.volatile.staged_term && old_st.persisted.voted_for != 0 ==>
                old_st.persisted.voted_for == old_st.volatile.staged_voted_for,
            old_st.volatile.commit_index <= MAX_LOG_WINDOW as u64,
            forall|k: int| 0 <= k < old_st.volatile.spec_pending_wal_writes_len() ==> {
                let pw = #[trigger] old_st.volatile.spec_pending_wal_writes()[k];
                pw.entry.index <= MAX_LOG_WINDOW as u64
                && 1 <= pw.persist_id < old_st.volatile.next_persist_id
                && old(self).book_state().wal_pids.contains_key(pw.persist_id)
                && old(self).book_state().wal_pids[pw.persist_id] == (pw.entry.index as nat, pw.entry.term as nat)
            },
            forall|j: int| 0 <= j < old_st.persisted.log.spec_len() && j < old_st.volatile.vol_log.spec_len()
                && old_st.persisted.log.spec_entries()[j].term == old_st.volatile.vol_log.spec_entries()[j].term
                ==> old_st.persisted.log.spec_entries()[j].entry_hash == old_st.volatile.vol_log.spec_entries()[j].entry_hash,
            forall|j: int| 0 <= j < old_st.persisted.log.spec_len() ==>
                old_st.persisted.log.spec_entries()[j].ts.earliest <= old_st.persisted.log.spec_entries()[j].ts.latest,
            forall|j: int| 0 <= j < old_st.volatile.vol_log.spec_len() ==>
                old_st.volatile.vol_log.spec_entries()[j].ts.earliest <= old_st.volatile.vol_log.spec_entries()[j].ts.latest,
            book_ok(old(self).book_state()),
            forall|t: nat, v: int| old(self).book_state().hs_reqs.contains((t, v)) ==> t <= old_st.volatile.staged_term as nat,
            forall|v: int| old(self).book_state().hs_reqs.contains((old_st.volatile.staged_term as nat, v)) && v != -1 ==>
                v == view_opt_node(old_st.volatile.staged_voted_for),
            forall|p: PersistId| old(self).book_state().hs_pids.contains_key(p) ==>
                p < old_st.volatile.next_persist_id && old(self).book_state().hs_pids[p].0 <= old_st.volatile.staged_term as nat,
            forall|p: PersistId| old(self).book_state().wal_pids.contains_key(p) ==> p < old_st.volatile.next_persist_id,
            pending_sends_wf(&old_st, old(self).book_state(), old(self).cluster_n()),
            1 <= from as int <= old(self).cluster_n(),
            from != old_st.cfg.self_id,
            term >= old_st.volatile.staged_term,
            e.index == prev_idx + 1,
            e.ts.earliest <= e.ts.latest,
            (e.index as int) <= old_st.persisted.log.spec_len()
                && old_st.persisted.log.spec_entries()[prev_idx as int].term == e.term
                ==> old_st.persisted.log.spec_entries()[prev_idx as int].entry_hash == e.entry_hash,
            old(self).recvd_seq().contains(AbsPkt {
                src: (from - 1) as int,
                dst: old(self).node_id(),
                msg: AbsMsg::AppendReq {
                    from: (from - 1) as int,
                    term: term as nat,
                    prev_idx: prev_idx as nat,
                    prev_term: prev_term as nat,
                    idx: e.index as nat,
                    entry: LogWindow::spec_abs_entry(e),
                    leader_commit: leader_commit as nat,
                },
            }),
            // Postconditions from `handle_net_append_req` Case (b):
            old(self).spec_state().persisted == old_st.persisted,
            old(self).spec_state().volatile.vol_log.spec_wave1_clean(),
            old(self).spec_state().volatile.vol_log.spec_anchor() == old_st.volatile.vol_log.spec_anchor(),
            old(self).spec_state().volatile.role == Role::Follower,
            old(self).spec_state().volatile.staged_term == term,
            old(self).spec_state().volatile.removal_latch == old_st.volatile.removal_latch,
            old(self).spec_state().volatile.end_lease_proposed_term == old_st.volatile.end_lease_proposed_term,
            old(self).spec_state().volatile.end_lease_committed_term == old_st.volatile.end_lease_committed_term,
            old(self).spec_state().volatile.observed_max_clock == old_st.volatile.observed_max_clock,
            old(self).spec_state().volatile.ctrl_query.target_index == 0,
            old(self).spec_state().volatile.spec_notified_departures() == NodeSet::spec_empty(),
            forall|k: int| 0 <= k < MAX_PEERS as int ==> old(self).spec_state().volatile.pending_departed_commit[k] == 0u64,
            old(self).spec_state().volatile.dedup.spec_wf(),
            old(self).spec_state().volatile.spec_pending_sends_len() <= MAX_PENDING_SENDS as int,
            old(self).spec_state().volatile.spec_pending_wal_writes_len() <= MAX_PENDING_WAL as int,
            forall|k: int| 0 <= k < old(self).spec_state().volatile.spec_pending_wal_writes_len() ==>
                old(self).spec_state().volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64
                && 1 <= old(self).spec_state().volatile.spec_pending_wal_writes()[k].persist_id < old(self).spec_state().volatile.next_persist_id,
            forall|k: int| 0 <= k < MAX_PEERS as int ==>
                old(self).spec_state().volatile.peers[k].match_index == old_st.volatile.peers[k].match_index,
            out.spec_wf(),
            ({
                let term_changed = term > old_st.volatile.staged_term;
                let became_f = term_changed || old_st.volatile.role != Role::Follower;
                let base_log = if became_f { old_st.persisted.log } else { old_st.volatile.vol_log };
                let base_vote: NodeId = if term_changed { 0 } else { old_st.volatile.staged_voted_for };
                let base_votes = if became_f { NodeSet::spec_empty() } else { old_st.volatile.votes_granted };
                let base_staged = if became_f { old_st.volatile.commit_index } else { old_st.volatile.spec_staged_leader_commit() };
                let base_sends = if term_changed { Seq::<PendingSend>::empty() } else { old_st.volatile.spec_pending_sends() };
                let base_wal = if became_f { Seq::<crate::machine::PendingWalWrite>::empty() } else { old_st.volatile.spec_pending_wal_writes() };
                let hs_needed = term_changed || old_st.persisted.term < term;
                let hs_pid = if hs_needed { old_st.volatile.next_persist_id } else { 0u64 };
                let mid_next_pid: PersistId = if hs_needed { (old_st.volatile.next_persist_id + 1) as PersistId } else { old_st.volatile.next_persist_id };
                let prev_ok = e.index == prev_idx + 1
                    && (prev_idx == 0 || (prev_idx as int <= base_log.spec_len() && base_log.spec_entries()[prev_idx as int - 1].term == prev_term));
                let prev_durable = prev_idx <= old_st.persisted.log.spec_last_index()
                    && old_st.persisted.log.spec_term_of(prev_idx) == Some(prev_term);
                let already_matches = e.index == prev_idx + 1
                    && (e.index as int) <= base_log.spec_len()
                    && base_log.spec_entries()[prev_idx as int].term == e.term;
                &&& prev_ok
                &&& old(self).spec_state().volatile.staged_voted_for == base_vote
                &&& old(self).spec_state().volatile.votes_granted == base_votes
                &&& old(self).spec_state().volatile.halted == old_st.volatile.halted
                &&& old(self).spec_state().volatile.vol_log.spec_entries() == (if already_matches {
                    base_log.spec_entries()
                } else {
                    base_log.spec_entries().take(prev_idx as int).push(e)
                })
                &&& old(self).spec_state().volatile.vol_log.spec_abs_log() == (if already_matches {
                    base_log.spec_abs_log()
                } else {
                    base_log.spec_abs_log().take(prev_idx as int).push(LogWindow::spec_abs_entry(e))
                })
                &&& spec_preserves_non_wal_sends(
                    base_sends,
                    old_st.volatile.spec_pending_wal_writes(),
                    old(self).spec_state().volatile.spec_pending_sends(),
                )
                &&& spec_wal_stage_ok(
                    base_sends,
                    base_wal,
                    mid_next_pid,
                    old(self).spec_state().volatile.spec_pending_sends(),
                    old(self).spec_state().volatile.spec_pending_wal_writes(),
                    old(self).spec_state().volatile.next_persist_id,
                    from,
                    term,
                    hs_pid,
                    e,
                )
                &&& old(self).spec_state().volatile.commit_index == (if leader_commit > old_st.volatile.commit_index && prev_durable {
                    let nc = if leader_commit < prev_idx { leader_commit } else { prev_idx };
                    if nc > old_st.volatile.commit_index { nc } else { old_st.volatile.commit_index }
                } else {
                    old_st.volatile.commit_index
                })
                &&& old(self).spec_state().volatile.spec_staged_leader_commit() == (if leader_commit > old_st.volatile.commit_index {
                    let sc = if leader_commit < e.index { leader_commit } else { e.index };
                    if sc > base_staged { sc } else { base_staged }
                } else {
                    base_staged
                })
                &&& (forall|k: int| 0 <= k < out.spec_len() ==> match #[trigger] out.spec_effects()[k] {
                    Effect::PersistHardState { persist_id, term: ht, voted_for: hv } =>
                        hs_needed && persist_id == hs_pid && ht == term && hv == base_vote,
                    Effect::PersistWalEntry { .. } | Effect::ApplyCommitted { .. } => true,
                    _ => false,
                })
            }),
        ensures
            final(self).node_inv(),
            final(self).spec_state() == old(self).spec_state(),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            final(self).sent_seq() == old(self).sent_seq(),
            final(self).recvd_seq() == old(self).recvd_seq(),
            grows(old(self).glog_seq(), final(self).glog_seq()),
            view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects()) == Seq::<AbsPkt>::empty(),
    {
        let n = self.n@;
        let id = self.node_id();
        let old_bk = self.book@@;
        let old_log = self.glog@@;
        let from_id = (from - 1) as int;
        let term_changed = term > old_st.volatile.staged_term;
        let became_f = term_changed || old_st.volatile.role != Role::Follower;
        let base_log = if became_f { old_st.persisted.log } else { old_st.volatile.vol_log };
        let base_vote: NodeId = if term_changed { 0 } else { old_st.volatile.staged_voted_for };
        let base_sends = if term_changed { Seq::<PendingSend>::empty() } else { old_st.volatile.spec_pending_sends() };
        let base_wal = if became_f { Seq::<crate::machine::PendingWalWrite>::empty() } else { old_st.volatile.spec_pending_wal_writes() };
        let hs_needed = term_changed || old_st.persisted.term < term;
        let hs_pid = if hs_needed { old_st.volatile.next_persist_id } else { 0u64 };
        let mid_next_pid: PersistId = if hs_needed { (old_st.volatile.next_persist_id + 1) as PersistId } else { old_st.volatile.next_persist_id };
        let already_matches = e.index == prev_idx + 1
            && (e.index as int) <= base_log.spec_len()
            && base_log.spec_entries()[prev_idx as int].term == e.term;

        let wal_pid = choose|wal_pid: PersistId| spec_wal_stage_with_pid(
            wal_pid,
            base_sends,
            base_wal,
            mid_next_pid,
            self.state.volatile.spec_pending_sends(),
            self.state.volatile.spec_pending_wal_writes(),
            self.state.volatile.next_persist_id,
            from,
            term,
            hs_pid,
            e,
        );

        let bk1 = if hs_needed {
            PersistBookState {
                hs_reqs: old_bk.hs_reqs.insert((term as nat, view_opt_node(base_vote))),
                hs_pids: old_bk.hs_pids.insert(hs_pid, (term as nat, view_opt_node(base_vote))),
                wal_pids: old_bk.wal_pids,
            }
        } else {
            old_bk
        };
        let is_fresh_wal = wal_pid == mid_next_pid && self.state.volatile.next_persist_id == mid_next_pid + 1;
        let new_bk = if is_fresh_wal {
            PersistBookState {
                hs_reqs: bk1.hs_reqs,
                hs_pids: bk1.hs_pids,
                wal_pids: bk1.wal_pids.insert(wal_pid, (e.index as nat, e.term as nat)),
            }
        } else {
            bk1
        };
        assert(new_bk.wal_pids.contains_key(wal_pid)
            && new_bk.wal_pids[wal_pid] == (e.index as nat, e.term as nat)) by {
            if !is_fresh_wal {
                let w = choose|w: int| 0 <= w < base_wal.len()
                    && base_wal[w].persist_id == wal_pid
                    && base_wal[w].entry.index == e.index
                    && base_wal[w].entry.term == e.term;
                assert(!became_f);
                assert(old_st.volatile.spec_pending_wal_writes()[w] == base_wal[w]);
            }
        }
        assert(book_step(old_bk, new_bk, self.state.volatile.next_persist_id)) by {
            if hs_needed {
                assert(!old_bk.hs_pids.contains_key(hs_pid) && !old_bk.wal_pids.contains_key(hs_pid));
            }
            if is_fresh_wal {
                assert(wal_pid >= old_st.volatile.next_persist_id);
                assert(!old_bk.hs_pids.contains_key(wal_pid) && !old_bk.wal_pids.contains_key(wal_pid));
                assert(!bk1.hs_pids.contains_key(wal_pid));
            }
        }
        self.book.borrow_mut().update(new_bk, self.state.volatile.next_persist_id);

        assert forall|k: int| 0 <= k < old_st.volatile.spec_pending_sends_len() implies {
            let pid = (#[trigger] old_st.volatile.spec_pending_sends()[k]).persist_id;
            !old_bk.wal_pids.contains_key(pid) ==> !new_bk.wal_pids.contains_key(pid)
        } by {
            reveal(pending_sends_wf);
            let pid = old_st.volatile.spec_pending_sends()[k].persist_id;
            assert(pid == 0 || old_bk.hs_pids.contains_key(pid) || old_bk.wal_pids.contains_key(pid));
            if is_fresh_wal {
                assert(pid != wal_pid);
            }
        }
        lemma_pending_sends_wf_plus_one(&old_st, &self.state, old_bk, new_bk, n, term_changed);
        lemma_view_match_index_eq(&old_st, &self.state, n);
        NodeSet::lemma_empty_set(n);
        lemma_view_effects_pkts_empty(old_st.cfg.self_id, out.spec_effects());

        assert(self.node_wave1_wf()) by {
            assert forall|k: int| 0 <= k < self.state.volatile.spec_pending_wal_writes_len() implies ({
                let pw = #[trigger] self.state.volatile.spec_pending_wal_writes()[k];
                pw.entry.index <= MAX_LOG_WINDOW as u64
                && 1 <= pw.persist_id < self.state.volatile.next_persist_id
                && new_bk.wal_pids.contains_key(pw.persist_id)
                && new_bk.wal_pids[pw.persist_id] == (pw.entry.index as nat, pw.entry.term as nat)
            }) by {
                let pw = self.state.volatile.spec_pending_wal_writes()[k];
                if base_wal.contains(pw) {
                    assert(!became_f);
                    let j = choose|j: int| 0 <= j < old_st.volatile.spec_pending_wal_writes().len()
                        && old_st.volatile.spec_pending_wal_writes()[j] == pw;
                    assert(0 <= j < old_st.volatile.spec_pending_wal_writes_len());
                    assert(old_st.volatile.spec_pending_wal_writes()[j] == pw);
                } else {
                    assert(pw.persist_id == wal_pid && pw.entry == e);
                }
            }
            assert forall|j: int|
                0 <= j < self.state.persisted.log.spec_len()
                && j < self.state.volatile.vol_log.spec_len()
                && self.state.persisted.log.spec_entries()[j].term == self.state.volatile.vol_log.spec_entries()[j].term
                implies self.state.persisted.log.spec_entries()[j].entry_hash == self.state.volatile.vol_log.spec_entries()[j].entry_hash by {
                if !already_matches {
                    if j < prev_idx as int {
                        assert(self.state.volatile.vol_log.spec_entries()[j] == base_log.spec_entries()[j]);
                    } else {
                        assert(j == prev_idx as int);
                        assert(self.state.volatile.vol_log.spec_entries()[j] == e);
                    }
                }
            }
            assert forall|j: int| 0 <= j < self.state.volatile.vol_log.spec_len() implies
                self.state.volatile.vol_log.spec_entries()[j].ts.earliest
                    <= self.state.volatile.vol_log.spec_entries()[j].ts.latest by {
                if !already_matches {
                    if j < prev_idx as int {
                        assert(self.state.volatile.vol_log.spec_entries()[j] == base_log.spec_entries()[j]);
                    } else {
                        assert(j == prev_idx as int);
                        assert(self.state.volatile.vol_log.spec_entries()[j] == e);
                    }
                }
            }
            if !term_changed && self.state.persisted.term == self.state.volatile.staged_term
                && self.state.persisted.voted_for != 0
            {
                assert(self.state.volatile.staged_voted_for == old_st.volatile.staged_voted_for);
            }
        }

        let base_hs = if term_changed { Set::<AbsMsg>::empty() } else { old_view.pending_hs_sends };
        if term_changed {
            lemma_view_pending_sends_upto_mem(&self.state, new_bk.hs_pids, self.state.volatile.spec_pending_sends_len(), true);
            assert(view_pending_hs_sends(&self.state, new_bk.hs_pids) =~= Set::<AbsMsg>::empty()) by {
                assert forall|m: AbsMsg| !view_pending_hs_sends(&self.state, new_bk.hs_pids).contains(m) by {
                    if view_pending_hs_sends(&self.state, new_bk.hs_pids).contains(m) {
                        let k = choose|k: int| 0 <= k < self.state.volatile.spec_pending_sends_len() && {
                            let ps = #[trigger] self.state.volatile.spec_pending_sends()[k];
                            (ps.persist_id == 0 || new_bk.hs_pids.contains_key(ps.persist_id))
                                && view_net_msg(self.state.cfg.self_id, ps.to, ps.msg) == Some(m)
                        };
                        let ps = self.state.volatile.spec_pending_sends()[k];
                        assert(ps.persist_id == wal_pid);
                        assert(!new_bk.hs_pids.contains_key(wal_pid));
                    }
                }
            }
        } else {
            assert forall|k: int| 0 <= k < old_st.volatile.spec_pending_sends_len() implies {
                let pid = (#[trigger] old_st.volatile.spec_pending_sends()[k]).persist_id;
                old_bk.hs_pids.contains_key(pid) <==> new_bk.hs_pids.contains_key(pid)
            } by {
                reveal(pending_sends_wf);
                let pid = old_st.volatile.spec_pending_sends()[k].persist_id;
                assert(pid == 0 || old_bk.hs_pids.contains_key(pid) || old_bk.wal_pids.contains_key(pid));
                if hs_needed {
                    assert(pid != hs_pid);
                }
            }
            lemma_view_pending_hs_sends_eq_non_wal(&old_st, &self.state, old_bk, new_bk);
        }

        let ack_abs = AbsMsg::AppendResp {
            from: id,
            to: from_id,
            term: term as nat,
            match_idx: e.index as nat,
        };
        let base_wal_sends = if term_changed { Set::<AbsMsg>::empty() } else { old_view.pending_wal_sends };
        lemma_view_pending_sends_upto_mem(&old_st, old_bk.hs_pids, old_st.volatile.spec_pending_sends_len(), false);
        lemma_view_pending_sends_upto_mem(&self.state, new_bk.hs_pids, self.state.volatile.spec_pending_sends_len(), false);
        assert(view_pending_wal_sends(&self.state, new_bk.hs_pids).subset_of(base_wal_sends.insert(ack_abs))) by {
            assert forall|m: AbsMsg| view_pending_wal_sends(&self.state, new_bk.hs_pids).contains(m) implies
                base_wal_sends.insert(ack_abs).contains(m) by {
                let k = choose|k: int| 0 <= k < self.state.volatile.spec_pending_sends_len() && {
                    let ps = #[trigger] self.state.volatile.spec_pending_sends()[k];
                    ps.persist_id != 0 && !new_bk.hs_pids.contains_key(ps.persist_id)
                        && view_net_msg(self.state.cfg.self_id, ps.to, ps.msg) == Some(m)
                };
                let ps = self.state.volatile.spec_pending_sends()[k];
                if !term_changed && old_st.volatile.spec_pending_sends().contains(ps) {
                    let j = choose|j: int| 0 <= j < old_st.volatile.spec_pending_sends().len()
                        && old_st.volatile.spec_pending_sends()[j] == ps;
                    assert(0 <= j < old_st.volatile.spec_pending_sends_len());
                    assert(old_st.volatile.spec_pending_sends()[j] == ps);
                    assert(!old_bk.hs_pids.contains_key(ps.persist_id));
                } else {
                    assert(m == ack_abs);
                }
            }
        }

        let opener = Entry::<UnanimeProto>::Recv(
            from_id,
            AbsMsg::AppendReq {
                from: from_id,
                term: term as nat,
                prev_idx: prev_idx as nat,
                prev_term: prev_term as nat,
                idx: e.index as nat,
                entry: LogWindow::spec_abs_entry(e),
                leader_commit: leader_commit as nat,
            },
        );
        let label = UnanimeLabel::RecvAppendReq {
            from: from_id,
            term: term as nat,
            prev_idx: prev_idx as nat,
            prev_term: prev_term as nat,
            entry: LogWindow::spec_abs_entry(e),
            leader_commit: leader_commit as nat,
            fast_durable: false,
            window_full: false,
        };
        let s_ = self.view_state();
        assert(unanime_action_holds(label, old_view, s_, self.consts(), Seq::empty()));
        let post_marks = if hs_needed {
            seq![
                UnanimeMark::ExposeHardState(term as nat, view_opt_node(base_vote)),
                UnanimeMark::ExposeWal(e.index as nat),
            ]
        } else {
            seq![UnanimeMark::ExposeWal(e.index as nat)]
        };
        record_zero_send_segment(
            self.glog.borrow_mut(),
            opener,
            label,
            s_,
            Seq::empty(),
            post_marks,
        );
        lemma_sends_recorded_mono(self.cfg(), id, old_log, self.glog@@, self.sent@@);
        lemma_recvs_read_after_segment(self.cfg(), id, old_log, self.glog@@, opener, self.recvd@@);
    }

    /// **Wave 1 Entry Point 10 (`RecvAppendReq` / `RecvHeartbeat` — Rule P1/P2/P5 Follower replication):**
    /// Accepts an inbound `AppendReq` (either Heartbeat `None` or log entry `Some(e)`) via
    /// `accept_wire_recv`, handles stale rejection, heartbeat commit advancement, fast-durable
    /// duplicate, WAL-staged entry append (`ExposeWal` / `ExposeHardState`), or `SafeHalt` on
    /// broken hash chain (emitting zero wire packets while keeping the certified ghost log intact),
    /// and crosses any emitted wire send via `emit_wire_sends`.
    #[verifier::spinoff_prover]
    pub fn recv_append_req(
        &mut self,
        from: NodeId,
        term: Term,
        prev_idx: LogIndex,
        prev_term: Term,
        prev_hash: Digest,
        entry: Option<EntryMeta>,
        leader_commit: LogIndex,
        now: ClockInterval,
    ) -> (out: StepEffects)
        requires
            old(self).node_inv(),
            1 <= from as int <= old(self).cluster_n(),
            from != old(self).spec_state().cfg.self_id,
            old(self).spec_state().volatile.spec_next_persist_id() < u64::MAX - 1,
            match entry {
                None => true,
                Some(e) =>
                    e.index == prev_idx + 1
                    && matches!(e.kind, EntryKind::Data | EntryKind::NoOp)
                    && e.ts.earliest <= e.ts.latest
                    && ((e.index as int) <= old(self).spec_state().persisted.log.spec_len()
                        && old(self).spec_state().persisted.log.spec_entries()[prev_idx as int].term == e.term
                        ==> old(self).spec_state().persisted.log.spec_entries()[prev_idx as int].entry_hash == e.entry_hash),
            },
        ensures
            final(self).spec_state().volatile.spec_halted() is None ==> final(self).node_inv(),
            final(self).spec_state().volatile.spec_halted() is Some ==> (
                view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects()) == Seq::<AbsPkt>::empty()
                && final(self).glog_handle().start() == init_node_state()
                && final(self).glog_handle().consts() == final(self).consts()
                && fully_closed::<UnanimeProto>(final(self).glog_seq())
                && final(self).glog_handle().perm() is None
                && routed::<UnanimeProto>(final(self).glog_seq())
                && UnanimeProto::node_scope(final(self).cfg(), final(self).node_id(), final(self).glog_seq())
                && sends_recorded::<UnanimeProto, UnanimeBridge>(
                    UnanimeBridge,
                    final(self).cfg(),
                    final(self).node_id(),
                    final(self).glog_seq(),
                    final(self).sent_seq(),
                )
                && recvs_read::<UnanimeProto, UnanimeBridge>(
                    UnanimeBridge,
                    final(self).cfg(),
                    final(self).node_id(),
                    final(self).glog_seq(),
                    final(self).recvd_seq(),
                )
            ),
            final(self).cluster_n() == old(self).cluster_n(),
            final(self).cluster_voters() == old(self).cluster_voters(),
            final(self).cluster_lease_delta() == old(self).cluster_lease_delta(),
            grows(old(self).glog_seq(), final(self).glog_seq()),
            sent_gains(
                old(self).sent_seq(),
                final(self).sent_seq(),
                view_effects_pkts(old(self).spec_state().cfg.self_id, out.spec_effects()),
            ),
            grows(old(self).sent_seq(), final(self).sent_seq()),
            recvd_gains(
                old(self).recvd_seq(),
                final(self).recvd_seq(),
                seq![AbsPkt {
                    src: (from - 1) as int,
                    dst: old(self).node_id(),
                    msg: match entry {
                        None => AbsMsg::Heartbeat {
                            from: (from - 1) as int,
                            term: term as nat,
                            prev_idx: prev_idx as nat,
                            prev_term: prev_term as nat,
                            leader_commit: leader_commit as nat,
                        },
                        Some(e) => AbsMsg::AppendReq {
                            from: (from - 1) as int,
                            term: term as nat,
                            prev_idx: prev_idx as nat,
                            prev_term: prev_term as nat,
                            idx: e.index as nat,
                            entry: LogWindow::spec_abs_entry(e),
                            leader_commit: leader_commit as nat,
                        },
                    },
                }],
            ),
            grows(old(self).recvd_seq(), final(self).recvd_seq()),
            out.spec_wf(),
    {
        let wire_msg = NetMsg::AppendReq {
            term,
            prev_idx,
            prev_term,
            prev_hash,
            entry,
            leader_commit,
        };
        self.accept_wire_recv(from, wire_msg);
        let ghost old_st = self.state;
        let ghost old_view = self.view_state();
        let ghost n = self.n@;
        let ghost voters = self.voters@;

        let mut out = StepEffects::new();
        proof {
            lemma_static_voters_props(voters, n);
            NodeSet::lemma_empty_bits();
        }
        handle_net_append_req(
            &mut self.state,
            from,
            term,
            prev_idx,
            prev_term,
            prev_hash,
            entry,
            leader_commit,
            now,
            &mut out,
        );
        if self.state.volatile.halted.is_some() {
            proof {
                lemma_view_effects_pkts_empty(old_st.cfg.self_id, out.spec_effects());
                lemma_grows_refl(self.glog@@);
                lemma_grows_refl(self.sent@@);
                assert(self.sent@@ + Seq::<AbsPkt>::empty() =~= self.sent@@);
            }
            return out;
        }
        proof {
            if term < old_st.volatile.staged_term {
                self.lemma_recv_append_req_stale(
                    old_st,
                    old_view,
                    from,
                    term,
                    prev_idx,
                    prev_term,
                    entry,
                    leader_commit,
                    &out,
                );
            } else {
                match entry {
                    None => {
                        self.lemma_recv_heartbeat_proof(
                            old_st,
                            old_view,
                            from,
                            term,
                            prev_idx,
                            prev_term,
                            prev_hash,
                            leader_commit,
                            &out,
                        );
                    }
                    Some(e) => {
                        let term_changed = term > old_st.volatile.staged_term;
                        let became_f = term_changed || old_st.volatile.role != Role::Follower;
                        let base_log = if became_f { old_st.persisted.log } else { old_st.volatile.vol_log };
                        let base_staged = if became_f { old_st.volatile.commit_index } else { old_st.volatile.spec_staged_leader_commit() };
                        let base_sends = if term_changed { Seq::<PendingSend>::empty() } else { old_st.volatile.spec_pending_sends() };
                        let base_wal = if became_f { Seq::<crate::machine::PendingWalWrite>::empty() } else { old_st.volatile.spec_pending_wal_writes() };
                        let hs_needed = term_changed || old_st.persisted.term < term;
                        let hs_pid = if hs_needed { old_st.volatile.next_persist_id } else { 0u64 };
                        let mid_next_pid: PersistId = if hs_needed { (old_st.volatile.next_persist_id + 1) as PersistId } else { old_st.volatile.next_persist_id };
                        let prev_ok = e.index == prev_idx + 1
                            && (prev_idx == 0 || (prev_idx as int <= base_log.spec_len() && base_log.spec_entries()[prev_idx as int - 1].term == prev_term));
                        let already_matches = e.index == prev_idx + 1
                            && (e.index as int) <= base_log.spec_len()
                            && base_log.spec_entries()[prev_idx as int].term == e.term;
                        let is_case_a = prev_ok
                            && already_matches
                            && (e.index as int) <= old_st.persisted.log.spec_len()
                            && old_st.persisted.log.spec_term_of(e.index) == Some(e.term)
                            && old_st.persisted.log.spec_hash_of(e.index) == Some(e.entry_hash)
                            && self.state.volatile.vol_log == base_log
                            && self.state.volatile.spec_staged_leader_commit() == base_staged
                            && self.state.volatile.next_persist_id == mid_next_pid
                            && self.state.volatile.spec_pending_wal_writes() == base_wal
                            && (!hs_needed ==> spec_preserves_non_wal_sends(
                                base_sends,
                                old_st.volatile.spec_pending_wal_writes(),
                                self.state.volatile.spec_pending_sends(),
                            ))
                            && self.state.volatile.commit_index == (if leader_commit > old_st.volatile.commit_index {
                                let nc = if leader_commit < e.index { leader_commit } else { e.index };
                                if nc > old_st.volatile.commit_index { nc } else { old_st.volatile.commit_index }
                            } else {
                                old_st.volatile.commit_index
                            })
                            && (forall|k: int| 0 <= k < self.state.volatile.spec_pending_sends_len() ==>
                                base_sends.contains(self.state.volatile.spec_pending_sends()[k])
                                || (hs_needed && self.state.volatile.spec_pending_sends()[k] == (PendingSend {
                                    persist_id: hs_pid,
                                    min_persisted_term: term,
                                    to: from,
                                    is_control: true,
                                    msg: NetMsg::AppendResp {
                                        term,
                                        success: true,
                                        match_idx: e.index,
                                        conflict_idx: 0,
                                        conflict_term: 0,
                                    },
                                })))
                            && (forall|k: int| 0 <= k < out.spec_len() ==> match #[trigger] out.spec_effects()[k] {
                                Effect::PersistHardState { persist_id, term: ht, voted_for: hv } =>
                                    hs_needed && persist_id == hs_pid && ht == term && hv == (if term_changed { 0 } else { old_st.volatile.staged_voted_for }),
                                Effect::ApplyCommitted { .. } => true,
                                Effect::NetSendControl { to, msg: m } =>
                                    !hs_needed && to == from && m == (NetMsg::AppendResp {
                                        term,
                                        success: true,
                                        match_idx: e.index,
                                        conflict_idx: 0,
                                        conflict_term: 0,
                                    }),
                                _ => false,
                            });
                        let prev_durable = prev_idx <= old_st.persisted.log.spec_last_index()
                            && old_st.persisted.log.spec_term_of(prev_idx) == Some(prev_term);
                        let is_case_b = prev_ok
                            && self.state.volatile.vol_log.spec_entries() == (if already_matches {
                                base_log.spec_entries()
                            } else {
                                base_log.spec_entries().take(prev_idx as int).push(e)
                            })
                            && self.state.volatile.vol_log.spec_abs_log() == (if already_matches {
                                base_log.spec_abs_log()
                            } else {
                                base_log.spec_abs_log().take(prev_idx as int).push(LogWindow::spec_abs_entry(e))
                            })
                            && spec_preserves_non_wal_sends(
                                base_sends,
                                old_st.volatile.spec_pending_wal_writes(),
                                self.state.volatile.spec_pending_sends(),
                            )
                            && spec_wal_stage_ok(
                                base_sends,
                                base_wal,
                                mid_next_pid,
                                self.state.volatile.spec_pending_sends(),
                                self.state.volatile.spec_pending_wal_writes(),
                                self.state.volatile.next_persist_id,
                                from,
                                term,
                                hs_pid,
                                e,
                            )
                            && self.state.volatile.commit_index == (if leader_commit > old_st.volatile.commit_index && prev_durable {
                                let nc = if leader_commit < prev_idx { leader_commit } else { prev_idx };
                                if nc > old_st.volatile.commit_index { nc } else { old_st.volatile.commit_index }
                            } else {
                                old_st.volatile.commit_index
                            })
                            && self.state.volatile.spec_staged_leader_commit() == (if leader_commit > old_st.volatile.commit_index {
                                let sc = if leader_commit < e.index { leader_commit } else { e.index };
                                if sc > base_staged { sc } else { base_staged }
                            } else {
                                base_staged
                            })
                            && (forall|k: int| 0 <= k < out.spec_len() ==> match #[trigger] out.spec_effects()[k] {
                                Effect::PersistHardState { persist_id, term: ht, voted_for: hv } =>
                                    hs_needed && persist_id == hs_pid && ht == term && hv == (if term_changed { 0 } else { old_st.volatile.staged_voted_for }),
                                Effect::PersistWalEntry { .. } | Effect::ApplyCommitted { .. } => true,
                                _ => false,
                            });
                        if is_case_a {
                            self.lemma_recv_append_entry_fast_or_rej(
                                old_st,
                                old_view,
                                from,
                                term,
                                prev_idx,
                                prev_term,
                                prev_hash,
                                e,
                                leader_commit,
                                true,
                                &out,
                            );
                        } else if is_case_b {
                            self.lemma_recv_append_entry_accepted(
                                old_st,
                                old_view,
                                from,
                                term,
                                prev_idx,
                                prev_term,
                                e,
                                leader_commit,
                                &out,
                            );
                        } else {
                            self.lemma_recv_append_entry_fast_or_rej(
                                old_st,
                                old_view,
                                from,
                                term,
                                prev_idx,
                                prev_term,
                                prev_hash,
                                e,
                                leader_commit,
                                false,
                                &out,
                            );
                        }
                    }
                }
            }
        }
        self.emit_wire_sends(&out);
        out
    }
}

// ===========================================================================
// 5. Phase 7 Top-Level End-to-End Composition Theorems (Obligation 6)
// ===========================================================================

/// **Phase 7 Top Theorem (Execution Run):**
/// Any cluster run of verified `unanime-kernel` nodes satisfying per-node `certs_ok`
/// (from [`VerifiedKernelNode::lemma_node_cert`]) and `exec_ok` (verified per-call
/// IOMatch + P1–P3 host contract) induces a causal distributed behavior whose EVERY
/// state satisfies all six [`unanime_safety`] properties:
/// Election Safety, Log Matching, State Machine Safety, Leader Completeness,
/// Deferred-Persistence Safety (Rules P1–P2), and LeaseGuard Read Safety.
#[verifier::spinoff_prover]
pub proof fn theorem_exec_unanime(
    cfg: UnanimeCfg,
    runs: Seq<NodeRun<UnanimeProto, AbsPkt>>,
) -> (sched: Seq<int>)
    requires
        1 <= cfg.n <= 7,
        certs_ok::<UnanimeProto>(cfg, finals(runs)),
        exec_ok::<UnanimeProto, UnanimeBridge>(UnanimeBridge, cfg, runs),
    ensures
        sched_ok::<UnanimeProto>(cfg, finals(runs), sched),
        causal::<UnanimeProto>(cfg, finals(runs), sched),
        forall|i: int| 0 <= i < cfg.n ==>
            #[trigger] count(sched, i, sched.len() as int) == nsegs::<UnanimeProto>(finals(runs)[i]),
        behavior_of::<UnanimeProto>(cfg, finals(runs), sched).len() == sched.len() + 1,
        forall|k: int| 0 <= k <= sched.len() ==>
            unanime_dinv(cfg, #[trigger] behavior_of::<UnanimeProto>(cfg, finals(runs), sched)[k]),
        forall|k: int| 0 <= k <= sched.len() ==>
            unanime_safety(cfg, #[trigger] behavior_of::<UnanimeProto>(cfg, finals(runs), sched)[k]),
{
    let sched = theorem_exec_run::<UnanimeProto, UnanimeBridge>(UnanimeBridge, cfg, runs);
    let trace = behavior_of::<UnanimeProto>(cfg, finals(runs), sched);
    theorem_spec_safety(cfg, trace);
    sched
}

/// **Phase 7 Top Theorem (Crash/Restart Run — `!UnanimeBridge.at_close()`):**
/// Any cluster run of verified `unanime-kernel` nodes across arbitrary crashes and
/// restarts satisfying `certs_ok` and `cexec_ok` (verified `cnode_ok` + P1–P3 +
/// `cnet_ok` exposure) induces a causal distributed behavior whose EVERY state
/// satisfies all six [`unanime_safety`] properties end-to-end.
#[verifier::spinoff_prover]
pub proof fn theorem_crash_unanime(
    cfg: UnanimeCfg,
    xs: Seq<CrashRun<UnanimeProto, AbsPkt>>,
) -> (sched: Seq<int>)
    requires
        1 <= cfg.n <= 7,
        certs_ok::<UnanimeProto>(cfg, cfinals(xs)),
        cexec_ok::<UnanimeProto, UnanimeBridge>(UnanimeBridge, cfg, xs),
    ensures
        !UnanimeBridge.at_close(),
        sched_ok::<UnanimeProto>(cfg, cfinals(xs), sched),
        causal::<UnanimeProto>(cfg, cfinals(xs), sched),
        forall|i: int| 0 <= i < cfg.n ==>
            #[trigger] count(sched, i, sched.len() as int) == nsegs::<UnanimeProto>(cfinals(xs)[i]),
        behavior_of::<UnanimeProto>(cfg, cfinals(xs), sched).len() == sched.len() + 1,
        forall|k: int| 0 <= k <= sched.len() ==>
            unanime_dinv(cfg, #[trigger] behavior_of::<UnanimeProto>(cfg, cfinals(xs), sched)[k]),
        forall|k: int| 0 <= k <= sched.len() ==>
            unanime_safety(cfg, #[trigger] behavior_of::<UnanimeProto>(cfg, cfinals(xs), sched)[k]),
{
    assert(!UnanimeBridge.at_close());
    let sched = theorem_crash_run::<UnanimeProto, UnanimeBridge>(UnanimeBridge, cfg, xs);
    let trace = behavior_of::<UnanimeProto>(cfg, cfinals(xs), sched);
    theorem_spec_safety(cfg, trace);
    sched
}

/// **Phase 7 Per-Call CrashRun Extension Lemma:**
/// Extending a valid `CrashRun` prefix `x` with any verified call boundary `(log1, sent1, recvd1)`
/// produced by a `VerifiedKernelNode` method (`grows` on all three handles + `recvs_read`,
/// keeping all prior positions via `all_pos`) preserves `cnode_ok`!
#[verifier::spinoff_prover]
pub proof fn lemma_verified_step_preserves_cnode_ok(
    cfg: UnanimeCfg,
    i: int,
    x: CrashRun<UnanimeProto, AbsPkt>,
    log1: Seq<Entry<UnanimeProto>>,
    sent1: Seq<AbsPkt>,
    recvd1: Seq<AbsPkt>,
    ts_new: int,
    te_new: int,
) -> (x1: CrashRun<UnanimeProto, AbsPkt>)
    requires
        0 <= i < cfg.n,
        cnode_ok::<UnanimeProto, UnanimeBridge>(UnanimeBridge, cfg, i, x),
        grows(x.r.logs[x.r.ts.len() as int], log1),
        grows(x.r.sent[x.r.ts.len() as int], sent1),
        grows(x.r.recvd[x.r.ts.len() as int], recvd1),
        recvs_read::<UnanimeProto, UnanimeBridge>(UnanimeBridge, cfg, i, log1, recvd1),
    ensures
        cnode_ok::<UnanimeProto, UnanimeBridge>(UnanimeBridge, cfg, i, x1),
        x1.r.logs.last() == log1,
        x1.r.sent.last() == sent1,
        x1.r.recvd.last() == recvd1,
        x1.r.ts.len() == x.r.ts.len() + 1,
{
    let n = x.r.ts.len() as int;
    let log0 = x.r.logs[n];
    assert(log0.is_prefix_of(log1)) by {
        assert(log1.subrange(0, log0.len() as int) =~= log1.take(log0.len() as int));
    }
    lemma_kept_all::<UnanimeProto>(log0, log1);
    let k_new = all_pos(log0.len() as int);
    let x1 = CrashRun::<UnanimeProto, AbsPkt> {
        r: NodeRun::<UnanimeProto, AbsPkt> {
            logs: x.r.logs.push(log1),
            sent: x.r.sent.push(sent1),
            recvd: x.r.recvd.push(recvd1),
            ts: x.r.ts.push(ts_new),
            te: x.r.te.push(te_new),
        },
        keep: x.keep.push(k_new),
    };
    assert(kept_ok::<UnanimeProto>(log0, log1, k_new));
    assert forall|c: int| 0 <= c < x1.r.ts.len() implies
        kept_ok::<UnanimeProto>(x1.r.logs[c], x1.r.logs[c + 1], #[trigger] x1.keep[c])
        && grows(x1.r.sent[c], x1.r.sent[c + 1])
        && grows(x1.r.recvd[c], x1.r.recvd[c + 1]) by {
        if c < n {
            assert(x1.r.logs[c] == x.r.logs[c]);
            assert(x1.r.logs[c + 1] == x.r.logs[c + 1]);
            assert(x1.keep[c] == x.keep[c]);
            assert(x1.r.sent[c] == x.r.sent[c]);
            assert(x1.r.sent[c + 1] == x.r.sent[c + 1]);
            assert(x1.r.recvd[c] == x.r.recvd[c]);
            assert(x1.r.recvd[c + 1] == x.r.recvd[c + 1]);
        } else {
            assert(c == n);
            assert(x1.r.logs[c] == log0);
            assert(x1.r.logs[c + 1] == log1);
            assert(x1.keep[c] == k_new);
        }
    }
    assert forall|c: int| 0 <= c <= x1.r.ts.len() implies
        recvs_read::<UnanimeProto, UnanimeBridge>(UnanimeBridge, cfg, i, #[trigger] x1.r.logs[c], x1.r.recvd[c]) by {
        if c <= n {
            assert(x1.r.logs[c] == x.r.logs[c]);
            assert(x1.r.recvd[c] == x.r.recvd[c]);
        }
    }
    x1
}

} // verus!
