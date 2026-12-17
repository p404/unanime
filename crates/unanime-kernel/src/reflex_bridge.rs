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
use crate::machine::{NodeState, PendingSend, PersistedState, crash_recover};
use crate::messages::{Effect, NetMsg, StepEffects};
use crate::reflex_spec::{
    AbsEntry, AbsMsg, AbsNodeState, AbsPkt, AbsRole, UnanimeBridge, UnanimeCfg, UnanimeConsts,
    UnanimeField, UnanimeLabel, UnanimeMark, UnanimeProto, UnanimeValue, init_node_state,
    msg_dst_matches, msg_term, servers, theorem_spec_safety, unanime_action_holds, unanime_dinv,
    unanime_safety,
};
use crate::types::{
    ClockInterval, ClockMode, EntryMeta, KernelConfig, MAX_LOG_WINDOW, MAX_PEERS,
    MAX_PENDING_SENDS, MAX_PENDING_WAL, Membership, NodeId, NodeSet, PersistId, Role,
};

use reflex_ghost_log::ghost_log_compose::{
    behavior_of, causal, certs_ok, count, node_cert_from, nsegs, sched_ok,
};
use reflex_ghost_log::ghost_log_core::{
    Entry, LogProtocol, fully_closed, is_close, is_mark, is_opener, last_boundary,
    lemma_boundaries_basic, lemma_is_boundary_push, lemma_last_boundary_is_boundary,
    lemma_log_grows_keeps, lemma_replay_from_push_passive, lemma_replay_from_push_set,
    mark_entry, replay_from, sends_between,
};
use reflex_ghost_log::ghost_log_run::RunProtocol;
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
            /// Active WAL `PersistId` set (strictly disjoint from `hs_pids.dom()`).
            pub wal_pids: Set<PersistId>,
        }

        impl PersistBookState {
            pub open spec fn empty() -> Self {
                PersistBookState {
                    hs_reqs: Set::empty(),
                    hs_pids: Map::empty(),
                    wal_pids: Set::empty(),
                }
            }
        }

        /// Invariant on `PersistBookState`: HardState and WAL persist IDs are non-zero,
        /// strictly disjoint, and every tracked HS pid corresponds to a recorded HS request.
        pub open spec fn book_ok(b: PersistBookState) -> bool {
            &&& !b.hs_pids.contains_key(0u64)
            &&& !b.wal_pids.contains(0u64)
            &&& forall|p: PersistId| b.hs_pids.contains_key(p) ==> !b.wal_pids.contains(p)
            &&& forall|p: PersistId| b.wal_pids.contains(p) ==> !b.hs_pids.contains_key(p)
            &&& forall|p: PersistId| b.hs_pids.contains_key(p) ==> b.hs_reqs.contains(b.hs_pids[p])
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
            &&& forall|p: PersistId| post.wal_pids.contains(p) ==> (p as int) < (next_pid as int)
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
        &&& (forall|k: int| 0 <= k < st.volatile.spec_pending_wal_writes_len() ==>
            st.volatile.spec_pending_wal_writes()[k].entry.index <= MAX_LOG_WINDOW as u64
            && 1 <= st.volatile.spec_pending_wal_writes()[k].persist_id < st.volatile.next_persist_id)
        &&& (forall|j: int|
            0 <= j < st.persisted.log.spec_len()
            && j < st.volatile.vol_log.spec_len()
            && st.persisted.log.spec_entries()[j].term == st.volatile.vol_log.spec_entries()[j].term
            ==> st.persisted.log.spec_entries()[j].entry_hash == st.volatile.vol_log.spec_entries()[j].entry_hash)
        &&& (forall|j: int| 0 <= j < st.persisted.log.spec_len() ==>
            st.persisted.log.spec_entries()[j].ts.earliest <= st.persisted.log.spec_entries()[j].ts.latest)
        &&& (forall|j: int| 0 <= j < st.volatile.vol_log.spec_len() ==>
            st.volatile.vol_log.spec_entries()[j].ts.earliest <= st.volatile.vol_log.spec_entries()[j].ts.latest)
        &&& book_ok(bk)
        &&& (forall|p: PersistId| bk.hs_pids.contains_key(p) ==> p < st.volatile.next_persist_id)
        &&& (forall|p: PersistId| bk.wal_pids.contains(p) ==> p < st.volatile.next_persist_id)
        &&& (forall|k: int| 0 <= k < st.volatile.spec_pending_sends_len() ==> {
            let ps = #[trigger] st.volatile.spec_pending_sends()[k];
            &&& 1 <= ps.to as int <= n
            &&& ps.to != st.cfg.self_id
            &&& view_net_msg(st.cfg.self_id, ps.to, ps.msg) is Some
            &&& ps.min_persisted_term as nat == msg_term(view_net_msg(st.cfg.self_id, ps.to, ps.msg).unwrap())
            &&& (ps.persist_id == 0 || bk.hs_pids.contains_key(ps.persist_id) || bk.wal_pids.contains(ps.persist_id))
        })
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
