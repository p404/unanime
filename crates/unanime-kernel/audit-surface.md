# Unanime Kernel ReFlex Audit Surface

## One-Sentence Claim

On `main` (`v0.1.4` hardening release), the Wave 1 core Raft consensus and deferred-persistence slice of `crates/unanime-kernel` — verified in-place across `types.rs`, `messages.rs`, `log_window.rs`, and `machine.rs` and wrapped by `VerifiedKernelNode` in `reflex_bridge.rs` — refines the abstract distributed `UnanimeProto` specification (`reflex_spec.rs`) under ReFlex ghost-log refinement (`LogProtocol`, `LocalInv`, `ComposeProtocol`, `RunProtocol`, `ExecBridge`, `CrashRun` with `!at_close()`), proving **Election Safety**, **Log Matching**, **State Machine Safety**, **Leader Completeness**, **Deferred-Persistence Safety (Rules P1–P2 / NC1 & NC6)**, and **LeaseGuard Read Safety** for unbounded terms, log lengths, and crash/restart runs, subject only to the host contract in `host-contract.md`.

## Component Boundary

- **Verified sans-IO core (`crates/unanime-kernel`):**
  - `#![no_std]`, `#![forbid(unsafe_code)]`, zero third-party runtime dependencies, standalone `Cargo.toml`.
  - Instrumented in-repo using `#[cfg(verus_keep_ghost)]` and `#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(...))]` so standard `cargo build`, `cargo test`, `clippy`, `cargo doc`, Kani, and Aeneas (`proofs/lean/extracted/Out.lean`) compile production Rust with zero runtime logic changes and zero ghost overhead (only crate-internal `pub(crate)` visibility promotions on `handle_persist_ack_{hardstate,wal}` and `handle_net_{vote_req,vote_resp,append_req,append_resp}` and private extract-method refactors).
- **Unverified host (`host-contract.md`):**
  - `crates/unanime-core` (`UnanimeReplica` driver / event loop), `crates/unanime-storage` (5-copy `SuperblockStore` + `TwoRingWal`), `crates/unanime-net` (TCP framing & CRC32C codec), system clocks, and single-replica call serialization.

## Scope & Wave 2 Exclusions

- **In scope (Wave 1, verified in this proof):**
  - Fixed static voter membership (`1 <= N <= 7`, non-joint, no `.faulty` slots, `anchor.index == 0`, `ClockMode::BoundedUncertainty`).
  - Disjoint-term election (`next_owned_term`), vote granting (`can_grant_vote`, `log_at_least_as_up_to_date`), and Rule P1 `PersistAck(HardState)` barrier (`PendingSend`, `hardstate_barrier_met`, `flush_pending_sends_after_hardstate`).
  - Rule P2 forward-before-leader-sync `Propose` (append to `vol_log` + immediate `AppendReq` without advancing `match_index[self]`), local leader WAL `PersistAck(Wal)`, follower `AppendReq` (Raft Fig. 2 Rule 3 duplicate preservation, fast-durable path, backpressure/reject path, and `SafeHalt` preservation) + `PersistAck(Wal)` barrier before `AppendResp`, leader `AppendResp`, periodic leader `Tick` replication / `CheckQuorum` step-down, and quorum `commit_index` advancement (`AdvanceCommit`).
  - `crash_recover` reload of durable `(persisted.term, persisted.voted_for, persisted.log)` and volatile reset (`CrashRun` with `!UnanimeBridge.at_close()`).
  - LeaseGuard Mode A/B read authorization (`authorize_read`) and prior-term commit deferral.
- **Explicitly excluded (deferred to Wave 2):**
  - Dynamic Joint Consensus reconfiguration (`Input::ProposeReconfig`, `EnterJoint`, `LeaveJoint`, `RemovalLatch`, `TakeoverHandoff`, `lsu_blocks_reconfig`).
  - CTRL `.faulty` slot corruption marking, `CtrlRepairReq`/`CtrlRepairResp`, and `nack_quorum` recovery (`Input::LocalCorruptSlot`, `RecoveringHead`).
  - Snapshot compaction and installation (`InstallSnapshot`, `PersistAckKind::Snapshot`, `build_local_snapshot_anchor`, `DedupRing`).
  - Liveness heuristics (`PreVoteReq`/`PreVoteResp`, `FailSlowCanary`, `TriggerCanaryRotation`).

---

## Authoritative Verification & Clean-Room VIR AST Audit (`vir-audit.json`)

- **Authoritative Full-Crate Run:** `verify-k1hrxm92121qvwjc` (`runner verifier verus --profile reflex --crate-manifest Cargo.toml --bundle-dir crates/unanime-kernel --cpu 8 --threads 8 --memory 12Gi --rlimit 20 --timeout 3300`)
- **Outcome:** `pass` (`exit_code: 0`, `no_cheating: true`, `entire_crate: true`, **`612` verified, `0` errors**)
- **Companion Aeneas Lean 4 Verification:** Extraction `verify-qlh0gru699hulw07` (`pass`, 3 standard axioms), zero drift `verify-l5d7zyxywcdlex79` + 6-kernel `--paranoid` replay `verify-4qpfd2k4saxljw0a` (`pass`, `leanchecker` / `leanchecker-paranoid` / `lean4lean` / `nanoda_bin` / `con-leche` / `con-ron`, `disallowed_axioms: []`)
- **Digests & Pins:**
  - `bundle_sha256`: `c2bddff4f9290d94e8b22b607727523c71da8867290b4ed1d5a1fe883d204448`
  - `crate_vir_sha256`: `84abcf874e53b26c6edaff33cda977839749d8761c59ff107397f3b2314f2a55`
  - `verus_version`: `0.2026.12.13.c2ee748` (`rustc 1.100.1`, `Z3 4.16.0`)
  - `reflex_rlib`: `87cd2ec91c2acc8b2a7487c21513dc6640f722ccc07fb6e442669c865795f10a`
  - `reflex_vir`: `b58bb5056e58ff104c32245849b9e5470c9c88df477409df6430fa4b65f21b9b`

### Clean-Room VIR Audit Summary (`vir-audit.json` from `verify-k1hrxm92121qvwjc`)

| Audit Category | Value | Status |
|---|---|---|
| `clean` / `cheat_detected` / `violations` | `true` / `false` / `[]` | Clean |
| `crate_functions` (`exec` / `proof` / `spec`) | `878` (`304` / `190` / `384`), `total_vir_functions: 1512` | Full crate |
| `external_body_fns` | `[]` (0) | Clean |
| `assume_or_admit_fns` | `[]` (0) | Clean |
| `assume_spec_fns` | `[]` (0) | Clean |
| `unsafe_fns` | `[]` (0) | Clean |
| `exec_assume_termination_fns` | `[]` (0) | Clean |
| `rlimit_override_fns` | `["unanime_kernel::machine::handle_net_append_entry", "unanime_kernel::machine::handle_net_append_req", "unanime_kernel::reflex_spec::lemma_persist_fwal_inv_acked", "unanime_kernel::reflex_spec::lemma_step_persist_follower_wal"]` (4) | `rlimit(60)` on two handlers and two proof lemmas, `rlimit: 20` elsewhere |
| `uninterp_spec_fns` | `[]` (0) | Clean |
| `reflex_glog_rollback_sites` | `[]` (0) | Clean |
| `reflex_glog_fresh_sites` | `["unanime_kernel::reflex_bridge::impl&%0::new"]` (1) | Matches constructor 1-to-1 |
| `reflex_io_cross_sites` | `["unanime_kernel::reflex_bridge::impl&%1::accept_wire_recv", "unanime_kernel::reflex_bridge::impl&%1::emit_wire_sends"]` (2) | Matches declared I/O wrappers 1-to-1 |

---

## Six ReFlex Obligations & Top Theorems

| # | Obligation | Concrete Witness in `crates/unanime-kernel` |
|---|---|---|
| **1** | **Ghost state is protected** | `VerifiedKernelNode` holds linear `Tracked<GLog<UnanimeProto>>`, `Tracked<IoRec<AbsPkt>>` (`sent`, `recvd`), and dedicated-submodule `Tracked<persist_book::PersistBook>` (`guarded_resource!`, enforces `book_ok` + monotonic `book_step` across every mutation). Zero bare mutable `Ghost<...>` history. `GLog::fresh` called solely in `VerifiedKernelNode::new` (`vir-audit.json` count = 1); zero rollbacks. |
| **2** | **IOMatch complete (both halves)** | `node_inv()` carries both `sends_recorded(UnanimeBridge, cfg, id, glog, sent)` and `recvs_read(UnanimeBridge, cfg, id, glog, recvd)`. Every entry point proves `grows` + `sent_gains`/`sent_same` + `recvd_gains`/`recvd_same` against host I/O records. |
| **3** | **Network / output boundary wrapped** | `emit_wire_sends` (requires every emitted packet is already `UnanimeBridge.recorded(...)` in `glog`) and `accept_wire_recv` are the ONLY two `IoRec::cross` call sites in the entire crate (`vir-audit.json` count = 2). No unrecorded packet can cross the wire. |
| **4** | **Tickets (interleaving)** | Not required: single-replica sans-IO calls are strictly sequential (`H1`, no interleaved open actions across calls). Every entry point opens, certifies, records, and closes complete segments before returning (`fully_closed` + `perm() is None` at every boundary). |
| **5** | **Permission before first record; stepwise recording** | `record_action_segment` and `record_zero_send_segment` prove `unanime_action_holds` BEFORE `open_with`, write each state field via `set_next`, emit each message via `send`, attach `UnanimeMark` durability marks (`ExposeHardState`/`ConfirmHardState`/`ExposeWal`/`ConfirmWal`), and finish via `close_done`. |
| **6** | **Composition to distributed & crash spec** | `reflex_spec.rs::theorem_spec_safety` (all 6 safety properties over distributed traces), `reflex_bridge.rs::lemma_node_cert`, `theorem_exec_unanime` (wraps `theorem_exec_run`), `theorem_crash_unanime` (wraps `theorem_crash_run` with `!UnanimeBridge.at_close()`), and `lemma_verified_step_preserves_cnode_ok`. Zero protocol-internal assumptions in top theorems. |

### `StateMatch` Projection (`reflex_bridge.rs::view_node_state`)

Maps all 15 abstract state fields of `AbsNodeState` from concrete `NodeState` + protected `PersistBookState`:
- Durable state: `(pers_term, pers_voted_for, pers_log)` from `state.persisted.{term, voted_for, log}`
- Volatile state: `(vol_term, vol_voted_for, vol_log, role, commit_index, staged_leader_commit, match_index, votes_granted, clock)` from `state.volatile`
- Deferred-persistence barriers: `pending_hs_reqs` from `PersistBookState.hs_reqs`; `pending_hs_sends` / `pending_wal_sends` partitioned from `state.volatile.pending_sends` by `PersistBookState.hs_pids` (disjoint from `wal_pids`, invariant `book_ok`).
- `Couple`: `self.view_state() == replay_from::<UnanimeProto>(init_node_state(), self.glog_seq())`.

---

## Verified Wave 1 Entry Point Table (`VerifiedKernelNode`)

| # | `VerifiedKernelNode` Method | Concrete `machine.rs` Call | Wire Boundary | `UnanimeLabel` / `UnanimeMark` |
|---|---|---|---|---|
| 0 | `new` | `NodeState::new` | `GLog::fresh`, `IoRec::fresh` × 2 | Initial closed empty log (`init_node_state()`) |
| 1 | `start_election` | `step(Input::ElectionTimeout)` -> `start_real_election` | `emit_wire_sends` (0 wire pkts; Rule P1) | `StartElection` + `ExposeHardState(next_term, id)` |
| 2 | `propose` | `step(Input::Propose)` -> `handle_propose` | `emit_wire_sends` (`AppendReq` forward; Rule P2) | `ProposeAndForward` + `ExposeWal(new_idx)` |
| 3 | `authorize_read` | `authorize_read` | None (read-only) | `LeaseGuardRead` (when authorized; 0-step when rejected) |
| 4 | `crash_and_restart` | `crash_recover` | None (0 wire pkts) | `CrashAndRestart` (restores `pers_*`, drops volatile & pending sends) |
| 5 | `tick_leader` | `step(Input::Tick)` | `emit_wire_sends` (Heartbeats / `AppendReq` / none) | `CheckQuorumStepDown` + `ExposeHardState`, or 0..`N` `ReplicateExisting` segments |
| 6 | `persist_hardstate` | `handle_persist_ack_hardstate` | `emit_wire_sends` (flushes HS-gated sends / Leader Heartbeats) | `PersistHardState` + `ConfirmHardState(term, voted_for)` |
| 7 | `persist_wal` | `handle_persist_ack_wal` | `emit_wire_sends` (flushes Follower WAL-gated `AppendResp`) | `DropStaleWal` / `PersistLeaderWal` + `ConfirmWal` (+ optional `AdvanceCommit`) / `PersistFollowerWal` + `ConfirmWal` |
| 7b | `begin_wal` | `begin_wal_write` | None (0 wire pkts) | `BeginFollowerWal` (when the write replaces durable entries; 0-step otherwise) |
| 8 | `recv_vote_req` | `handle_net_vote_req` | `accept_wire_recv` + `emit_wire_sends` (stale reject or 0 wire pkts) | `RecvVoteReq` (+ `ExposeHardState` when `!rejected_early`) |
| 9 | `recv_vote_resp` | `handle_net_vote_resp` | `accept_wire_recv` + `emit_wire_sends` (Leader Heartbeats on promote) | `RecvVoteResp` (+ `ExposeHardState` on step-down) |
| 10 | `recv_append_req` | `handle_net_append_req` | `accept_wire_recv` + `emit_wire_sends` (when `!hs_needed`; `SafeHalt` returns early) | `RecvHeartbeat` / `RecvAppendReq` (stale, Case a fast-durable, Case b accepted + `ExposeWal`, Case c backpressure/reject) + optional `ExposeHardState` |
| 11 | `recv_append_resp` | `handle_net_append_resp` | `accept_wire_recv` + `emit_wire_sends` (0 wire pkts) | `RecvAppendResp` / `RecvAppendReject` (+ `ExposeHardState` on step-down, or optional `AdvanceCommit`) |

---

## Code Audit Findings Discovered During Verification

Five edge-case/hardening findings were surfaced in `crates/unanime-kernel` while discharging the `v0.1.3` Verus proofs. All three actionable defense-in-depth findings (#1, #2, #5) have now been **fixed in-kernel** with tightened Verus contracts (zero `usize::MAX` preconditions and no `from != self_id` requirement on `recv_append_resp`), refreshed Aeneas Lean 4 proofs, and regression tests in `crates/unanime-sim/tests/kernel_regressions.rs`:

1. **FIXED — 32-bit `usize` offset truncation in `LogWindow` (`log_window.rs` & `machine.rs::follower_headroom_blocks_append`):**
   - Replaced all raw `(index - anchor.index - 1) as usize` casts with `u64` bounds checks before casting (`diff < self.len as u64`, `diff < MAX_LOG_WINDOW as u64`, `new_last_index >= self.last_index()`, and clamped `shift_u64 >= self.len as u64` in `install_snapshot_inner`). Removed all 39 `usize::MAX` Verus preconditions across `log_window.rs`, `machine.rs`, and `reflex_bridge.rs`, and dropped the 32-bit truncation caveat from `host-contract.md` (`H9`). Covered by `log_window_u64_indices_above_u32_max_do_not_truncate`.
2. **FIXED — Missing `from != state.cfg.self_id` guard in `handle_net_append_resp` (`machine.rs`):**
   - Added `if from == state.cfg.self_id { return; }` at entry to `handle_net_append_resp` so Rule P2 self-match protection and higher-term loopback rejection are enforced inside `unanime-kernel` itself. Removed `from != self_id` from `VerifiedKernelNode::recv_append_resp` and tightened `host-contract.md` (`H2`). Covered by `self_addressed_append_resp_ignored_inside_kernel`.
3. **VERIFIED SAFE (by design) — `become_follower` resets `vol_log = persisted.log` without clamping `commit_index` (`machine.rs`):**
   - When stepping down with `commit_index > persisted.log.len()`, `commit_index` remains above `vol_log.len()` until the follower catches up. Proven **safe** by our proof (`committed_idx_at_or_before` + `lemma_leader_commit_le_len` guarantee any future leader owns all committed indices, and `apply_committed` caps delivery at `min(commit_index, persisted.log.last_index())`).
4. **VERIFIED SAFE (by design) — `emit_or_defer_wal_write` checks `state.persisted.term >= entry.term` rather than `>= state.volatile.staged_term` (`machine.rs`):**
   - Proven **safe** via `term_epoch` induction (an entry from an older term written while a higher term's HardState is still pending cannot violate Log Matching or Rule P1/P2 because `AppendResp` remains gated behind both `wal_pid` and `min_persisted_term`).
5. **FIXED — `sync_persisted_log_to_wal` / `find_persisted_divergence` compared only `.term` and discarded `pers_log.push_new` `Result` (`machine.rs`):**
   - Added `const fn opt_u128_eq` and updated `find_persisted_divergence` to compare both `term_of` and `hash_of`, updating its Verus postcondition to prove full `(term, entry_hash)` agreement before divergence. Updated `sync_persisted_log_to_wal` to check `match pers_log.push_new(e, local_t) { Ok(_) => {}, Err(_) => { sync_ok = false; } }` (Aeneas-clean, zero custom axioms) instead of `let _ = ...`. Covered by `sync_persisted_log_detects_same_term_hash_divergence`.

---

## Negative Controls (Phase 8 — All 5 Verified as `outcome: "violation"`)

All 5 required negative controls were executed on isolated mutant copies of `v0.1.4` via `runner verifier verus --profile reflex --expect violation --crate-manifest Cargo.toml --cpu 16 --threads 16 --memory 12Gi --rlimit 20`. Every single mutant compiled cleanly, produced `report.schema_ok: true` and `no_cheating: true`, and failed with `outcome: "violation"` (zero `spec_error`, zero `incomplete`).

| # | Control | Mutation | Run ID | Outcome | Errors / Verified | Elapsed | Caught Obligation / Diagnostic |
|---|---|---|---|---|---|---|---|
| **NC1** | **Non-vacuity** | Insert `assert(false);` in `theorem_crash_unanime`, `theorem_exec_unanime`, and an inhabited `theorem_spec_safety` witness (`n = 1`, `trace = [unanime_dinit(cfg)]`) | `verify-4iuf8m6d1gb1w4t2` | `violation` (`as_expected: true`) | `3` / `596` | `47.5s` | All 3 top theorems have consistent, inhabited premises (`error: assertion failed` × 3) |
| **NC2** | **Rule P1 (`etcd#551`)** | Set `unsynced_vote = true` in `machine.rs::start_real_election` (emit `VoteReq` directly onto wire before `PersistHardState`) | `verify-8e69l2kzjs6oapw7` | `violation` (`as_expected: true`) | `1` / `597` | `25.0s` | Rule P1 barrier caught (`error: invariant not satisfied before loop`) |
| **NC3** | **Rule P2 (`etcd#12257`)** | Advance `state.volatile.peers[self_id - 1].match_index = new_idx` inside `machine.rs::handle_propose` before `PersistLeaderWal` | `verify-vmd6peehqgpigyys` | `violation` (`as_expected: true`) | `1` / `597` | `24.6s` | Rule P2 self-match barrier caught (`error: invariant not satisfied before loop`) |
| **NC4** | **Unrecorded / mutated wire send (Obligations 2 & 3)** | Push a forged packet (`AppendReject { term: 999999 }`) onto `self.sent.borrow_mut().cross(...)` inside `reflex_bridge.rs::emit_wire_sends` | `verify-ik5hkjreoyuztiux` | `violation` (`as_expected: true`) | `1` / `597` | `48.4s` | IOMatch (`sends_recorded` / `sent_gains`) caught unrecorded wire emission (`error: assertion failed`) |
| **NC5** | **Weakened promotion guard (Obligation 5)** | Set `unsynced = true` in `machine.rs::handle_net_vote_resp` (bypass `persisted.term == staged_term` before `become_leader`) | `verify-btoy0t6bvkhy4upk` | `violation` (`as_expected: true`) | `1` / `597` | `28.4s` | Guard violation caught (`error: postcondition not satisfied`) |
