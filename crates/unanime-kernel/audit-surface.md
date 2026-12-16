# Unanime Kernel ReFlex Audit Surface

## One-Sentence Claim

On branch `feat/reflex-verus` (branched from `v0.1.2` `683743d`), the core Raft consensus and deferred-persistence slice of `crates/unanime-kernel` (`next_owned_term`, `can_grant_vote`, `log_at_least_as_up_to_date`, `hardstate_barrier_met`, `authorize_read`, `crash_recover`, `step` election / `PersistAck(HardState|Wal)` / forward-before-leader-sync `Propose` / `AppendReq` / `AppendResp` / commit advancement, and the `PendingSend` / `PendingWalWrite` egress barriers) refines the abstract distributed `UnanimeBase` specification under ReFlex ghost-log refinement (`LogProtocol`, `LocalInv`, `ComposeProtocol`, `RunProtocol`, `ExecBridge`, `CrashRun`), proving Election Safety, Log Matching, Leader Completeness, State Machine Safety, Deferred-Persistence Safety (Rules P1-P2), and LeaseGuard Read Safety for unbounded terms, logs, and crash/restart runs, subject to the host assumptions in `host-contract.md`.

## Component Boundary

- **Verified sans-IO core (`crates/unanime-kernel`):**
  - `#![no_std]`, `#![forbid(unsafe_code)]`, zero third-party runtime dependencies, standalone `Cargo.toml`.
  - Instrumented in-repo using `#[cfg(verus_keep_ghost)]` and `#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec(...))]` so `cargo build`, `cargo test`, `clippy`, `cargo doc`, Kani, and Aeneas (`proofs/lean/extracted/Out.lean`) compile production Rust identically with zero ghost overhead and zero runtime logic changes.
- **Unverified host (`host-contract.md`):**
  - `crates/unanime-core` (`UnanimeReplica` driver / event loop), `crates/unanime-storage` (5-copy `SuperblockStore` + `TwoRingWal`), `crates/unanime-net` (TCP framing & CRC32C codec), system clocks, and single-replica call serialization.

## Scope & Wave 2 Exclusions

- **In scope (Wave 1, this proof):**
  - Fixed static voter membership (`1 <= N <= MAX_PEERS`, non-joint, no `.faulty` slots, `anchor.index == 0`).
  - Disjoint-term election (`next_owned_term`), vote granting (`can_grant_vote`, `log_at_least_as_up_to_date`), and Rule P1 `PersistAck(HardState)` barrier (`PendingSend`, `hardstate_barrier_met`, `flush_pending_sends_after_hardstate`).
  - Rule P2 forward-before-leader-sync `Propose` (append to `vol_log` + immediate `AppendReq` without advancing `match_index[self]`), local leader WAL `PersistAck(Wal)`, follower `AppendReq` (Raft Fig. 2 Rule 3 duplicate preservation) + `PersistAck(Wal)` barrier before `AppendResp`, leader `AppendResp`, and quorum `commit_index` advancement.
  - `crash_recover` reload of durable `(persisted.term, persisted.voted_for, persisted.log)` and volatile reset (`CrashRun`).
  - LeaseGuard Mode A/B read authorization (`authorize_read`) and prior-term commit deferral.
- **Explicitly excluded (deferred to Wave 2):**
  - Dynamic Joint Consensus reconfiguration (`Input::ProposeReconfig`, `EnterJoint`, `LeaveJoint`, `RemovalLatch`, `TakeoverHandoff`, `lsu_blocks_reconfig`).
  - CTRL `.faulty` slot corruption marking, `CtrlRepairReq`/`CtrlRepairResp`, and `nack_quorum` recovery (`Input::LocalCorruptSlot`, `RecoveringHead`).
  - Snapshot compaction and installation (`InstallSnapshot`, `PersistAckKind::Snapshot`, `build_local_snapshot_anchor`, `DedupRing`).
  - Liveness heuristics (`PreVoteReq`/`PreVoteResp`, `FailSlowCanary`, `TriggerCanaryRotation`).

## Spec Provenance & Modeling Notes

- Derived directly from `specs/tla/UnanimeBase.tla` (Rules P1-P4) and `crates/unanime-kernel/src/{types,messages,log_window,machine}.rs`.
- Deliberate refinement details over `UnanimeBase.tla`:
  - `UnanimeBase.tla` models `HandleVoteReq` and `HandleAppendReq` as atomic persist+reply transitions, whereas `unanime-kernel` splits them into staging (`Input::NetRecv` -> `PendingSend`) followed by `Input::PersistAck(HardState|Wal)` releasing the queued `VoteResp`/`AppendResp`. `src/reflex_spec.rs` models this exact two-phase `PendingSend` barrier faithfully so `CrashAndRestart` between receipt and `PersistAck` drops unreleased replies, matching `machine.rs` 1-to-1.
  - Step-down (`term > vol_term`) in `RecvVoteReq` and `RecvAppendReq` clamps `commit_index` and `staged_leader_commit` to `min(commit_index, pers_log.len())` because uncommitted volatile tail entries above `pers_log` are discarded on step-down.
  - `RecvAppendResp` enforces `from != self` (Rule P2 self-response exclusion): a leader's own `match_index[self]` advances solely via `PersistLeaderWal`, never via a wire `AppendResp`.
- Actions on a single node are sequential (no interleaved open segments across calls): every `step` call opens, certifies, records, and closes at most one segment (zero tickets required).

### Phase 2 Abstract Actions (`UnanimeLabel` in `src/reflex_spec.rs`)

| # | Action (`UnanimeLabel`) | Source | Wire Sends | Key Frame / Barrier |
|---|---|---|---|---|
| 1 | `StartElection { next_term }` | `UnanimeBase.tla` / `machine.rs::start_real_election` | None (Rule P1) | `((next_term - 1) % 7) == id`; stages `VoteReq` in `pending_hs_sends` & `(next_term, id)` in `pending_hs_reqs` |
| 2 | `PersistHardState { term, voted_for }` | `UnanimeBase.tla` P1 / `machine.rs::handle_persist_ack(HardState)` | Flushes `pending_hs_sends` iff `hs_flush_valid` (`pers_term >= msg_term`, vote matches) | Monotonic HardState lattice; promotes `Candidate -> Leader` if quorum votes granted and `pers_term == vol_term` |
| 3 | `RecvVoteReq { from, term, last_log_term, last_log_idx, grant }` | `UnanimeBase.tla` / `machine.rs::handle_net_recv(VoteReq)` | None when `term >= vol_term` (or stale reject if `pers_term >= term`) | Compares against `pers_log` (Rule P1); stages `VoteResp` in `pending_hs_sends` |
| 4 | `RecvVoteResp { from, term, granted }` | `UnanimeBase.tla` / `machine.rs::handle_net_recv(VoteResp)` | None | Steps down on `term > vol_term`; promotes `Candidate -> Leader` only if `pers_term == vol_term` |
| 5 | `ProposeAndForward { entry }` | `UnanimeBase.tla` P2 / `machine.rs::handle_propose` | `AppendReq` before local WAL sync | Appends to `vol_log`; **`match_index[self]` unchanged** (Rule P2) |
| 6 | `ReplicateExisting { idx, dst }` | `UnanimeBase.tla` / `machine.rs` replication | `AppendReq` from `vol_log[idx-1]` | Read-only node state (`s_ == s`) |
| 7 | `PersistLeaderWal { durable_index }` | `UnanimeBase.tla` P2 / `machine.rs::handle_persist_ack(Wal)` | None | Advances `pers_log = vol_log.take(durable_index)` and `match_index[self]` |
| 8 | `RecvAppendReq { from, term, prev_idx, prev_term, entry, leader_commit }` | `UnanimeBase.tla` / `machine.rs::handle_net_recv(AppendReq)` | None | Raft Fig. 2 Rule 3 duplicate preservation; stages `AppendResp` in `pending_wal_sends` and `staged_leader_commit` |
| 9 | `PersistFollowerWal { durable_index, new_commit }` | `UnanimeBase.tla` P2 / `machine.rs::handle_persist_ack(Wal)` | Flushes `pending_wal_sends` iff `wal_flush_valid` (`pers_log.take(m) == vol_log.take(m)`) | Advances `pers_log` (preserving matching prefix) and `commit_index <= min(durable_index, staged_leader_commit)` |
| 10 | `RecvAppendResp { from, term, match_idx }` | `UnanimeBase.tla` / `machine.rs::handle_net_recv(AppendResp)` | None | `from != self`; monotonic `match_index[from]` update |
| 11 | `AdvanceCommit { new_commit }` | `UnanimeBase.tla` / `machine.rs::try_advance_commit_and_apply_inner` | None | Current-term entry (`vol_log[new_commit-1].term == vol_term`) backed by durable quorum in `match_index` |
| 12 | `LeaseGuardRead { req_ts }` | `UnanimeBase.tla` / `machine.rs::authorize_read` | None | Read-only node state (`s_ == s`); checks leader lease (`clock.min + lease_delta <= req_ts`) and current-term commit |
| 13 | `CrashAndRestart` | `UnanimeBase.tla` / `machine.rs::crash_recover` | None | Restores `(vol_term, vol_voted_for, vol_log) = (pers_term, pers_voted_for, pers_log)`, resets volatile state and drops staged sends |

## Verified Modules & Top Theorem (Populated Through Phases 2-8)

- `src/reflex_spec.rs`: Abstract protocol spec, Phase 2 safety theorems (`election_safety`, `log_matching`, `state_machine_safety`, `leader_completeness`, `deferred_persistence_safety`, `leaseguard_read_safety`, `theorem_spec_safety`), `LogProtocol`, `LocalInv`, `ComposeProtocol`, `RunProtocol`, `ExecBridge` (`!at_close()`).
  - Phase 2 authoritative run: `verify-8tjpfsj5uwdwkvan` (`outcome: pass`, `entire_crate: true`, `verified: 57`, `errors: 0`, `rlimit: 20`, `12.1s`, `vir_audit.clean: true`, `cheat_detected: false`, `crate_vir_sha256: efa530af58d92f4f5050f37e393e614e1bd208dd882f50acee89e532b330cefc`).
- `src/reflex_bridge.rs`: `StateMatch` (`view`, `Couple`, `Inv`), protected `Tracked<GLog<...>>` and `Tracked<IoRec<...>>` handles, declared I/O wrappers, permission-first instrumented wrappers over verified `unanime-kernel` exec paths, and top `theorem_crash_unanime` / `theorem_exec_unanime`.
- Boundary call sites (`vir-audit.json`), exact run IDs, and negative controls are populated in Phase 7-8.
