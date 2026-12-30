# Unanime Systems Correctness Specification (L0)

- **Repository:** `https://github.com/p404/unanime`
- **sync_commit**: `2353036`
- **Audit Scope:** Workspace v0.1.2 (`unanime-kernel`, `unanime-storage`, `unanime-net`, `unanime-core`, `unanime-sim`, root facade `unanime`) + `specs/` + `proofs/` + standalone Simulacro 0.8.0 KVM DST harness.

---

## 1. Stage 0 Recon: Capability Flags, 5-Surface Map & Tool Preflight

### 1.1 Capability Flags (`audit_gate.py recon --repo .`)
| Flag | Value | Scope / Rationale |
|---|---|---|
| `has_rust` | `true` | 5 workspace crates + root facade (`#![forbid(unsafe_code)]`) |
| `has_unsafe` | `false` | `#![forbid(unsafe_code)]` across every production crate |
| `has_ffi` | `false` | Pure Rust; POSIX positional I/O via `std::os::unix::fs::FileExt` |
| `has_async` | `false` | Synchronous sans-IO core + synchronous `std::net::TcpStream` framing |
| `has_concurrency` | `true` | `RemovalLatch` (`AtomicBool`), `DualLanePeerRouter`, multi-threaded TCP tests |
| `has_atomics` | `true` | `RemovalLatch` (`AtomicBool` Acquire/Release), `ManualClock` (`AtomicU64`) |
| `has_fs_io` | `true` | `SuperblockStore` (5-copy 4 KiB sectors), `TwoRingWal`, `OsFileDevice` |
| `has_k8s_or_db` | `false` (keyword false-positive on `Lease`) | Library crate with no K8s API client or external SQL/S3 database |
| `has_peer_net` | `true` | Synchronous TCP peer framing (`unanime-net::tcp`) + `DualLanePeerRouter` |

### 1.2 5-Surface Codebase Map & Deep-Review Defects Fixed (`D-1..D-16`)
1. **Protocol & State-Machine Core (`crates/unanime-kernel/src/{machine.rs,log_window.rs,types.rs,messages.rs}`):**
   - `step`, `crash_recover`, `authorize_read`, `LogWindow::{push_new,append_entry,install_snapshot,repair_faulty_slot}`, `next_owned_term`, `failover_rank`, `ctrl_query_min_term`.
   - **Fixed defects:**
     - `D-1` (P0): `ctrl_query` accumulated stale NACKs across `min_term` increases, and `PersistAckKind::Wal` advanced/acked past a `.faulty` predecessor (`machine.rs:ctrl_query_min_term`, `refresh_recovery_role`, `CtrlRepairResp::Nack`, `PersistAckKind::Wal`, `handle_local_corrupt_slot`).
     - `D-2` (P0): Duplicate deferred `AppendReq` arriving while HardState was pending appended a trailing `truncate_suffix: true` write after newer entries (`machine.rs:AppendReq`, `find_pending_wal_write`).
     - `D-3` (P1): Out-of-order delayed `PersistAckKind::Wal` scanned past `durable_index` and truncated higher durable entries (`machine.rs:PersistAckKind::Wal`).
     - `D-4` (P1): Cancelling deferred WAL writes leaked dependent `pending_sends` slots (`machine.rs:clear_pending_wal_writes`, `prune_pending_wal_writes`, `flush_pending_wal_writes`).
     - `D-5` (P1): Entering `RecoveringHead` via `LocalCorruptSlot` failed to invalidate already-queued `VoteReq`/`VoteResp` (`machine.rs:drop_pending_election_sends`, `flush_pending_sends_after_hardstate`).
     - `D-6` (P1): Mode A `authorize_read` could inherit a lease from a committed `EndLease` entry/term; Mode B local compaction dropped valid `local_ts` at `anchor.index` (`machine.rs:authorize_read`, `log_window.rs:anchor_local_ts`).
     - `D-7` (P2): `PreVoteReq`/`VoteReq` lacked `removal_latch` fence; `start_real_election` wiped state before voter/term checks; `u64::MAX` term saturation; heartbeat `AppendResp` prematurely decremented `inflight_msgs` (`machine.rs`).
2. **Crash-Atomic Persistence (`crates/unanime-storage/src/{superblock.rs,wal.rs,block_io.rs,checksum.rs}`):**
   - `SuperblockStore::{format,open,commit_update,repair}`, `TwoRingWal::{append_batch_and_sync_with_truncate,truncate_suffix_above,recover,recycle_upto,read_payload,mark_header_faulty}`, `OsFileDevice::open_or_create`.
   - **Fixed defects:**
     - `D-8` (P0): `truncate_suffix_above` synced Ring 1 zeroing before Ring 2 tombstones (`wal.rs:truncate_suffix_above`).
     - `D-9` (P0): `append_batch_and_sync_with_truncate` mutated `slot_locations`/Ring 1 mid-batch without rollback or live-slot pinning and wrote Ring 2 before syncing Ring 1 (`wal.rs:append_batch_inner`).
     - `D-10` (P0): Ring 1 prepare frames omitted `conflict: WriteStamp`, dropping `FLAG_CONFLICT_TRUNCATE_ABOVE` when healing lower-term conflicts (`wal.rs:PREPARE_PREFIX_SIZE`, `recover`).
     - `D-11` (P0): `header_fence` was never reset after a newer `Valid` header, silently truncating committed `CorruptHeader` slots; replaced stale header intervals remained in `live_intervals` masking wrapped tail prepares (`wal.rs:recover`).
     - `D-12` (P0): `SuperblockStore::open` Phase 4 Pass 2 could overwrite the sole copy of a unique `stored_copy` tag; `commit_update` allowed `sequence == u64::MAX` self-fork (`superblock.rs:open`, `commit_update`).
     - `D-13` (P1/P2): `mark_header_faulty` wrote `sequence = 0` and dropped `term` / `highest_written_index`; `stale` guard skipped `anchor.index + 1` on lower-term post-snapshot entries; `read_payload` ignored decoded `EntryMeta` and Ring 2 header; `OsFileDevice::open_or_create` skipped dir sync on existing pre-zeroed files and accepted oversized files; `prezero_range` / `read_at` / `write_at` used `saturating_add` instead of `checked_add` (`wal.rs`, `block_io.rs`).
     - `S5-F1..F3` (P1/P2, caught by Stage 5 independent review `run-4245781632`): `stage_append*` / `stage_repair` buffered Ring 2 headers and slot-map commits until `sync_both_rings()` completes Ring 1 `sync_data()` first while keeping existing live frames pinned; `heal_prepare_header` poisons handle on Ring 2 sync error; `recover()` tracks running `active_conflict_fence` across subsequent intact entries so stale pre-conflict headers at `k+2..` are dropped cleanly without ghost `.faulty` slots (`wal.rs`).
3. **Wire Codec & Dual-Lane Flow Control (`crates/unanime-net/src/{codec.rs,lanes.rs,tcp.rs}`):**
   - `try_encode_envelope`, `decode_envelope`, `decode_payload`, `DualLanePeerRouter::enqueue`, `read_frame`/`write_frame`.
   - **Fixed defects:**
     - `D-14` (P1/P2): `read_bool` accepted non-canonical bytes `2..=255`; `encode_envelope` truncated lengths > `u32::MAX`; `DualLanePeerRouter` exempted oversized frames when `data_bytes == 0` even with a 0-byte Data frame already queued (`codec.rs`, `lanes.rs`, `tcp.rs`).
4. **Replica Driver, Concurrency & Fail-Slow Canary (`crates/unanime-core/src/{driver.rs,fail_slow.rs,liveness.rs,clock.rs}`):**
   - `UnanimeReplica::{open,propose,propose_reconfig,authorize_read,step_wire,tick,take_ready}`, `RemovalLatch`, `FailSlowCanary::{record_real_latency_us,record_shadow_probe_ack,on_leader_change,on_membership_change,evaluate}`.
   - **Fixed defects:**
     - `D-15` (P1): `UnanimeReplica::authorize_read` ignored external `RemovalLatch::close()`; rejected `propose` could evict an existing durable payload; `hot_payloads` retained unreferenced superseded payloads; `take_ready` left `missing_payload_fetches` populated after removal/halt; stale/lower-term `AppendReq` poisoned `last_leader_commit`; reordered `ShadowProbeAck` could overwrite fresher peer commit (`driver.rs`).
     - `D-16` (P1): `FailSlowCanary` stored unbounded per-bucket sample `Vec`s, lacked voter-change peer invalidation, capped cooldown backoff shift at `4`, and lacked config bounds validation in `UnanimeReplica::open` (`fail_slow.rs`, `driver.rs`); Stage 5 (`run-2445897908`) also hardened `open` to reject `initial_cooldown_ms == 0` and dropped self-addressed frames at `enqueue_outbound`.
     - `DST-1` (P1, caught by Simulacro 0.8.0 KVM `broad.app-broad.g3` `e65baab6ad4904498119cceac7a39cd5-323-1`, 5/5 identical K6 replay): Pre-snapshot `ReadyWork::applies` emitted in the same batch as an inbound `InstallSnapshot` (`persist_snapshots`) could double-apply on top of installed snapshot state if a host processed `persist_snapshots` before `applies`. Fixed in `driver.rs` (`PersistAckKind::Snapshot` prunes superseded `ready.applies <= anchor_index` + documented mandatory applies-before-snapshots `ReadyWork` order + regression test `dst_snapshot_ack_prunes_superseded_pre_snapshot_applies`), verified same-seed `FAIL -> PASS` (`17f112296075783fb374276681669001-325-1`).
5. **Deterministic Simulator & Spec Artifacts (`crates/unanime-sim/`, `specs/`, `proofs/`):**
   - `SimCluster`, `SPEC.md` (`ReadyWork::truncate_wal_suffix_above` doc sync), Aeneas Lean 4 proofs, Anneal MIR->Lean 4 proofs, Kani harnesses, Veil 2.0, TLA+ / TLC, WarpSpec GPU, SMT-LIB2 (Z3 & cvc5).

### 1.3 Tool Preflight (Stage 0)
| Tool | Status | Detail |
|---|---|---|
| `runner` + 8 verifiers (`lean`, `anneal`, `kani`, `veil`, `tla`, `warpspec`, `cvc5`, `z3`) | installed | `runner 0.1.0`; `runner doctor` healthy |
| `cc-check` | installed | `0.2.0` (`cc-check format` + `cc-check list`) |
| `altiro` | installed | `0.1.5` |
| `codegraph` | installed | `1.6.0` |
| `evpack` | installed | `0.8.0` |
| `z3` | installed | `Z3 version 4.16.0` |
| `miri` / `llvm-tools` / `cargo-careful` | installed | nightly `miri` + `rust-src` + `llvm-tools` ready |
| `cargo-mutants` / `ephyra` / `cargo-bolero` / `cargo-anneal` | installed | `27.1.0` / ready / `0.13.5` / `0.2.0-alpha.16` |
| `simulacro` | installed | `0.8.0` (`dst doctor --profile operator` all `ok`) |
| `tgrep` | missing | Substituted by `rg` (`ripgrep`) |

---

## 2. Numbered Correctness Properties (`P1..P10`)

- **P1 — Election Safety & Disjoint Term Ownership**
  - *Guarantee:* At most one leader is elected per term, and `next_owned_term(self_id, base, _voter_count)` partitions terms strictly disjointly across distinct voters (`t1 != t2` for `id1 != id2` in `1..=MAX_PEERS`).
  - *Harm if violated:* Split-brain dual leadership and divergent committed histories.
  - *Observation boundary:* `NodeState` across all replicas in cluster + `next_owned_term` / `failover_rank` return values (`crates/unanime-kernel/src/types.rs`, `crates/unanime-kernel/src/machine.rs:step`, `@cc halt-and-persist-before-send`).
- **P2 — Persist-Before-Send & Crash-Safe Quorum Counting (Rules P1–P5)**
  - *Guarantee:* No `VoteReq`, `VoteResp`, or `AppendResp(success: true)` is emitted before its backing `HardState` or `Wal` persistence ack; a leader never self-counts an unsynced WAL entry (`etcd#12257`); WAL acks never advance past a `.faulty` predecessor; `PersistWalEntry` is deferred until `persisted.term >= entry.term`.
  - *Harm if violated:* Double-voting after crash-restart or committing entries lost on power failure.
  - *Observation boundary:* `StepEffects` emitted by `machine::step` and `ReadyWork` drained by `UnanimeReplica::take_ready` (`crates/unanime-kernel/src/machine.rs:step`, `crates/unanime-core/src/driver.rs:take_ready`, `@cc halt-and-persist-before-send`).
- **P3 — 5-Copy Superblock Monotonicity, Fork Detection & Crash-Safe Auto-Repair**
  - *Guarantee:* `SuperblockStore::open` elects a winning record only with `>= 2` distinct physical `stored_copy` tags, rejects forks/parent mismatches exceeding the single-stray budget, preserves `>= 2` distinct tags across every intermediate sync in Phase 4 repair (repairing non-winners and duplicate-tag copies before unique-tag copies), and `commit_update` enforces non-wrapping `sequence + 1` hash chaining with `>= 4/5` verified serial read-back copies.
  - *Harm if violated:* Silent hard-state term/vote rollback or permanent superblock bricking after crash.
  - *Observation boundary:* Physical 5×4 KiB sector contents before/after any crash point (`crates/unanime-storage/src/superblock.rs:{open,commit_update}`, `@cc superblock-open-quorum-and-unique-tag-repair`, `@cc superblock-chained-quorum-commit`).
- **P4 — 2-Ring WAL Crash Atomicity & CTRL Non-Truncation**
  - *Guarantee:* `TwoRingWal` writes and syncs Ring 1 (`wal_prepares`) before Ring 2 (`wal_headers`) on append/batch/repair, pre-validates batch allocations without overwriting live committed frames, syncs Ring 2 tombstones before zeroing Ring 1 prepares on `truncate_suffix_above`, persists conflict-truncation stamps in Ring 1, never silently truncates corrupt prefixes/view mismatches/`CorruptHeader` past superseded tombstones, reports every slot up to the newest live stamped record of either ring (`Evidence::last_live_index`) instead of ending the log at a lost header, and CTRL `quorum_nack_prepare` clears stale NACKs whenever `ctrl_query_min_term` increases.
  - *Harm if violated:* Silent committed data loss or permanent `RecoveringHead` recovery wedge.
  - *Observation boundary:* `WalRecoveryReport` after arbitrary power-loss/bit-flip/torn-write schedules and kernel `CtrlRepairResp::Nack` handling (`crates/unanime-storage/src/wal.rs:{append_batch_and_sync_with_truncate,truncate_suffix_above,recover}`, `crates/unanime-kernel/src/machine.rs:ctrl_query_min_term`, `@cc wal-atomic-batch-ring1-before-ring2`, `@cc wal-tombstone-before-zero`, `@cc wal-ctrl-non-truncation`, `@cc ctrl-nack-term-epoch-monotonicity`).
- **P5 — Log Matching, Hash-Chain Continuity & Snapshot Compatibility**
  - *Guarantee:* Every intact entry `i > anchor.index` satisfies `term >= prev.term` (`LogTermsSorted`) and `parent_hash == prev.entry_hash`; `install_snapshot` preserves suffix entries strictly above `new_anchor.index` iff `snapshot_compatible_with_suffix` holds across all remaining suffix slots, and zeroes evicted tail slots canonically.
  - *Harm if violated:* Divergent logs at equal `(index, term)` or corrupted state-machine replay across snapshots.
  - *Observation boundary:* `LogWindow` invariants across `push_new`, `append_entry`, `install_snapshot`, and `repair_faulty_slot` (`crates/unanime-kernel/src/log_window.rs:install_snapshot`, `@cc snapshot-compat-and-local-ts`).
- **P6 — Linearizable 0-RTT Read Leases (`LeaseGuard` Mode A & Mode B)**
  - *Guarantee:* `authorize_read` returns `ReadAuth::LocalImmediate` only for a live, synced, non-removed, non-halted leader with an unexpired lease, never after `EndLease` proposed/committed in `staged_term`, never inheriting across `EndLease` in Mode A, never inheriting prior-term commits in Mode B (`commit_term == staged_term` required, preserving valid `anchor_local_ts` across live local compaction and clearing it on reboot), and blocking Mode A inherited reads on keys in the limbo region `(commit_index, last_prior_term_index]`.
  - *Harm if violated:* Stale linearizable read returning superseded state.
  - *Observation boundary:* Return value of `UnanimeReplica::authorize_read` and `machine::authorize_read` paired with cluster commit history (`crates/unanime-kernel/src/machine.rs:authorize_read`, `crates/unanime-core/src/driver.rs:authorize_read`, `@cc lease-guard-read-fence`, `@cc replica-removal-latch-read-fence`).
- **P7 — Joint Consensus Reconfiguration, Sticky Removal Latch & Fail-Closed Halt**
  - *Guarantee:* Membership changes transition strictly via `EnterJoint(C_old,new)` -> `LeaveJoint(C_new)` (rejecting direct voter removal); once permanently removed, `RemovalLatch` latches monotonically (`false -> true`); once removed or halted (`state.volatile.halted.is_some()`), `UnanimeReplica` suppresses all outbound sends, reads, proposals, votes, and pending payload fetches.
  - *Harm if violated:* Disjoint quorums during reconfiguration or zombie removed-replica traffic/reads.
  - *Observation boundary:* Atomic `RemovalLatch::is_removed()`, `NodeState::volatile.{removal_latch,halted}`, and `ReadyWork` (`crates/unanime-core/src/driver.rs`, `crates/unanime-kernel/src/machine.rs`, `@cc halt-and-persist-before-send`, `@cc replica-removal-latch-read-fence`).
- **P8 — Wire Framing Integrity, Fail-Closed Config & Bounded Resource Accounting**
  - *Guarantee:* `decode_envelope` rejects truncated/oversized frames, trailing bytes, CRC mismatches, non-canonical booleans (`> 1`), and invalid `DedupRing` bounds; `UnanimeReplica::open` rejects degenerate configs; `DualLanePeerRouter` prioritizes Control over Data and enforces soft byte exemptions strictly when `q.data.is_empty()`; `hot_payloads` prunes unreferenced payloads and `FailSlowCanary` bounds per-bucket samples.
  - *Harm if violated:* Wire spoofing, silent payload corruption, panic/OOM under malformed input, or slow-peer starvation.
  - *Observation boundary:* `decode_envelope`/`try_encode_envelope` return values, `UnanimeReplica::open` errors, `DualLanePeerRouter::enqueue` outcomes (`crates/unanime-net/src/{codec.rs,lanes.rs}`, `crates/unanime-core/src/{driver.rs,fail_slow.rs}`, `@cc wire-canonical-crc-and-bounds`, `@cc replica-fail-closed-config`, `@cc replica-wire-digest-and-probe-ordering`).
- **P9 — Safety-Orthogonal Fail-Slow Detection & Quorum Guard**
  - *Guarantee:* `FailSlowCanary` suppresses rotation whenever peer probe evidence is stale/invalidated by membership change or follower commit lag exceeds `max_lag_entries`; `step_wire` ignores reordered `ShadowProbeAck` (`probe_id < last_acked_probe_id`) and unaccepted `AppendReq` commit hints; cooldown scales exponentially up to `max_cooldown_ms`.
  - *Harm if violated:* Spurious leader deposition during follower-local slowdown or leader ping-pong storms.
  - *Observation boundary:* `FailSlowCanary::evaluate` decisions and `UnanimeReplica::tick` outputs (`crates/unanime-core/src/{fail_slow.rs,driver.rs}`, `@cc replica-wire-digest-and-probe-ordering`).
- **P10 — Exactly-Once Client Deduplication Across Compaction & Crash-Restart**
  - *Guarantee:* `DedupRing` persists chronologically through `SnapshotAnchor`, `SuperblockRecord`, and `InstallSnapshot` wire codecs so retried `(client_id, seq_no)` entries within the ring window never double-apply across compaction or crash-restart.
  - *Harm if violated:* Duplicate side effects on retried client mutations.
  - *Observation boundary:* `is_duplicate` flag in `Effect::ApplyCommitted` / `ReadyWork::applies` and `DedupRing::lookup` (`crates/unanime-kernel/src/types.rs`, `crates/unanime-storage/src/superblock.rs`, `crates/unanime-net/src/codec.rs`).

---

## 3. Numbered Assumptions (`A1..A13`)

- **A1 (Crash-Stop / Non-Byzantine Nodes):** Replicas fail by crashing, pausing, clock-skewing within configured bounds, or experiencing storage/network faults; replicas do not forge valid cryptographic/digest-chained entries maliciously.
- **A2 (Hash & Checksum Collision Resistance):** 128-bit `payload_digest_128` / `entry_hash` and CRC32C detect accidental bit-flips and torn writes with negligible collision probability.
- **A3 (Clock Discipline):** In Mode A (`BoundedUncertainty`), physical true time lies within `[ClockInterval.earliest, ClockInterval.latest]`. In Mode B (`LocalMonotonic`), `now.earliest`/`now.latest` and driver `now_ms` share a monotonic single-process timebase whose drift rate stays within `drift_epsilon / lease_delta`.
- **A4 (Storage Sync & fsync-Failure Reopen Semantics):** Successful `BlockDevice::sync_data()` + `sync_parent_dir()` flushes preceding writes to durable media; uncommitted writes prior to `sync_data()` may be lost, reordered, or torn at 512 B subsector granularity. After a failed `sync_data()` (`EIO`), POSIX hosts MUST discard the poisoned handles / restart the process rather than relying on dirty page-cache reads, and MUST treat a failed `SuperblockStore::commit_update` as indeterminate ("maybe durable" if `>= 2` copies landed).
- **A5 (Bounded Cluster Size, Unique IDs & Ring Sizing):** Cluster size is bounded by `MAX_PEERS = 7` with unique `self_id` in `1..=7`; hot log window is bounded by `MAX_LOG_WINDOW = 64`; hosts size `wal_headers` to `>= MAX_LOG_WINDOW` slots (`>= 8 KiB`) and `wal_prepares` with spare capacity for control frames.
- **A6 (Single-Process Monotonic Removal & Single Writer):** A permanently removed replica instance keeps its `RemovalLatch` closed for its process lifetime; rejoining requires a fresh process/storage identity. Only a single writer process opens a replica's superblock/WAL files at any time (`OsFileDevice` takes no advisory lock).
- **A7 (Copy-Invariant Superblock CRC & Fault Budget of One):** Per TigerBeetle's design (`SPEC.md` §6.2), `SuperblockRecord`'s 2-byte `copy` tag is intentionally outside CRC32C so CRC is identical across copies `0..5`. Superblock liveness/auto-repair assumes at most one concurrently dead/stray sector at a time (`>= 2` concurrent strays fail closed safely).
- **A8 (Host Persistence, Prefix-Ordered Ack & Compaction Discipline):** Hosts execute `ReadyWork::persist_hard_states`, `truncate_wal_suffix_above`, `persist_wal`, `persist_snapshots`, and `truncate_wal_upto` (`recycle_upto` only after `snapshot_anchor` is durable in the superblock) in order, run WAL work in the order it was taken and deliver prefix-ordered WAL acks (never delivering pre-crash `PersistId`s after restart), and supply all uncompacted bodies above `anchor.index` in `UnanimeReplica::open`'s `initial_payloads`.
- **A9 (Uniform Wire Body Cap):** All peers decode with `max_body_bytes >= DEFAULT_MAX_BODY_BYTES` (8 MiB), matching `MAX_PROPOSE_PAYLOAD_BYTES`.
- **A10 (Fail-Slow Canary Quorum Scope):** `FailSlowCanary` tracks the freshest non-leader peer ack (`last_peer_ack_ms`), which proves a 2-of-3 quorum in 3-voter clusters; in 5- or 7-voter clusters it serves as a conservative connectivity check rather than a strict majority-peer witness.
- **A11 (Driver-Enforced Removal Egress Fence):** Full outbound suppression on permanent removal is enforced at the `UnanimeReplica` driver boundary (`driver.rs:950,985`); embedding `unanime-kernel` directly without `RemovalLatch` egress checks must enforce suppression in the caller.
- **A12 (Dedup Ring Wire Canonical Fill Order):** `DedupRing` fills sequentially from slot 0 (`cursor == len` when `len < 64`), matching `codec.rs:dedup_ring_to_wire`.
- **A13 (Page-Cache Read-Back on `OsFileDevice`):** `SuperblockStore` 4/5 read-back uses positional `pread` without `O_DIRECT`, verifying written buffers in the OS buffer cache; latent media errors surface on cold reopen/scrub.

---

## 4. What's Not Covered (Living Gaps Ledger)

1. **Byzantine / adversarial peers:** Unanime assumes crash-fault + storage-corruption (`A1`), not Byzantine equivocation.
2. **Bit-flips solely within `SuperblockRecord.copy` (`0..5`):** Intentionally outside CRC32C (`A7`, tested by `prop_superblock_roundtrip_and_copy_invariance`); a random bit-flip transforming one valid copy tag (`0..4`) into another valid copy tag (`0..4`) is not CRC-rejected (only reduces distinct-tag count).
3. **Unbounded >7-node clusters & `u64::MAX` term exhaustion:** Fixed `NodeSet` (`u16` bitmask, `MAX_PEERS = 7`) and `MAX_LOG_WINDOW = 64` are compile-time caps (`A5`); saturating near `u64::MAX` terms fails closed safely (no elections above `u64::MAX`, liveness limit).
4. **Mode A volatile `EndLease` across reboot/compaction:** Stage 5 (`run-521201714`, D1) noted `end_lease_committed_term` is volatile and not persisted in `SnapshotAnchor`; Mode A limbo-key fencing and successor commit-wait still guard safety, while strict spec conformance across reboot/compaction through `EndLease` would require persisting the `EndLease` term in `SnapshotAnchor` (tracked for v0.2).
5. **Removal that is compacted before a leader change:** The leader repeats a removal to the removed replica until its leadership ends, and a new leader rebuilds the notice from its log. If the removal is already compacted and the leader changes before the replica hears of it, no leader tells it, and the operator must stop it. The replica sends no acknowledgement after its `RemovalLatch` closes (P7), so the leader never learns that the notice arrived. If the removal overlaps with another membership change of the same replica that is lost or not finished, the replica can hear of it only with the next compaction, or not at all.
6. **Real multi-host kernel/NVMe hardware faults beyond QEMU/KVM fault injection:** Covered up to Simulacro 0.8.0 KVM (`s1-crashfs` FUSE power-loss/tear/EIO + `broad` + `m3` network/clock faults), not bare-metal physical SSD firmware testing.
7. **Async runtime cancellation (`tokio`) & `turmoil` simulated async TCP:** Not applicable (`has_async = false`); Unanime is synchronous sans-IO + `std::net`.

---

## 5. Stage 0–6 Coverage Scorecard

| Stage | Tool | Status | Positive Receipt | Negative Control / Discrimination |
|---|---|---|---|---|
| Stage 0 | Recon (`audit_gate.py recon`) + multi-model deep review (`codex-reviewer` + `research`) | RAN | Scanned 66 files at `2353036`; fixed 16 defect families (`D-1..D-16`) + Stage 5 storage/driver fixes (`S5-F1..F3`); `make all` green across all 6 crates + doc `-D warnings` | N/A (Stage 0 recon & baseline preflight) |
| Stage 1 | `@cc` (`code-contracts` / `cc-check`) + L0 Spec | RAN | `CONTRACTS` (3 dir contracts) + 13 colocated `@cc` contracts across 6 files; `cc-check format` exit 0; `RUSTDOCFLAGS="-D warnings" cargo doc` exit 0 | Duplicate `@cc` ID fixture `/tmp/cc_test_repo/bad.rs` rejected by `cc-check format` (`exit 1`: `Contract ID "dup-id" is not unique within its declaration`) |
| Stage 2 | Lean 4 / Aeneas (`runner verifier lean`) | RAN | Re-extracted `proofs/lean/extracted/Out.lean` on updated `unanime-kernel` (`verify-mxlyfopgxkvt6wni`, 3 standard axioms, 0 warnings); zero-drift `--committed-dir extracted` (`verify-6dlhcjsdagc5wwjp`, `drift_files: []`); 6-kernel `--paranoid` proof replay (`verify-2qzs2fcczgsqzczs`, 6/6 kernels: `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, `con-ron`, `disallowed_axioms: []`) | `Proofs_neg.lean` flipping `base.val < t.val` -> `base.val > t.val` rejected (`verify-4kpfgzgb660kls0l`, `proof_error`: `omega could not prove the goal` at lines 290 & 308) |
| Stage 2 | Anneal (`runner verifier anneal`) | RAN | MIR-to-Lean 4 `verify` on `machine::log_at_least_as_up_to_date` (`verify-ci3c66qjrf9nequf`, `pass`) + offline Receipt Schema v3 `inspect` (`verify-l80ic4ixfhelmhd3`, 826,068 B receipt, `pass`) | `Spec_neg.lean` flipping `qHigherTerm` to `boolRet false` rejected (`verify-jklzyepaagj4kd6p`, `violation`, `as_expected: true`) |
| Stage 2 | Kani (`runner verifier kani`) | RAN | 5/5 bounded CBMC harnesses proved on updated `crates/unanime-kernel` (`verify-u09ofh7jokcuzr4q`: `kani_disjoint_term_ownership`, `kani_joint_quorum_intersection`, `kani_rule3_duplicate_append_preserves_suffix`, `kani_leaseguard_mode_b_safety`, `kani_leaseguard_mode_a_expiry_safety`) | `specs/kani/disjoint_term_bug.rs` disproved (`verify-n0f7nym5puludhh3`, `violation`: `assertion failed: ta != tb`, `as_expected: true`) |
| Stage 2 | Veil 2.0 (`runner verifier veil`) | RAN | `invariants --paranoid` on `specs/veil/UnanimeProtocol.lean` (`verify-k4w60p9qmo45vu0g`: 130/130 VCs proved, `smt_trusted: false`, 6/6 paranoid kernels) + `model_check --check-expectations` (`verify-5eaa8ef23qmirp31`, 294,400 states explored, `expectations_matched`) | `specs/veil/UnanimeProtocol_bug.lean` disproved (`verify-1jd3joeqnv9bb9hk`: `129 proved, 1 disproven: lease_exclusivity`, `as_expected: true`) |
| Stage 2 | TLA+ TLC (`runner verifier tla`) | RAN | `UnanimeBase_pos_exhaustive.cfg` (`verify-9jg5glle4ooqq26q`, 4,043,292 distinct states, depth 30, `pass`); `UnanimeReconfig_pos_exhaustive.cfg` (`verify-62jotvbzd65xq600`, 18,328,670 distinct states, depth 38, `pass`) | 7 protocol bug negative controls all caught `violation: Safety` (`as_expected: true`): NC1 `verify-u4o5tvww37fbiw03` (11 steps), NC2 `verify-dy5hosm0l1bohff3` (17 steps), NC3 `verify-ukhxg110zkyeak5f` (20 steps), NC4 `verify-fx57l1m97ivnyl35` (19 steps), NC5 `verify-7ot2f8zoqjsd1l8v` (12 steps), NC6 `verify-hvruo19bymwqtrnf` (15 steps), NC7 `verify-2k2fx64z71etid6x` (10 steps) |
| Stage 2 | WarpSpec GPU (`runner verifier warpspec`) | RAN | `UnanimeWarp_pos.cfg` on RTX 5090 (`verify-s4g2lo53issa58tx`, 5,588,656 distinct / 38,071,026 generated states, depth 37, `pass`) | `UnanimeWarp_neg_self_count.cfg` on RTX 5090 (`verify-comv4ik5fmuaxljs`, `violation: Safety`, `as_expected: true`) |
| Stage 2 | cvc5 (`runner verifier cvc5`) | RAN | `specs/smt/unanime_invariants.smt2` proved `unsat` (`verify-n5d1ishaeq0tt6ei`, `pass`) + non-vacuity satisfiability (`verify-tplz7rh1n9ajp9bp`, `sat`) | Mutated SMT invariant refuted `sat` (`verify-8goo4qnm7c6rmfkt`, `as_expected: true`) |
| Stage 2 | Z3 (`runner verifier z3`) | RAN | `specs/smt/unanime_invariants.smt2` proved `unsat` (`verify-gzjy214zltdebm7d`, `pass`) + non-vacuity satisfiability (`verify-foy7ai1m9jmr6bi3`, `sat`) | Mutated SMT invariant refuted `sat` (`verify-2odn73wrntpz11xd`, `as_expected: true`) |
| Stage 3 | `proptest` / `proptest-state-machine` | RAN | 17/17 property & state-machine tests passed across `proptest_codec`, `proptest_storage`, and `proptest_log_window` | 2 built-in negative controls passed (`#[should_panic]`): `neg_control_proptest_catches_crc_bypass` and `neg_control_proptest_state_machine_catches_rule3_bug` |
| Stage 3 | `ephyra` | RAN | `ephyra check` 2/2 generators passed (10,000 tests / 10,000 distinct / 0 discarded each; seeds `3825840752829862747` & `5584094244591955168`) + coverage-guided `ephyra test` 2/2 passed | `neg_control_ephyra_catches_term_collision` (`#[should_panic]`, seed `0xE0F1_A001`) caught colliding-term bug deterministically |
| Stage 3 | `bolero` | RAN | >2.2M inputs fuzzed with 0 panics (1,343,026 `bolero_codec` + 890,064 `bolero_storage`) | `neg_control_bolero_catches_non_canonical_bool` (`#[should_panic(expected = "test failed")]`) caught non-canonical bool byte in 248µs |
| Stage 3 | `cargo-mutants` | RAN | `--in-diff` on `unanime-net` + `unanime-core`: 100% kill rate (86 tested: 77 caught, 9 unviable, 0 missed, 0 timeouts); `unanime-storage`: 215 tested (163 caught, 13 unviable, 35 missed, 4 timeouts) + added `audit_storage_mutant_killers` killing key `prezero_range`, Phase 4 Tier 1 loop, `truncate_suffix_above` retention, and `read_payload` header-mismatch mutants | Mutation engine natively verifies discrimination by injecting 301 code mutants and confirming 240+ kills |
| Stage 4 | `CancelAt(k)` | N/A: `has_async=false` (synchronous sans-IO kernel + `std::net`) | Verified `has_async=false` in Stage 0 recon | N/A (no async futures or cancel points exist) |
| Stage 4 | `miri` | RAN | 14/14 pure tests passed under nightly Miri (`MIRIFLAGS="-Zmiri-disable-isolation"`): `net_suite` (8/8), `storage_faults` (3/3), `kernel_regressions` (3/3) | Negative control UB fixture caught out-of-bounds pointer arithmetic (`attempting to offset pointer by 5 bytes`) |
| Stage 4 | `cargo-careful` | RAN | Passed 100% across `net_suite` (10/10), `storage_faults` (38/38), `core_suite` (24/24), `kernel_regressions` (29/29) | Runtime UB negative control (`std::hint::black_box(ptr::null())`) caught `unsafe precondition(s) violated: slice::from_raw_parts` |
| Stage 4 | `shuttle` | RAN | 4/4 passed (`shuttle_pct_replica_and_latch_coordination`, `shuttle_random_dual_lane_router_conservation` + 2 negative controls) | Built-in `shuttle_neg_control_catches_toctou_race` + deterministic replay schedule `91020fe18ea4fdaec8c994ed01104052924012` caught TOCTOU race |
| Stage 4 | `loom` | RAN | 3/3 passed (`--release --cfg loom`) verifying `RemovalLatch` Acquire/Release monotonicity under C11 weak memory | Built-in weak-memory `Relaxed` negative control caught stale read (`left: 0, right: 42`) |
| Stage 4 | `stateright` | RAN | 2/2 passed (`--release`): 117,516 unique real-kernel states explored (`max_depth=20, leader=true, commit=true`, 0 safety violations) | Built-in NC1 negative control discovered 6-action counterexample |
| Stage 4 | `turmoil` | N/A: `has_async=false` (uses synchronous `std::net`, not `tokio::net`) | Verified `has_async=false` in Stage 0 recon; peer network tested via `blackbox_tcp` + Simulacro KVM | N/A (no tokio network layer exists) |
| Stage 5 | Cross-family refutation (`agentlink-subagents`) | RAN | 3 independent `claude-fable-5-2` passes covering 100% of production crates (`run-4245781632` storage, `run-2445897908` net/core, `run-521201714` kernel — all `judge=ok`): 0 P0 defects; 2 storage P1/P2 findings (`S5-F1..F3`) and 2 driver hardening items fixed + regression-tested; all unstated assumptions codified in §3/§4 | Refutation pass actively falsified 2 real storage gaps (`stage_append*` Ring-1/Ring-2 ordering & multi-slot conflict fence) and 2 P2 spec/driver gaps prior to fix |
| Stage 6 | CI (`make all` / `make package`) | RAN | `cargo fmt --all -- --check`, 3-tier `clippy -D warnings` (incl. `--no-default-features`), `no-std` check, full workspace tests + doctests, `RUSTDOCFLAGS="-D warnings" cargo doc`, and `cargo package --workspace --exclude unanime-sim --locked --allow-dirty` all exit 0 | Verified `storage_faults` caught a temporary regression on legacy zero-sequence frame fencing (`line 550`) during `S5-F3` development prior to fix |
| Stage 6 | `runner chaos` / `sandbox` | N/A: consensus library crate (not a K8s service); real-node fault/crash chaos executed via Simulacro 0.8.0 KVM DST on `worker-3` | Library workspace verified in `Cargo.toml` (no K8s manifests/deployments); Simulacro 0.8.0 KVM passed 48/48 seeds across `crashfs` (`d9907e67d4a2ea45b5f586a97acacb3f-322-1`, 16/16), `broad` post-fix (`17f112296075783fb374276681669001-325-1`, 16/16, same-seed `FAIL -> PASS` on `g3`), and `m3` (`bf922a562f9351c5c2e7af85d7d87dcc-324-1`, 16/16) | Qualified via `simulacro dst mutate` on `worker-3`: clean control 4/4 PASS (`a895c0cf2c97d841fec1354a84339b61-320-1`), `skip-sync-data` mutant 4/4 KILLED on `unanime.quorum-durability` (`9e241aa729fe6686439fc63f838b2383-321-1`, 100% kill rate, 3/3 K6 replay `cmp=PASS raw=5/5 e4=pass vth=identical`) |
| Stage 6 | `runner bench` | N/A: no `.bench.yml` in repo; release `make bakeoff` (`local_bakeoff`) executed locally | `cargo run --release -p unanime-core --example local_bakeoff`: 52 KiB WAL x24 `p50=24169 us`, `p99=27003 us`; LeaseGuard 0-RTT `100000/100000` avg `12.7 ns/op`; FailSlowCanary 300ms stall detected `<=100 ms` | Fail-slow canary rotation verified with synthetic +300 ms stall trigger (`RotateLeader(SevereLeaderStall { severe_buckets: 2 })`) |
| Stage 6 | Trace-file / history check (`UnanimeTrace.tla`) | RAN | Fresh 31-line NDJSON exported from updated `unanime-sim --example export_trace` validated against `UnanimeTrace.tla` via TLC (`verify-4otef8p4anwcgy61`: 59 distinct states, depth 32, `TraceAccepted = TRUE`, `Safety = TRUE`) | Mutated trace negative control rejected at depth 1 (`verify-zd1hh1kzhka9rbje`, `spec_error`, `as_expected: true`) |
| Stage 6 | `evpack` archive | RAN | Archived Stage 0–5 audit receipts & contracts via `evpack ingest` to `s3://evpack/correctness-audit/2026/12/15/unanime-audit-20261215-20261215T181658Z-3ce14057/manifest.json` (`manifest_sha256: a61887f921f463e83554339fa0b52e531989b19c946910fc25207110a8196d8d`, 5 artifacts, 29,215 B -> 13,764 B stored) | Verified via `evpack verify --alias dsm-bronze` integrity check against recorded `manifest_sha256` |
