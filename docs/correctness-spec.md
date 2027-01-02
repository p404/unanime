# Unanime Systems Correctness Specification (L0)

- **Repository:** `https://github.com/p404/unanime`
- **sync_commit**: `c4baa154abfddb5a223f5cefbe3be0773fdd3fdd`
- **Audit Scope:** Workspace v0.1.7 (`unanime-kernel`, `unanime-storage`, `unanime-net`, `unanime-core`, `unanime-sim`, root facade `unanime`) + `specs/` + `proofs/` + a separate Simulacro 0.8.0 KVM test harness.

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
| `has_verus` | `true` | Contracts in `unanime-kernel`, compiled only by Verus (`cfg(verus_keep_ghost)`) |
| `has_durability` | `true` | WAL and superblock survive a crash (`unanime-storage`) |
| `has_peer_net` | `true` | Synchronous TCP peer framing (`unanime-net::tcp`) + `DualLanePeerRouter` |

### 1.2 5-Surface Codebase Map & Defects Fixed in v0.1.2 (`D-1..D-16`)

The run IDs in this section are from the audit of v0.1.2. The defects fixed since v0.1.5 are in `CHANGELOG.md`.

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
| `runner` + 9 verifiers (`lean`, `anneal`, `kani`, `verus`, `veil`, `tla`, `warpspec`, `cvc5`, `z3`) | installed | `runner 0.1.0`; `runner doctor` healthy |
| `cc-check` | installed | `0.2.0` (`cc-check format` + `cc-check list`) |
| `altiro` | installed | `0.1.5` |
| `codegraph` | installed | `1.6.0` |
| `evpack` | installed | `0.8.0` |
| `z3` | installed | `Z3 version 4.16.0` |
| `miri` / `llvm-tools` / `cargo-careful` | installed | nightly `miri` + `rust-src` + `llvm-tools` ready |
| `cargo-mutants` / `ephyra` / `cargo-bolero` / `cargo-anneal` | installed | `27.1.0` / ready / `0.13.5` / `0.2.0-alpha.16` |
| `cargo-llvm-cov` / `cargo-semver-checks` / `rustc` | installed | `0.8.7` / `0.51.0` / `1.100.0` |
| `specular` | installed | `1.7.1` |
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
  - *Guarantee:* `TwoRingWal` writes and syncs Ring 1 (`wal_prepares`) before Ring 2 (`wal_headers`) on append/batch/repair, pre-validates batch allocations without overwriting live committed frames, syncs Ring 2 tombstones before zeroing Ring 1 prepares on `truncate_suffix_above`, persists conflict-truncation stamps in Ring 1, never silently truncates corrupt prefixes/view mismatches/`CorruptHeader` past superseded tombstones (unless that header no longer names its slot and a complete scan of Ring 1 finds no frame of that index), reports every slot up to the newest live stamped record of either ring (`Evidence::last_live_index`) instead of ending the log at a lost header, and CTRL `quorum_nack_prepare` clears stale NACKs whenever `ctrl_query_min_term` increases.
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
4. **`EndLease` is not kept across a restart or compaction:** `end_lease_committed_term` is not in `SnapshotAnchor`. A leader that has compacted the entry serves no inherited read, and its successor waits for the lease. So this costs time, not safety.
5. **Removal that is compacted before a leader change:** The leader repeats a removal to the removed replica until its leadership ends, and a new leader rebuilds the notice from its log. If the removal is already compacted and the leader changes before the replica hears of it, no leader tells it, and the operator must stop it. The replica sends no acknowledgement after its `RemovalLatch` closes (P7), so the leader never learns that the notice arrived. If the replica holds an older, uncommitted change that adds it again and the leader has compacted the removal, it hears of the removal only after the leader has written an entry above its snapshot.
6. **Real multi-host kernel/NVMe hardware faults beyond QEMU/KVM fault injection:** Covered up to Simulacro 0.8.0 KVM (`s1-crashfs` FUSE power-loss/tear/EIO + `broad` + `m3` network/clock faults), not bare-metal physical SSD firmware testing.
7. **Two damaged slots after a replacement:** If the header of an entry that replaced others and the truncation marker above it are both lost, recovery reports the first slot as damaged and can return a replaced entry above it as intact. The replica does not vote until the damaged slot is repaired, and the next conflicting entry from the leader removes the old one.
8. **Stops after lost headers:** A replica with a lost header needs an entry of its own term to prove what the slot held. If the last leader wrote nothing in its term, or the replica did not store it, the group can stop until an operator acts. In 72,000 random groups that restart with up to two lost headers in each replica, and whose hosts call `propose_noop` after each election, 87 stopped for this reason although a good copy existed. In 48,000 more groups where replicas had also compacted, 90 stopped for it. Without `propose_noop`, it was 535 of 24,000. No other group with enough good copies stopped, and no run lost a committed entry. The same holds if another replica replaced the lost entries in a newer term that the damaged replica has not stored. Since 0.1.7 a peer that has compacted the damaged slot offers its snapshot, also if no leader runs. That does not help if the damaged entry is above the end of the snapshot: if the third replica is gone, nobody can send that entry, and the group stays stopped. In all these groups at least two of the three replicas were damaged or down.
9. **The start of a `MonotonicClock`:** Its first reading is 1 ms, also within the first millisecond. In `LocalMonotonic` mode the first lease of a process can be up to 1 ms too long, so `drift_epsilon` must cover it.
10. **Async runtime cancellation (`tokio`) & `turmoil` simulated async TCP:** Not applicable (`has_async = false`); Unanime is synchronous sans-IO + `std::net`.
11. **A crash between a snapshot and its second cut:** If the WAL is full, the host has taken a snapshot with its cut, and a new leader then lets it drop the writes that the cut counts on, an old entry can stay above the snapshot until the next cut. If the host crashes in between, the replica takes that entry for a damaged one and waits for a repair. No committed entry is lost.
12. **A joining voter with a full log needs a leader with a snapshot:** If the leader has not compacted either, for example because it restarted without commit hints, the change that adds the voter can wait for good. Add new replicas as learners first, and turn on commit hints. A group can also stop if a host makes an empty replica a voter directly while another new voter has a damaged entry. `SPEC.md` section 7 rules this out: a new replica must catch up as a learner first. Found by the independent fuzzer (seed 45015983).
13. **An entry that loses both of its copies:** The WAL stores every entry twice, as a frame and as a header, and recovery needs one of them to see that the entry existed (`wal_one_fault_per_slot` tests one fault per slot). If a disk loses both copies of its newest entry, the replica does not know that it acknowledged it, and it votes. If the other replicas that have the entry are down then, the group can lose it although it was committed. Since 0.1.7 this includes an entry whose header is corrupt and no longer names its slot, if its frame is damaged so that it does not name the entry either. Older versions still reported such an entry as damaged.
14. **A change to a group whose only voter is damaged:** If the leader removes all voters but one and that one holds a damaged entry that no other replica has, the group needs it both to elect a leader and to drop the entry. The group stops until an operator acts. Found by the independent fuzzer (seed 40008361). 0.1.6 does the same.
15. **Corrupt headers that look like lost entries:** If the log was longer before and the truncation marker directly above it gets damaged, recovery can take it for one lost entry. If the header of a compacted entry is damaged so that it names the next entry of its slot (64 entries later), and the host stops between storing the snapshot and `recycle_upto`, recovery takes all slots up to that one for lost. The replica asks its peers and does not vote until they deny these entries. If another replica is down, the group can stop. No entry is lost. While a leader runs, such a slot only stops counting as damaged when the log reaches it. If the log is full before that, a host has to compact first. In 300,000 groups with at most one fault per slot, 20 still had a damaged or late replica at the end although a leader ran. All of them finish once their hosts compact and the group writes a few more entries. In 1,000,000 histories of one WAL with at most one fault per slot, recovery reported slots as damaged without need in 29, and more than 20 slots at once in 5 of these. In the same histories, 0.1.6 did so in 2,988 and 2,733. In 100,000 groups with at most one fault per slot, 48 of 638,609 restarts with damage reported more than 20 slots.
16. **Headers that cannot be read at every start:** Recovery can forget an entry if its header is readable while another slot is repaired and unreadable at the starts before and after, and that repair overwrites its frame in a nearly full ring. It can also give out a write stamp twice if the newest marker was unreadable at one start. Both take more than one fault in a slot.

---

## 5. Stage 0–6 Coverage Scorecard

All rows are for 0.1.7, unless a row names an older version. The source did not change after these runs. The storage and network crates have not changed since the first audit of 0.1.7, so runs of their own tests from then still count. The Veil, TLA+, WarpSpec and SMT rows check models of the protocol, not this source. The models have not changed since 0.1.5, so these rows are from that audit.

| Stage | Tool | Status | Positive Receipt | Negative Control / Discrimination |
|---|---|---|---|---|
| Stage 0 | Recon (`audit_gate.py recon`) | RAN | 90 files scanned. Flags in section 1.1 unchanged | N/A (inventory only) |
| Stage 1 | `@cc` (`cc-check`) + L0 Spec | RAN | `CONTRACTS` (3 directory contracts) and 14 `@cc` contracts in 6 files. `cc-check format` exit 0 | A contract without text was rejected: `Contract "ctrl-lost-header-repair" has no prose body` |
| Stage 1 | `cargo-matrix` | RAN | executed=390; `cargo test --workspace` 390 passed, 0 failed, 2 ignored. Default members 267, `--release` 266. The kernel also builds without `std`, with `fault-injection`, with `trace` and with both (`clippy -D warnings`) | Without `--cfg loom` the loom target runs 0 tests, so the loom row counts only the run with the flag |
| Stage 1 | `cargo-hack` | N/A: the kernel has 2 features and all 4 combinations are in the `cargo-matrix` row | Feature list read from the 5 `Cargo.toml` files | N/A |
| Stage 1 | `cargo-semver-checks` | RAN | All 5 published crates against 0.1.6: no semver update required | A removed public function (`unanime_net::try_encode_envelope`) was reported as a major change (0.1.5) |
| Stage 2 | Lean 4 / Aeneas (`runner verifier lean`) | RAN | Extraction `verify-dl3ta6uaks8cs7gr`. Zero drift against `proofs/lean/extracted` `verify-82v0qtv65z3jchzv`. Proof replay `verify-8o5ml8bhblkelpxg` on 6 of 6 kernels, no disallowed axioms | Same proofs on a kernel where `authorize_read` ignores `removal_latch` (extraction `verify-5sw9g6xn4sdt7ap2`): rejected with unsolved goals, `verify-6o4vxi4o86vhfnjh` |
| Stage 2 | `verus` (ReFlex profile) | RAN | `verify-p04gumtrwccsz8a2`: whole kernel crate, 641 verified, 0 errors, 325 executable functions. `bundle_sha256` `b4fb8e64efedfbcccb0e2c4ba877c2016e3ddfe7dba1d981414da0f2345d5a96`, `crate_vir_sha256` `757b63a1d061e606f6be692a55149580f0f18f7910a20420b8d131581e6faf65` | 6 of 6 mutations rejected at the intended obligation (list in `audit-surface.md`): `verify-7q21an1njoboolqp`, `verify-3dyqw4iycz809fc0`, `verify-xkpf0k7lvtyxfba8`, `verify-ucivi90flykd0qj9`, `verify-hijcwz8a27jub9hd`, `verify-cc9zd7j6x2pdt12t` |
| Stage 2 | Anneal (`runner verifier anneal`) | RAN | `verify-p4m91qq6uej2kk3c`: `machine::log_at_least_as_up_to_date`, `pass` | `i1 > i2` instead of `i1 >= i2`: `verify-swgkmf8a3z2y7zqh`, `violation` |
| Stage 2 | Kani (`runner verifier kani`) | RAN | `verify-wdh6wksxgzoqj8y3`: 5 of 5 harnesses | Mode A lease expiry 1 ms too late: `verify-ardwtrok387w9b43`, `violation` |
| Stage 2 | Veil 2.0 (`runner verifier veil`) | RAN | `verify-hhtqbfrrauymmp2a`: 130 of 130 conditions proved. Model check `verify-zned4uowuzbfwwzo`: 294,400 states | `UnanimeProtocol_bug.lean`: `verify-56yo2d7c3c2sauzn`, 1 condition disproved |
| Stage 2 | TLA+ TLC (`runner verifier tla`) | RAN | `UnanimeBase_pos_exhaustive.cfg` `verify-wa8x07k2e0ee91qs`: 4,043,292 distinct states, depth 30. `UnanimeReconfig_pos_exhaustive.cfg` `verify-3s0mi9pznbxtgk4z`: 18,328,670 distinct states, depth 38 | 7 of 7 protocol bugs found: `verify-txxc42dlu4e4dxjo`, `verify-zudm9n8gw0vw8w47`, `verify-kwfw6m4g03wcktoz`, `verify-05yjzgn7qbsz4htx`, `verify-od9aoz30bueh5ig4`, `verify-6a9wj6vag67iqmxh`, `verify-a62f148q6jlay0e7` |
| Stage 2 | WarpSpec GPU (`runner verifier warpspec`) | RAN | `UnanimeWarp_pos.cfg` `verify-jh4pi5jkx406njvm`: 5,588,656 distinct states, depth 37 | `UnanimeWarp_neg_self_count.cfg` `verify-7ut6ueeesduapavz`: `violation` |
| Stage 2 | cvc5 (`runner verifier cvc5`) | RAN | `unanime_invariants.smt2` `unsat` (`verify-np1ndk5q87s8bhj5`), not vacuous (`verify-58052dv8uohc1hzz`, `sat`) | Mutated invariant `sat` (`verify-0taz6l7s2wr3dw71`) |
| Stage 2 | Z3 (`runner verifier z3`) | RAN | `unanime_invariants.smt2` `unsat` (`verify-mfax83oejiecc5gs`), not vacuous (`verify-craac2yl0ubbykdj`, `sat`) | Mutated invariant `sat` (`verify-fp6dzzb97x33ldpg`) |
| Stage 3 | `proptest` / `proptest-state-machine` | RAN | 26 tests of the `proptest`, `bolero` and `ephyra` targets passed in release mode | `neg_control_proptest_catches_crc_bypass` and `neg_control_proptest_state_machine_catches_rule3_bug` (`#[should_panic]`) |
| Stage 3 | `ephyra` | RAN | 0.1.5, and the decoders have not changed since: `ephyra check`: 2 of 2 generators, 10,000 cases each | `neg_control_ephyra_catches_term_collision` (`#[should_panic]`) |
| Stage 3 | `bolero` | RAN | 0.1.5, and the decoders have not changed since: 3,000,000 random inputs for each of the 5 decoder targets, no panic. The coverage-guided engine did not link on the macOS host | `neg_control_bolero_catches_non_canonical_bool` (`#[should_panic]`) |
| Stage 3 | `cargo-mutants` | RAN | First all changed lines since 0.1.6 (kernel, driver, WAL) except one proof annotation: 156 mutants, 142 caught, 10 missed, 1 timeout, 3 did not build. New tests catch 2 of the missed mutants, and Verus rejects one (`verify-sm3byigal5fm3qdc`). 4 change `repeat_repairs`, an older check in the driver that newer checks now cover. One differs only for two entries with the same index and term, which Raft rules out. The last 2 are in the WAL: one moves the write position to where a restart would put it, one also erases damaged old frames of the last entry. The lines of the last fix (which slots a replica asks for): 49 more mutants, 43 caught, 3 timeouts from endless loops, 3 missed. Verus rejects one of these (`verify-ya4wc8pb2plkoduw`). One only swaps the ticks of the two kinds of questions. One needs a slot that has lost only one of its term and hash, and recovery never reports such a slot | 142 mutants made a test fail, and 2 more with the new tests. For the last fix it was 43. A timeout does not count as caught. Without `repeat_repairs`, 100,000 groups with one fault per slot and 200,000 histories of the second fuzzer give the same findings as with it. With each of the 2 WAL mutants, 1,000,000 WAL histories forget no entry and bring back no old one |
| Stage 3 | `cargo-llvm-cov` | RAN | Line coverage of the workspace 93.1%. Lowest: `messages.rs` 71%, `tcp.rs` 74%, `clock.rs` 76% | Without the tests in `wal_upgrade.rs` a branch of `wal.rs` changes from covered to not covered (0.1.5) |
| Stage 4 | `CancelAt(k)` | N/A: `has_async=false` (synchronous sans-IO kernel + `std::net`) | Section 1.1 | N/A |
| Stage 4 | `miri` | RAN | One process per test. Storage: 83 of 86 tests passed, 2 are too slow, 1 uses a call that Miri lacks. Net: 14 of 14. Core and simulator: 155 of 275 passed, 114 did not finish in 5 minutes, 5 use calls that Miri lacks (TCP, `fsync`, stack limits). In 1, Miri reports undefined behavior inside `bitvec` 1.1.1, which only the test tool `shuttle` uses. With more time, on the source before the last fix, all 19 tests of `damage_while_running` passed | A fixture with an out-of-bounds pointer was reported (0.1.5) |
| Stage 4 | `cargo-careful` | RAN | 266 tests of the 4 library crates passed | A slice from a null pointer was reported: `unsafe precondition(s) violated: slice::from_raw_parts` (0.1.5) |
| Stage 4 | `shuttle` | RAN | 4 of 4 tests | `shuttle_neg_control_catches_toctou_race` |
| Stage 4 | `loom` | RAN | 3 of 3 tests with `--cfg loom` | The `Relaxed` control reads a stale value |
| Stage 4 | `stateright` | RAN | 2 of 2 tests, 115,947 states of the real kernel | The NC1 control finds a counterexample |
| Stage 4 | `turmoil` | N/A: `has_async=false` (uses `std::net`, not `tokio::net`) | Section 1.1. TCP is tested by `blackbox_tcp` and Simulacro | N/A |
| Stage 5 | Independent refutation | RAN | Reviews of the fixes in 0.1.7 by four different model families. A content filter stopped the review by a fifth. After the merge, runs with new random groups found a group that stopped although it held every entry (section 6, "Old and new repair questions"). Three model families then reviewed that fix. Every finding was checked: fixed, shown to be wrong, or listed in section 4 | The reviews led to six code changes: answers that a replica no longer waits for, the rule for corrupt headers, snapshots of the leader that are older than the applied state, the write position after a compacted repair, reading a new marker back, and erasing damaged frames above the end of the log. Some of these defects are also in 0.1.6. Without each change, a test fails. The reviews of the last fix led to two more: a replica asks for every damaged slot in turn, and it still asks the peer that answered at once. The reviews of the final code found no further defect |
| Stage 6 | CI (`make all` / `make package`) | RAN | `make all` 657 tests passed, 0 failed. `make package` exit 0 | The tests of the fixes failed on the code before them |
| Stage 6 | `cargo-nextest` | N/A: CI and the Makefile use `cargo test` | `.github/workflows` and `Makefile` | N/A |
| Stage 6 | `runner chaos` / `sandbox` | N/A: a library, not a Kubernetes service. Simulacro 0.8.0 KVM runs the crash tests | 384 of 384 cases without a violation: `crashfs` 64 (`a4ea5cdc60ef5cc2a8bee43d7caa143b-716-1`), `broad` 64 (`55f8e83b9b35aaa50d34775f3d642c93-715-1`), `reconfig` 128 (`9c214d0e8e41317172fb250e3d766cf6-717-1`), `m3` 64 (`47dfcd4ef5a68e219588e4f5f672d36b-718-1`), `ctrl` 64 (`fa1f69b300c484bfe2570c05ab75e35b-719-1`) | From the source before the last fix, with the same test program: a clean run on the same cases before each planted bug found nothing. 6 of 6 planted bugs caught, each by the property that it breaks: `skip-sync-data` (`bdc09cff7ab7ecef66ef3904d44c2ea4-690-1`), `ctrl-truncate-corrupt-slot` (`22b360a8eec24db0d80601b1c9a324e8-693-1`), `reconfig-skip-removal-latch` (`2103b9ce5f4421845332b77ac3001815-694-1`), `reconfig-allow-direct-removal` (`801f98643f846070943cb5c09a9b6ba7-696-1`), `modea-ignore-limbo` (`a841c662b96f693fe9e173c915f23c08-698-1`), and `overlap-keep-replaced` in 1 of 16 cases (`6146e1bf44fc3fde47ad3d1e31a2df6c-689-1`) |
| Stage 6 | `runner bench` | N/A: no `.bench.yml`. `local_bakeoff` ran locally | `local_bakeoff`: 52 KiB WAL writes p50 21 ms, p99 36 ms, while other tests ran | A stall of 300 ms was detected |
| Stage 6 | Trace-file / history check (`UnanimeTrace.tla`) | RAN | 31-line trace of the real kernel accepted: `verify-59zzq2ng7pyblbmv` | Trace with a changed `commit_index` rejected (`TraceAccepted` is false): `verify-cgjjbxi6myuh474i` |
| Stage 6 | `evpack` archive | RAN | `evpack ingest` and `evpack verify` (`verified: true`): `s3://evpack/correctness-audit/2027/01/02/unanime-audit-0-1-7-20270102T025844Z-1d9f4c4f/manifest.json`, `manifest_sha256` `ea178755ad1ad9ac7e800e77da87dd587b09daa6dee60bf16c693d6e8f3d1da1`, 754 artifacts | One changed byte in a local bundle was rejected by `evpack verify` |

---

## 6. Random Tests for 0.1.7

| Test | Result |
|---|---|
| Damage while running | 90,000 groups in which a host reports damaged entries, also while their writes and repairs are on the way. Hosts are fast, busy or have slow disks, and confirm writes one by one, together or late. No replica counts an entry that is not on disk, and every group goes on that has to. On the code before the last fixes of 0.1.6, each of 6 runs failed within a few hundred groups |
| Independent fuzzer | A reviewer wrote a second fuzzer with its own host model: 400,000 histories with damage, restarts, compaction and membership changes, and 200,000 others before the last fix. No replica counts a missing entry and no committed entry is lost. Two groups stopped that should go on, for the reasons in section 4, items 12 and 14 |
| One fault per slot, groups | 300,000 groups with at most one disk fault per slot, also in unused and compacted slots, and with torn appends: what a replica has acknowledged survives every restart, as an entry or as a damaged slot. Three times a restart dropped a repair above a slot that was still damaged. The replica had not acknowledged it. Control: with the WAL code from before the fix for forgotten entries in 0.1.5, 3 of 10,000 groups fail |
| One fault per slot, WAL | 4,000,000 histories of one WAL with the same faults, truncations, compactions and power losses, also during recovery: no acknowledged entry is forgotten or comes back changed. Slots reported as damaged without need: section 4, item 15 |
| Skipped writes | 100,000 histories in which a host drops failed writes as `ReadyWork` describes: the disk never holds an old entry below a newer one. A host that drops only some of these writes fails in 267 of 100,000 |
| Lost headers | 72,000 groups that restart with lost headers, and 72,000 more with compaction (section 4, item 8) |
| Old and new repair questions | A replica used to ask only one peer for the slot that its proof needs. Of 24,000 groups with lost headers, 2 stopped for good although they held every entry, and 10 of 200,000 groups with one fault per slot. Now none of them does. In more than 100,000 other groups with 3, 5 and 7 voters, also with replicas that come and go, every group that recovers with the old questions recovers with the new ones, and more than 2,000 recover only with the new ones |
| Overlapping WAL writes | 10,000,000 random schedules where writes overlap and finish in any order: every listed entry is on disk |
| Slow disks | 12,000 groups with slow WAL writes and crashes: no committed entry lost. Control: with a host that confirms 1 of 200 writes without making it, 128 of 500 groups lose an entry |
| Membership changes | 16,000 groups with 20,166 changes and 2,157,209 compactions: all finish and agree |
| Mixed versions | 30,000 groups with crashes during writes, lost messages, compactions and version changes: 10,000 that mix 0.1.7 and 0.1.6 (both directions), 10,000 that go from 0.1.1 to 0.1.7, 10,000 only 0.1.7. 30,000 more groups with damaged disks, half of them mixed with 0.1.6. No committed entry lost or replaced, no group stopped. A version with a planted bug fails in 2 of 200 groups |

The proofs cover the kernel with a fixed set of voters. The WAL code, damaged slots, snapshots and membership changes rest on tests and simulation.
