# `unanime` Protocol & Systems Specification (v0.1)

**Scope:** Single-region multi-AZ ($n = 3$ primary, $n \ge 3$ general) crash- and
storage-fault-tolerant, sans-IO Rust consensus engine.

Every safety invariant in §2–§7 maps 1-to-1 to `specs/tla/UnanimeBase.tla`,
`specs/tla/UnanimeReconfig.tla`, and `crates/unanime-kernel`. Every liveness
heuristic in §8 is safety-orthogonal (misconfiguration or false triggers cannot
violate any invariant in §2–§7).

---

## 1. System & Fault Model

- **Deployment topology:** Single cloud region, 3 Availability Zones (0.5–3 ms
  RTT, private backbone), local NVMe or persistent block volumes.
- **Fault model:**
  1. **Crash-recovery:** Arbitrary node crashes, process pauses (`SIGSTOP`), and
     reboots with durable disk state preserved (except under modeled storage
     faults below).
  2. **Network:** Asynchronous message delay, reordering, duplication, loss,
     symmetric/asymmetric/non-transitive partitions, and flapping links.
  3. **Fail-slow / gray faults:** Graded disk (`fdatasync`), NIC, or CPU
     slowdowns where heartbeats still pass while data-plane commits stall.
  4. **Storage faults (CTRL / VSR boundary):** Single-storage-fault-per-slot
     assumption covering silent bit-flips, linear & non-linear torn writes,
     misdirected writes, lost `fdatasync`, and `EIO`/read-only errors.
  5. **Clocks (for 0-RTT read leases only; never required for log agreement):**
     - *Mode A (Bounded-uncertainty):* `interval_now() -> [earliest, latest]`
       containing true time (e.g., AWS TimeSync / ClockBound). Enables 0-RTT
       leader reads + inherited limbo-region reads across failover.
     - *Mode B (Local monotonic):* Monotonic local clock with bounded drift
       rate $\pm\epsilon$ over lease duration $\Delta$. Enables 0-RTT leader
       reads for own-term commits only (inherited reads forbidden).

---

## 2. Explicit State Split (`unanime-kernel`)

Every replica maintains strictly separated `PersistedState` and `VolatileState`:

```text
PersistedState (durable on 5-copy superblock + 2-ring WAL):
  term:                  u64              // monotonic term
  voted_for:             Option<NodeId>   // vote in `term`
  snapshot_anchor:       SnapshotAnchor   // (index, term, entry_hash, parent_hash,
                                          //  last_ts, max_prior_term_ts_latest, conf_state, dedup_ring)
  log_meta:              LogMeta          // durable WAL prefix [snapshot_anchor.index+1 .. pers_last_index]
  faulty_slots:          BitSet           // slots with un-disentanglable corruption (CTRL)
  fortified_lead:        Option<(NodeId, u64)> // only when LivenessProvider::ENABLED (V2)

VolatileState (reset on crash_recover):
  role:                  Follower | PreCandidate | Candidate | Leader | RecoveringHead
  staged_term:           u64              // >= persisted.term (pending superblock PersistAck)
  staged_voted_for:      Option<NodeId>   // pending superblock PersistAck
  staged_log_tail:       Vec<EntryMeta>   // leader entries forwarded before local WAL PersistAck
  pending_sends:         Vec<(PersistId, NetMsg)> // held strictly until PersistAck
  commit_index:          u64              // highest index known committed by quorum
  applied_index:         u64              // <= min(commit_index, persisted_last_index)
  match_index[peer]:     u64              // durable persisted index confirmed on peer
  next_index[peer]:      u64
  votes_granted:         NodeSet
  pre_votes_granted:     NodeSet
  pre_vote_base_term:    u64              // burned-term escape without mutating durable term
  limbo_keys:            SmallSet<KeyId>  // keys touched in (commit_index, last_prior_term_index]
  client_dedup:          DedupTable       // retry-invariant (client_id, seq_no) -> applied_index
  removal_latch:         bool             // sticky once removed from active config
```

### Mandatory `PersistAck` Barrier (Closing `etcd/raft#551`)
- **Rule P1 (HardState before control RPCs):** Whenever a transition mutates
  `staged_term` or `staged_voted_for`, any resulting `RequestVote`,
  `RequestVoteResp`, `AppendResp`, `TakeoverHandoff`, or first `Append` of the
  new term **MUST** be held in `pending_sends` and emitted **only** after
  `Input::PersistAck(persist_id)` confirms 5-copy superblock durability.
- **Rule P2 (Forward-before-leader-sync):** Once `persisted.term == staged_term`
  and `role == Leader`, normal-case `Append` messages for newly proposed entries
  **MAY** be emitted immediately on `Effect::NetSendData` in parallel with
  `Effect::PersistWal`.
- **Rule P3 (Strict self-`match_index`, closing `etcd#12257`):**
  - Followers NEVER send `AppendResp(ok=true)` before local WAL `PersistAck`.
  - Leader NEVER advances `match_index[self]` before local WAL `PersistAck`.
  - At $n = 3$, before leader's own WAL `PersistAck` returns, commit requires
    **both** followers (`{F1, F2}` = 2 durable disks); after leader's WAL
    `PersistAck`, commit requires leader + 1 follower (= 2 durable disks).
- **Rule P4 (Durable apply / snapshot boundary, closing `etcd#10219`, `CRDB#38380`):**
  Leader NEVER persists `HardState.commit`, local state-machine checkpoints, or
  snapshots past `persisted_last_index`.
- **Rule P5 (IO ordering):** Durable WAL entries of term $T$ NEVER hit disk
  ahead of `persisted.term >= T`.

---

## 3. Disjoint-Term Ranked Pre-Vote & `CheckQuorum`

1. **Disjoint term stride (`(T' - 1) % MAX_PEERS == (node_id - 1)`):** Replica `i` only
   campaigns using `next_term(i, base) = min { t > base | (t - 1) % MAX_PEERS == i - 1 }`
   (using fixed `MAX_PEERS = 7` stride so disjointness holds across dynamic membership
   resizes, Bug 16). Same-term split votes are structurally impossible. Voters NEVER
   reject a valid `T' > term` for non-contiguous term numbers or rank mismatch.
2. **Deterministic first-attempt rank stagger:** After leader silence
   `T_detect`, replica `i` waits `rank(i, T) * Δ_rank` before its first
   `PreVote` (`Δ_rank ≈ 2–3 × RTT`, e.g., 15–30 ms in 3-AZ).
3. **Instant lagging-primary handoff (closing `RATIS-1265`):** `PreVoteResp`
   carries `(granted, responder_term, has_active_leader, log_more_up_to_date)`.
   On `!has_active_leader && log_more_up_to_date`, the lagging candidate yields
   and the fresher voter immediately cancels its stagger wait and starts its own
   `PreVote`.
4. **Burned-term escape:** On `!has_active_leader && !log_more_up_to_date &&
   responder_term >= T'`, candidate raises volatile `pre_vote_base_term` without
   mutating durable `term`.
5. **Randomized retry fallback:** Attempts $\ge 1$ add jitter `uniform(Δ_min, 2·Δ_min)`.
6. **`CheckQuorum` (closing `KAFKA-15489`):** Leader steps down and halts
   heartbeats if it fails to observe majority acks within `T_detect`.

---

## 4. Log-Coupled 0-RTT Read Leases (`LeaseGuard` V1 & `Bodega-Fixed` V2)

### 4.1 V1 Default — `LeaseGuard` ("The Log Is the Lease")
- **Commit deferral (writes):** Leader in term $t_1$ appends & replicates writes
  immediately, but advances `commit_index` **only** when:
  - *Mode A:* `max_prior_term_ts_latest + Δ < now.earliest` (max over **all**
    entries with `entry.term < t_1`, including `snapshot_anchor.max_prior_term_ts_latest`).
  - *Mode B:* every prior-term entry has local age `> Δ + ε` (on reboot, all
    recovered entries are conservatively stamped with `boot_monotonic_now`).
- **0-RTT read authorization:**
  - *Mode A:* `commit_index > 0 && last_committed_ts.earliest + Δ >= now.latest`.
    If `last_committed_term < current_term`, serve immediately iff key/range is
    disjoint from `limbo_keys` (entries in `(commit_index, last_prior_term_index]`).
  - *Mode B:* `commit_index > 0 && last_committed_term == current_term && local_age < Δ - ε`
    (inherited reads strictly disabled).
- **Mandatory re-check:** Any read that waits (apply or limbo) MUST re-verify
  read lease authorization before replying.
- **Planned handover:** Outgoing leader commits an `EndLease` control entry so
  the successor skips waiting $\Delta$.
- **Exactly-once dedup:** Every mutating command carries retry-invariant
  `(client_id, seq_no)` deduplicated deterministically inside RSM apply and
  persisted in snapshots (closing Bodega Bug #2 & Holt `quepaxa` Bug Q2).

### 4.2 V2 Opt-In — `Bodega-Fixed` AZ-Local Follower Reads
- Strictly opt-in for read-dominated key ranges (at $n = 3$, covering all 3 AZs
  turns writes into 3/3 quorums).
- **EPFL Lean 4 Bug #1 fix:** `AcceptNote` early-accept is **prohibited**;
  responders hold reads on keys with uncommitted slots strictly until
  `CommitNotice` arrives and re-verify roster stability.
- **EPFL Lean 4 Bug #2 fix:** Retry-invariant `(client_id, seq_no)` dedup.
- **Crash-restart & reconfig fences:** Rebooted grantors persist
  `max_grant_expiry` (or quarantine `t_guard + t_lease + t_delta`); every
  membership reconfiguration stabilizes an empty responder roster first.

---

## 5. Storage-Fault Tolerance (VSR CTRL) & Durable WAL

### 5.1 2-Ring Physically Separated WAL (`unanime-storage`)
- **Write order:** Write hash-chained frame (`entry.parent == prev.checksum`) to
  `wal_prepares` **first**, then fixed-size redundant header to `wal_headers`
  **second**, then **one** coalesced `fdatasync()`.
- **Preallocation & recycling:** Background physical pre-zeroing (never raw
  `fallocate(0)` alone, avoiding `ext4`/`XFS` unwritten-extent `jbd2` syncs) +
  in-place segment recycling with monotonic `segment_gen` + `fsync(parent_dir)`.
- **Fault classification on recovery:**
  - *Proven torn tail (`@TruncateTorn`):* Truncate ONLY when `op_max` is certain,
    slot is in `(op_max, op_prepare_max]`, redundant header is from a prior wrap,
    prepare CRC is invalid, and torn count $\le$ `max_inflight_writes`.
  - *Corrupt prefix or misdirected view mismatch (`header.idx == prepare.idx &&
    header.term != prepare.term`, TigerBeetle PR `#2711`):* Mark slot `.faulty`
    (write invalid marker to redundant header until repaired); **never**
    truncate locally.
- **Uncommitted corruption `nack_quorum` rule ($n = 3 \implies \text{quorum\_nack} = 2$):**
  - A `.faulty` slot sets `nack = false, present = false`.
  - A slot may be discarded/truncated ONLY with $\ge \text{quorum\_nack}$ (`2` at
    $n=3$) explicit non-faulty `nack`s whose `nack.term > min_term` (where
    `min_term` is the highest known term across `[index..=last_index]`, falling back
    to `staged_term` for unbounded lost-header tails); repaired via CTRL `Present(e)`
    ONLY when local slot metadata `(term, entry_hash)` is known and matches `e`
    (lost-header `(0, 0)` slots are repaired exclusively by leader `AppendReq` or
    `InstallSnapshot`); stalls (`.awaiting_repair`) or safely halts
    (`.complete_invalid`) if neither threshold is reachable.

### 5.2 5-Copy Redundant Superblock
- 5 physically distinct 4 KiB sectors (`SUPERBLOCK_TOTAL_BYTES = 20 KiB`,
  `SUPERBLOCK_RECORD_BYTES = 1724` including the 1,540-byte `SnapshotAnchor.dedup_ring`,
  leaving 2,372 B spare headroom per sector); **serial** write 0→1→2→3→4 + serial
  read-back verify quorum **4/5**; startup open quorum **2/5** (`4 + 2 > 5`) with
  automatic open-time repair to **>= 3/5** durable copies before returning (Bug 11).
- Tolerates 1 permanently dead/read-only (`EIO`) sector across `format`, `open`,
  `repair`, `commit_update`, and mid-update power loss without bricking (Bug 14).
- `copy: u16` excluded from CRC to deduplicate misdirected reads; monotonic
  `sequence` + `parent` hash chain; strict `SuperblockFork`/`SuperblockParentMismatch`
  checks (allowing at most 1 stray conflicting copy on a dead sector while rejecting
  multi-copy forks) and safe `RepairPlan`.
- *V1 format compatibility note:* `SB_VERSION = 1` and `WIRE_VERSION = 1` remain
  pre-release V1 (`0.1.0`); pre-Bug-14 4-copy (`16 KiB` / `184 B`) superblocks fail
  closed on `SuperblockStore::open` (`SuperblockOpenQuorumLost`) and require fresh
  bootstrap/re-format rather than silent in-place upgrade.

---

## 6. Joint Consensus, Learners & Snapshot Continuity

- **3-AZ mandatory Joint Consensus:** Replica replacement always runs
  `Learner` catch-up → `C_old,new` → `C_new` → `Learner -> None`. Direct
  `Voter -> None` is forbidden (`etcd#12359`).
- **Config admission guard:** Leader proposes a config change ONLY when
  `term(commit_index) == current_term` AND `commit_index >= last_config_index`
  (plus `LSU == MaxLSU` when `LivenessProvider::ENABLED`).
- **Append-time config activation:** Nodes adopt config entries on append (and
  roll back on log truncation); 0-byte `AutoLeave` is exempt from
  `max_uncommitted_size` dropping and re-triggered by new leaders.
- **Snapshot install invariants:**
  1. Reject if `role != Follower` or `self` absent from `snap.conf_state`, or if
     `snap.index < commit_index` and the local suffix is incompatible with `snap`
     (a compatible snapshot covering a committed `.faulty` slot `<= commit_index`
     IS accepted to repair it without discarding committed entries above it, Bug 3a/3b).
  2. Preserve local entries strictly above `snap.index` iff `snapshot_compatible_with_suffix`
     holds (matching known term/hash at `snap.index`, matching `parent_hash`/term at
     `snap.index + 1`, and `term >= snap.term` across the entire suffix); otherwise
     **discard the incompatible local log tail** (HashiCorp Bug #3 + Bug 3a).
  3. Order: `HardState` (`term = max`, never clear `voted_for` unless `term` increases)
     before or atomically with `SuperblockStore` snapshot anchor persist (`fsync(snap)`
     + rename + `fsync(dir)`) → restore app & chronologically merge `snap.dedup_ring`
     under newer local dedup records (Bug 6) → advance `applied_index` → truncate WAL
     at **`idx <= snap.index`** (closing `etcd#22442`).
  4. **Hash-chain anchor (TigerBeetle PR `#1951`):** Snapshot embeds
     `checkpoint_header = (index, term, entry_hash, parent_hash)`; entry
     `snap.index + 1` MUST satisfy `parent_hash == snap.entry_hash`.
  5. **Lease & dedup anchor:** Snapshot embeds `last_included_ts`,
     `max_prior_term_ts_latest`, and `dedup_ring`; clears limbo.

---

## 7. 4-Layer Slow-Follower Flow Control & `LivenessProvider`

1. **Dual-bounded `Inflights`:** Per-follower `(max_msgs, max_bytes)` with soft
   byte floor (`max_bytes >= max_frame_size`, 8–16 MiB for 52 KiB–2 MiB frames).
2. **2-of-3 quorum-paced `max_uncommitted_size` (32–64 MiB):** Drains on 2-of-3
   commits; slow 3rd AZ never stalls foreground writes.
3. **Zero unbounded leader RAM:** Evict committed payloads from leader RAM; serve
   lagging follower from WAL or rate-limited snapshot with truncation grace window.
4. **Dual-lane transport:** Priority control lane (heartbeats, PreVote/RequestVote,
   `ShadowProbe`, `TakeoverHandoff`) isolated from bulk data lane; full per-peer
   data queue drops non-blockingly and signals `PeerUnreachable`.
5. **Pluggable `LivenessProvider` (`const ENABLED: bool`):** `NoopLiveness`
   compiles to 0 bytes / 0 cycles for single-group deployments; `StoreLivenessFabric`
   (CRDB SIGMOD '26) plugs in for multi-group scaling.

---

## 8. Safety-Orthogonal Fail-Slow Canary (Avicenna / ADR Synthesis)

- Healthiest follower $R_1$ probes $R_2$ every 25–50 ms with a 4 KiB scratch WAL
  `fdatasync` + `ShadowProbe` RTT (excluding leader $R_0$).
- 10 × 50 ms trailing buckets compare $r_b = \text{Tail}_{90}(\text{real})$ vs.
  $g_b = \text{Tail}_{90}(\text{shadow})$ plus in-flight *at-least* early-report
  for stalled leader fsyncs.
- Trigger iff $\ge 6/10$ buckets satisfy $r_b > 1.5\,g_b + \max(5\text{ ms}, 2\times\text{batch})$
  (or 2 buckets $> 250\text{ ms}$ while $g_b < 20\text{ ms}$) **AND** $R_2$
  responded within 100 ms **AND** $R_1$ lag is within bound.
- Executes 2–4 ms `TakeoverHandoff` (or 50 ms stuck-leader `PreVote` step-down),
  then enters a 10 s exponential cooldown (`10s → 20s → 40s → 60s`).

---

## 9. Formal Verification & Reaching Negative Controls

All specs live in `specs/tla/`:
- `UnanimeBase.tla`: Core safety, `PersistAck`, forward-before-sync, disjoint
  terms, LeaseGuard + limbo, CTRL `nack_quorum` & repair.
- `UnanimeReconfig.tla`: Joint Consensus + Learners + `TakeoverHandoff` +
  `LSU == MaxLSU` conf guard.
- `UnanimeTrace.tla`: DFS trace validation (`StateDeque`, `VIEW TraceView`,
  `TraceAccepted`) consuming O(1) NDJSON traces from `unanime-sim`.
