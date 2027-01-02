# `unanime` Protocol & Systems Specification (`0.1.7`)

**Scope:** Crash- and storage-fault-tolerant, sans-IO Raft consensus library for
Rust targeting single-region multi-AZ deployments ($n = 3$ primary, up to
`MAX_PEERS = 7` total replicas including learners and reconfiguration members).

## 0. Implementation & Responsibility Scope

| Capability | Status in `0.1.7` | Entry Point |
| --- | --- | --- |
| Deterministic `no_std` consensus kernel (`PersistedState` / `VolatileState`, `PersistAck` barrier) | Implemented | `unanime_kernel::step` |
| Parallel leader forward-before-sync with strict `match_index[self]` durability gating | Implemented | `unanime_kernel::step` |
| Disjoint-term ownership (`MAX_PEERS = 7` stride), ranked Pre-Vote, `CheckQuorum` | Implemented | `next_owned_term`, `failover_rank` |
| Joint consensus (`C_old -> C_old,new -> C_new`), learners, `RemovalLatch`, `TakeoverHandoff` | Implemented | `UnanimeReplica::{propose_reconfig, request_takeover}` |
| LeaseGuard 0-RTT leader reads (Mode A bounded uncertainty + limbo; Mode B local monotonic) | Implemented | `authorize_read` |
| Bounded 64-entry client deduplication ring (`MAX_DEDUP_ENTRIES = 64`) | Implemented | `DedupRing`, `SnapshotAnchor` |
| 64-entry log window with 8-slot control/recovery headroom | Implemented | `MAX_LOG_WINDOW`, `LOG_WINDOW_CONTROL_HEADROOM`, `propose_noop` |
| CTRL corruption-tolerant recovery (`RecoveringHead`, joint `is_nack_quorum`, peer repair) | Implemented | `LogWindow`, `TwoRingWal::recover` |
| 5-copy serial write-verify superblock (`4/5` write, `2/5` open, `>= 3/5` open repair) | Implemented | `SuperblockStore` |
| 2-ring WAL (`wal_prepares` + `wal_headers`), in-place recycling, CRC32C wire framing | Implemented | `TwoRingWal`, `unanime_net` |
| Pluggable `LivenessProvider` (`NoopLiveness` and `StoreLivenessFabric` `LSU == max_lsu` guard) | Implemented | `LivenessProvider`, `StoreLivenessFabric` |
| Safety-orthogonal fail-slow canary triggering Pre-Vote leader rotation | Implemented | `FailSlowCanary`, `Input::TriggerCanaryRotation` |
| `SuperblockRecord::{fortified_lead, fortified_lead_epoch}` storage fields | Reserved (`0`) | Persisted in schema; unused by kernel in `0.1.7` |
| Event loop, durable sync barriers, snapshot payload transfer, clock bounds, peer transport/auth | Host responsibility | Application driving `UnanimeReplica` |
| Follower local reads / multi-group manager | Not implemented | Out of scope for `0.1.x` |

---

## 1. System & Fault Model

- **Deployment topology:** Single region (typically 3 availability zones) with
  local NVMe or persistent block volumes and authenticated peer transport.
- **Fault model:**
  1. **Crash-recovery:** Arbitrary replica crashes, process pauses, and restarts
     with durable storage preserved (subject to the storage-fault boundary below).
  2. **Network:** Asynchronous delay, reordering, duplication, loss, and
     symmetric, asymmetric, or flapping partitions.
  3. **Fail-slow / gray faults:** Graded disk (`fdatasync`), NIC, or CPU
     slowdowns where control heartbeats still pass while data-plane commits stall.
  4. **Storage faults (CTRL / VSR boundary):** Single-fault-per-slot corruption
     covering silent bit-flips, linear and non-linear torn writes, misdirected
     writes, lost syncs, and sector `EIO` / read-only errors.
  5. **Clocks (for 0-RTT leader read leases only; never required for log agreement):**
     - *Mode A (`ClockMode::BoundedUncertainty`):* `ClockSource::now()` returns
       `[earliest, latest]` enclosing true time. Enables 0-RTT leader reads and
       inherited prior-term reads on keys outside `limbo_keys`.
     - *Mode B (`ClockMode::LocalMonotonic`):* Local monotonic clock with
       configured drift bound `drift_epsilon < lease_delta`. Enables 0-RTT leader
       reads for current-term commits only (inherited prior-term reads are
       forbidden).

---

## 2. Explicit State Split (`unanime-kernel`)

`unanime-kernel` runs with `#![no_std]`, `#![forbid(unsafe_code)]`, zero heap
allocation, and zero third-party dependencies. Every replica separates durable
and volatile state explicitly:

```text
PersistedState (durable on 5-copy SuperblockStore + 2-ring TwoRingWal):
  term:                  Term             // monotonic term
  voted_for:             NodeId           // vote in `term` (0 = none)
  log:                   LogWindow        // durable anchor + up to MAX_LOG_WINDOW (64) slots + faulty_bits: u64
  fortified_lead:        NodeId           // reserved (0 in 0.1.7)
  fortified_lead_epoch:  u64              // reserved (0 in 0.1.7)
  dedup:                 DedupRing        // client dedup ring at `log.anchor.index`

VolatileState (reconstructed by `crash_recover`):
  role:                  Role             // Follower | PreCandidate | Candidate | Leader | RecoveringHead
  staged_term:           Term             // >= persisted.term (pending HardState PersistAck)
  staged_voted_for:      NodeId           // pending HardState PersistAck (0 = none)
  vol_log:               LogWindow        // leader forwarded tail or follower staged entries
  pending_sends:         [PendingSend; MAX_PENDING_SENDS]      // held strictly until PersistAck
  pending_wal_writes:    [PendingWalWrite; MAX_PENDING_WAL]    // held strictly until persisted.term >= entry.term
  commit_index:          LogIndex         // highest index known committed by a quorum
  applied_index:         LogIndex         // <= min(commit_index, persisted.log.last_index())
  peers:                 [PeerProgress; MAX_PEERS]             // match_index / next_index / inflights
  votes_granted:         NodeSet
  pre_votes_granted:     NodeSet
  pre_vote_base_term:    Term             // volatile burned-term escape floor
  limbo_keys:            [KeyId; MAX_LIMBO_KEYS]               // Mode A keys in (commit_index, last_prior_term_index]
  dedup:                 DedupRing        // active 64-entry FIFO client dedup ring at applied_index
  removal_latch:         bool             // sticky once permanently removed from membership
  current_lsu / max_lsu: u64              // LivenessProvider quorum support deadlines
  halted:                Option<SafeHaltReason>
```

### Mandatory `PersistAck` Barriers

1. **HardState before control RPCs:** Whenever a transition updates `staged_term`
   or `staged_voted_for`, any resulting `VoteReq`, `VoteResp`, `AppendResp`,
   `TakeoverHandoff`, or new-term control message is held in `pending_sends` and
   released only after `Input::PersistAck { kind: PersistAckKind::HardState { .. }, .. }`
   confirms durable superblock storage.
2. **Forward-before-leader-sync:** Once `role == Role::Leader` and
   `persisted.term == staged_term`, newly proposed `AppendReq` messages are
   emitted on `Effect::NetSendData` in parallel with `Effect::PersistWalEntry`.
3. **Strict self-`match_index`:**
   - Followers never emit `AppendResp { success: true, .. }` before local WAL
     `PersistAckKind::Wal`.
   - The leader never advances `match_index[self]` before local WAL
     `PersistAckKind::Wal`.
   - With $n = 3$, committing before the leader's own WAL sync finishes requires
     durable acknowledgements from both followers; after local WAL sync, leader
     plus either follower suffices.
4. **Durable apply and snapshot boundary:** `applied_index` and local compaction
   anchors never advance past `min(commit_index, persisted.log.last_index())`.
5. **WAL term ordering:** `Effect::PersistWalEntry` for an entry of term `T` is
   withheld inside both the kernel (`pending_wal_writes`) and `UnanimeReplica`
   until `PersistAckKind::HardState` confirms `persisted.term >= T`.
6. **Replacing writes:** Before the host starts a WAL write that replaces older
   entries, `begin_wal_write` removes those entries from `persisted.log`.
   `UnanimeReplica::take_ready` calls it. The host runs WAL writes in the order it
   took them, but it may give the replica other input before it acknowledges them. An
   acknowledgement does not count while a later taken write removes or replaces the
   entry again. A second write of an entry that the host still has to store does not
   truncate the entries after it.
7. **Applies and received snapshots:** Once the host has taken a snapshot from
   `ReadyWork::persist_snapshots`, `take_ready` returns no entry up to its index.
8. **Failed writes:** `take_ready` hands out hard states and snapshots only once. If one
   cannot be stored, the host tries again or restarts the replica from its disk. The
   rules for a full WAL are in the documentation of `ReadyWork`.

---

## 3. Log Window Capacity & Control Headroom

- `LogWindow` stores a fixed-size in-memory window of `MAX_LOG_WINDOW = 64`
  entries above `anchor.index`, reserving `LOG_WINDOW_CONTROL_HEADROOM = 8` slots
  for control and recovery progress:
  - Normal client `Data`, `NoOp`, and `EnterJoint` proposals are admitted up to
    `MAX_LOG_WINDOW - LOG_WINDOW_CONTROL_HEADROOM` (**56** entries). Beyond 56,
    proposals return `ProposeError::Backpressure` until the host compacts.
  - The final 8 slots (`57..=64`) are reserved for `LeaveJoint`, `EndLease`, and
    a new leader's current-term commit barrier (`UnanimeReplica::propose_noop`
    or a bounded `Data` barrier within `max_uncommitted_bytes`) so a restarted
    leader with a full normal window can still commit prior-term entries and
    unblock compaction.
  - Followers enforce symmetric headroom admission on inbound `AppendReq` so an
    uncompacted follower cannot be filled past 56 slots by normal streaming
    writes while still accepting control entries, current-term barriers, and
    pre-compaction historical catch-up.
- **Host compaction contract:** Hosts must periodically build and persist a
  checkpoint via `UnanimeReplica::build_local_snapshot_anchor`, commit it to
  `SuperblockStore`, call `UnanimeReplica::complete_local_compaction`, and
  recycle the WAL via `TwoRingWal::recycle_upto` before accumulating 56
  uncompacted entries.
- **Commit hints (optional, `UnanimeReplica::enable_commit_hints`):** a restarted
  replica knows only that its anchor was committed, so each new leader must use a
  headroom slot before anything can be compacted. Eight restarts without a
  compaction used to fill the window for good. A commit hint, stored beside the
  superblock record, lets a replica apply and compact up to the hint on its own.
  - The host must store a hint when 32 entries sit above the last one. At 40, a
    leader refuses client writes (`Backpressure`) and a follower ignores new entries
    until a hint is durable. The first entry of a leader's term is exempt. So is a
    follower that has applied nothing above its last hint: it has nothing to store.
  - A hint is adopted only if its learning term is at most `persisted.term`, the
    recovered log holds the same term and hash at that index, no slot is faulty,
    and the replica is a member at that index.
  - Remaining limit: 24 or more consecutive runs that each add a leader entry and
    stop before storing a hint can still fill the window.

---

## 4. Disjoint-Term Ranked Pre-Vote & `CheckQuorum`

1. **Disjoint term stride:** `next_owned_term(self_id, base, _)` picks the
   smallest `t > base` with `(t - 1) % MAX_PEERS == (self_id - 1) % MAX_PEERS`
   (fixed stride `MAX_PEERS = 7`). Distinct replica IDs in `1..=7` never propose
   the same election term, even across membership changes.
2. **Deterministic first-attempt stagger:** After `detect_ticks` of leader
   silence, replica `i` waits `failover_rank(i, prev_term, voters) * rank_stagger_ticks`
   before its first Pre-Vote. Subsequent retries add caller-supplied `retry_jitter`.
3. **Lagging-candidate handoff:** If a voter replies to `PreVoteReq` with
   `!has_active_leader && log_more_up_to_date`, the lagging pre-candidate yields
   and the fresher voter starts its own Pre-Vote immediately.
4. **Burned-term escape:** When `!has_active_leader && !log_more_up_to_date` and
   `responder_term >= target_term`, the pre-candidate advances volatile
   `pre_vote_base_term` without mutating durable `persisted.term`.
5. **`CheckQuorum`:** A leader steps down if it does not observe quorum
   acknowledgements within `detect_ticks`.

---

## 5. Log-Coupled 0-RTT Leader Read Leases (`LeaseGuard`) & Deduplication

- **Commit deferral:** A leader in term `T` replicates entries immediately but
  advances `commit_index` only once prior-term read leases are guaranteed expired:
  - *Mode A (`BoundedUncertainty`):* `max_prior_term_ts_latest + lease_delta < now.earliest`
    (over all entries with `term < T`, including `anchor.max_compacted_ts_latest`).
  - *Mode B (`LocalMonotonic`):* every prior-term entry's local timestamp has
    aged past `lease_delta + drift_epsilon` (on `crash_recover`, all recovered
    entries are conservatively stamped with `boot_now.latest`).
  - *Planned handover:* the wait is skipped if the new leader knows that an
    `EndLease` entry is committed and no later term before `T` wrote to the log. The
    old leader sends its commit index just before `TakeoverHandoff`, so that the
    target knows. A leader that proposed `EndLease` steps down after `detect_ticks`
    if no replica takes over. Hosts may propose `EndLease` only when every replica
    runs a version with the next rule; 0.1.4 and earlier can serve a stale inherited
    read after the handover.
- **0-RTT read authorization (`authorize_read`):**
  - Returns `ReadAuth::NoLease` unless `role == Leader`, not halted or removed,
    `persisted.term == staged_term`, `commit_index > 0`, and no `EndLease` was
    proposed in the current term.
  - *Mode A:* requires `commit_ts.earliest + lease_delta >= now.latest`. If
    `commit_term < staged_term`, returns `ReadAuth::LimboBlocked` when `key`
    overlaps `limbo_keys` (entries in `(commit_index, last_prior_term_index]`)
    and `ReadAuth::LocalImmediate { read_index }` otherwise. Returns
    `ReadAuth::NoLease` if the lease was ended by `EndLease`, or if the entry at
    `commit_index` was compacted, because it may have been one.
  - *Mode B:* requires `commit_term == staged_term` and local elapsed time
    `< lease_delta - drift_epsilon` (inherited prior-term reads always return
    `ReadAuth::NoLease`).
  - Any read that waits for apply or limbo resolution must re-check
    `authorize_read` before replying.
- **Bounded client deduplication (`DedupRing`):**
  - Non-zero `(client_id, seq_no)` pairs are tracked in a bounded 64-entry FIFO
    ring (`MAX_DEDUP_ENTRIES = 64`) inside `drain_committed_applies` and flagged
    via `Effect::ApplyCommitted { is_duplicate: true, .. }` when a duplicate
    commits at a strictly higher index while still in the ring.
  - `build_local_snapshot_anchor` reconstructs the exact `DedupRing` as of
    `anchor_index` by replaying `persisted.log.anchor.dedup_ring` over
    `(anchor.index + 1)..=anchor_index`.
  - `crash_recover` initializes `volatile.dedup` and `persisted.dedup` strictly
    from `persisted.log.anchor.dedup_ring` so replaying `(anchor.index + 1)..`
    produces identical duplicate decisions across crashes.

---

## 6. Storage-Fault Tolerance (CTRL), 2-Ring WAL & 5-Copy Superblock

### 6.1 2-Ring Physically Separated WAL (`TwoRingWal`)

- **Write order:** Write hash-chained prepare frame (`PREPARE_PREFIX_SIZE = 152`
  bytes + payload + 4-byte CRC32C; the 140-byte prefix written by 0.1.1 is still
  read) to Ring 1 (`wal_prepares`), write the fixed
  128-byte redundant header (`HEADER_SLOT_SIZE = 128`) to Ring 2 (`wal_headers`),
  then call `sync_both_rings()` which runs `sync_data()` sequentially on Ring 1
  followed by Ring 2. Any sync error poisons the WAL handle until `recover()`.
- **Preallocation & recycling:** `OsFileDevice::open` synchronously pre-zeroes
  newly allocated space in 256 KiB chunks and syncs the parent directory.
  `TwoRingWal::recycle_upto` reclaims slots `<= upto_index` and zeroes evicted
  header slots. If no slot is left, not even a `.faulty` one, the next write starts at
  offset 0. Hosts should size the `wal_prepares` ring with spare room beyond
  normal client payloads for empty control frames (`PREPARE_PREFIX_SIZE + 4`
  bytes each) appended during recovery.
- **Recovery classification (`TwoRingWal::recover`):**
  - *Proven torn tail:* truncated only when `op_max` is certain, the header
    predates the wrap, prepare CRC fails, and the torn count is bounded by
    `max_inflight_writes`.
  - *Corrupt prefix, lost header, or view mismatch (`header.term != prepare.term`):*
    marked `.faulty` (never locally truncated).
  - *Corrupt header* (bad checksum, foreign index, or unreadable): below an entry that another record
    proves, it is a `.faulty` slot. Above the last such entry, it stands for a lost entry if it still
    names its slot (the magic number and the index are intact), if Ring 1 has a frame of that index,
    also one that was replaced, or if part of Ring 1 is unreadable. Every empty slot below it is then
    lost too. Behind a truncation marker that no newer header follows, it never counts. Recovery
    takes any other corrupt header for a leftover and writes a marker over it. It fails if the device
    refuses that write. A corrupt truncation marker directly above the log can look like one lost
    entry.
  - *Fault budget:* one fault per slot. Each entry is stored twice, as a frame and as a header.
    If the disk loses both copies of the newest entry, nothing shows that it was written, and the
    replica does not know that it acknowledged it.
  - *Next write position:* behind the newest intact frame that a header names or that belongs
    to a `.faulty` slot. Compacted frames and frames that a truncation retired do not count.
  - *Overwriting a lost slot's frame:* if a write lands on a frame of a slot with an unknown
    header, the slot is first marked `FLAG_FAULTY_INVALID` in Ring 2, synced and read back. The
    frame can be the only sign that the slot was ever written. If the mark cannot be read, the write
    fails before it touches the frame, and the WAL handle is poisoned.
  - *Dropped appends:* recovery erases every damaged frame of an index above the end of the recovered
    log, up to the last index that fits into the log window. Otherwise a torn append could look like a
    lost entry after the next write or compaction. An acknowledged entry is not lost this way: its
    header is intact if its frame is damaged, so the log does not end below it.
- **CTRL peer repair & `nack_quorum`:**
  - A `.faulty` slot never sends `Present` or `Nack`.
  - A faulty slot is discarded only upon collecting a joint-aware
    `Membership::is_nack_quorum` of explicit non-faulty `Nack` replies with
    `responder_term > min_term`. `min_term` is the highest known term from that slot on,
    or `staged_term` if any of those slots has a lost header, because later slots can be
    stale and do not bound it. A slot is repaired from `Present(entry)` only when local
    known `(term, entry_hash)` matches; halts fail-closed (`SafeHalt`) if
    unrecoverable.
  - A slot whose own header is lost accepts a peer's entry only if the entry's hash
    verifies and the entry is certainly in the log of the leader of
    `persisted.term`: it has that term, or the known slots after it link it by hash
    to an entry that does. That leader's log contains every entry committed before
    its election, so a different entry in the slot cannot have been committed.
    Otherwise the slot waits for a leader `AppendReq` or for a snapshot.
  - The replica asks all voters for its lowest damaged slot in each tick. If a peer has that entry
    but the replica cannot prove it yet, or has compacted it, the replica asks that peer for its
    highest damaged slot too, because the proof runs through the slots above. A repaired slot
    counts as proof once it is durable. The replica acknowledges and commits nothing past a
    slot that is still damaged.
  - The peer that has the lowest entry can have lost the higher one itself. So a replica in the
    role `RecoveringHead` also asks all voters for one more damaged slot in each tick, if there is
    one above the lowest. If one of these has a lost header, it asks about every second time for
    the one that the proof needs first: the highest below the next known entry of
    `persisted.term`, or the highest of all if no such entry is known above. Otherwise it is any
    damaged slot: perhaps no peer has that first one, and a peer that has another one can be gone
    later. In other roles the replica asks only the two questions above.
  - A peer that has compacted the slot answers `Compacted`. If it has not heard from a leader
    for `detect_ticks`, it also offers its snapshot, at most once per `detect_ticks` to each
    replica. The offer is an `InstallSnapshot` with term 0, which versions before 0.1.7 refuse
    as outdated. A leader sends its snapshot as before.
  - The damaged replica takes an offer that contains a damaged slot, comes from a voter and
    names this replica as a member, unless it has a leader itself. The offer changes neither
    its leader nor its election timer, unless the snapshot is of a newer term than the replica
    knows: then it stores that term first. What a snapshot contains is committed. Entries above it
    that do not follow it, or that are older than its term, can never commit, so they go. If a
    lost slot is in the log, the entries above the snapshot can hide that a newer entry was
    lost. Then the replica takes the offer only in these cases: nothing is above the snapshot; the
    snapshot is of a newer term than `persisted.term`; its own entry at the end of the snapshot is
    intact, has no lost slot below it and is a different one; or the entries above follow the
    snapshot, and either no lost slot is at or below its end, or these entries prove that the leader
    of `persisted.term` had its last entry. It never takes an offer that would drop an entry that it
    knows to be committed.
  - The damaged replica does not answer an offer. The answer would carry its term, and a replica
    that learns of a newer term can no longer prove what its own lost slots held. Versions before
    0.1.7 do answer, with their own term. For the same reason, `UnanimeReplica` hands an `AppendResp`
    only to a leader, and a `VoteResp` only to a candidate or a leader. A host that drives
    `unanime-kernel` itself has to do the same.
  - If the damaged replica has applied all that a snapshot contains, it asks its own host for a
    snapshot at its applied index instead, if none is on its way yet. This holds for an offer and for
    a snapshot of the leader.
  - If the damaged entry is still in memory, `take_ready` returns its write again at once, so no
    peer is needed. Until the host confirms that write, the replica still asks its peers. A repair
    whose write is on its way stays when a new term starts, also if this replica starts it.
  - Weaker evidence is not enough. The next slot alone may be left over from an
    overwritten log if a disk lost a write, and delayed replies from several peers can
    describe an entry that was replaced.
  - *Limit:* if a damaged replica holds no entry of its persisted term, for example because
    the last elected leader wrote none, it can prove nothing. If too few undamaged replicas
    remain to elect a leader, the group then stays stopped. Leaders should call
    `propose_noop` when they are elected.
  - *Limit:* the same holds if another replica replaced the lost entries in a newer term that the
    damaged replica has not stored, and that replica cannot be repaired either.
  - *Limit:* an offer repairs only slots that the snapshot contains. If the damaged entry is above
    the end of the snapshot and the third replica is gone, nobody can send it, and the group stays
    stopped.

### 6.2 5-Copy Redundant Superblock (`SuperblockStore`)

- 5 physically distinct 4 KiB sectors (`SUPERBLOCK_COPIES = 5`,
  `SUPERBLOCK_TOTAL_BYTES = 20 KiB`, `SUPERBLOCK_RECORD_BYTES = 1724` including
  the 1,540-byte `SnapshotAnchor.dedup_ring`, leaving 2,372 bytes spare per
  sector).
- `copy: u16` is excluded from CRC32C so misdirected reads deduplicate cleanly.
- Serial write 0→4 with per-copy `sync_data()` and serial read-back requires
  `SUPERBLOCK_WRITE_QUORUM = 4` verified copies (`4/5`).
- `SuperblockStore::open` requires `SUPERBLOCK_OPEN_QUORUM = 2` matching copies
  (`4 + 2 > 5`), checks monotonic `sequence` + `parent_hash` for
  `SuperblockFork` / `SuperblockParentMismatch`, and automatically repairs the
  winning record to at least `SUPERBLOCK_OPEN_REPAIR_QUORUM = 3` durable copies
  before returning. Tolerates 1 permanently dead (`EIO`) sector without bricking.
- A 52-byte checksummed commit hint may follow the record, at byte 1724 of each
  sector. It is outside the record's hash and CRC, so 0.1.4 opens the file, ignores
  the hint, and erases it with its next write.

---

## 7. Joint Consensus, Learners & Snapshot Continuity

- **Mandatory Joint Consensus:** Voter replacement runs `None -> Learner`
  catch-up → `EnterJoint(C_old,new)` → `LeaveJoint(C_new)` → `Learner -> None`.
  Direct `Voter -> None` removal is rejected (`ProposeError::InvalidMembership`),
  and on a compacted leader (`anchor.index > 0`), adding a brand-new voter
  requires adding it as a learner and refreshing the snapshot anchor first.
- **Starting a joining replica:** Its initial membership must name it as a learner. A
  replica that its own membership does not name takes itself for a removed one.
- **Joining voters:** If a later entry adds a voter that the leader's snapshot does not
  name, the leader names it as a learner in the snapshot that it sends. The leader tells
  a joining voter the commit index once the voter has stored the entry that adds it. Until
  that entry commits, the voter does not follow the commit index past an older change
  that left it out. It would take itself for removed if a new leader replaced the entry.
  It cannot compact past that change either, so if its log is full, the leader sends it the
  snapshot.
- **Leaving voters:** A voter that the last entry removes can still campaign and lead
  until that entry commits. It does not count its own vote or its own copy. A later change
  in its log proves that the entry has committed.
- **Config admission guard (`handle_propose_reconfig`):** requires
  `role == Leader`, `term(commit_index) == staged_term`, no prior uncommitted
  config change, and `current_lsu >= max_lsu` when `LivenessProvider::ENABLED`.
- **Append-time activation & `AutoLeave`:** Membership entries take effect on
  append and roll back on log truncation; `LeaveJoint` is emitted automatically
  once `EnterJoint` commits and is exempt from `max_uncommitted_bytes` and normal
  56-slot client backpressure.
- **Removal notice:** A removed replica is no longer a member, so the leader keeps
  sending it the removal and that commit index on every tick, or the snapshot if the
  removal is compacted. An acknowledgement does not end this, because the replica can
  store the entry before it knows that the entry is committed. The replica can also hold an
  older, uncommitted change that adds it again. So the leader also sends the entries after
  the removal, one at a time, until one of them replaces that change, and raises the commit
  index to the last entry that the replica is known to hold. The replica can have heard of a
  commit index after the removal before. If the replica is behind the leader's snapshot and
  that does not contain the removal, the leader asks its host for one at its applied index.
  A replica that applied its removal closes its `RemovalLatch` and sends nothing. A new
  leader finds committed removals in its log and continues. It cannot do that for a removal
  that was compacted before it became leader. The notice ends when the id is a member again,
  so add an id back before you start a new replica for it.
- **Snapshot install (`NetMsg::InstallSnapshot`):**
  1. Steps down to `Role::Follower` if `msg.term >= staged_term` (rejecting
     lower-term snapshots; term 0 is an offer from a replica that does not lead, see 6.1).
     Accepts removal snapshots omitting `self` so a departed replica can close its sticky
     `RemovalLatch`. Never stages a snapshot that is older than the applied state: that would
     undo entries that `take_ready` does not return again.
  2. Preserves local entries strictly above `snap.index` iff
     `LogWindow::snapshot_compatible_with_suffix` holds; otherwise discards the
     incompatible tail when the snapshot arrives, and surfaces
     `ReadyWork::truncate_wal_suffix_above` with the snapshot in `unanime-core`.
  3. Ordering: host persists `HardState` before (or atomically with) the
     snapshot anchor in `SuperblockStore`, truncates the WAL suffix before it stores
     the anchor, restores application state, confirms
     `PersistAckKind::Snapshot`, and recycles WAL `idx <= snap.index`.
  4. Hash-chain continuity: entry `snap.index + 1` must satisfy
     `parent_hash == snap.entry_hash`.

---

## 8. Slow-Follower Flow Control, `LivenessProvider` & Fail-Slow Canary

1. **Per-peer `Inflights`:** Dual `(max_inflight_msgs, max_inflight_bytes)`
   limits per follower.
2. **Quorum-paced `max_uncommitted_bytes`:** Drains on quorum commit so a slow
   third replica does not stall foreground writes.
3. **Bounded leader RAM:** Hosts may evict committed payloads via
   `UnanimeReplica::evict_committed_payloads`; catch-up reads missing bodies
   from `TwoRingWal::read_payload` via `ReadyWork::missing_payload_fetches`.
4. **Dual-lane queues (`DualLanePeerRouter`):** Isolates priority `Lane::Control`
   traffic from bulk `Lane::Data`; saturated per-peer data queues drop
   non-blockingly and report `EnqueueOutcome::DroppedSlowPeer`.
5. **Pluggable `LivenessProvider`:** `NoopLiveness` (`ENABLED = false`) compiles
   to zero overhead; `StoreLivenessFabric` (`ENABLED = true`) computes quorum
   `LSU = max_{quorum Q} min_{p in Q} support_until[p]` for consecutive-reconfig
   fencing (`lsu_blocks_reconfig`).
6. **Safety-orthogonal fail-slow canary (`FailSlowCanary`):**
   - Followers exchange `WirePayload::ShadowProbe` / `ShadowProbeAck` measuring
     peer RTT plus local scratch `fdatasync` latency across `10 × 50 ms`
     trailing buckets, comparing recent 90th-percentile latencies.
   - When sustained slowdown or severe stall persists and the quorum-liveness
     guard passes (peer heard within timeout and follower lag within bound),
     `UnanimeReplica::tick` raises `Input::TriggerCanaryRotation` (a
     stickiness-bypassing Pre-Vote) and enters exponential cooldown
     (`10s -> 20s -> 40s -> 60s`). Cooperative 1-message `TakeoverHandoff` is
     triggered explicitly via `UnanimeReplica::request_takeover`.

---

## 9. Formal Specifications & Proofs

- `specs/tla/UnanimeBase.tla`: Bounded TLA+ model of `PersistAck`, parallel
  forward-before-sync, disjoint terms, LeaseGuard + limbo, and CTRL repair
  (5 conjoined invariants in `Safety`, plus negative controls NC1–NC4, NC6).
- `specs/tla/UnanimeReconfig.tla`: Bounded TLA+ model of Joint Consensus and
  the `LSU == max_lsu` reconfiguration guard (plus negative controls NC5, NC7).
- `specs/tla-trace/UnanimeTrace.tla`: Trace validation over NDJSON traces
  emitted by `cargo run -p unanime-sim --example export_trace`.
- `specs/warpspec/`, `specs/veil/`, `specs/smt/`: Additional fixed-channel TLA+,
  Veil 2.0, and SMT-LIB2 (`QF_LIA`) safety models.
- `proofs/lean/Proofs.lean`: Unbounded Lean 4 theorems over the Aeneas
  extraction (`proofs/lean/extracted/Out.lean`) of `unanime-kernel` proving
  `next_owned_term` disjointness/monotonicity, `Membership::is_quorum` joint
  intersection, and `authorize_read` lease fences.
