# Changelog

All notable changes to Unanime are documented in this file.

## [0.1.7] - 2027-01-01

### Fixed
- **A replica that has compacted an entry can now repair it without a leader.** Only a leader sent
  its snapshot. If the group needed the vote of the damaged replica to elect one, it stopped for
  good although a snapshot held the entry. A replica that hears of no leader now offers its
  snapshot to a damaged one. Snapshot data can therefore come from a replica that does not lead: a
  host that fetches it separately must ask the sender of the `InstallSnapshot` message. A replica
  that has already applied the damaged entry asks its own host for a snapshot instead, also while it
  does not lead: see `ReadyWork::persist_snapshots` for how to tell the two apart.
- **Replicas that lost different headers in a circle now repair each other.** What a lost header
  described is proven through the slots above it. A replica asked only one peer for the slot that it
  needs for this: the one that still had the lower entry. If that peer had lost the same slot, nobody
  asked the third replica, and the group stopped for good although it still held every entry. The
  replica now asks all voters too, and while it recovers, every damaged slot gets its turn.
- **A snapshot of the leader no longer undoes what a replica has applied.** A replica that found a
  damaged entry could get a snapshot from the leader that was older than the state of its own host.
  The host went back to the older state, and `take_ready` did not return the entries in between
  again. The replica now asks its own host for a snapshot.
- **A damaged entry that is still in memory is written again at once.** The replica asked its peers
  for it. If none could answer, it did not vote, although it still had the entry.
- **A repair survives a new term.** If a new term started while the host still wrote a repair, the
  replica forgot it and needed its peers again, although the copy on its disk was good. This also
  holds if the replica starts the new term itself.
- **A late answer no longer changes the term of a replica.** A replica took over a newer term from an
  answer that it was not waiting for any more, for example a late vote. If it had lost a header, it
  could then no longer prove what the slot had held, because it had no entry of that term. With
  another replica down, the group could stop.
- **A new entry is no longer taken for damaged** if the host skips the write of an older repair in its
  slot while the new entry waits for its term. The leader had to send it again.
- **The WAL no longer reports that it is full because a damaged entry turned out intact.** After a
  snapshot replaced all intact entries, it wrote from the start of the ring again. If a damaged entry
  above the snapshot turned out intact after a restart, the next writes ran into it, and
  `append_and_sync` returned `WalCapacityExceeded` until the host compacted that entry.
- **A corrupt header that belongs to no entry no longer counts as up to 64 lost entries.** WAL
  recovery took a bad header in an unused slot for the header of a lost entry, and every empty slot
  between the log and it for lost too. The replica did not vote until its peers denied each of these
  entries, so with another replica down the group could stop. A bad header of a compacted entry had
  the same effect if the host stopped between storing the snapshot and `recycle_upto`. Such a header
  still counts if a part of the frame ring cannot be read, or if the damage makes it name the next
  entry of its slot. A corrupt truncation marker directly above the log can still count as one lost
  entry. In return, recovery no longer notices a lost entry
  if its header and its frame are both so damaged that neither names it.
- **A power loss during an append no longer looks like a lost entry** if the replica had just dropped a
  damaged entry, or had compacted an entry that it repaired last. The same could happen one restart
  later, if the replica stored a snapshot of its whole log in between, or if the append was the second
  one of a batch.

The wire format is unchanged, and replicas of 0.1.6 and 0.1.7 work in one group. Versions before
0.1.7 refuse the offered snapshots, so a damaged replica profits only once it and the replica with
the snapshot run 0.1.7. Do not leave a group mixed for long: with two damaged replicas and the third
one down, a mixed group can in rare cases stop where a group of only one version goes on.

**If you upgrade from 0.1.4 or older, do it while the replica has no damaged slot.** When the frame
ring is nearly full, a repair in these versions can overwrite the last readable trace of another
damaged entry. 0.1.5 and 0.1.6 still see from a corrupt header that an entry is missing there, and
0.1.7 does not. A replica that has damaged slots should run 0.1.6 until its repairs are done.

## [0.1.6] - 2026-12-31

### Fixed
- **A group recovers when a replica loses several WAL headers.** A replica asked its peers
  only for its lowest damaged slot. What a lost header described is proven through the slots
  above it, so a second lost slot there blocked the repair for good. The replica now also asks
  for its highest damaged slot, and uses a repaired slot as proof while a lower one is still
  damaged. In 24,000 random groups that restart with lost headers, every group whose logs
  still show what was lost now goes on, if each damaged replica has an entry of its last term.
  Leaders still need to call `propose_noop` after each election. A group can still stop if the
  only good replica has compacted the lost entry: see section 4 of `docs/correctness-spec.md`.
- **A repair is asked for again if the host skipped its confirmation.** A host may confirm a
  batch of WAL writes with the last one. If the batch held a repair of a lower damaged slot,
  the replica took that repair for running until its next restart and could not vote.
- **A write counts after the repair of an older entry.** If the host confirmed a write while an
  older entry was damaged, a leader never counted that write. With another replica down, the
  group then committed nothing until the next write or a new leader.
- **An entry that is damaged before it counts is written again.** `report_local_corruption`
  ignored an entry whose write was not confirmed yet, or did not count yet because an older one
  was damaged. The replica then counted the damaged entry once a later write was confirmed. It
  now hands out the write of that entry again, and counts no later entry before it.
- **Damage to an entry no longer blocks the one that replaces it.** If the host reported an entry
  as damaged while its replacement still had to be written, the replica also took the replacement
  for damaged. It then ignored that write and could not vote until its next restart.
- **Damage to an old entry no longer drops newer writes.** Entries of a new term wait until the host
  has stored that term. If the host reported an older entry as damaged in the meantime, the replica
  forgot these writes but kept the entries. After the repair, the next write could count such an
  entry although it was never written. The replica then acknowledged an entry it did not have.
- **A late confirmation no longer counts a damaged repair.** The host could report an entry as
  damaged, store its repair, find that copy damaged too, and only then confirm the repair. The
  replica then counted the entry as intact.
- **An entry counts only if every entry below it is confirmed.** The kernel counts all entries up
  to a confirmed write. The driver now checks first that the host has confirmed a write for each of
  them.
- **Repairs that are confirmed together all count.** The replica took all but the last for lost and
  needed its peers again.
- **A replica no longer halts while a repair is on its way.** If its peers reported the entry as
  missing or damaged in the meantime, it stopped although it had the entry again.
- **An intact entry behind a repaired one is no longer forgotten** when a new leader sends its first
  entry before the repair is stored.
- **A repair is no longer lost while many writes wait.** If 16 writes already waited for a new term
  to be stored, a repair of an older entry was dropped, and later answers could not repeat it.
- **More removed replicas hear of their removal.** A replica did not learn of it if it was
  added and removed after the last snapshot of the leader, or if it still held an older,
  uncommitted change that adds it again. For this, a leader can now ask its host for a snapshot
  through `persist_snapshots` when it removes a replica, not only when it adds one.
- **`request_takeover` no longer deposes a leader for nothing.** The leader compared only
  indexes, so it could hand over to a replica with older entries, which then lost the election.
  The target must now hold every entry of the leader. Without `propose_end_lease`, the request
  is still a single attempt, so ask again if the target was behind.
- **A handover waits for an older lease.** A leader that still had to wait for the lease of
  the leader before it could step down before its `EndLease` entry was able to commit.
- `WalRecoveryReport::next_prepare_offset` is the offset of the next write. It could be up to
  151 bytes too low.
- The `background_compaction` example no longer panics if the replica cannot build a snapshot
  anchor.

## [0.1.5] - 2026-12-30

### Added
- **Commit hints (`unanime-core`, `unanime-storage`).**
  `UnanimeReplica::enable_commit_hints`, `commit_hint`, `commit_hint_due` and
  `commit_hint_persisted`, with `SuperblockStore::commit_hint` and
  `commit_update_with_hint`. They let a restarted replica apply and compact its log
  without a leader. Hosts must opt in; see the fix below.
- `UnanimeReplica::propose_end_lease` starts a planned handover. Call `request_takeover`
  right after it: the driver sends the takeover when the `EndLease` entry has committed and
  the target has it, and repeats it on every tick.
- `unanime_kernel::begin_wal_write` and `forget_wal_write`, for hosts that call
  `unanime_kernel::step` themselves.
- The `background_compaction` example stores checkpoints and the superblock on a second
  thread, so that writes do not wait for a compaction, and compares the two ways.

### Fixed
- **Repeated restarts no longer fill the log window.** Every new leader needs one
  log slot before it can commit older entries. After eight restarts without a
  compaction, no leader could commit or compact again. Hosts that turn on commit
  hints are protected; hosts that do not keep the old behavior.
- **A group recovers when several replicas lose different WAL headers.** A slot with
  a lost header could be repaired only by a leader, and no leader could be elected
  while two of three replicas had such a slot. A replica now also accepts the entry
  from a peer if its own log proves that the leader of its current term had it. This
  needs an entry from that term. If the last elected leader wrote nothing, the group
  still stops, so call `propose_noop` after each election.
- **Writes after a restart no longer land on newer entries.** If the newest WAL headers
  were lost, recovery continued writing behind the newest header it could read. That
  could overwrite the only remaining record of an acknowledged entry, or fail every
  write with `WalCapacityExceeded`. It now also continues behind the newest entries of
  damaged slots.
- **A repair no longer hides another damaged slot.** The write could overwrite the only
  trace of a second slot with a lost header. After the next restart the replica had
  forgotten that entry, and the group could commit another one in its place. The WAL
  now marks such a slot on disk first, with the marker that 0.1.4 already reads.
- **A slot with a lost header is no longer dropped too early.** Peers that do not have
  the entry must be in a later term than this replica. The bound used to come from the
  next slot, which can be stale, so a committed entry could be dropped.
- **Planned handovers skip the lease wait for every pair of replicas.** The check
  compared consecutive term numbers, but each replica owns every seventh term, so
  most handovers waited for the full lease. The old leader now also tells its successor
  that the `EndLease` entry committed before it hands over.
- **A handover that nobody takes over no longer blocks the group.** The old leader
  refused reads and writes forever. It now steps down after `detect_ticks`.
- **The first lease after a start is no longer 1 ms too long.** `MonotonicClock` stood still
  in its first millisecond. A leader elected in that time could serve reads slightly longer
  than `lease_delta` allows, if `drift_epsilon` was smaller than that.
- **An older `EndLease` no longer hides a newer one.** A leader with a slow disk can apply an
  old `EndLease` entry after the group has committed its own. It then forgot that its own had
  committed and did not hand over.
- **No inherited reads after a compacted `EndLease`.** With bounded clocks, a new
  leader that had compacted or received the `EndLease` entry in a snapshot could
  still serve reads from the ended lease, while its successor skipped the wait.
- **An `EndLease` entry never names a single key (`unanime-kernel`).** A caller of the
  kernel API could propose one with a key hint. The next leader then protected only
  that key and could serve a stale read of another. The kernel now ignores the hint.
  `propose_end_lease` was not affected.
- **Journals written by 0.1.1 are readable again (`unanime-storage`).** 0.1.2 grew
  the prepare prefix from 140 to 152 bytes without changing its magic, so 0.1.2,
  0.1.3 and 0.1.4 read every uncompacted 0.1.1 entry as corrupt. Restarting all
  replicas at once on those versions halted the group with
  `CtrlUnrecoverableCorruption`. Recovery now reads both layouts.
- **A replaced entry no longer comes back during a WAL write.** The replica counted on the
  old entries until the host acknowledged the write that replaced them. If the term
  changed in that time, or a snapshot was acknowledged, it took entries for durable that
  the disk had already lost, and a restart could lose a committed entry. The replica now
  drops them when the host takes the write. An acknowledgement also no longer counts if a
  later write that the host has yet to run removes or replaces the entry again. Hosts of
  0.1.4 and earlier must acknowledge each WAL write before they give the replica any other
  input.
- **Entries are no longer applied again on top of a snapshot that contains them.** If a
  heartbeat arrived or an election started while the host was installing a received
  snapshot, `take_ready` could return entries that the snapshot already contains. It could
  also return entries after the snapshot in the same batch, and installing the snapshot
  then undid them. They now come with the next batch.
- **A group no longer stops for good if it compacts while voters are being added.** The
  leader does not send a snapshot to a voter that the snapshot does not name. If the
  leader compacted right after a change that adds voters directly, for example from one
  replica to three, the new voters could get neither the log nor a snapshot. The leader
  now names the voter as a learner in the snapshot that it sends. This also helps a group
  that has already stopped. Adding the replicas as learners first was not affected.
- **A joining voter no longer stops the group when its log is full.** The leader did not
  tell it the commit index until the change was committed. It could then not compact, nor
  store the entry that commits the change. It now learns the commit index once it has
  stored the change. It does not follow it past an older change that left it out, because it
  would take itself for removed if a new leader replaced the change that adds it. If its log
  is still full, the leader sends it the snapshot.
- **A voter that is being removed can lead until its removal commits.** If the entry that
  ends a change had reached only voters that leave, and their leader failed, nobody could
  be elected. The others lacked that entry, and those that had it did not campaign.
- **Replies no longer get stuck behind writes that never finish.** A follower keeps at most
  16 replies that wait for a WAL write. Writes that a snapshot replaced, or that the host
  dropped, kept their places, so the follower could confirm new entries only on heartbeats
  until the next term.
- **A received snapshot removes old WAL entries that do not follow it.** After a crash they
  could look like damaged entries. The replica could then not vote until a leader repaired
  them, and with another replica down the group stopped. `take_ready` now returns the
  truncation together with the snapshot. Hosts must run `truncate_wal_suffix_above` before
  they store the snapshot. One case is left: the WAL is full, a new leader takes over after
  the host has taken the snapshot, and the host crashes right after it stored the snapshot.
- **A slow vote write no longer deposes a healthy leader.** A candidate whose own vote was
  not on disk yet could give up and start over. Its vote requests still went out once the
  write finished, and the group lost its leader for nothing.
- **A stale entry no longer hides damaged slots above it.** If a slot lost its header and
  an old entry was left behind it, the next entry from the leader removed every slot
  above, including slots that could hold acknowledged entries. Those slots now stay
  damaged until the leader or a peer repairs them.
- **WAL recovery no longer ends the log too early.** After a lost header write, recovery
  could stop at an old header or an old truncation marker and forget intact, acknowledged
  entries behind it. It now compares the write order recorded in both rings, and reports
  what it cannot rebuild as damaged. With at most one fault per slot, it no longer forgets
  an acknowledged entry.
- **The WAL no longer overlooks a frame.** An old frame whose checksum ends with the first
  bytes of the frame magic still looks intact when a new frame starts in those bytes.
  Recovery then skipped the new frame and could forget its entry if its header was lost
  too, and `truncate_suffix_above` could fail. Erasing an old frame also leaves the bytes
  alone that it can share with an intact one.
- **The mark for a damaged slot no longer replaces a newer header.** The mark could make the
  slot look older than a truncation, and a replaced entry could come back.
- **An interrupted batch of repairs no longer erases later entries.** If the disk lost the
  mark for a damaged slot and power failed before the repair was stored, recovery took the
  intact entries above that slot for an unfinished append.
- **Writes staged before one sync now see each other.** When a host staged an entry a second
  time, or went back to an older one, the WAL compared it with the entries on disk instead
  of the staged ones. It could remove newer staged entries or keep stale ones.
- **Recovery cleans up after a power loss in the middle of a write.** It finishes an
  interrupted truncation and erases appends that never finished. Before, their remains
  could return after later writes and show up as damaged slots. A torn write that
  replaces entries can still leave a damaged slot, which a peer repairs.
- **A removed replica learns that it was removed (`unanime-kernel`).** The leader stopped
  sending the notice once the replica had stored the removal, even if the replica did not
  know yet that the removal was committed. A new leader never sent it at all. After a slow
  write, a short network outage or a leader change, the replica could keep running with its
  `RemovalLatch` open. The leader now repeats the notice for as long as it leads, and a new
  leader continues. One case is left: if the removal is compacted and the leader then
  changes before the replica hears of it, stop that replica yourself.

### Changed
- `UnanimeReplica::applied_index` counts an entry only once `take_ready` has returned it. It
  used to count entries that were still queued. Compaction refuses those entries too.
- Hosts that call `unanime_kernel::step` themselves must call the new `begin_wal_write`
  before they start the write of a `PersistWalEntry` effect. `UnanimeReplica` does this in
  `take_ready`.
- After a write fails with `WalCapacityExceeded`, a host must drop the taken writes that the
  log no longer holds, and store the failed one before any later write. `ReadyWork`
  describes the rules.

### Compatibility
- The WAL format is unchanged from 0.1.4: new entries still use the 152-byte
  prefix.
- Commit hints use spare bytes after the superblock record. 0.1.4 opens such a
  file, ignores the hint and erases it with its next write.
- The wire format is unchanged. A replica on this version repairs lost headers from
  0.1.4 peers; a damaged 0.1.4 replica must be upgraded first.
- Upgrading from 0.1.1 or 0.1.4 works all at once or one replica at a time. A batch that
  0.1.4 wrote keeps one weakness until it is compacted: if the disk stores the truncation
  marker of a slot but loses the header written over it in the same sync, that entry looks
  removed.
- Slots above a lost header now stay in the log and keep their space in the prepare ring
  until they are repaired. A host that frees that space itself before it stores a
  replacing entry must not expect those slots to be gone.
- To use the id of a removed replica again, add it to the group and drop messages that
  still wait for the old replica before you start the new one. Before, the other order
  could work after a leader change. Now the new replica can hear of the old removal and
  stop.
- Call `propose_end_lease` only when every replica runs this version. Older replicas
  can serve a stale read after a handover.
- Returning to 0.1.4 works once every uncompacted entry was written by 0.1.2 or
  later. 0.1.4 cannot read older entries.
- Returning to 0.1.1 after new writes must be done one replica at a time, waiting
  for each to repair from its peers. Returning all replicas at once halts them.

## [0.1.4] - 2026-12-16

### Fixed
- **Consensus kernel defense-in-depth hardening (`unanime-kernel`):**
  - Ignored self-addressed `AppendResp` packets (`from == state.cfg.self_id`)
    inside `handle_net_append_resp`, enforcing Rule P2 self-match protection and
    higher-term loopback rejection inside the kernel itself and removing the
    `from != self_id` precondition from `VerifiedKernelNode::recv_append_resp`
    (closes ReFlex Audit Finding #2).
  - Updated `find_persisted_divergence` to compare `hash_of` alongside `term_of`
    (`opt_u128_eq`) and updated `sync_persisted_log_to_wal` to check
    `pers_log.push_new` errors via explicit `match` rather than discarding the
    `Result` (closes ReFlex Audit Finding #5).
  - Replaced all raw `usize` offset casts in `LogWindow` (`log_window.rs`) and
    `follower_headroom_blocks_append` (`machine.rs`) with `u64` bounds checks
    prior to casting, eliminating 32-bit `usize` index truncation and removing
    all 39 `usize::MAX` Verus preconditions across `unanime-kernel` (closes
    ReFlex Audit Finding #1).

### Changed
- **Formal verification & regression coverage:**
  - Re-verified full-crate `unanime-kernel` `0.1.4` under ReFlex / Verus
    `0.2026.12.13` (`verify-wudq9qc77cwbev1n`: `599/599` verified, `0` errors,
    `rlimit: 20`, clean-room `vir-audit.json` clean, byte-exact `bundle_sha256`
    `ae3d0f26f86afa7d9f8052b230540e08a0a61fde157edd4fd0bd592a077423ec`).
  - Re-extracted Aeneas Lean 4 output (`proofs/lean/extracted/Out.lean`,
    `verify-jqaf0v2nia4norr0`, 3 standard axioms, 0 warnings) and replayed
    `proofs/lean/Proofs.lean` across all 6 paranoid Lean kernels
    (`verify-svsflun7lc2kalfz`).
  - Added 3 targeted kernel regression tests in
    `crates/unanime-sim/tests/kernel_regressions.rs` and updated
    `crates/unanime-kernel/audit-surface.md` and
    `crates/unanime-kernel/host-contract.md`.

## [0.1.3] - 2026-12-16

### Added
- **Unbounded ReFlex / Verus formal refinement proof for `unanime-kernel`:**
  - Verified the Wave 1 core Raft consensus and deferred-persistence slice of
    `crates/unanime-kernel` (`types.rs`, `messages.rs`, `log_window.rs`, and
    `machine.rs`) in-place under `#[cfg(verus_keep_ghost)]` with zero runtime
    logic changes and zero new dependencies.
  - Added abstract distributed protocol specification and unbounded safety proofs
    in `crates/unanime-kernel/src/reflex_spec.rs` proving Election Safety, Log
    Matching, State Machine Safety, Leader Completeness, Deferred-Persistence
    Safety (Rules P1–P2), and LeaseGuard Read Safety (`theorem_spec_safety`).
  - Added ReFlex ghost-log refinement bridge in
    `crates/unanime-kernel/src/reflex_bridge.rs` (`VerifiedKernelNode`,
    `PersistBook` guarded resource, single-constructor `GLog::fresh`, exact
    `accept_wire_recv` / `emit_wire_sends` `IoRec::cross` wrappers, all 11 Wave 1
    entry points, `theorem_exec_unanime`, and `theorem_crash_unanime` with
    `!at_close()`).
  - Added `crates/unanime-kernel/audit-surface.md` (recording the clean-room
    `vir-audit.json` audit, all 5 negative-control mutant verifications, and 5
    code audit findings) and `crates/unanime-kernel/host-contract.md` (mapping
    host premises `H1`–`H10` to Simulacro, Kani, Aeneas, Loom, and fuzz owners),
    included in the published `unanime-kernel` crate tarball.
  - Verified full-crate `unanime-kernel` `0.1.3` with Verus `0.2026.12.13`
    (`verify-wgzq8g89qk8w51pp`: `598/598` verified, `0` errors, `rlimit: 20`,
    clean-room `vir-audit.json` clean, `5/5` `--expect violation` negative
    controls confirmed).

## [0.1.2] - 2026-12-15

### Fixed
- **Consensus kernel (`unanime-kernel`):**
  - Tracked `CtrlQueryState::min_term` across both `persisted.log` and `vol_log`,
    clearing stale NACK peers when the term floor rises, refused advancing or
    acking `PersistAckKind::Wal` past a `.faulty` predecessor, and dropped queued
    `AppendResp(success: true)` and pending WAL writes above newly corrupted slots.
  - Prevented duplicate deferred `AppendReq` frames from setting
    `truncate_suffix = true` below `vol_log.last_index()` and coalesced duplicate
    deferred WAL writes.
  - Bounded out-of-order WAL ack divergence scans, dropped dependent
    `pending_sends` when cancelling deferred WAL writes, and dropped queued
    `VoteReq`/`VoteResp` upon entering `RecoveringHead`.
  - Blocked Mode A inherited reads across committed `EndLease`, preserved Mode B
    `anchor_local_ts` across live local compaction (cleared on reboot), and
    hardened election voter/term-exhaustion/removal-latch guards.
- **Crash-atomic storage (`unanime-storage`):**
  - Enforced Ring 2 `FLAG_TRUNCATED` tombstone sync before Ring 1 zeroing in
    `TwoRingWal::truncate_suffix_above`.
  - Pre-validated batch and staged allocations against live and intra-batch slots,
    synced Ring 1 (`wal_prepares`) strictly before writing/syncing Ring 2
    (`wal_headers`) in both `append_batch_and_sync_with_truncate` and
    `stage_append*`/`stage_repair` + `sync_both_rings`, and committed slot state
    only after both syncs succeed.
  - Persisted conflict stamps in Ring 1 (`PREPARE_PREFIX_SIZE = 152`) so recovery
    heals `FLAG_CONFLICT_TRUNCATE_ABOVE`, fixed `recover()` header-fence reset,
    index-scoped `tail_header_fence`, tagged `live_intervals` eviction, and
    multi-slot running `active_conflict_fence` propagation.
  - Made `SuperblockStore::open` Phase 4 repair preserve `>= 2` distinct
    `stored_copy` tags across every intermediate crash point and rejected
    `sequence == u64::MAX` rollover in `commit_update`.
  - Fixed `mark_header_faulty` write stamps/terms, `read_payload` cross-ring
    header checks, `OsFileDevice::open_or_create` parent-directory sync and
    oversized-file rejection, and checked offset arithmetic.
- **Wire codec and replica driver (`unanime-net`, `unanime-core`):**
  - Rejected non-canonical boolean tags (`> 1`), added bounds-checked
    `try_encode_envelope` (used by `tcp::write_frame`), and fixed
    `DualLanePeerRouter` empty-data-queue soft-byte exemption.
  - Pruned superseded pre-snapshot `ReadyWork::applies` on
    `PersistAckKind::Snapshot` and documented mandatory applies-before-snapshots
    batch ordering (caught by Simulacro KVM DST on `broad.app-broad.g3`).
  - Fenced `UnanimeReplica::authorize_read` on external `RemovalLatch::close()`,
    prevented rejected proposals from evicting existing durable payloads, pruned
    unreferenced `hot_payloads`, gated `last_leader_commit` and reordered
    `ShadowProbeAck`, bounded per-bucket canary samples, validated canary config
    bounds (`ConfigError::InvalidCanaryConfig`), and dropped self-addressed frames.

### Added
- `try_encode_envelope` in `unanime-net` and `ConfigError::InvalidCanaryConfig`
  in `unanime-core`.
- Colocated `@cc` code contracts (`CONTRACTS` + 13 item contracts) and full
  Stages 0–6 verification specification (`docs/correctness-spec.md`), plus
  re-extracted Aeneas Lean 4 proofs (`proofs/lean/extracted/Out.lean`) verified
  by all 6 paranoid kernels.

## [0.1.1] - 2026-12-14

### Fixed
- **Checkpoint client deduplication accuracy:** `build_local_snapshot_anchor` now
  replays `persisted.log.anchor.dedup_ring` over `(anchor.index + 1)..=anchor_index`
  instead of reading the live volatile ring, preventing newer writes from evicting
  older deduplication entries before checkpoint replay.
- **Crash-recovery deduplication initialization:** `crash_recover` now initializes
  deduplication state strictly from `persisted.log.anchor.dedup_ring` so post-anchor
  records cannot evict anchored requests before WAL replay.
- **Full log-window restart deadlock:** Reserved `LOG_WINDOW_CONTROL_HEADROOM = 8`
  slots of the 64-entry `LogWindow` for control entries and current-term commit
  barriers (enforced symmetrically on leaders and followers), added
  `UnanimeReplica::propose_noop`, and enforced checked log-index increments.
- **Packaging and metadata:** Anchored `include` globs in root `Cargo.toml` so
  `specs/tla/README.md` is excluded from the published `unanime` tarball, added
  `repository` metadata across all publishable crates, and enabled `missing_docs`
  across the workspace.

### Added
- `LOG_WINDOW_CONTROL_HEADROOM` constant in `unanime-kernel` and
  `UnanimeReplica::propose_noop` in `unanime-core`.
- `Display` and `core::error::Error` implementations for `ProposeError`.
- Full test suites, TLA+/Veil/SMT specifications, Kani harnesses, and refreshed
  Lean 4 / Aeneas proofs in the repository.
- GitHub Actions CI workflow (`.github/workflows/ci.yml`).

## [0.1.0] - 2026-12-14

- Initial release of `unanime`, `unanime-kernel`, `unanime-storage`,
  `unanime-net`, and `unanime-core`.
