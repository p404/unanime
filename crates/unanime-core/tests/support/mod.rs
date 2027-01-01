//! A three-replica group over real WAL and superblock bytes, stepped tick by tick.

#![allow(dead_code)]

use std::collections::{BTreeMap, VecDeque};

use unanime_core::{NoopLiveness, UnanimeReplica};
use unanime_kernel::{
    ClockInterval, ClockMode, EntryMeta, KernelConfig, NodeId, NodeSet, PersistAckKind, PersistId,
    PersistedState, Role,
};
use unanime_net::{DEFAULT_MAX_BODY_BYTES, LaneLimits, decode_envelope, encode_envelope};
use unanime_storage::{
    BlockDevice, FaultyMemDevice, HEADER_SLOT_SIZE, SUPERBLOCK_TOTAL_BYTES, SuperblockRecord,
    SuperblockStore, TwoRingWal, WalHeaderSlot,
};

/// Lease length in ticks. A leader that must wait out an old lease needs at least this long.
pub const LEASE_TICKS: u64 = 200;
const PREPARE_BYTES: usize = 256 * 1024;

pub fn at(t: u64) -> ClockInterval {
    ClockInterval::bounded(t - 1, t + 1)
}

pub fn voters() -> NodeSet {
    NodeSet::EMPTY.insert(1).insert(2).insert(3)
}

#[derive(Clone)]
pub struct Disk {
    pub superblock: FaultyMemDevice,
    pub prepares: FaultyMemDevice,
    pub headers: FaultyMemDevice,
}

impl Disk {
    pub fn fresh() -> Self {
        Self::with_wal(
            &vec![0; PREPARE_BYTES],
            &vec![0; 64 * HEADER_SLOT_SIZE],
            SuperblockRecord::bootstrap(voters()),
        )
    }

    pub fn with_wal(prepares: &[u8], headers: &[u8], record: SuperblockRecord) -> Self {
        let device = |bytes: &[u8]| {
            let mut dev = FaultyMemDevice::new(bytes.len());
            dev.write_at(0, bytes).unwrap();
            dev.sync_data().unwrap();
            dev
        };
        let superblock =
            SuperblockStore::format(FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES), record).unwrap();
        Self {
            superblock: superblock.device().clone(),
            prepares: device(prepares),
            headers: device(headers),
        }
    }

    pub fn corrupt_header(&mut self, index: u64) {
        let offset = (index - 1) * HEADER_SLOT_SIZE as u64 + 40;
        let mut byte = [0u8];
        self.headers.read_at(offset, &mut byte).unwrap();
        self.headers.write_at(offset, &[byte[0] ^ 0xFF]).unwrap();
        self.headers.sync_data().unwrap();
    }

    /// Damages the stored payload of `index`, so that only its header is still known.
    pub fn damage_payload(&mut self, index: u64) {
        let mut raw = [0u8; HEADER_SLOT_SIZE];
        let offset = (index - 1) * HEADER_SLOT_SIZE as u64;
        self.headers.read_at(offset, &mut raw).unwrap();
        let header = WalHeaderSlot::decode(&raw).unwrap();
        let last_payload_byte = header.prepare_offset + u64::from(header.prepare_len) - 5;
        let mut byte = [0u8];
        self.prepares.read_at(last_payload_byte, &mut byte).unwrap();
        self.prepares
            .write_at(last_payload_byte, &[byte[0] ^ 0xFF])
            .unwrap();
        self.prepares.sync_data().unwrap();
    }

    pub fn lose_header(&mut self, index: u64, lose_prepare: bool) {
        let offset = (index - 1) * HEADER_SLOT_SIZE as u64;
        let mut raw = [0u8; HEADER_SLOT_SIZE];
        self.headers.read_at(offset, &mut raw).unwrap();
        let header = WalHeaderSlot::decode(&raw).unwrap();
        assert_eq!(header.index, index);
        self.headers
            .write_at(offset, &[0; HEADER_SLOT_SIZE])
            .unwrap();
        self.headers.sync_data().unwrap();
        if lose_prepare {
            let zeros = vec![0; header.prepare_len as usize];
            self.prepares
                .write_at(header.prepare_offset, &zeros)
                .unwrap();
            self.prepares.sync_data().unwrap();
        }
    }
}

pub struct Node {
    pub replica: UnanimeReplica<NoopLiveness>,
    pub superblock: SuperblockStore<FaultyMemDevice>,
    pub wal: TwoRingWal<FaultyMemDevice, FaultyMemDevice>,
    pub faulty_at_boot: Vec<u64>,
    /// Set to false to model a host that is slow to store commit hints.
    pub stores_hints: bool,
    /// Set to true to model a host that is busy: it takes no work.
    pub is_busy: bool,
    /// Entries that the host finds damaged: one after each of the next WAL writes, before it confirms
    /// that write.
    pub damage_after_writes: VecDeque<u64>,
    /// Set to true to model a host that confirms a batch of WAL writes with its last one.
    pub confirms_batches: bool,
    /// Set to true to model a host that confirms WAL writes only when it runs the next ones.
    pub confirms_late: bool,
    pub unconfirmed: Vec<(PersistId, EntryMeta)>,
    /// Set to true to model a host that drops the writes of entries that the log no longer holds.
    pub drops_old_writes: bool,
    /// Set to true to model a slow disk: WAL writes wait until `store_writes` is called.
    pub has_slow_disk: bool,
    pub waiting_writes: VecDeque<(PersistId, EntryMeta, Vec<u8>, bool)>,
    /// Set to true to model a host that is slow to store terms: they wait until `store_terms` is
    /// called.
    pub stores_terms_late: bool,
    pub waiting_terms: Vec<(PersistId, u64, NodeId)>,
    /// Index of every entry written to the WAL since boot, in order.
    pub wal_writes: Vec<u64>,
    /// Hash of every entry that is intact on disk.
    pub intact: BTreeMap<u64, u128>,
}

impl Node {
    pub fn open(disk: Disk, id: NodeId, t: u64, clock_mode: ClockMode) -> Self {
        let superblock = SuperblockStore::open(disk.superblock).unwrap().0;
        let record = superblock.current();
        let mut wal = TwoRingWal::new(disk.prepares, disk.headers, record.segment_gen);
        let report = wal.recover(record.snapshot_anchor, 16, t).unwrap();
        let log = &report.log;
        let intact = (log.anchor.index + 1..=log.last_index())
            .filter(|&i| !log.is_faulty(i))
            .map(|i| (i, log.hash_of(i).unwrap()))
            .collect();
        let persisted = PersistedState {
            term: record.term,
            voted_for: record.voted_for,
            log: report.log,
            fortified_lead: 0,
            fortified_lead_epoch: 0,
            dedup: record.snapshot_anchor.dedup_ring,
        };
        let config = KernelConfig {
            self_id: id,
            clock_mode,
            lease_delta: LEASE_TICKS,
            drift_epsilon: 2,
            detect_ticks: 15,
            rank_stagger_ticks: 4,
            max_uncommitted_bytes: 32 << 20,
            max_inflight_msgs: 64,
            max_inflight_bytes: 16 << 20,
            liveness_fabric_enabled: false,
        };
        let mut replica = UnanimeReplica::open(
            config,
            persisted,
            report.payloads,
            NoopLiveness,
            LaneLimits::default(),
            Default::default(),
            at(t),
        )
        .unwrap();
        replica.enable_commit_hints(superblock.commit_hint());
        Self {
            replica,
            superblock,
            wal,
            faulty_at_boot: report.faulty_indices,
            stores_hints: true,
            is_busy: false,
            damage_after_writes: VecDeque::new(),
            confirms_batches: false,
            confirms_late: false,
            unconfirmed: Vec::new(),
            drops_old_writes: false,
            has_slow_disk: false,
            waiting_writes: VecDeque::new(),
            stores_terms_late: false,
            waiting_terms: Vec::new(),
            wal_writes: Vec::new(),
            intact,
        }
    }

    /// Reports that the host found `index` damaged.
    pub fn damage(&mut self, index: u64) {
        self.intact.remove(&index);
        self.replica.report_local_corruption(index, false);
    }

    /// Drops the entries that the replica has applied from its memory. If one gets damaged now, only
    /// a peer can repair it.
    pub fn forget_bodies(&mut self) {
        self.replica.evict_committed_payloads(0);
    }

    /// Checks that every entry the replica counts as durable is intact on disk.
    pub fn assert_counts_only_intact_entries(&self) {
        let log = &self.replica.kernel_state().persisted.log;
        for index in log.anchor.index + 1..=log.last_index() {
            assert!(
                log.is_faulty(index) || self.intact.get(&index) == log.hash_of(index).as_ref(),
                "counts entry {index}, which is not on disk"
            );
        }
    }

    /// Compacts everything this replica has applied.
    pub fn compact(&mut self, t: u64) {
        let upto = self.replica.applied_index();
        let anchor = self.replica.build_local_snapshot_anchor(upto, 0).unwrap();
        let mut next = self.superblock.current().next_update();
        next.snapshot_anchor = anchor;
        self.superblock.commit_update(next).unwrap();
        self.replica.complete_local_compaction(upto, 0, at(t));
        self.wal.recycle_upto(upto).unwrap();
    }

    pub fn into_disk(self) -> Disk {
        Disk {
            superblock: self.superblock.device().clone(),
            prepares: self.wal.prepares_device().clone(),
            headers: self.wal.headers_device().clone(),
        }
    }

    /// Stores the terms and votes that wait.
    pub fn store_terms(&mut self, t: u64) {
        for (pid, term, voted_for) in std::mem::take(&mut self.waiting_terms) {
            let mut next = self.superblock.current().next_update();
            next.term = term;
            next.voted_for = voted_for;
            let hint = self.replica.commit_hint(term).filter(|_| self.stores_hints);
            self.superblock.commit_update_with_hint(next, hint).unwrap();
            let ack = PersistAckKind::HardState { term, voted_for };
            self.replica.step_persist_ack(pid, ack, at(t));
            if let Some(hint) = hint {
                self.replica.commit_hint_persisted(hint);
            }
        }
    }

    /// Stores the oldest `count` waiting WAL writes.
    pub fn store_writes(&mut self, count: usize, t: u64) {
        self.confirm_all(t);
        if self.drops_old_writes {
            let log = self.replica.kernel_state().volatile.vol_log;
            self.waiting_writes
                .retain(|w| log.get(w.1.index) == Some(w.1));
        }
        for left in (0..count.min(self.waiting_writes.len())).rev() {
            let (pid, entry) = self.run_write();
            if let Some(damaged) = self.damage_after_writes.pop_front() {
                self.damage(damaged);
            }
            if self.confirms_late {
                self.unconfirmed.push((pid, entry));
            } else if !self.confirms_batches || left == 0 {
                self.confirm(pid, entry, t);
            }
        }
    }

    /// Runs the oldest waiting WAL write, but does not confirm it yet.
    pub fn run_write(&mut self) -> (PersistId, EntryMeta) {
        let (pid, entry, body, truncate) = self.waiting_writes.pop_front().unwrap();
        self.wal_writes.push(entry.index);
        if truncate {
            self.intact.split_off(&entry.index);
        }
        self.intact.insert(entry.index, entry.entry_hash);
        self.wal
            .append_and_sync_with_truncate(entry, &body, truncate)
            .unwrap();
        (pid, entry)
    }

    pub fn confirm(&mut self, pid: PersistId, entry: EntryMeta, t: u64) {
        let ack = PersistAckKind::Wal {
            durable_index: entry.index,
            durable_term: entry.term,
        };
        self.replica.step_persist_ack(pid, ack, at(t));
    }

    fn confirm_all(&mut self, t: u64) {
        for (pid, entry) in std::mem::take(&mut self.unconfirmed) {
            self.confirm(pid, entry, t);
        }
    }

    /// Persists everything that is ready and returns the frames to send.
    pub fn drain(&mut self, t: u64) -> Vec<(NodeId, Vec<u8>)> {
        let mut frames = Vec::new();
        if self.is_busy {
            return frames;
        }
        for _ in 0..16 {
            let work = self.replica.take_ready();
            let due = self.stores_hints && self.replica.commit_hint_due().is_some();
            if work.is_empty() && !due {
                break;
            }
            self.waiting_terms.extend(work.persist_hard_states);
            if !self.stores_terms_late {
                self.store_terms(t);
            }
            let due = self.replica.commit_hint_due();
            if let Some(hint) = due.filter(|_| self.stores_hints) {
                let next = self.superblock.current().next_update();
                self.superblock
                    .commit_update_with_hint(next, Some(hint))
                    .unwrap();
                self.replica.commit_hint_persisted(hint);
            }
            if let Some(keep) = work.truncate_wal_suffix_above {
                // The waiting writes are older than the cut.
                self.store_writes(usize::MAX, t);
                self.confirm_all(t);
                self.wal.truncate_suffix_above(keep).unwrap();
                self.intact.split_off(&(keep + 1));
            }
            self.waiting_writes.extend(work.persist_wal);
            let changes_start =
                !work.persist_snapshots.is_empty() || work.truncate_wal_upto.is_some();
            if !self.has_slow_disk || changes_start {
                self.store_writes(usize::MAX, t);
            }
            if changes_start {
                self.confirm_all(t);
            }
            for (pid, anchor) in work.persist_snapshots {
                // No entry is applied twice, so the host would lose what it has applied since.
                assert!(anchor.index >= self.replica.applied_index(), "older state");
                let mut next = self.superblock.current().next_update();
                next.snapshot_anchor = anchor;
                self.superblock.commit_update(next).unwrap();
                let ack = PersistAckKind::Snapshot {
                    anchor_index: anchor.index,
                };
                self.replica.step_persist_ack(pid, ack, at(t));
            }
            if let Some(upto) = work.truncate_wal_upto {
                self.wal.recycle_upto(upto).unwrap();
            }
            let mut missing: Vec<u64> = work.missing_payload_fetches.iter().map(|m| m.0).collect();
            missing.dedup();
            for index in missing {
                if let Ok(Some(body)) = self.wal.read_payload(index) {
                    self.replica.provide_wal_payload(index, body);
                }
            }
            frames.extend(work.sends.iter().map(|e| (e.to, encode_envelope(e))));
        }
        frames
    }
}

pub struct Group {
    pub nodes: Vec<Option<Node>>,
    pub now: u64,
    pub next_seq: u64,
}

impl Group {
    pub fn open(disks: Vec<Disk>, now: u64) -> Self {
        Self::open_with(disks, now, ClockMode::BoundedUncertainty)
    }

    pub fn open_with(disks: Vec<Disk>, now: u64, mode: ClockMode) -> Self {
        let nodes = (1..)
            .zip(disks)
            .map(|(id, d)| Some(Node::open(d, id, now, mode)));
        Self {
            nodes: nodes.collect(),
            now,
            next_seq: 0,
        }
    }

    pub fn run(&mut self, ticks: u64) {
        for _ in 0..ticks {
            self.tick();
            for _ in 0..8 {
                if !self.deliver() {
                    break;
                }
            }
        }
    }

    pub fn tick(&mut self) {
        self.now += 1;
        for node in self.nodes.iter_mut().flatten() {
            let _ = node.replica.tick(at(self.now), 0, self.now);
        }
    }

    /// Persists what is ready and delivers every message once. Returns whether there was any.
    pub fn deliver(&mut self) -> bool {
        let mut frames = Vec::new();
        for node in self.nodes.iter_mut().flatten() {
            frames.extend(node.drain(self.now));
        }
        let any = !frames.is_empty();
        for (to, frame) in frames {
            let peer = self.nodes.get_mut(usize::from(to) - 1);
            if let Some(node) = peer.and_then(Option::as_mut) {
                let envelope = decode_envelope(&frame, DEFAULT_MAX_BODY_BYTES).unwrap();
                node.replica
                    .step_wire(envelope, at(self.now), self.now, 400);
            }
        }
        any
    }

    pub fn node(&mut self, id: NodeId) -> &mut UnanimeReplica<NoopLiveness> {
        &mut self.nodes[usize::from(id) - 1].as_mut().unwrap().replica
    }

    pub fn leader(&mut self) -> Option<&mut Node> {
        self.nodes
            .iter_mut()
            .flatten()
            .find(|n| n.replica.role() == Role::Leader)
    }

    pub fn write(&mut self) -> bool {
        self.next_seq += 1;
        let (seq, now) = (self.next_seq, self.now);
        self.leader().is_some_and(|n| {
            n.replica
                .propose(9, seq, 1, vec![seq as u8; 256], at(now))
                .is_some()
        })
    }

    pub fn commits(&self) -> Vec<u64> {
        let live = self.nodes.iter().flatten();
        live.map(|n| n.replica.commit_index()).collect()
    }

    pub fn stop(self) -> (Vec<Disk>, u64) {
        let disks = self.nodes.into_iter().flatten().map(Node::into_disk);
        (disks.collect(), self.now + 500)
    }

    pub fn assert_commits_a_new_write(&mut self) {
        assert!(
            self.write(),
            "no leader accepts writes: {:?}",
            self.states()
        );
        self.run(300);
        let last = self
            .leader()
            .unwrap()
            .replica
            .kernel_state()
            .persisted
            .log
            .last_index();
        assert!(
            self.commits().iter().all(|&c| c == last),
            "{:?}",
            self.states()
        );
    }

    pub fn states(&self) -> Vec<(Role, u64, u64)> {
        let live = self.nodes.iter().flatten();
        live.map(|n| (n.replica.role(), n.replica.term(), n.replica.commit_index()))
            .collect()
    }
}

pub fn group_with_entries(count: u64) -> Group {
    let mut group = Group::open(vec![Disk::fresh(), Disk::fresh(), Disk::fresh()], 10);
    group.run(60);
    for _ in 0..count {
        assert!(group.write());
        group.run(5);
    }
    group.run(20);
    assert_eq!(group.commits(), vec![count; 3]);
    group
}
