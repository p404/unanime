//! Three replicas whose disks are slower than the network. Every host runs and confirms its disk
//! work in the order it took it, and gives the replica other input meanwhile.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::indexing_slicing)]

use std::collections::{BTreeMap, VecDeque};

use unanime_core::{FailSlowConfig, NoopLiveness, UnanimeReplica};
use unanime_kernel::{
    ClockInterval, ClockMode, Digest, EntryMeta, KernelConfig, NodeId, NodeSet, PersistAckKind,
    PersistId, PersistedState, Role, Term,
};
use unanime_net::{LaneLimits, WireEnvelope};
use unanime_storage::{FaultyMemDevice, HEADER_SLOT_SIZE, TwoRingWal};

type Wal = TwoRingWal<FaultyMemDevice, FaultyMemDevice>;

fn at(t: u64) -> ClockInterval {
    ClockInterval::exact(t)
}

struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        let mut rng = Self(seed.wrapping_mul(0x2545_F491_4F6C_DD1D) | 1);
        for _ in 0..8 {
            rng.below(1);
        }
        rng
    }

    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 11) % n
    }

    fn percent(&mut self, p: u64) -> bool {
        self.below(100) < p
    }
}

enum Op {
    HardState(PersistId, Term, NodeId),
    Write(PersistId, EntryMeta, Vec<u8>, bool),
    CutAbove(u64),
}

struct Node {
    /// `None` while the replica is down.
    replica: Option<UnanimeReplica<NoopLiveness>>,
    id: NodeId,
    term: Term,
    voted_for: NodeId,
    wal: Wal,
    /// What the WAL should hold.
    stored: BTreeMap<u64, EntryMeta>,
    ops: VecDeque<Op>,
    slow_until: u64,
    down_until: u64,
}

impl Node {
    fn new(id: NodeId) -> Self {
        let prepares = FaultyMemDevice::new(512 * 1024);
        let headers = FaultyMemDevice::new(64 * HEADER_SLOT_SIZE);
        let mut node = Self {
            replica: None,
            id,
            term: 0,
            voted_for: 0,
            wal: TwoRingWal::new(prepares, headers, 1),
            stored: BTreeMap::new(),
            ops: VecDeque::new(),
            slow_until: 0,
            down_until: 0,
        };
        node.start(10);
        node
    }

    fn start(&mut self, now: u64) {
        let config = KernelConfig {
            self_id: self.id,
            clock_mode: ClockMode::BoundedUncertainty,
            lease_delta: 20,
            drift_epsilon: 2,
            detect_ticks: 15,
            rank_stagger_ticks: 4,
            max_uncommitted_bytes: 1024 * 1024,
            max_inflight_msgs: 16,
            max_inflight_bytes: 1024 * 1024,
            liveness_fabric_enabled: false,
        };
        let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
        let mut persisted = PersistedState::bootstrap(voters);
        persisted.term = persisted.term.max(self.term);
        persisted.voted_for = self.voted_for;
        let (prepares, headers) = (self.wal.prepares_device(), self.wal.headers_device());
        self.wal = TwoRingWal::new(prepares.clone(), headers.clone(), 1);
        let report = self.wal.recover(persisted.log.anchor, 16, now).unwrap();
        persisted.log = report.log;
        let replica = UnanimeReplica::open(
            config,
            persisted,
            report.payloads,
            NoopLiveness,
            LaneLimits::default(),
            FailSlowConfig::default(),
            at(now),
        );
        self.replica = Some(replica.unwrap());
    }

    /// Takes the ready work. Returns the messages and the entries to apply.
    fn take(&mut self) -> (Vec<WireEnvelope>, Vec<EntryMeta>) {
        let (mut sends, mut applies) = (Vec::new(), Vec::new());
        let replica = self.replica.as_mut().unwrap();
        for _ in 0..6 {
            let work = replica.take_ready();
            let states = work.persist_hard_states.into_iter();
            self.ops
                .extend(states.map(|(id, term, vote)| Op::HardState(id, term, vote)));
            self.ops
                .extend(work.truncate_wal_suffix_above.map(Op::CutAbove));
            let writes = work.persist_wal.into_iter();
            self.ops
                .extend(writes.map(|(id, entry, body, cut)| Op::Write(id, entry, body, cut)));
            for (index, ..) in work.missing_payload_fetches {
                if let Some(body) = self.wal.read_payload(index).unwrap() {
                    replica.provide_wal_payload(index, body);
                }
            }
            sends.extend(work.sends);
            applies.extend(work.applies.into_iter().map(|a| a.0));
        }
        (sends, applies)
    }

    fn run_disk(&mut self, now: u64) {
        let Some(op) = self.ops.pop_front() else {
            return;
        };
        let (persist_id, kind) = match op {
            Op::HardState(persist_id, term, voted_for) => {
                (self.term, self.voted_for) = (term, voted_for);
                (persist_id, PersistAckKind::HardState { term, voted_for })
            }
            Op::CutAbove(keep) => {
                self.stored.split_off(&(keep + 1));
                self.wal.truncate_suffix_above(keep).unwrap();
                return;
            }
            Op::Write(persist_id, entry, body, cut) => {
                self.wal
                    .append_and_sync_with_truncate(entry, &body, cut)
                    .unwrap();
                if cut {
                    self.stored.split_off(&entry.index);
                }
                self.stored.insert(entry.index, entry);
                let (durable_index, durable_term) = (entry.index, entry.term);
                let kind = PersistAckKind::Wal {
                    durable_index,
                    durable_term,
                };
                (persist_id, kind)
            }
        };
        let replica = self.replica.as_mut().unwrap();
        replica.step_persist_ack(persist_id, kind, at(now));
    }

    fn check(&self, seed: u64, now: u64) {
        let log = &self.replica.as_ref().unwrap().kernel_state().persisted.log;
        for index in (log.anchor.index + 1..=log.last_index()).filter(|&i| !log.is_faulty(i)) {
            assert_eq!(
                self.stored.get(&index).copied(),
                log.get(index),
                "seed {seed}, tick {now}: replica {} lists entry {index}, but its disk differs",
                self.id
            );
        }
    }
}

/// Runs a group with lost messages, crashes and one replica at a time cut off. Returns how many
/// entries were applied.
fn run(seed: u64) -> usize {
    let mut rng = Rng::new(seed);
    let mut nodes: Vec<Node> = (1..=3).map(Node::new).collect();
    let mut network: Vec<(u64, WireEnvelope)> = Vec::new();
    let mut applied: BTreeMap<u64, Digest> = BTreeMap::new();
    let (mut cut_off, mut cut_until, mut seq_no) = (0, 0, 0);
    for now in 11..1_500 {
        if now > cut_until && rng.percent(2) {
            cut_off = rng.below(5) as NodeId;
            cut_until = now + 20 + rng.below(80);
        }
        let is_cut_off = |id: NodeId| now <= cut_until && cut_off == id;
        let (due, later) = network.into_iter().partition(|(t, _)| *t <= now);
        network = later;
        let due: Vec<(u64, WireEnvelope)> = due;
        for (_, envelope) in due {
            let lost = is_cut_off(envelope.from) || is_cut_off(envelope.to) || rng.percent(5);
            let to = &mut nodes[usize::from(envelope.to) - 1];
            if let Some(replica) = to.replica.as_mut().filter(|_| !lost) {
                replica.step_wire(envelope, at(now), now, 100);
            }
        }
        for node in &mut nodes {
            if node.replica.is_none() {
                if now >= node.down_until {
                    node.start(now);
                }
                continue;
            }
            if rng.below(200) == 0 {
                node.replica = None;
                node.ops.clear();
                node.down_until = now + 1 + rng.below(30);
                continue;
            }
            if rng.percent(2) {
                node.slow_until = now + 5 + rng.below(40);
            }
            let replica = node.replica.as_mut().unwrap();
            let _ = replica.tick(at(now), 0, now);
            let last = replica.kernel_state().volatile.vol_log.last_index();
            if replica.role() == Role::Leader && last < 55 && rng.percent(25) {
                seq_no += 1;
                let _ = replica.propose(9, seq_no, 1, vec![seq_no as u8; 8], at(now));
            }
            let (sends, applies) = node.take();
            network.extend(sends.into_iter().map(|e| (now + 1 + rng.below(3), e)));
            for entry in applies {
                let first = *applied.entry(entry.index).or_insert(entry.entry_hash);
                assert_eq!(
                    first, entry.entry_hash,
                    "seed {seed}: committed entry changed"
                );
            }
            if now >= node.slow_until {
                for _ in 0..rng.below(4) {
                    node.run_disk(now);
                    node.check(seed, now);
                }
            }
        }
    }
    applied.len()
}

#[test]
fn replicas_on_slow_disks_list_only_what_they_have_stored() {
    let applied: usize = (1..=60).map(run).sum();
    assert!(applied > 1_000, "only {applied} entries were applied");
}
