//! Compacts the log without holding up writes, and measures the difference.
//!
//! A compaction makes a checkpoint and the superblock durable, which takes many syncs. Here a
//! second thread owns both files. The write path only builds the snapshot anchor and, once the
//! thread reports that it is durable, trims the log. The group has one voter, so that only disk
//! work is measured.
//!
//! Run with: `cargo run --release -p unanime-core --example background_compaction -- DIR`

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::indexing_slicing,
    clippy::print_stdout
)]

use std::collections::BTreeMap;
use std::fs::File;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::mpsc::{Receiver, Sender, channel};
use std::time::{Duration, Instant};

use unanime_core::{ClockSource, FailSlowConfig, MonotonicClock, NoopLiveness, UnanimeReplica};
use unanime_kernel::{
    KernelConfig, MAX_LOG_WINDOW, NodeId, NodeSet, PersistAckKind, PersistId, PersistedState, Role,
    SnapshotAnchor, Term,
};
use unanime_net::LaneLimits;
use unanime_storage::{
    CommitHint, HEADER_SLOT_SIZE, OsFileDevice, SUPERBLOCK_TOTAL_BYTES, SuperblockRecord,
    SuperblockStore, TwoRingWal,
};

const WRITES: u64 = 2_000;
/// Start a compaction early enough that it ends before the 56-entry window is full.
const COMPACT_AFTER: u64 = 24;

/// Work for the thread that owns the superblock and the checkpoint. It runs in order, so a
/// term is always durable before a later commit hint or anchor.
#[derive(Clone)]
enum Job {
    HardState(PersistId, Term, NodeId, Option<CommitHint>),
    Hint(CommitHint),
    Compact(Box<SnapshotAnchor>, Vec<u8>),
}

fn run_jobs(
    dir: &Path,
    mut store: SuperblockStore<OsFileDevice>,
    jobs: &Receiver<Job>,
    done: &Sender<Job>,
) {
    for job in jobs {
        let mut next = store.current().next_update();
        let mut new_hint = None;
        match &job {
            Job::HardState(_, term, voted_for, hint) => {
                next.term = *term;
                next.voted_for = *voted_for;
                new_hint = *hint;
            }
            Job::Hint(hint) => new_hint = Some(*hint),
            Job::Compact(anchor, state) => {
                // The checkpoint must be durable before the anchor that refers to it. A real
                // application also keeps the previous one until the superblock is updated.
                let mut file = File::create(dir.join("checkpoint.bin")).unwrap();
                file.write_all(state).unwrap();
                file.sync_data().unwrap();
                next.snapshot_anchor = **anchor;
            }
        }
        store.commit_update_with_hint(next, new_hint).unwrap();
        if done.send(job).is_err() {
            return;
        }
    }
}

struct Host {
    replica: UnanimeReplica<NoopLiveness>,
    wal: TwoRingWal<OsFileDevice, OsFileDevice>,
    clock: MonotonicClock,
    /// Application state: the sum of all payload bytes.
    state: u64,
    jobs: Sender<Job>,
    done: Receiver<Job>,
    compacting: bool,
    storing_hint: bool,
    /// Wait for every job, as a host without a second thread does.
    inline: bool,
}

impl Host {
    fn open(dir: &Path, inline: bool) -> Self {
        let device = |name: &str, bytes: usize| {
            let path = dir.join(name);
            let _ = std::fs::remove_file(&path);
            OsFileDevice::open_or_create(&path, bytes as u64).unwrap()
        };
        let voters = NodeSet::EMPTY.insert(1);
        let record = SuperblockRecord::bootstrap(voters);
        let superblock = device("superblock.bin", SUPERBLOCK_TOTAL_BYTES);
        let store = SuperblockStore::format(superblock, record).unwrap();
        let stored_hint = store.commit_hint();
        let headers = device("headers.bin", 2 * MAX_LOG_WINDOW * HEADER_SLOT_SIZE);
        let wal = TwoRingWal::new(device("prepares.bin", 4 << 20), headers, 1);

        let clock = MonotonicClock::new();
        let config = KernelConfig {
            self_id: 1,
            clock_mode: clock.mode(),
            lease_delta: 200,
            drift_epsilon: 5,
            detect_ticks: 100,
            rank_stagger_ticks: 20,
            max_uncommitted_bytes: 32 << 20,
            max_inflight_msgs: 64,
            max_inflight_bytes: 16 << 20,
            liveness_fabric_enabled: false,
        };
        let mut replica = UnanimeReplica::open(
            config,
            PersistedState::bootstrap(voters),
            BTreeMap::new(),
            NoopLiveness,
            LaneLimits::default(),
            FailSlowConfig::default(),
            clock.now(),
        )
        .unwrap();
        replica.enable_commit_hints(stored_hint);

        let (jobs, queue) = channel();
        let (finished, done) = channel();
        let dir = dir.to_path_buf();
        std::thread::spawn(move || run_jobs(&dir, store, &queue, &finished));
        Self {
            replica,
            wal,
            clock,
            state: 0,
            jobs,
            done,
            compacting: false,
            storing_hint: false,
            inline,
        }
    }

    fn finish(&mut self, job: Job) {
        let now = self.clock.now();
        match job {
            Job::HardState(id, term, voted_for, hint) => {
                let ack = PersistAckKind::HardState { term, voted_for };
                self.replica.step_persist_ack(id, ack, now);
                if let Some(hint) = hint {
                    self.replica.commit_hint_persisted(hint);
                }
            }
            Job::Hint(hint) => {
                self.storing_hint = false;
                self.replica.commit_hint_persisted(hint);
            }
            Job::Compact(anchor, _) => {
                self.compacting = false;
                self.replica
                    .complete_local_compaction(anchor.index, anchor.state_checksum, now);
                self.wal.recycle_upto(anchor.index).unwrap();
            }
        }
    }

    fn start(&mut self, job: Job) {
        // Nothing may be written in a new term before the term is durable.
        let wait = self.inline || matches!(job, Job::HardState(..));
        self.jobs.send(job).unwrap();
        while wait && (self.compacting || self.storing_hint || !self.replica_has_term()) {
            let job = self.done.recv().unwrap();
            self.finish(job);
        }
    }

    fn replica_has_term(&self) -> bool {
        self.replica.persisted_term() == self.replica.term()
    }

    /// Persists and applies everything that is ready.
    fn drain(&mut self) {
        while let Ok(job) = self.done.try_recv() {
            self.finish(job);
        }
        loop {
            let work = self.replica.take_ready();
            if work.is_empty() {
                break;
            }
            for (id, term, voted_for) in work.persist_hard_states {
                let hint = self.replica.commit_hint(term);
                self.start(Job::HardState(id, term, voted_for, hint));
            }
            for (id, entry, body, truncate) in work.persist_wal {
                self.wal
                    .append_and_sync_with_truncate(entry, &body, truncate)
                    .unwrap();
                let ack = PersistAckKind::Wal {
                    durable_index: entry.index,
                    durable_term: entry.term,
                };
                self.replica.step_persist_ack(id, ack, self.clock.now());
            }
            for (_, body, is_duplicate) in work.applies {
                if !is_duplicate {
                    self.state += body.iter().map(|&b| u64::from(b)).sum::<u64>();
                }
            }
        }
        if let Some(hint) = self
            .replica
            .commit_hint_due()
            .filter(|_| !self.storing_hint)
        {
            self.storing_hint = true;
            self.start(Job::Hint(hint));
        }
        let applied = self.replica.applied_index();
        let anchor = self.replica.kernel_state().persisted.log.anchor.index;
        if !self.compacting && applied >= anchor + COMPACT_AFTER {
            let checksum = u128::from(self.state);
            // The kernel refuses an anchor it cannot vouch for, e.g. while the removal
            // latch is closed. Skip this round and try again on a later drain.
            if let Some(anchor) = self.replica.build_local_snapshot_anchor(applied, checksum) {
                self.compacting = true;
                let state = self.state.to_le_bytes().to_vec();
                self.start(Job::Compact(Box::new(anchor), state));
            }
        }
    }

    /// Commits one write and returns how long it took.
    fn write(&mut self, seq: u64) -> Duration {
        let started = Instant::now();
        let index = loop {
            let _ = self.replica.tick(self.clock.now(), 0, 0);
            if self.replica.role() == Role::Leader {
                let now = self.clock.now();
                if let Some(index) = self.replica.propose(1, seq, 1, vec![7; 256], now) {
                    break index;
                }
            }
            self.drain();
            std::thread::sleep(Duration::from_micros(100));
        };
        while self.replica.commit_index() < index {
            self.drain();
            let _ = self.replica.tick(self.clock.now(), 0, 0);
        }
        started.elapsed()
    }
}

fn main() {
    let dir = std::env::args().nth(1).map_or_else(
        || std::env::temp_dir().join("unanime-background-compaction"),
        PathBuf::from,
    );
    std::fs::create_dir_all(&dir).unwrap();
    for (name, inline) in [("inline", true), ("background", false)] {
        let mut host = Host::open(&dir, inline);
        // The first write also elects the leader and waits out the lease.
        let _ = host.write(1);
        let mut times: Vec<_> = (2..=WRITES).map(|seq| host.write(seq)).collect();
        times.sort_unstable();
        let at = |per_mille: usize| times[times.len() * per_mille / 1000].as_secs_f64() * 1e3;
        let anchor = host.replica.kernel_state().persisted.log.anchor.index;
        println!(
            "{name:>10}: write p50 {:.2} p90 {:.2} p99 {:.2} p99.9 {:.2} ms, compacted up to {anchor}",
            at(500),
            at(900),
            at(990),
            at(999),
        );
        assert!(anchor > WRITES - 60, "compaction fell behind");
        assert_eq!(host.state, WRITES * 256 * 7);
    }
}
