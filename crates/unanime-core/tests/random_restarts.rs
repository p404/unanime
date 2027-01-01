//! Random elections, partitions and writes in a group of three, then a full restart on disks that
//! lost some WAL headers. A committed entry must never change. If the disks that are left still
//! show what every damaged slot held, the group must elect a leader and commit again.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::indexing_slicing)]

mod support;

use std::collections::BTreeMap;

use support::{Disk, Group, at};
use unanime_kernel::Role;
use unanime_net::{DEFAULT_MAX_BODY_BYTES, decode_envelope};

const SEEDS: u64 = 120;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    fn percent(&mut self, chance: u64) -> bool {
        self.below(100) < chance
    }
}

/// Index, term and hash of every entry on one replica.
type Log = Vec<(u64, u64, u128)>;

#[derive(Clone, Copy, PartialEq)]
enum Hosts {
    Fast,
    /// Often take no work, and confirm a batch of writes with the last one.
    Busy,
    /// Take all work at once, but store terms late and only a few of the waiting writes at a time.
    SlowDisks,
}

struct History {
    group: Group,
    /// The replica that finds damaged entries while it runs, counted from 0.
    unlucky: usize,
    /// The last term in which each replica wrote its first entry as a leader.
    led: [u64; 3],
    committed: BTreeMap<u64, u128>,
    hosts: Hosts,
    /// Whether hosts with slow disks confirm writes only when they run the next ones.
    confirms_late: bool,
    /// Whether hosts with slow disks drop the writes of entries that the log no longer holds.
    drops_old_writes: bool,
    /// The unlucky replica finds an entry damaged as soon as it has this many entries that it cannot
    /// write yet, because the host has not stored their term. The second number counts back from the
    /// last entry on disk.
    coming_damage: Option<(u64, u64)>,
    /// How many entries the leader still proposes, one in each round.
    coming_writes: u64,
}

impl History {
    /// Runs the group, except for the links in `cut` (sender and receiver, counted from 0).
    fn run(&mut self, ticks: u64, cut: &[(usize, usize)]) {
        for _ in 0..ticks {
            self.group.now += 1;
            let now = self.group.now;
            for (node, led) in self.group.nodes.iter_mut().zip(&mut self.led) {
                let Some(node) = node else { continue };
                let _ = node.replica.tick(at(now), 0, now);
                let term = node.replica.term();
                if node.replica.role() == Role::Leader
                    && *led != term
                    && node.replica.propose_noop(at(now)).is_some()
                {
                    *led = term;
                    self.coming_writes = term % 4;
                }
            }
            for round in 0..8 {
                if self.coming_writes > 0 && (0..3).any(|id| self.write_on(id)) {
                    self.coming_writes -= 1;
                }
                let mut frames = Vec::new();
                for (from, node) in self.group.nodes.iter_mut().enumerate() {
                    if let Some(node) = node {
                        let is_turn = (round + from) % 3 == 0;
                        node.is_busy = self.hosts == Hosts::Busy && !is_turn;
                        node.confirms_batches = self.hosts != Hosts::Fast;
                        node.has_slow_disk = self.hosts == Hosts::SlowDisks;
                        node.confirms_late = node.has_slow_disk && self.confirms_late;
                        node.drops_old_writes = node.has_slow_disk && self.drops_old_writes;
                        // The damage has to come while a term waits.
                        let is_late = from == self.unlucky && self.coming_damage.is_some();
                        node.stores_terms_late = is_late || self.hosts == Hosts::SlowDisks;
                        if !is_late || now.is_multiple_of(50) {
                            node.store_terms(now);
                        }
                        if is_turn {
                            node.store_writes(1 + (now as usize + from) % 3, now);
                        }
                    }
                    let sent = node.as_mut().map(|n| n.drain(now)).unwrap_or_default();
                    frames.extend(
                        sent.into_iter()
                            .map(|(to, f)| (from, usize::from(to) - 1, f)),
                    );
                }
                for node in self.group.nodes.iter().flatten() {
                    node.assert_counts_only_intact_entries();
                }
                if frames.is_empty() && self.hosts == Hosts::Fast {
                    break;
                }
                for (from, to, frame) in frames {
                    if !cut.contains(&(from, to))
                        && let Some(node) = &mut self.group.nodes[to]
                    {
                        let env = decode_envelope(&frame, DEFAULT_MAX_BODY_BYTES).unwrap();
                        node.replica.step_wire(env, at(now), now, 400);
                    }
                }
                if let Some((waiting, back)) = self.coming_damage
                    && let Some(node) = &mut self.group.nodes[self.unlucky]
                {
                    let state = node.replica.kernel_state();
                    let last = state.persisted.log.last_index();
                    if state.persisted.term < state.volatile.staged_term
                        && state.volatile.vol_log.last_index() >= last + waiting
                        && last > back
                    {
                        node.damage(last - back);
                        self.coming_damage = None;
                        self.coming_writes = 8;
                    }
                }
            }
        }
        self.check_commits();
    }

    fn check_commits(&mut self) {
        for node in self.group.nodes.iter().flatten() {
            let log = &node.replica.kernel_state().persisted.log;
            // A leader can commit an entry before its own disk has it.
            for index in 1..=node.replica.commit_index().min(log.last_index()) {
                if index < log.anchor.index || log.is_faulty(index) {
                    continue;
                }
                let hash = log.hash_of(index).unwrap();
                let first = *self.committed.entry(index).or_insert(hash);
                assert_eq!(first, hash, "committed entry {index} changed");
            }
        }
    }

    fn write_on(&mut self, id: usize) -> bool {
        self.group.next_seq += 1;
        let (seq, now) = (self.group.next_seq, self.group.now);
        self.group.nodes[id].as_mut().is_some_and(|n| {
            n.replica.role() == Role::Leader
                && n.replica
                    .propose(9, seq, 1, vec![seq as u8; 256], at(now))
                    .is_some()
        })
    }

    /// The unlucky replica finds an entry damaged, now or after its next write.
    fn damage(&mut self, rng: &mut Rng) {
        let node = self.group.nodes[self.unlucky].as_mut().unwrap();
        let last = node.replica.kernel_state().persisted.log.last_index();
        let mut index = 1 + rng.below(last + 2);
        // Damage to an entry that the host is writing or has just written.
        let waiting = node.waiting_writes.iter().map(|w| w.1.index);
        let written = node.unconfirmed.iter().map(|w| w.1.index);
        let busy: Vec<u64> = waiting.chain(written).collect();
        if !busy.is_empty() && rng.percent(70) {
            index = busy[rng.below(busy.len() as u64) as usize];
        }
        if rng.percent(50) {
            node.damage_after_writes = [index].into();
        } else {
            node.damage(index);
        }
    }

    /// Some of the hosts compact what they have applied.
    fn compact(&mut self, rng: &mut Rng) {
        for node in self.group.nodes.iter_mut().flatten() {
            let anchor = node.replica.kernel_state().persisted.log.anchor.index;
            if rng.percent(30) && node.replica.applied_index() > anchor {
                node.compact(self.group.now);
            }
        }
    }

    fn has_repair_on_its_way(&self) -> bool {
        let node = self.group.nodes[self.unlucky].as_ref().unwrap();
        let state = node.replica.kernel_state();
        state.persisted.log.has_any_faulty() && !state.volatile.vol_log.has_any_faulty()
    }

    /// Whether another replica holds every entry that the unlucky one has damaged.
    fn can_repair(&self) -> bool {
        let log_of = |node: &support::Node| node.replica.kernel_state().persisted.log;
        let log = log_of(self.group.nodes[self.unlucky].as_ref().unwrap());
        let others = (0..3).filter(|&id| id != self.unlucky);
        let others: Vec<_> = others
            .filter_map(|id| self.group.nodes[id].as_ref().map(log_of))
            .collect();
        let first = log.anchor.index + 1;
        let mut damaged = (first..=log.last_index()).filter(|&i| log.is_faulty(i));
        damaged.all(|i| {
            let mut peers = others.iter();
            peers.any(|peer| {
                peer.anchor.index >= i || (!peer.is_faulty(i) && peer.hash_of(i) == log.hash_of(i))
            })
        })
    }

    fn commits_a_new_write(&mut self) -> bool {
        let newest = |h: &Self| h.group.commits().into_iter().max().unwrap();
        for _ in 0..10 {
            self.run(500, &[]);
            let before = newest(self);
            if (0..3).any(|id| self.write_on(id)) {
                self.run(400, &[]);
                if newest(self) > before {
                    return true;
                }
            }
        }
        false
    }

    fn logs(&self) -> Vec<Log> {
        let log_of = |node: &support::Node| {
            let log = &node.replica.kernel_state().persisted.log;
            let entries = (log.anchor.index + 1..=log.last_index()).filter_map(|i| log.get(i));
            entries.map(|e| (e.index, e.term, e.entry_hash)).collect()
        };
        let nodes = self.group.nodes.iter();
        nodes
            .map(|n| n.as_ref().map(log_of).unwrap_or_default())
            .collect()
    }
}

fn random_cut(rng: &mut Rng) -> Vec<(usize, usize)> {
    let links = (0..3).flat_map(|a| (0..3).map(move |b| (a, b)));
    let links = links.filter(|(a, b)| a != b);
    match rng.below(4) {
        0 => Vec::new(),
        1 | 2 => {
            let alone = rng.below(3) as usize;
            links.filter(|&(a, b)| a == alone || b == alone).collect()
        }
        _ => links.filter(|_| rng.percent(35)).collect(),
    }
}

/// Loses or corrupts up to two headers on most disks.
fn damage(disks: &mut [Disk], logs: &[Log], rng: &mut Rng) {
    for (disk, log) in disks.iter_mut().zip(logs) {
        let last = log.last().map_or(0, |e| e.0);
        if last == 0 || !rng.percent(75) {
            continue;
        }
        let mut index = || log[rng.below(log.len() as u64) as usize].0;
        let (first, second) = (index(), index());
        for index in [
            Some(first),
            Some(second).filter(|&i| i != first && rng.percent(50)),
        ] {
            let Some(index) = index else { continue };
            // Without its header, the last entry would look like it was never written.
            if index == last || rng.percent(30) {
                disk.corrupt_header(index);
            } else {
                disk.lose_header(index, rng.percent(60));
            }
        }
    }
}

/// Whether the replicas that are left can find out what every damaged slot held.
fn is_decidable(history: &History, before: &[Log], after: &[Log]) -> bool {
    let nodes = &history.group.nodes;
    let alive: Vec<usize> = (0..3).filter(|&n| nodes[n].is_some()).collect();
    let damaged = |n: usize| &nodes[n].as_ref().unwrap().faulty_at_boot;
    let compacted = |n: usize| {
        let state = nodes[n].as_ref().unwrap().replica.kernel_state();
        state.persisted.log.anchor.index
    };
    alive.iter().all(|&n| {
        let others = || alive.iter().filter(move |&&p| p != n);
        let is_known = |&index: &u64| {
            let entry = before[n].iter().find(|e| e.0 == index);
            let on_a_peer = others().any(|&p| {
                compacted(p) >= index
                    || (!damaged(p).contains(&index) && after[p].iter().any(|e| Some(e) == entry))
            });
            let never_committed = others()
                .filter(|&&p| compacted(p) < index && after[p].iter().all(|e| e.0 != index))
                .count()
                == 2;
            on_a_peer || never_committed
        };
        // The documented limit: a replica needs an entry of its own term to prove what it lost.
        let term = nodes[n].as_ref().unwrap().replica.term();
        let has_entry_of_its_term = after[n].iter().any(|e| e.1 == term);
        damaged(n).is_empty() || (has_entry_of_its_term && damaged(n).iter().all(is_known))
    })
}

/// Runs a group through random writes and partitions. The unlucky replica also finds damaged entries.
fn random_history(seed: u64) -> (History, Rng) {
    let mut rng = Rng(seed);
    let disks = vec![Disk::fresh(), Disk::fresh(), Disk::fresh()];
    let mut history = History {
        group: Group::open(disks, 10),
        unlucky: 0,
        led: [0; 3],
        committed: BTreeMap::new(),
        hosts: [Hosts::Fast, Hosts::Busy, Hosts::SlowDisks][seed as usize % 3],
        confirms_late: seed / 3 % 2 == 1,
        drops_old_writes: seed / 6 % 2 == 1,
        coming_damage: None,
        coming_writes: 0,
    };
    let compacts = seed / 12 % 2 == 1;
    history.run(60, &[]);
    history.unlucky = rng.below(3) as usize;
    if rng.percent(60) {
        history.coming_damage = Some((1 + rng.below(2), rng.below(3)));
    }
    for _ in 0..1 + rng.below(6) {
        let cut = random_cut(&mut rng);
        for _ in 0..1 + rng.below(3) {
            for id in 0..3 {
                if rng.percent(50) {
                    history.write_on(id);
                }
            }
            for _ in 0..rng.below(5) {
                if rng.percent(20) {
                    history.damage(&mut rng);
                }
                history.run(1, &cut);
                if history.has_repair_on_its_way() && rng.percent(40) {
                    history.damage(&mut rng);
                }
            }
            let ticks = [1, 5, 40, 300, 700][rng.below(5) as usize];
            history.run(ticks, &cut);
            if compacts {
                history.compact(&mut rng);
            }
        }
    }
    // From here on the group may need every replica.
    history.coming_damage = None;
    (history, rng)
}

/// Returns whether the group had to recover from damage and did.
fn restart_after_damage(seed: u64) -> bool {
    let (mut history, mut rng) = random_history(seed);
    let before = history.logs();
    let dead = rng.percent(25).then(|| rng.below(3) as usize);
    let (mut disks, now) = history.group.stop();
    damage(&mut disks, &before, &mut rng);
    history.group = Group::open(disks, now);
    let after = history.logs();
    if let Some(dead) = dead {
        history.group.nodes[dead] = None;
    }
    let is_damaged = history
        .group
        .nodes
        .iter()
        .flatten()
        .any(|n| !n.faulty_at_boot.is_empty());
    let must_recover = is_decidable(&history, &before, &after);
    let recovers = history.commits_a_new_write();
    assert!(recovers || !must_recover, "seed {seed} stays stopped");
    is_damaged && must_recover
}

/// One of the other replicas can also stop.
#[test]
fn group_goes_on_after_damage_on_one_replica() {
    for seed in 0..SEEDS / 2 {
        let (mut history, mut rng) = random_history(seed);
        if rng.percent(50) {
            let stopped = (history.unlucky + 1 + rng.below(2) as usize) % 3;
            history.group.nodes[stopped] = None;
        }
        let unlucky = history.group.nodes[history.unlucky].as_mut().unwrap();
        unlucky.damage_after_writes.clear();
        let must_go_on = history.can_repair();
        let goes_on = history.commits_a_new_write();
        assert!(goes_on || !must_go_on, "seed {seed} stays stopped");
    }
}

#[test]
fn group_recovers_from_random_damage_if_the_disks_allow_it() {
    let recovered = (0..SEEDS)
        .filter(|&seed| restart_after_damage(seed))
        .count();
    assert!(
        recovered > SEEDS as usize / 3,
        "only {recovered} cases had damage to repair"
    );
}
