//! A replica that the cluster removed must find out, or it keeps running as if it were a member.
//!
//! The leader tells it by repeating the removal and its commit index. These tests delay or lose
//! messages at every moment around the removal and check that the replica always learns of it.

#![allow(clippy::unwrap_used, clippy::panic, clippy::indexing_slicing)]

use unanime_kernel::{ClockMode, FaultMutants, NodeId, NodeSet};
use unanime_sim::{SimCluster, SwarmConfig};

#[derive(Clone, Copy, Default)]
struct Fault {
    /// Extra ticks for each write on the removed replica.
    slow_disk: u64,
    /// Ticks without a link between the leader and the removed replica.
    outage: u64,
    /// Replace the leader that committed the removal.
    change_leader: bool,
}

fn node(cluster: &SimCluster, id: NodeId) -> &unanime_kernel::NodeState {
    &cluster.nodes[id as usize - 1].state
}

/// Removes one replica and injects `fault` `delay` ticks after the request.
///
/// Returns whether the replica learned of its removal, or `None` if this seed did not reach a
/// committed removal.
fn removed_replica_learns(seed: u64, delay: u64, fault: Fault) -> Option<bool> {
    let mut cluster = SimCluster::new(
        3,
        seed,
        ClockMode::BoundedUncertainty,
        SwarmConfig::calm_3az(),
        FaultMutants::default(),
    );
    for _ in 0..40 {
        cluster.run_ticks(20).unwrap();
        if cluster.current_leader().is_some() {
            break;
        }
    }
    let leader = cluster.current_leader()?;
    let removed = (1..=3).find(|&id| id != leader)?;
    let keep = (1..=3)
        .filter(|&id| id != removed)
        .fold(NodeSet::EMPTY, NodeSet::insert);
    for seq in 1..=5 {
        cluster
            .propose(leader, 7, seq, 1, 100 + u128::from(seq), 64)
            .ok()?;
        cluster.run_ticks(5).unwrap();
    }

    // A voter becomes a learner first; only a learner can leave.
    cluster
        .propose_reconfig(leader, keep, NodeSet::EMPTY.insert(removed))
        .ok()?;
    cluster.run_ticks(150).unwrap();
    let leader = cluster.current_leader()?;
    let demoted = node(&cluster, leader).volatile.vol_log.latest_membership();
    if demoted.is_joint() || demoted.voters_old != keep || !demoted.all_members().contains(removed)
    {
        return None;
    }

    cluster.nodes[removed as usize - 1].slow_disk_extra_delay = fault.slow_disk;
    cluster
        .propose_reconfig(leader, keep, NodeSet::EMPTY)
        .ok()?;
    cluster.run_ticks(delay).unwrap();
    if fault.outage > 0 {
        cluster.set_link_blocked(leader, removed, true);
        cluster.run_ticks(fault.outage).unwrap();
        cluster.set_link_blocked(leader, removed, false);
    }
    if fault.change_leader {
        cluster.isolate_node(leader, true);
        cluster.run_ticks(200).unwrap();
        cluster.isolate_node(leader, false);
    }
    cluster.nodes[removed as usize - 1].slow_disk_extra_delay = 0;
    cluster.run_ticks(600).unwrap();

    let state = node(&cluster, cluster.current_leader()?);
    let committed = state
        .volatile
        .vol_log
        .membership_at(state.volatile.commit_index);
    if committed.all_members().contains(removed) {
        return None;
    }
    Some(node(&cluster, removed).volatile.removal_latch)
}

fn check(fault: Fault) {
    let mut removals = 0;
    for seed in 0..8 {
        for delay in 0..25 {
            if let Some(learned) = removed_replica_learns(seed, delay, fault) {
                assert!(
                    learned,
                    "seed {seed}, delay {delay}: the replica never learned that it was removed"
                );
                removals += 1;
            }
        }
    }
    assert!(
        removals >= 50,
        "only {removals} of 200 cases removed a replica"
    );
}

#[test]
fn replica_with_a_slow_disk_learns_of_its_removal() {
    check(Fault {
        slow_disk: 15,
        ..Fault::default()
    });
}

#[test]
fn replica_that_missed_messages_learns_of_its_removal() {
    check(Fault {
        outage: 5,
        ..Fault::default()
    });
}

#[test]
fn slow_replica_that_missed_messages_learns_of_its_removal() {
    check(Fault {
        slow_disk: 15,
        outage: 20,
        ..Fault::default()
    });
}

#[test]
fn next_leader_tells_the_replica_of_its_removal() {
    check(Fault {
        change_leader: true,
        ..Fault::default()
    });
}

#[test]
fn next_leader_tells_a_slow_replica_of_its_removal() {
    check(Fault {
        slow_disk: 15,
        change_leader: true,
        ..Fault::default()
    });
}

// ---------------------------------------------------------------------------
// Histories that start from a committed log. Each state below is one that a correct host and
// correct peers reach: the leader compacted what it had applied, and the removed replica missed
// the messages around its removal. The group {1, 2} then elects a leader, commits one write and
// the replica hears from it again.
// ---------------------------------------------------------------------------

use unanime_kernel::{
    ClockInterval, DedupRing, Digest, Effect, EntryKind, EntryMeta, Input, KernelConfig, LogIndex,
    LogWindow, Membership, NetMsg, PersistAckKind, PersistedState, SnapshotAnchor, crash_recover,
    step,
};

/// Term of every entry the group committed before each history starts.
const OLD_TERM: u64 = 3;

fn set(ids: &[NodeId]) -> NodeSet {
    ids.iter().fold(NodeSet::EMPTY, |s, &id| s.insert(id))
}

fn members(voters: &[NodeId], learners: &[NodeId]) -> Membership {
    Membership {
        voters_old: set(voters),
        voters_new: NodeSet::EMPTY,
        learners: set(learners),
        outgoing_learners: NodeSet::EMPTY,
    }
}

/// The change the leader proposes to go from `voters_old` to `voters_new`. A learner that
/// leaves stays in `learners` and in `outgoing` until the change commits.
fn joint(
    voters_old: NodeSet,
    voters_new: NodeSet,
    learners: NodeSet,
    outgoing: NodeSet,
) -> EntryKind {
    EntryKind::EnterJoint(Membership {
        voters_old,
        voters_new,
        learners,
        outgoing_learners: outgoing,
    })
}

fn config(self_id: NodeId) -> KernelConfig {
    KernelConfig {
        self_id,
        clock_mode: ClockMode::BoundedUncertainty,
        lease_delta: 20,
        drift_epsilon: 2,
        detect_ticks: 30,
        rank_stagger_ticks: 6,
        max_uncommitted_bytes: 32 * 1024 * 1024,
        max_inflight_msgs: 64,
        max_inflight_bytes: 16 * 1024 * 1024,
        liveness_fabric_enabled: false,
    }
}

fn entry(index: u64, term: u64, parent_hash: u128, kind: EntryKind) -> EntryMeta {
    let ts = ClockInterval::exact(index);
    let is_data = matches!(kind, EntryKind::Data);
    let (digest, bytes, id, seq_no) = if is_data {
        (u128::from(index), 64, 1, index)
    } else {
        (0, 0, 0, 0)
    };
    let entry_hash = EntryMeta::compute_full_hash(
        index,
        term,
        parent_hash,
        digest,
        bytes,
        ts,
        id,
        id,
        seq_no,
        kind,
    );
    EntryMeta {
        index,
        term,
        parent_hash,
        entry_hash,
        payload_digest: digest,
        payload_bytes: bytes,
        ts,
        key_hint: id,
        client_id: id,
        seq_no,
        kind,
    }
}

/// Chains `kinds` into a log starting at index 1, all in `term`.
fn chain(kinds: &[EntryKind], term: u64) -> Vec<EntryMeta> {
    let mut log: Vec<EntryMeta> = Vec::new();
    for (i, kind) in kinds.iter().enumerate() {
        let index = i as u64 + 1;
        let parent: Digest = log.last().map_or(0, |e| e.entry_hash);
        log.push(entry(index, term, parent, *kind));
    }
    log
}

/// Entries 1..=5 remove voter 3: 2 and 3 demote it to a learner, 4 and 5 remove it. The entries
/// after that are plain writes.
fn voter_removal(writes: usize) -> Vec<EntryKind> {
    let three = set(&[1, 2, 3]);
    let two = set(&[1, 2]);
    let learner_3 = set(&[3]);
    let mut kinds = vec![
        EntryKind::NoOp,
        joint(three, two, learner_3, NodeSet::EMPTY),
        EntryKind::LeaveJoint(members(&[1, 2], &[3])),
        joint(two, two, learner_3, learner_3),
        EntryKind::LeaveJoint(members(&[1, 2], &[])),
    ];
    for _ in 0..writes {
        kinds.push(EntryKind::Data);
    }
    kinds
}

/// Entries 6..=9 add learner 3 and remove it again. Nothing before names 3.
fn learner_added_and_removed() -> Vec<EntryKind> {
    let two = set(&[1, 2]);
    let mut kinds = vec![EntryKind::NoOp; 5];
    kinds.push(joint(two, two, set(&[3]), NodeSet::EMPTY));
    kinds.push(EntryKind::LeaveJoint(members(&[1, 2], &[3])));
    kinds.push(joint(two, two, set(&[3]), set(&[3])));
    kinds.push(EntryKind::LeaveJoint(members(&[1, 2], &[])));
    kinds
}

fn membership_at(log: &[EntryMeta], initial: Membership, upto: u64) -> Membership {
    let mut m = initial;
    for e in log {
        if e.index <= upto {
            match e.kind {
                EntryKind::EnterJoint(c) | EntryKind::LeaveJoint(c) => m = c,
                _ => {}
            }
        }
    }
    m
}

/// A replica that booted with `initial`, holds `log` above index 0, and compacted up to
/// `snapshot` if given.
fn replica(log: &[EntryMeta], initial: Membership, snapshot: Option<u64>) -> PersistedState {
    let mut persisted =
        PersistedState::bootstrap_with_learners(initial.voters_old, initial.learners);
    if let Some(s) = snapshot {
        let last = log[s as usize - 1];
        let anchor = SnapshotAnchor {
            index: s,
            term: last.term,
            entry_hash: last.entry_hash,
            parent_hash: last.parent_hash,
            state_checksum: 0,
            last_included_ts: last.ts,
            max_compacted_ts_latest: last.ts.latest,
            membership: membership_at(log, initial, s),
            dedup_ring: DedupRing::new(),
        };
        persisted.log = LogWindow::new(anchor);
        for e in &log[s as usize..] {
            persisted.log.push_new(*e, e.index).unwrap();
        }
    } else {
        for e in log {
            persisted.log.push_new(*e, e.index).unwrap();
        }
    }
    persisted.term = OLD_TERM;
    persisted.voted_for = 1;
    persisted
}

/// Starts the replicas on `states` with replica 3 cut off, lets {1, 2} elect a leader and commit
/// one write, then lets replica 3 hear from the leader again. `heard` is a commit index replica 3
/// heard from the old leader before it was cut off, behind `heard.0`. `compact` is where the new
/// leader's host compacts once the write committed. Returns whether replica 3 learned of its
/// removal, or `None` if the history did not reach a committed removal.
fn removed_replica_hears_again(
    seed: u64,
    states: [PersistedState; 3],
    heard: Option<(LogIndex, LogIndex)>,
    compact: Option<LogIndex>,
) -> Option<bool> {
    let mut cluster = SimCluster::new(
        3,
        seed,
        ClockMode::BoundedUncertainty,
        SwarmConfig::calm_3az(),
        FaultMutants::default(),
    );
    let start = ClockInterval::exact(1);
    for id in 1..=3 {
        cluster.nodes[id as usize - 1].state =
            crash_recover(config(id), states[id as usize - 1], start);
    }
    cluster.heal_all();
    if let Some((prev_idx, commit)) = heard {
        let log = &node(&cluster, 1).persisted.log;
        let (prev_term, prev_hash) = (log.term_of(prev_idx)?, log.hash_of(prev_idx)?);
        cluster
            .drive_node(
                3,
                Input::NetRecv {
                    from: 1,
                    msg: NetMsg::AppendReq {
                        term: OLD_TERM,
                        prev_idx,
                        prev_term,
                        prev_hash,
                        entry: None,
                        leader_commit: commit,
                    },
                    now: cluster.node_clock(3),
                },
            )
            .ok()?;
        cluster.run_ticks(20).ok()?;
    }
    cluster.isolate_node(3, true);
    let mut leader = None;
    for _ in 0..20 {
        cluster.run_ticks(20).ok()?;
        if let Some(l) = cluster.current_leader() {
            leader = Some(l);
            break;
        }
    }
    let leader = leader?;
    // The leases of the old term must expire before the new leader commits.
    cluster.run_ticks(60).ok()?;
    let old_last = node(&cluster, leader).volatile.vol_log.last_index();
    for seq in 1..=20u64 {
        cluster
            .propose(leader, 7, seq, 1, 100 + u128::from(seq), 64)
            .ok()?;
        cluster.run_ticks(10).ok()?;
        if node(&cluster, leader).volatile.commit_index > old_last {
            break;
        }
    }
    if node(&cluster, leader).volatile.commit_index <= old_last {
        return None;
    }
    if node(&cluster, leader).volatile.pending_departure(3) == 0 {
        return None;
    }
    if let Some(snapshot) = compact {
        let now = cluster.node_clock(leader);
        cluster
            .drive_node(
                leader,
                Input::PersistAck {
                    persist_id: 0,
                    kind: PersistAckKind::Snapshot {
                        anchor_index: snapshot,
                    },
                    now,
                },
            )
            .ok()?;
        if node(&cluster, leader).volatile.vol_log.anchor.index != snapshot {
            return None;
        }
        cluster.propose(leader, 7, 21, 1, 121, 64).ok()?;
        cluster.run_ticks(20).ok()?;
    }
    cluster.heal_all();
    for _ in 0..600 {
        check_next_messages(&cluster);
        cluster.run_ticks(1).ok()?;
    }
    Some(node(&cluster, 3).volatile.removal_latch)
}

/// Each entry or heartbeat that the leader sends on its next tick must follow an entry it knows.
fn check_next_messages(cluster: &SimCluster) {
    let Some(leader) = cluster.current_leader() else {
        return;
    };
    let mut state = *node(cluster, leader);
    let tick = Input::Tick {
        now: cluster.node_clock(leader),
        retry_jitter: 0,
    };
    let effects = step(&mut state, tick);
    for effect in (0..effects.len()).filter_map(|i| effects.get(i)) {
        if let Effect::PersistSnapshot { .. } = effect {
            // The snapshot that the leader has must not contain the removal already.
            let removal = state.volatile.pending_departure(3);
            assert!(removal > state.persisted.log.anchor.index);
        }
        if let Effect::NetSendControl { to, msg } | Effect::NetSendData { to, msg } = effect
            && let NetMsg::AppendReq {
                prev_idx,
                prev_term,
                entry,
                ..
            } = msg
        {
            assert_eq!(
                state.volatile.vol_log.term_of(prev_idx),
                Some(prev_term),
                "message to {to} after entry {prev_idx}"
            );
            let removal = state.volatile.pending_departure(to);
            if removal != 0 && entry.is_some_and(|e| e.index > removal) {
                // A replica that knows of its removal does not answer.
                assert_eq!(state.volatile.peers[to as usize - 1].inflight_msgs, 1);
            }
        }
    }
}

/// The removal commits, then a change that does not name replica 3 commits too, all while the
/// replica hears nothing. The leader must still know where the replica left.
#[test]
fn replica_learns_of_its_removal_when_a_later_change_commits_too() {
    let mut removals = 0;
    for seed in 0..4 {
        if let Some(learned) = removal_then_later_change(seed) {
            assert!(
                learned,
                "seed {seed}: the replica never learned that it was removed"
            );
            removals += 1;
        }
    }
    assert!(
        removals >= 2,
        "only {removals} of 4 cases removed a replica"
    );
}

fn removal_then_later_change(seed: u64) -> Option<bool> {
    let mut cluster = SimCluster::new(
        3,
        seed,
        ClockMode::BoundedUncertainty,
        SwarmConfig::calm_3az(),
        FaultMutants::default(),
    );
    for _ in 0..40 {
        cluster.run_ticks(20).unwrap();
        if cluster.current_leader().is_some() {
            break;
        }
    }
    let leader = cluster.current_leader()?;
    for seq in 1..=5 {
        cluster
            .propose(leader, 7, seq, 1, 100 + u128::from(seq), 64)
            .ok()?;
        cluster.run_ticks(5).ok()?;
    }
    let two = set(&[1, 2]);
    cluster.propose_reconfig(leader, two, set(&[3])).ok()?;
    cluster.run_ticks(150).ok()?;
    let leader = cluster.current_leader()?;
    if node(&cluster, leader)
        .volatile
        .vol_log
        .latest_membership()
        .is_joint()
    {
        return None;
    }
    cluster.isolate_node(3, true);
    cluster.propose_reconfig(leader, two, NodeSet::EMPTY).ok()?;
    cluster.run_ticks(150).ok()?;
    let leader = cluster.current_leader()?;
    let committed = node(&cluster, leader).volatile.commit_index;
    if node(&cluster, leader)
        .volatile
        .vol_log
        .membership_at(committed)
        .all_members()
        .contains(3)
    {
        return None;
    }
    cluster.propose_reconfig(leader, two, set(&[4])).ok()?;
    cluster.run_ticks(150).ok()?;
    let leader = cluster.current_leader()?;
    if node(&cluster, leader)
        .volatile
        .vol_log
        .latest_membership()
        .is_joint()
    {
        return None;
    }
    let removal = node(&cluster, leader).volatile.pending_departure(3);
    cluster.heal_all();
    cluster.run_ticks(600).ok()?;
    if removal == 0 {
        // Nothing told the leader where replica 3 left, so nothing can reach it.
        return None;
    }
    Some(node(&cluster, 3).volatile.removal_latch)
}

/// The leader compacted at 5, then added learner 3 and removed it. The learner holds nothing, so
/// it can only learn of the removal from a snapshot.
#[test]
fn learner_added_and_removed_above_the_snapshot_learns_of_its_removal() {
    let log = chain(&learner_added_and_removed(), OLD_TERM);
    let two = Membership::simple(set(&[1, 2]));
    let learner = members(&[1, 2], &[3]);
    for seed in 0..4 {
        let states = [
            replica(&log, two, Some(5)),
            replica(&log, two, Some(5)),
            replica(&[], learner, None),
        ];
        let learned = removed_replica_hears_again(seed, states, Some((5, 8)), None)
            .unwrap_or_else(|| panic!("seed {seed}: no committed removal"));
        assert!(
            learned,
            "seed {seed}: the replica never learned that it was removed"
        );
    }
}

/// The removal is the last entry, and nobody writes after it. The leader does not wait for another
/// write: its snapshot for the learner ends right there.
#[test]
fn learner_learns_of_its_removal_without_a_later_write() {
    let log = chain(&learner_added_and_removed()[..7], OLD_TERM);
    let two = Membership::simple(set(&[1, 2]));
    for seed in 0..4 {
        let mut cluster = SimCluster::new(
            3,
            seed,
            ClockMode::BoundedUncertainty,
            SwarmConfig::calm_3az(),
            FaultMutants::default(),
        );
        let states = [
            replica(&log, two, Some(5)),
            replica(&log, two, Some(5)),
            replica(&[], members(&[1, 2], &[3]), None),
        ];
        for (id, state) in (1..).zip(states) {
            cluster.nodes[id as usize - 1].state =
                crash_recover(config(id), state, ClockInterval::exact(1));
        }
        cluster.heal_all();
        cluster.isolate_node(3, true);
        cluster.run_ticks(200).unwrap();
        let leader = cluster.current_leader().unwrap();
        cluster.propose(leader, 7, 1, 1, 101, 64).unwrap();
        cluster.run_ticks(60).unwrap();
        cluster
            .propose_reconfig(leader, set(&[1, 2]), NodeSet::EMPTY)
            .unwrap();
        cluster.run_ticks(60).unwrap();
        let state = node(&cluster, leader);
        let removal = state.volatile.pending_departure(3);
        assert!(removal > 5, "seed {seed}: no committed removal");
        assert_eq!(state.volatile.applied_index, removal);
        assert_eq!(state.volatile.vol_log.last_index(), removal);
        assert_eq!(state.persisted.log.anchor.index, removal, "seed {seed}");

        cluster.heal_all();
        cluster.run_ticks(600).unwrap();
        assert!(node(&cluster, 3).volatile.removal_latch, "seed {seed}");
    }
}

/// Replica 3 still holds an uncommitted change from the old term that adds it again. The new
/// leader has another entry in that slot.
fn states_with_older_change() -> [PersistedState; 3] {
    let log = chain(&voter_removal(3), OLD_TERM);
    let mut stale = log.clone();
    let parent: Digest = log.last().map_or(0, |e| e.entry_hash);
    let readd = joint(
        set(&[1, 2]),
        set(&[1, 2, 3]),
        NodeSet::EMPTY,
        NodeSet::EMPTY,
    );
    stale.push(entry(9, OLD_TERM, parent, readd));
    let three = Membership::simple(set(&[1, 2, 3]));
    [
        replica(&log, three, None),
        replica(&log, three, None),
        replica(&stale, three, None),
    ]
}

#[test]
fn replica_with_an_older_change_that_adds_it_learns_of_its_removal() {
    for seed in 0..4 {
        let learned = removed_replica_hears_again(seed, states_with_older_change(), None, None)
            .unwrap_or_else(|| panic!("seed {seed}: no committed removal"));
        assert!(
            learned,
            "seed {seed}: the replica never learned that it was removed"
        );
    }
}

/// Same as above, but the new leader's host compacted the removal at 6.
#[test]
fn replica_with_an_older_change_above_the_snapshot_learns_of_its_removal() {
    for seed in 0..4 {
        let learned = removed_replica_hears_again(seed, states_with_older_change(), None, Some(6))
            .unwrap_or_else(|| panic!("seed {seed}: no committed removal"));
        assert!(
            learned,
            "seed {seed}: the replica never learned that it was removed"
        );
    }
}

/// Replica 3 was a member again when it heard that 8 is committed. The removal at 5 is older than
/// that, so the removal alone does not tell the replica that it is still out.
#[test]
fn replica_that_heard_a_later_commit_index_learns_of_its_removal() {
    for compact in [None, Some(5), Some(6)] {
        for seed in 0..4 {
            let learned = removed_replica_hears_again(
                seed,
                states_with_older_change(),
                Some((8, 8)),
                compact,
            )
            .unwrap_or_else(|| panic!("seed {seed}: no committed removal"));
            assert!(
                learned,
                "seed {seed}, snapshot {compact:?}: the replica never learned that it was removed"
            );
        }
    }
}

/// The replica's own entry at the end of the snapshot is an old one that was replaced, and the
/// change that adds the replica again comes after it.
#[test]
fn replica_whose_log_conflicts_with_the_snapshot_learns_of_its_removal() {
    let log = chain(&voter_removal(3), OLD_TERM);
    let mut stale = log.clone();
    let parent: Digest = log.last().map_or(0, |e| e.entry_hash);
    let replaced = entry(9, OLD_TERM, parent, EntryKind::Data);
    let readd = joint(
        set(&[1, 2]),
        set(&[1, 2, 3]),
        NodeSet::EMPTY,
        NodeSet::EMPTY,
    );
    stale.push(replaced);
    stale.push(entry(10, OLD_TERM, replaced.entry_hash, readd));
    let three = Membership::simple(set(&[1, 2, 3]));
    for seed in 0..4 {
        let states = [
            replica(&log, three, None),
            replica(&log, three, None),
            replica(&stale, three, None),
        ];
        let learned = removed_replica_hears_again(seed, states, None, Some(9))
            .unwrap_or_else(|| panic!("seed {seed}: no committed removal"));
        assert!(
            learned,
            "seed {seed}: the replica never learned that it was removed"
        );
    }
}

/// A host saves the state it has, which is the state after the last applied entry. A snapshot
/// that the leader asks for must not claim to end earlier.
#[test]
fn snapshot_for_a_removed_replica_ends_at_the_last_applied_entry() {
    const REMOVAL: LogIndex = 9;
    let log = chain(&learner_added_and_removed(), OLD_TERM);
    let two = Membership::simple(set(&[1, 2]));
    let mut asked = 0;
    for seed in 0..4 {
        let states = [
            replica(&log, two, Some(5)),
            replica(&log, two, Some(5)),
            replica(&[], members(&[1, 2], &[3]), None),
        ];
        let mut cluster = SimCluster::new(
            3,
            seed,
            ClockMode::BoundedUncertainty,
            SwarmConfig::calm_3az(),
            FaultMutants::default(),
        );
        for id in 1..=3 {
            cluster.nodes[id as usize - 1].state =
                crash_recover(config(id), states[id as usize - 1], ClockInterval::exact(1));
        }
        cluster.heal_all();
        cluster.isolate_node(3, true);
        for node in &mut cluster.nodes[..2] {
            node.slow_disk_extra_delay = 5;
        }
        let mut waiting_for = None;
        for tick in 0..600u64 {
            if let Some(leader) = cluster.current_leader() {
                // What the leader does on its next tick.
                let mut state = *node(&cluster, leader);
                let clock = cluster.node_clock(leader);
                if waiting_for.is_some_and(|(id, index)| {
                    id != leader || state.persisted.log.anchor.index >= index
                }) {
                    waiting_for = None;
                }
                let tick_input = Input::Tick {
                    now: ClockInterval {
                        earliest: clock.earliest + 1,
                        latest: clock.latest + 1,
                    },
                    retry_jitter: 0,
                };
                let effects = step(&mut state, tick_input);
                for effect in (0..effects.len()).filter_map(|i| effects.get(i)) {
                    if let Effect::PersistSnapshot { anchor, .. } = effect {
                        assert_eq!(anchor.index, state.volatile.applied_index);
                        assert!(anchor.index >= REMOVAL);
                        assert_eq!(waiting_for, None, "the host has not confirmed the last one");
                        waiting_for = Some((leader, anchor.index));
                        asked += 1;
                    }
                }
                let _ = cluster.propose(leader, 7, tick + 1, 1, 100 + u128::from(tick), 64);
            }
            cluster.run_ticks(1).unwrap();
        }
    }
    assert!(asked >= 4, "the leader asked for only {asked} snapshots");
}

/// The replica refuses a snapshot that leaves it out, because it holds a later change that adds it.
/// It says where its log matches, but not before the new term is on disk.
#[test]
fn answer_to_a_refused_snapshot_waits_for_the_new_term() {
    let [good, _, stale] = states_with_older_change();
    let three = Membership::simple(set(&[1, 2, 3]));
    let entries: Vec<EntryMeta> = (1..=8).filter_map(|i| good.log.get(i)).collect();
    let anchor = replica(&entries, three, Some(6)).log.anchor;
    let now = ClockInterval::exact(2);
    let term = OLD_TERM + 1;
    let mut state = crash_recover(config(3), stale, ClockInterval::exact(1));
    let mut receive = |input: Input| -> Vec<Effect> {
        let effects = step(&mut state, input);
        (0..effects.len()).filter_map(|i| effects.get(i)).collect()
    };
    let snapshot = Input::NetRecv {
        from: 1,
        msg: NetMsg::InstallSnapshot { term, anchor },
        now,
    };
    let answer = Effect::NetSendControl {
        to: 1,
        msg: NetMsg::AppendResp {
            term,
            success: false,
            match_idx: 0,
            conflict_idx: 6,
            conflict_term: OLD_TERM,
        },
    };
    let effects = receive(snapshot);
    let [
        Effect::PersistHardState {
            persist_id,
            voted_for,
            ..
        },
    ] = effects[..]
    else {
        panic!("expected only the write of the new term, got {effects:?}");
    };
    let stored = Input::PersistAck {
        persist_id,
        kind: PersistAckKind::HardState { term, voted_for },
        now,
    };
    assert_eq!(receive(stored), [answer]);
    assert_eq!(receive(snapshot), [answer]);
}
