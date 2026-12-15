#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing
)]

use std::collections::BTreeMap;

use proptest::prelude::*;
use proptest_state_machine::{ReferenceStateMachine, StateMachineTest, prop_state_machine};
use unanime_kernel::{
    AppendOutcome, ClockInterval, DedupRing, EntryKind, EntryMeta, LogIndex, LogWindow,
    MAX_LOG_WINDOW, Membership, NodeSet, SnapshotAnchor,
};

fn base_voters() -> NodeSet {
    NodeSet::EMPTY.insert(1).insert(2).insert(3)
}

fn make_entry(index: LogIndex, term: u64, parent_hash: u128, payload_tag: u64) -> EntryMeta {
    let ts = ClockInterval::exact(index * 10);
    let payload_digest = u128::from(payload_tag);
    let entry_hash =
        EntryMeta::compute_hash(index, term, parent_hash, payload_digest, ts, 1, index);
    EntryMeta {
        index,
        term,
        parent_hash,
        entry_hash,
        payload_digest,
        payload_bytes: 8,
        ts,
        key_hint: (payload_tag % 8) + 1,
        client_id: 1,
        seq_no: index,
        kind: EntryKind::Data,
    }
}

#[derive(Clone, Debug)]
enum LogTransition {
    /// Push a fresh entry at `last_index + 1` with `term >= last_term`.
    PushNew { term_delta: u64, payload_tag: u64 },
    /// Raft Fig. 2 Rule 3: re-apply an identical existing entry (MUST NOT truncate suffix!).
    ApplyDuplicateExisting { offset_from_anchor: u64 },
    /// Apply a conflicting entry at an existing index with higher term (MUST truncate suffix!).
    ApplyConflictingOverwrite {
        offset_from_anchor: u64,
        term_bump: u64,
        payload_tag: u64,
    },
    /// Apply next sequential entry via `apply_append_entry`.
    ApplyAppendNext { term_delta: u64, payload_tag: u64 },
    /// Mark an existing index CTRL `.faulty`.
    MarkFaulty { offset_from_anchor: u64 },
    /// Repair a `.faulty` slot with its original valid entry.
    RepairFaulty { offset_from_anchor: u64 },
    /// Truncate uncommitted tail down to `keep_index`.
    TruncateTailTo { keep_offset: u64 },
    /// Install snapshot advancing anchor forward.
    InstallSnapshot { advance_by: u64, term_bump: u64 },
}

#[derive(Clone, Debug)]
struct RefLogModel {
    anchor: SnapshotAnchor,
    /// Map of `index -> (original_valid_entry, is_faulty)`.
    slots: BTreeMap<LogIndex, (EntryMeta, bool)>,
}

impl RefLogModel {
    fn last_index(&self) -> LogIndex {
        self.slots
            .keys()
            .next_back()
            .copied()
            .unwrap_or(self.anchor.index)
    }

    fn last_term(&self) -> u64 {
        self.slots
            .values()
            .next_back()
            .map(|(e, _)| e.term)
            .unwrap_or(self.anchor.term)
    }

    fn hash_of(&self, index: LogIndex) -> Option<u128> {
        if index == self.anchor.index {
            Some(self.anchor.entry_hash)
        } else {
            self.slots.get(&index).map(|(e, _)| e.entry_hash)
        }
    }

    fn has_any_faulty(&self) -> bool {
        self.slots.values().any(|(_, faulty)| *faulty)
    }

    fn has_faulty_upto(&self, upto: LogIndex) -> bool {
        self.slots
            .iter()
            .any(|(&k, &(_, faulty))| k <= upto && faulty)
    }
}

struct LogWindowRefMachine;

impl ReferenceStateMachine for LogWindowRefMachine {
    type State = RefLogModel;
    type Transition = LogTransition;

    fn init_state() -> BoxedStrategy<Self::State> {
        Just(RefLogModel {
            anchor: SnapshotAnchor {
                index: 0,
                term: 0,
                entry_hash: 0,
                parent_hash: 0,
                state_checksum: 0,
                last_included_ts: ClockInterval::exact(0),
                max_compacted_ts_latest: 0,
                membership: Membership::simple(base_voters()),
                dedup_ring: DedupRing::new(),
            },
            slots: BTreeMap::new(),
        })
        .boxed()
    }

    fn transitions(state: &Self::State) -> BoxedStrategy<Self::Transition> {
        let len = state.slots.len() as u64;
        let mut choices: Vec<BoxedStrategy<LogTransition>> = vec![
            (0u64..3, any::<u64>())
                .prop_map(|(term_delta, payload_tag)| LogTransition::PushNew {
                    term_delta,
                    payload_tag,
                })
                .boxed(),
            (0u64..3, any::<u64>())
                .prop_map(|(term_delta, payload_tag)| LogTransition::ApplyAppendNext {
                    term_delta,
                    payload_tag,
                })
                .boxed(),
            (1u64..=4, 0u64..3)
                .prop_map(|(advance_by, term_bump)| LogTransition::InstallSnapshot {
                    advance_by,
                    term_bump,
                })
                .boxed(),
        ];

        if len > 0 {
            choices.push(
                (1u64..=len)
                    .prop_map(|offset_from_anchor| LogTransition::ApplyDuplicateExisting {
                        offset_from_anchor,
                    })
                    .boxed(),
            );
            choices.push(
                (1u64..=len, 1u64..=3, any::<u64>())
                    .prop_map(|(offset_from_anchor, term_bump, payload_tag)| {
                        LogTransition::ApplyConflictingOverwrite {
                            offset_from_anchor,
                            term_bump,
                            payload_tag,
                        }
                    })
                    .boxed(),
            );
            choices.push(
                (1u64..=len)
                    .prop_map(|offset_from_anchor| LogTransition::MarkFaulty { offset_from_anchor })
                    .boxed(),
            );
            choices.push(
                (1u64..=len)
                    .prop_map(|offset_from_anchor| LogTransition::RepairFaulty {
                        offset_from_anchor,
                    })
                    .boxed(),
            );
            choices.push(
                (0u64..=len)
                    .prop_map(|keep_offset| LogTransition::TruncateTailTo { keep_offset })
                    .boxed(),
            );
        }

        proptest::strategy::Union::new(choices).boxed()
    }

    fn preconditions(state: &Self::State, transition: &Self::Transition) -> bool {
        let len = state.slots.len();
        match transition {
            LogTransition::PushNew { .. } | LogTransition::ApplyAppendNext { .. } => {
                len < MAX_LOG_WINDOW
            }
            LogTransition::ApplyDuplicateExisting { offset_from_anchor } => {
                let idx = state.anchor.index + offset_from_anchor;
                matches!(state.slots.get(&idx), Some((_, false)))
                    && state.hash_of(idx - 1).is_some()
            }
            LogTransition::ApplyConflictingOverwrite {
                offset_from_anchor, ..
            } => {
                let idx = state.anchor.index + offset_from_anchor;
                state.slots.contains_key(&idx) && !state.has_faulty_upto(idx - 1)
            }
            LogTransition::MarkFaulty { offset_from_anchor } => {
                let idx = state.anchor.index + offset_from_anchor;
                state.slots.contains_key(&idx)
            }
            LogTransition::RepairFaulty { offset_from_anchor } => {
                let idx = state.anchor.index + offset_from_anchor;
                matches!(state.slots.get(&idx), Some((_, true)))
            }
            LogTransition::TruncateTailTo { keep_offset } => {
                (*keep_offset as usize) <= state.slots.len()
            }
            LogTransition::InstallSnapshot { .. } => true,
        }
    }

    fn apply(mut state: Self::State, transition: &Self::Transition) -> Self::State {
        match transition {
            LogTransition::PushNew {
                term_delta,
                payload_tag,
            } => {
                let idx = state.last_index() + 1;
                let term = state.last_term().saturating_add(*term_delta).max(1);
                let prev_hash = state.hash_of(idx - 1).unwrap_or(0);
                let entry = make_entry(idx, term, prev_hash, *payload_tag);
                state.slots.insert(idx, (entry, false));
            }
            LogTransition::ApplyAppendNext {
                term_delta,
                payload_tag,
            } => {
                let idx = state.last_index() + 1;
                let prev_faulty = state.has_faulty_upto(idx - 1);
                if !prev_faulty {
                    let term = state.last_term().saturating_add(*term_delta).max(1);
                    let prev_hash = state.hash_of(idx - 1).unwrap_or(0);
                    let entry = make_entry(idx, term, prev_hash, *payload_tag);
                    state.slots.insert(idx, (entry, false));
                }
            }
            LogTransition::ApplyDuplicateExisting { .. } => {
                // Rule 3: duplicate with matching term MUST leave the entire log (including suffix!) unchanged.
            }
            LogTransition::ApplyConflictingOverwrite {
                offset_from_anchor,
                term_bump,
                payload_tag,
            } => {
                let idx = state.anchor.index + offset_from_anchor;
                if let Some((old_e, _)) = state.slots.get(&idx).copied() {
                    let prev_hash = state.hash_of(idx - 1).unwrap_or(0);
                    let new_term = old_e.term.saturating_add(*term_bump);
                    let new_entry = make_entry(idx, new_term, prev_hash, *payload_tag);
                    state.slots.retain(|&k, _| k < idx);
                    state.slots.insert(idx, (new_entry, false));
                }
            }
            LogTransition::MarkFaulty { offset_from_anchor } => {
                let idx = state.anchor.index + offset_from_anchor;
                if let Some((_, faulty)) = state.slots.get_mut(&idx) {
                    *faulty = true;
                }
            }
            LogTransition::RepairFaulty { offset_from_anchor } => {
                let idx = state.anchor.index + offset_from_anchor;
                if let Some((_, faulty)) = state.slots.get_mut(&idx) {
                    *faulty = false;
                }
            }
            LogTransition::TruncateTailTo { keep_offset } => {
                let keep_idx = state.anchor.index + keep_offset;
                state.slots.retain(|&k, _| k <= keep_idx);
            }
            LogTransition::InstallSnapshot {
                advance_by,
                term_bump,
            } => {
                let new_idx = state.anchor.index + advance_by;
                let new_term = state.last_term().saturating_add(*term_bump).max(1);
                let new_anchor = SnapshotAnchor {
                    index: new_idx,
                    term: new_term,
                    entry_hash: (new_idx as u128) ^ 0xA5A5_5A5A,
                    parent_hash: state.anchor.entry_hash,
                    state_checksum: new_idx as u128,
                    last_included_ts: ClockInterval::exact(new_idx * 10),
                    max_compacted_ts_latest: new_idx * 10,
                    membership: state.anchor.membership,
                    dedup_ring: DedupRing::new(),
                };
                let keep_suffix = matches!(
                    state.slots.get(&new_idx),
                    Some((e, false)) if e.term == new_anchor.term && e.entry_hash == new_anchor.entry_hash
                );
                state.anchor = new_anchor;
                if keep_suffix {
                    state.slots.retain(|&k, _| k > new_idx);
                } else {
                    state.slots.clear();
                }
            }
        }
        state
    }
}

struct SutLogWindow<const BUG_TRUNCATE_RULE3: bool> {
    window: LogWindow,
    oracle_entries: BTreeMap<LogIndex, EntryMeta>,
}

impl<const BUG_TRUNCATE_RULE3: bool> StateMachineTest for SutLogWindow<BUG_TRUNCATE_RULE3> {
    type SystemUnderTest = Self;
    type Reference = LogWindowRefMachine;

    fn init_test(ref_state: &<Self::Reference as ReferenceStateMachine>::State) -> Self {
        Self {
            window: LogWindow::new(ref_state.anchor),
            oracle_entries: BTreeMap::new(),
        }
    }

    fn apply(
        mut state: Self::SystemUnderTest,
        ref_state: &<Self::Reference as ReferenceStateMachine>::State,
        transition: <Self::Reference as ReferenceStateMachine>::Transition,
    ) -> Self::SystemUnderTest {
        match transition {
            LogTransition::PushNew {
                term_delta,
                payload_tag,
            } => {
                let idx = state.window.last_index() + 1;
                let term = state.window.last_term().saturating_add(term_delta).max(1);
                let prev_hash = state.window.hash_of(idx - 1).unwrap_or(0);
                let entry = make_entry(idx, term, prev_hash, payload_tag);
                let res = state.window.push_new(entry, idx * 10);
                assert_eq!(res, Ok(idx));
                state.oracle_entries.insert(idx, entry);
            }
            LogTransition::ApplyAppendNext {
                term_delta,
                payload_tag,
            } => {
                let idx = state.window.last_index() + 1;
                let prev_idx = idx - 1;
                let prev_term = state.window.term_of(prev_idx).unwrap_or(0);
                let prev_hash = state.window.hash_of(prev_idx).unwrap_or(0);
                let term = state.window.last_term().saturating_add(term_delta).max(1);
                let entry = make_entry(idx, term, prev_hash, payload_tag);
                let prev_faulty =
                    prev_idx > state.window.anchor.index && state.window.has_faulty_upto(prev_idx);
                let outcome = state.window.apply_append_entry_with_fault(
                    prev_idx,
                    prev_term,
                    entry,
                    idx * 10,
                    BUG_TRUNCATE_RULE3,
                );
                if prev_faulty {
                    assert!(matches!(outcome, AppendOutcome::PrevMismatch { .. }));
                } else {
                    assert_eq!(
                        outcome,
                        AppendOutcome::Accepted {
                            last_index: idx,
                            was_matching_duplicate: false,
                            truncated_conflict: false
                        }
                    );
                    state.oracle_entries.insert(idx, entry);
                }
            }
            LogTransition::ApplyDuplicateExisting { offset_from_anchor } => {
                let idx = state.window.anchor.index + offset_from_anchor;
                let prev_idx = idx - 1;
                let before_last = state.window.last_index();
                let existing = state.window.get(idx).unwrap();
                let prev_term = state.window.term_of(prev_idx).unwrap();
                let prev_faulty =
                    prev_idx > state.window.anchor.index && state.window.has_faulty_upto(prev_idx);
                let outcome = state.window.apply_append_entry_with_fault(
                    prev_idx,
                    prev_term,
                    existing,
                    idx * 10,
                    BUG_TRUNCATE_RULE3,
                );
                if prev_faulty {
                    assert!(matches!(outcome, AppendOutcome::PrevMismatch { .. }));
                } else {
                    // Raft Fig. 2 Rule 3: MUST NOT truncate suffix!
                    assert_eq!(
                        state.window.last_index(),
                        before_last,
                        "Rule 3 violation: duplicate append truncated suffix from {before_last} to {}",
                        state.window.last_index()
                    );
                    assert_eq!(
                        outcome,
                        AppendOutcome::Accepted {
                            last_index: before_last,
                            was_matching_duplicate: true,
                            truncated_conflict: false
                        },
                        "Rule 3 violation: matching duplicate was overwritten instead of preserved"
                    );
                }
            }
            LogTransition::ApplyConflictingOverwrite {
                offset_from_anchor,
                term_bump,
                payload_tag,
            } => {
                let idx = state.window.anchor.index + offset_from_anchor;
                let prev_idx = idx - 1;
                let old_term = state.window.term_of(idx).unwrap();
                let prev_term = state.window.term_of(prev_idx).unwrap();
                let prev_hash = state.window.hash_of(prev_idx).unwrap();
                let new_entry = make_entry(
                    idx,
                    old_term.saturating_add(term_bump),
                    prev_hash,
                    payload_tag,
                );
                let outcome = state.window.apply_append_entry_with_fault(
                    prev_idx,
                    prev_term,
                    new_entry,
                    idx * 10,
                    BUG_TRUNCATE_RULE3,
                );
                assert_eq!(
                    outcome,
                    AppendOutcome::Accepted {
                        last_index: idx,
                        was_matching_duplicate: false,
                        truncated_conflict: true
                    }
                );
                state.oracle_entries.retain(|&k, _| k < idx);
                state.oracle_entries.insert(idx, new_entry);
            }
            LogTransition::MarkFaulty { offset_from_anchor } => {
                let idx = state.window.anchor.index + offset_from_anchor;
                assert!(state.window.mark_faulty(idx));
            }
            LogTransition::RepairFaulty { offset_from_anchor } => {
                let idx = state.window.anchor.index + offset_from_anchor;
                let original = state.oracle_entries[&idx];
                assert!(state.window.repair_faulty_slot(original));
            }
            LogTransition::TruncateTailTo { keep_offset } => {
                let keep_idx = state.window.anchor.index + keep_offset;
                state.window.truncate_tail_to(keep_idx);
                state.oracle_entries.retain(|&k, _| k <= keep_idx);
            }
            LogTransition::InstallSnapshot { .. } => {
                state.window.install_snapshot(ref_state.anchor, 0);
                state
                    .oracle_entries
                    .retain(|&k, _| k > ref_state.anchor.index);
            }
        }
        state
    }

    fn check_invariants(
        state: &Self::SystemUnderTest,
        ref_state: &<Self::Reference as ReferenceStateMachine>::State,
    ) {
        assert_eq!(state.window.last_index(), ref_state.last_index());
        assert_eq!(state.window.has_any_faulty(), ref_state.has_any_faulty());
        assert_eq!(state.window.anchor.index, ref_state.anchor.index);
        for (&idx, (expected_entry, expected_faulty)) in &ref_state.slots {
            assert_eq!(state.window.is_faulty(idx), *expected_faulty);
            assert_eq!(state.window.get(idx), Some(*expected_entry));
            assert_eq!(state.window.term_of(idx), Some(expected_entry.term));
            assert_eq!(state.window.hash_of(idx), Some(expected_entry.entry_hash));
        }
    }
}

type CleanLogWindow = SutLogWindow<false>;
type BuggyRule3LogWindow = SutLogWindow<true>;

prop_state_machine! {
    #![proptest_config(ProptestConfig {
        cases: 128,
        failure_persistence: None,
        ..ProptestConfig::default()
    })]

    #[test]
    fn proptest_state_machine_log_window(sequential 1..32 => CleanLogWindow);

    /// Negative control: enables `NC7` (`bug_truncate_on_matching = true`) and proves
    /// `proptest-state-machine` automatically synthesizes and shrinks a Rule-3 violation!
    #[test]
    #[should_panic(expected = "Rule 3 violation")]
    fn neg_control_proptest_state_machine_catches_rule3_bug(sequential 1..32 => BuggyRule3LogWindow);
}
