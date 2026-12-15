#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing
)]

use proptest::prelude::*;
use unanime_kernel::{
    ClockInterval, CtrlSlotStatus, DedupEntry, DedupRing, EntryKind, EntryMeta, MAX_DEDUP_ENTRIES,
    Membership, NetMsg, NodeSet, SnapshotAnchor,
};
use unanime_net::{
    DEDUP_ENTRY_WIRE_BYTES, DEFAULT_MAX_BODY_BYTES, DedupRingWire, FRAME_HEADER_LEN, Lane,
    NetError, WireEnvelope, WirePayload, decode_dedup_ring, decode_envelope, decode_payload,
    encode_dedup_ring, encode_envelope,
};

fn arb_node_set() -> impl Strategy<Value = NodeSet> {
    (0u16..=0x007f).prop_map(|bits| {
        let mut ns = NodeSet::EMPTY;
        for id in 1u16..=7u16 {
            if (bits & (1u16 << (id - 1))) != 0 {
                ns = ns.insert(id);
            }
        }
        ns
    })
}

fn arb_membership() -> impl Strategy<Value = Membership> {
    (
        arb_node_set(),
        arb_node_set(),
        arb_node_set(),
        arb_node_set(),
    )
        .prop_map(|(voters_old, voters_new, learners, outgoing)| Membership {
            voters_old,
            voters_new,
            learners,
            outgoing_learners: if voters_new.is_empty() {
                NodeSet::EMPTY
            } else {
                learners.intersect(outgoing)
            },
        })
}

fn arb_clock() -> impl Strategy<Value = ClockInterval> {
    (any::<u64>(), 0u64..10_000).prop_map(|(e, d)| ClockInterval {
        earliest: e,
        latest: e.saturating_add(d),
    })
}

fn arb_entry_kind() -> impl Strategy<Value = EntryKind> {
    prop_oneof![
        Just(EntryKind::Data),
        Just(EntryKind::NoOp),
        Just(EntryKind::EndLease),
        arb_membership().prop_map(EntryKind::EnterJoint),
        arb_membership().prop_map(EntryKind::LeaveJoint),
    ]
}

fn arb_entry_meta() -> impl Strategy<Value = EntryMeta> {
    (
        (any::<u64>(), any::<u64>(), any::<u128>(), any::<u128>()),
        (any::<u128>(), any::<u32>(), arb_clock(), any::<u64>()),
        (any::<u64>(), any::<u64>(), arb_entry_kind()),
    )
        .prop_map(
            |(
                (index, term, parent_hash, entry_hash),
                (payload_digest, payload_bytes, ts, key_hint),
                (client_id, seq_no, kind),
            )| EntryMeta {
                index,
                term,
                parent_hash,
                entry_hash,
                payload_digest,
                payload_bytes,
                ts,
                key_hint,
                client_id,
                seq_no,
                kind,
            },
        )
}

fn arb_dedup_ring() -> impl Strategy<Value = DedupRing> {
    (0usize..=MAX_DEDUP_ENTRIES).prop_flat_map(|len| {
        let cursor_strat: BoxedStrategy<usize> = if len == MAX_DEDUP_ENTRIES {
            (0usize..MAX_DEDUP_ENTRIES).boxed()
        } else {
            Just(len).boxed()
        };
        (
            Just(len),
            cursor_strat,
            prop::collection::vec((any::<u64>(), any::<u64>(), any::<u64>()), len),
        )
            .prop_map(|(len, cursor, active)| {
                let mut entries = [DedupEntry::ZERO; MAX_DEDUP_ENTRIES];
                for (slot, (client_id, seq_no, applied_index)) in entries.iter_mut().zip(active) {
                    *slot = DedupEntry {
                        client_id,
                        seq_no,
                        applied_index,
                    };
                }
                DedupRing::from_parts(entries, len, cursor).expect("valid generated DedupRing")
            })
    })
}

fn arb_snapshot_anchor() -> impl Strategy<Value = SnapshotAnchor> {
    (
        any::<u64>(),
        any::<u64>(),
        any::<u128>(),
        any::<u128>(),
        any::<u128>(),
        arb_clock(),
        any::<u64>(),
        arb_membership(),
        arb_dedup_ring(),
    )
        .prop_map(
            |(
                index,
                term,
                entry_hash,
                parent_hash,
                state_checksum,
                last_included_ts,
                max_compacted_ts_latest,
                membership,
                dedup_ring,
            )| SnapshotAnchor {
                index,
                term,
                entry_hash,
                parent_hash,
                state_checksum,
                last_included_ts,
                max_compacted_ts_latest,
                membership,
                dedup_ring,
            },
        )
}

fn arb_ctrl_status() -> impl Strategy<Value = CtrlSlotStatus> {
    prop_oneof![
        arb_entry_meta().prop_map(CtrlSlotStatus::Present),
        Just(CtrlSlotStatus::Nack),
        Just(CtrlSlotStatus::Faulty),
        Just(CtrlSlotStatus::Compacted),
    ]
}

fn arb_net_msg() -> impl Strategy<Value = NetMsg> {
    prop_oneof![
        (any::<u64>(), any::<u64>(), any::<u64>(), any::<bool>()).prop_map(
            |(term, last_log_term, last_log_idx, bypass_leader_stickiness)| NetMsg::PreVoteReq {
                term,
                last_log_term,
                last_log_idx,
                bypass_leader_stickiness,
            }
        ),
        (any::<u64>(), any::<bool>(), any::<bool>(), any::<bool>()).prop_map(
            |(term, granted, has_active_leader, log_more_up_to_date)| NetMsg::PreVoteResp {
                term,
                granted,
                has_active_leader,
                log_more_up_to_date,
            }
        ),
        (any::<u64>(), any::<u64>(), any::<u64>(), any::<bool>()).prop_map(
            |(term, last_log_term, last_log_idx, force_transfer)| NetMsg::VoteReq {
                term,
                last_log_term,
                last_log_idx,
                force_transfer,
            }
        ),
        (any::<u64>(), any::<bool>(), any::<u64>()).prop_map(|(term, granted, voter_clock)| {
            NetMsg::VoteResp {
                term,
                granted,
                voter_clock,
            }
        }),
        (
            any::<u64>(),
            any::<u64>(),
            any::<u64>(),
            any::<u128>(),
            prop::option::of(arb_entry_meta()),
            any::<u64>(),
        )
            .prop_map(
                |(term, prev_idx, prev_term, prev_hash, entry, leader_commit)| NetMsg::AppendReq {
                    term,
                    prev_idx,
                    prev_term,
                    prev_hash,
                    entry,
                    leader_commit,
                }
            ),
        (
            any::<u64>(),
            any::<bool>(),
            any::<u64>(),
            any::<u64>(),
            any::<u64>(),
        )
            .prop_map(|(term, success, match_idx, conflict_idx, conflict_term)| {
                NetMsg::AppendResp {
                    term,
                    success,
                    match_idx,
                    conflict_idx,
                    conflict_term,
                }
            }),
        (any::<u64>(), any::<u16>(), any::<u64>()).prop_map(|(term, target, last_log_idx)| {
            NetMsg::TakeoverHandoff {
                term,
                target,
                last_log_idx,
            }
        }),
        (any::<u64>(), arb_snapshot_anchor())
            .prop_map(|(term, anchor)| NetMsg::InstallSnapshot { term, anchor }),
        (any::<u64>(), any::<u64>())
            .prop_map(|(term, index)| NetMsg::CtrlRepairReq { term, index }),
        (any::<u64>(), any::<u64>(), arb_ctrl_status()).prop_map(|(term, index, status)| {
            NetMsg::CtrlRepairResp {
                term,
                index,
                status,
            }
        }),
    ]
}

fn arb_envelope() -> impl Strategy<Value = WireEnvelope> {
    let lane = prop_oneof![Just(Lane::Control), Just(Lane::Data)];
    let payload = prop_oneof![
        (arb_net_msg(), prop::collection::vec(any::<u8>(), 0..256))
            .prop_map(|(msg, body)| WirePayload::Consensus { msg, body }),
        (any::<u64>(), any::<u64>(), any::<u64>()).prop_map(
            |(probe_id, sender_ts_us, sender_scratch_fsync_us)| WirePayload::ShadowProbe {
                probe_id,
                sender_ts_us,
                sender_scratch_fsync_us,
            }
        ),
        (any::<u64>(), any::<u64>(), any::<u64>(), any::<u64>()).prop_map(
            |(probe_id, sender_ts_us, responder_scratch_fsync_us, responder_commit_index)| {
                WirePayload::ShadowProbeAck {
                    probe_id,
                    sender_ts_us,
                    responder_scratch_fsync_us,
                    responder_commit_index,
                }
            }
        ),
    ];
    (any::<u16>(), any::<u16>(), lane, payload).prop_map(|(from, to, lane, payload)| WireEnvelope {
        from,
        to,
        lane,
        payload,
    })
}

fn arb_dedup_ring_wire() -> impl Strategy<Value = DedupRingWire> {
    (0usize..=MAX_DEDUP_ENTRIES).prop_flat_map(|len| {
        let cursor_strat: BoxedStrategy<usize> = if len == MAX_DEDUP_ENTRIES {
            (0usize..MAX_DEDUP_ENTRIES).boxed()
        } else {
            Just(len).boxed()
        };
        (
            Just(len),
            cursor_strat,
            prop::collection::vec((any::<u64>(), any::<u64>(), any::<u64>()), len),
        )
            .prop_map(|(len, cursor, active)| {
                let mut entries = [(0u64, 0u64, 0u64); MAX_DEDUP_ENTRIES];
                for (slot, item) in entries.iter_mut().zip(active) {
                    *slot = item;
                }
                DedupRingWire {
                    entries,
                    len,
                    cursor,
                }
            })
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    #[test]
    fn prop_dedup_ring_wire_roundtrip(ring in arb_dedup_ring_wire()) {
        let encoded = encode_dedup_ring(&ring).unwrap();
        prop_assert_eq!(encoded.len(), 2 + ring.len * DEDUP_ENTRY_WIRE_BYTES);
        let decoded = decode_dedup_ring(&encoded).unwrap();
        prop_assert_eq!(decoded, ring);
    }

    #[test]
    fn prop_dedup_ring_wire_truncation_rejected(
        ring in arb_dedup_ring_wire(),
        cut_selector in any::<usize>(),
    ) {
        let encoded = encode_dedup_ring(&ring).unwrap();
        let cut = cut_selector % encoded.len();
        prop_assert!(matches!(
            decode_dedup_ring(&encoded[..cut]),
            Err(NetError::TruncatedPayload)
        ));
    }

    #[test]
    fn prop_dedup_ring_wire_trailing_bytes_rejected(
        ring in arb_dedup_ring_wire(),
        junk in prop::collection::vec(any::<u8>(), 1..32),
    ) {
        let mut encoded = encode_dedup_ring(&ring).unwrap();
        encoded.extend_from_slice(&junk);
        let err = decode_dedup_ring(&encoded).unwrap_err();
        prop_assert!(
            matches!(err, NetError::TrailingBytes { remaining } if remaining == junk.len()),
            "expected TrailingBytes({}), got {:?}",
            junk.len(),
            err
        );
    }

    #[test]
    fn prop_dedup_ring_wire_arbitrary_bytes_never_panic(
        raw in prop::collection::vec(any::<u8>(), 0..2048)
    ) {
        if let Ok(ring) = decode_dedup_ring(&raw) {
            prop_assert!(ring.is_valid());
            let reencoded = encode_dedup_ring(&ring).unwrap();
            prop_assert_eq!(reencoded, raw);
        }
    }

    #[test]
    fn prop_wire_envelope_roundtrip(env in arb_envelope()) {
        let encoded = encode_envelope(&env);
        let decoded = decode_envelope(&encoded, DEFAULT_MAX_BODY_BYTES).unwrap();
        prop_assert_eq!(decoded, env);
    }

    #[test]
    fn prop_wire_single_bit_flip_always_rejected(
        env in arb_envelope(),
        bit_selector in any::<usize>(),
    ) {
        let mut encoded = encode_envelope(&env);
        let total_bits = encoded.len() * 8;
        let bit_idx = bit_selector % total_bits;
        encoded[bit_idx / 8] ^= 1u8 << (bit_idx % 8);
        prop_assert!(
            decode_envelope(&encoded, DEFAULT_MAX_BODY_BYTES).is_err(),
            "single-bit flip at bit {bit_idx} / {total_bits} was silently accepted!"
        );
    }

    #[test]
    fn prop_wire_truncation_always_rejected(
        env in arb_envelope(),
        cut_selector in any::<usize>(),
    ) {
        let encoded = encode_envelope(&env);
        let cut = cut_selector % encoded.len();
        prop_assert!(decode_envelope(&encoded[..cut], DEFAULT_MAX_BODY_BYTES).is_err());
    }

    #[test]
    fn prop_wire_trailing_payload_bytes_rejected(
        env in arb_envelope(),
        junk in prop::collection::vec(any::<u8>(), 1..32),
    ) {
        let encoded = encode_envelope(&env);
        let tag = u16::from_le_bytes([encoded[10], encoded[11]]);
        let body_len = u32::from_le_bytes([encoded[12], encoded[13], encoded[14], encoded[15]]) as usize;
        let mut payload = encoded[FRAME_HEADER_LEN..FRAME_HEADER_LEN + body_len].to_vec();
        payload.extend_from_slice(&junk);
        let err = decode_payload(tag, &payload).unwrap_err();
        prop_assert!(
            matches!(err, NetError::TrailingBytes { remaining } if remaining == junk.len()),
            "expected TrailingBytes({}), got {:?}",
            junk.len(),
            err
        );
    }

    #[test]
    fn prop_wire_arbitrary_bytes_never_panic(raw in prop::collection::vec(any::<u8>(), 0..512)) {
        let _ = decode_envelope(&raw, 64 * 1024);
    }
}

/// Negative control: proves our single-bit-flip property catches a weakened decoder
/// that skips the body CRC32C check.
#[test]
#[should_panic(expected = "negative control: bit flip accepted when CRC skipped")]
fn neg_control_proptest_catches_crc_bypass() {
    let env = WireEnvelope {
        from: 1,
        to: 2,
        lane: Lane::Control,
        payload: WirePayload::ShadowProbe {
            probe_id: 42,
            sender_ts_us: 1000,
            sender_scratch_fsync_us: 50,
        },
    };
    let mut encoded = encode_envelope(&env);
    let body_byte = FRAME_HEADER_LEN + 2;
    encoded[body_byte] ^= 0x01;
    assert!(decode_envelope(&encoded, DEFAULT_MAX_BODY_BYTES).is_err());
    let tag = u16::from_le_bytes([encoded[10], encoded[11]]);
    let body_len =
        u32::from_le_bytes([encoded[12], encoded[13], encoded[14], encoded[15]]) as usize;
    if decode_payload(tag, &encoded[FRAME_HEADER_LEN..FRAME_HEADER_LEN + body_len]).is_ok() {
        panic!("negative control: bit flip accepted when CRC skipped");
    }
}
