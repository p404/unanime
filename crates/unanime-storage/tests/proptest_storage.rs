#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing
)]

use proptest::prelude::*;
use unanime_kernel::{
    ClockInterval, DedupEntry, DedupRing, EntryKind, EntryMeta, MAX_DEDUP_ENTRIES, Membership,
    NodeSet, SnapshotAnchor,
};
use unanime_storage::{
    HEADER_SLOT_SIZE, SECTOR_SIZE, SUPERBLOCK_COPIES, SUPERBLOCK_RECORD_BYTES, SuperblockRecord,
    WalHeaderSlot, decode_prepare_frame, encode_prepare_frame, payload_digest_128,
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

fn arb_superblock() -> impl Strategy<Value = SuperblockRecord> {
    (
        (any::<u64>(), any::<u128>(), any::<u64>(), any::<u16>()),
        (any::<u16>(), any::<u64>(), any::<u64>()),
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
        ),
    )
        .prop_map(
            |(
                (sequence, parent_hash, term, voted_for),
                (fortified_lead, fortified_lead_epoch, segment_gen),
                (
                    index,
                    a_term,
                    entry_hash,
                    a_parent_hash,
                    state_checksum,
                    last_included_ts,
                    max_compacted_ts_latest,
                    membership,
                    dedup_ring,
                ),
            )| SuperblockRecord {
                sequence,
                parent_hash,
                term,
                voted_for,
                fortified_lead,
                fortified_lead_epoch,
                segment_gen,
                snapshot_anchor: SnapshotAnchor {
                    index,
                    term: a_term,
                    entry_hash,
                    parent_hash: a_parent_hash,
                    state_checksum,
                    last_included_ts,
                    max_compacted_ts_latest,
                    membership,
                    dedup_ring,
                },
            },
        )
}

fn arb_wal_header() -> impl Strategy<Value = WalHeaderSlot> {
    (
        (any::<u64>(), any::<u64>(), any::<u128>(), any::<u128>()),
        (
            any::<u64>(),
            any::<u32>(),
            any::<u32>(),
            any::<u64>(),
            any::<u32>(),
        ),
    )
        .prop_map(
            |(
                (index, term, entry_hash, parent_hash),
                (prepare_offset, prepare_len, payload_crc32c, segment_gen, flags),
            )| WalHeaderSlot {
                index,
                term,
                entry_hash,
                parent_hash,
                prepare_offset,
                prepare_len,
                payload_crc32c,
                segment_gen,
                flags,
            },
        )
}

fn arb_entry_and_payload() -> impl Strategy<Value = (EntryMeta, Vec<u8>)> {
    let kind = prop_oneof![
        Just(EntryKind::Data),
        Just(EntryKind::NoOp),
        Just(EntryKind::EndLease),
        arb_membership().prop_map(EntryKind::EnterJoint),
        arb_membership().prop_map(EntryKind::LeaveJoint),
    ];
    (
        (any::<u64>(), any::<u64>(), any::<u128>()),
        (any::<u64>(), any::<u64>(), any::<u64>(), arb_clock()),
        kind,
        prop::collection::vec(any::<u8>(), 0..512),
    )
        .prop_map(
            |((index, term, parent_hash), (client_id, seq_no, key_hint, ts), kind, payload)| {
                let payload_digest = payload_digest_128(&payload);
                let entry_hash = EntryMeta::compute_hash(
                    index,
                    term,
                    parent_hash,
                    payload_digest,
                    ts,
                    client_id,
                    seq_no,
                );
                let entry = EntryMeta {
                    index,
                    term,
                    parent_hash,
                    entry_hash,
                    payload_digest,
                    payload_bytes: payload.len() as u32,
                    ts,
                    key_hint,
                    client_id,
                    seq_no,
                    kind,
                };
                (entry, payload)
            },
        )
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    #[test]
    fn prop_superblock_roundtrip_and_copy_invariance(
        rec in arb_superblock(),
        copy_a in 0u16..(SUPERBLOCK_COPIES as u16),
        copy_b in 0u16..(SUPERBLOCK_COPIES as u16),
    ) {
        let mut sec_a = [0u8; SECTOR_SIZE];
        let mut sec_b = [0u8; SECTOR_SIZE];
        rec.encode_sector(copy_a, &mut sec_a);
        rec.encode_sector(copy_b, &mut sec_b);

        // CRC32C at bytes `[SUPERBLOCK_RECORD_BYTES-4..SUPERBLOCK_RECORD_BYTES]` MUST be identical
        // across all copies `0..SUPERBLOCK_COPIES` (`copy` excluded from CRC!).
        prop_assert_eq!(
            &sec_a[SUPERBLOCK_RECORD_BYTES - 4..SUPERBLOCK_RECORD_BYTES],
            &sec_b[SUPERBLOCK_RECORD_BYTES - 4..SUPERBLOCK_RECORD_BYTES]
        );

        let (dec_a, stored_a) = SuperblockRecord::decode_sector(&sec_a).unwrap();
        let (dec_b, stored_b) = SuperblockRecord::decode_sector(&sec_b).unwrap();
        prop_assert_eq!(dec_a, rec);
        prop_assert_eq!(dec_b, rec);
        prop_assert_eq!(stored_a, copy_a);
        prop_assert_eq!(stored_b, copy_b);
        prop_assert_eq!(dec_a.self_hash(), dec_b.self_hash());
    }

    #[test]
    fn prop_superblock_single_bit_flip_outside_copy_rejected(
        rec in arb_superblock(),
        copy in 0u16..(SUPERBLOCK_COPIES as u16),
        byte_sel in 0usize..(SUPERBLOCK_RECORD_BYTES - 2),
        bit in 0u8..8u8,
    ) {
        // Map onto every CRC-protected byte `[0..10]` union `[12..SUPERBLOCK_RECORD_BYTES]`,
        // covering all header fields, `dedup_ring`, embedded `self_hash`, and trailing CRC32C.
        let byte_idx = if byte_sel < 10 { byte_sel } else { byte_sel + 2 };
        let mut sec = [0u8; SECTOR_SIZE];
        rec.encode_sector(copy, &mut sec);
        sec[byte_idx] ^= 1u8 << bit;
        prop_assert!(
            SuperblockRecord::decode_sector(&sec).is_none(),
            "bit flip at byte {byte_idx} bit {bit} accepted by SuperblockRecord::decode_sector"
        );
    }

    #[test]
    fn prop_wal_header_roundtrip_and_single_bit_flip(
        hdr in arb_wal_header(),
        bit_sel in 0usize..(HEADER_SLOT_SIZE * 8),
    ) {
        let mut raw = hdr.encode();
        prop_assert_eq!(WalHeaderSlot::decode(&raw), Some(hdr));
        raw[bit_sel / 8] ^= 1u8 << (bit_sel % 8);
        prop_assert_eq!(WalHeaderSlot::decode(&raw), None);
    }

    #[test]
    fn prop_prepare_frame_roundtrip_and_single_bit_flip(
        (entry, payload) in arb_entry_and_payload(),
        segment_gen in 1u64..1_000_000,
        bit_sel in any::<usize>(),
    ) {
        let mut frame = encode_prepare_frame(entry, &payload, segment_gen);
        let (dec_entry, dec_payload, dec_gen) = decode_prepare_frame(&frame).unwrap();
        prop_assert_eq!(dec_entry, entry);
        prop_assert_eq!(dec_payload, payload);
        prop_assert_eq!(dec_gen, segment_gen);

        let total_bits = frame.len() * 8;
        let bit_idx = bit_sel % total_bits;
        frame[bit_idx / 8] ^= 1u8 << (bit_idx % 8);
        prop_assert!(
            decode_prepare_frame(&frame).is_none(),
            "prepare frame bit flip at bit {bit_idx}/{total_bits} accepted"
        );
    }

    #[test]
    fn prop_storage_decoders_never_panic(raw in prop::collection::vec(any::<u8>(), 0..512)) {
        let _ = decode_prepare_frame(&raw);
        let mut hdr = [0u8; HEADER_SLOT_SIZE];
        let copy_len = raw.len().min(HEADER_SLOT_SIZE);
        hdr[..copy_len].copy_from_slice(&raw[..copy_len]);
        let _ = WalHeaderSlot::decode(&hdr);
    }
}
