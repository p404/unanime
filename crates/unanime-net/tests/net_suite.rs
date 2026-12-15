//! Wire codec, CRC corruption, dual-lane priority, slow-peer non-blocking drop,
//! and loopback TCP streaming tests for `unanime-net`.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::indexing_slicing)]

use std::net::{TcpListener, TcpStream};
use std::thread;

use unanime_kernel::{
    ClockInterval, CtrlSlotStatus, EntryKind, EntryMeta, MAX_DEDUP_ENTRIES, Membership, NetMsg,
    NodeSet, SnapshotAnchor,
};
use unanime_net::{
    DEDUP_ENTRY_WIRE_BYTES, DEFAULT_MAX_BODY_BYTES, DedupRingWire, DualLanePeerRouter,
    EnqueueOutcome, Lane, LaneLimits, MAX_DEDUP_RING_WIRE_BYTES, NetError, WireEnvelope,
    WirePayload, decode_dedup_ring, decode_envelope, encode_dedup_ring, encode_envelope,
    read_frame, write_frame,
};

fn sample_entry() -> EntryMeta {
    EntryMeta {
        index: 42,
        term: 7,
        parent_hash: 0xDEAD_BEEF_1234,
        entry_hash: 0xCAFE_BABE_5678,
        payload_digest: 0x9999_8888,
        payload_bytes: 2 * 1024 * 1024,
        ts: ClockInterval::bounded(1000, 1004),
        key_hint: 9,
        client_id: 77,
        seq_no: 3,
        kind: EntryKind::EnterJoint(Membership {
            voters_old: NodeSet::EMPTY.insert(1).insert(2).insert(3),
            voters_new: NodeSet::EMPTY.insert(1).insert(2).insert(4),
            learners: NodeSet::EMPTY.insert(3),
            outgoing_learners: NodeSet::EMPTY,
        }),
    }
}

#[test]
fn codec_roundtrips_all_messages_including_2mib_streaming_wal_frame() {
    let e = sample_entry();
    let big_payload = vec![0x5Au8; 2 * 1024 * 1024];
    let anchor = SnapshotAnchor {
        index: 100,
        term: 5,
        entry_hash: 0x1111,
        parent_hash: 0x2222,
        state_checksum: 0x3333,
        last_included_ts: ClockInterval::bounded(500, 502),
        max_compacted_ts_latest: 502,
        membership: Membership::simple(NodeSet::EMPTY.insert(1).insert(2).insert(3)),
        dedup_ring: unanime_kernel::DedupRing::new(),
    };

    let cases = vec![
        WireEnvelope {
            from: 1,
            to: 2,
            lane: Lane::Control,
            payload: WirePayload::Consensus {
                msg: NetMsg::PreVoteReq {
                    term: 4,
                    last_log_term: 3,
                    last_log_idx: 99,
                    bypass_leader_stickiness: true,
                },
                body: Vec::new(),
            },
        },
        WireEnvelope {
            from: 2,
            to: 1,
            lane: Lane::Control,
            payload: WirePayload::Consensus {
                msg: NetMsg::PreVoteResp {
                    term: 4,
                    granted: false,
                    has_active_leader: false,
                    log_more_up_to_date: true,
                },
                body: Vec::new(),
            },
        },
        WireEnvelope {
            from: 1,
            to: 3,
            lane: Lane::Data,
            payload: WirePayload::Consensus {
                msg: NetMsg::AppendReq {
                    term: 7,
                    prev_idx: 41,
                    prev_term: 7,
                    prev_hash: e.parent_hash,
                    entry: Some(e),
                    leader_commit: 40,
                },
                body: big_payload,
            },
        },
        WireEnvelope {
            from: 1,
            to: 3,
            lane: Lane::Data,
            payload: WirePayload::Consensus {
                msg: NetMsg::InstallSnapshot { term: 7, anchor },
                body: vec![1, 2, 3, 4],
            },
        },
        WireEnvelope {
            from: 2,
            to: 1,
            lane: Lane::Control,
            payload: WirePayload::Consensus {
                msg: NetMsg::CtrlRepairResp {
                    term: 7,
                    index: 42,
                    status: CtrlSlotStatus::Present(e),
                },
                body: b"repaired-body".to_vec(),
            },
        },
        WireEnvelope {
            from: 2,
            to: 3,
            lane: Lane::Control,
            payload: WirePayload::ShadowProbe {
                probe_id: 99,
                sender_ts_us: 123_456,
                sender_scratch_fsync_us: 450,
            },
        },
        WireEnvelope {
            from: 3,
            to: 2,
            lane: Lane::Control,
            payload: WirePayload::ShadowProbeAck {
                probe_id: 99,
                sender_ts_us: 123_456,
                responder_scratch_fsync_us: 510,
                responder_commit_index: 40,
            },
        },
    ];

    for env in cases {
        let raw = encode_envelope(&env);
        let decoded = decode_envelope(&raw, DEFAULT_MAX_BODY_BYTES).expect("valid decode");
        assert_eq!(decoded, env);
    }
}

#[test]
fn codec_rejects_header_and_body_crc_corruption() {
    let env = WireEnvelope {
        from: 1,
        to: 2,
        lane: Lane::Control,
        payload: WirePayload::ShadowProbe {
            probe_id: 1,
            sender_ts_us: 10,
            sender_scratch_fsync_us: 20,
        },
    };
    let mut bad_hdr = encode_envelope(&env);
    bad_hdr[6] ^= 0x01;
    assert!(matches!(
        decode_envelope(&bad_hdr, DEFAULT_MAX_BODY_BYTES),
        Err(NetError::HeaderCrcMismatch)
    ));

    let mut bad_body = encode_envelope(&env);
    bad_body[22] ^= 0x80;
    assert!(matches!(
        decode_envelope(&bad_body, DEFAULT_MAX_BODY_BYTES),
        Err(NetError::BodyCrcMismatch)
    ));
}

#[test]
fn dual_lane_router_prioritizes_control_and_drops_slow_peer_data_nonblocking() {
    let limits = LaneLimits {
        max_control_msgs: 8,
        max_data_msgs: 2,
        max_data_bytes: 1024,
    };
    let mut router = DualLanePeerRouter::new(limits);

    let data_msg = |sz: usize| WireEnvelope {
        from: 1,
        to: 3,
        lane: Lane::Data,
        payload: WirePayload::Consensus {
            msg: NetMsg::AppendReq {
                term: 1,
                prev_idx: 0,
                prev_term: 0,
                prev_hash: 0,
                entry: None,
                leader_commit: 0,
            },
            body: vec![0u8; sz],
        },
    };

    // Enqueue 1st data frame (600 B) -> ok
    assert_eq!(router.enqueue(data_msg(600)), EnqueueOutcome::Queued);
    // Enqueue 2nd data frame (600 B, total 1200 > 1024) -> non-blocking slow-peer drop!
    assert_eq!(
        router.enqueue(data_msg(600)),
        EnqueueOutcome::DroppedSlowPeer { peer: 3 }
    );

    // Enqueue priority Control ShadowProbe even while Data lane is saturated -> succeeds!
    let ctrl = WireEnvelope {
        from: 1,
        to: 3,
        lane: Lane::Control,
        payload: WirePayload::ShadowProbe {
            probe_id: 7,
            sender_ts_us: 100,
            sender_scratch_fsync_us: 300,
        },
    };
    assert_eq!(router.enqueue(ctrl.clone()), EnqueueOutcome::Queued);

    // Pop MUST yield Control BEFORE Data!
    assert_eq!(router.pop_next(3), Some(ctrl));
    assert!(matches!(
        router.pop_next(3),
        Some(WireEnvelope {
            lane: Lane::Data,
            ..
        })
    ));
    assert_eq!(router.peer_stats(3).3, 1);
}

#[test]
fn tcp_loopback_framing_roundtrip() {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind loopback");
    let addr = listener.local_addr().expect("local addr");

    let env = WireEnvelope {
        from: 1,
        to: 2,
        lane: Lane::Data,
        payload: WirePayload::Consensus {
            msg: NetMsg::TakeoverHandoff {
                term: 9,
                target: 2,
                last_log_idx: 123,
            },
            body: vec![0x42u8; 64 * 1024],
        },
    };
    let expected = env.clone();

    let srv = thread::spawn(move || {
        let (mut stream, _) = listener.accept().expect("accept");
        read_frame(&mut stream, DEFAULT_MAX_BODY_BYTES).expect("read frame")
    });

    let mut client = TcpStream::connect(addr).expect("connect");
    let n = write_frame(&mut client, &env).expect("write frame");
    assert!(n > 64 * 1024);

    let got = srv.join().expect("join server");
    assert_eq!(got, expected);
}

#[test]
fn stage0_defect_d4_codec_rejects_trailing_garbage_bytes() {
    use unanime_net::decode_payload;
    let env = WireEnvelope {
        from: 1,
        to: 2,
        lane: Lane::Control,
        payload: WirePayload::ShadowProbe {
            probe_id: 1,
            sender_ts_us: 2,
            sender_scratch_fsync_us: 3,
        },
    };
    let mut raw = encode_envelope(&env);
    // Extract exact encoded payload section (24 bytes for ShadowProbe) and append 1 trailing byte
    let mut payload = raw[20..raw.len() - 4].to_vec();
    payload.push(0x99);
    let err = decode_payload(2, &payload).expect_err("trailing byte must fail");
    assert!(matches!(err, NetError::TrailingBytes { remaining: 1 }));
    assert!(err.to_string().contains("trailing"));
    let _ = &mut raw;
}

#[test]
fn dual_lane_router_control_eviction_cross_peer_priority_and_data_boundaries() {
    let ctrl_msg = |to: u16, probe_id: u64| WireEnvelope {
        from: 3,
        to,
        lane: Lane::Control,
        payload: WirePayload::ShadowProbe {
            probe_id,
            sender_ts_us: probe_id * 1000,
            sender_scratch_fsync_us: 250,
        },
    };
    let data_msg = |to: u16, sz: usize| WireEnvelope {
        from: 3,
        to,
        lane: Lane::Data,
        payload: WirePayload::Consensus {
            msg: NetMsg::AppendReq {
                term: 1,
                prev_idx: 0,
                prev_term: 0,
                prev_hash: 0,
                entry: None,
                leader_commit: 0,
            },
            body: vec![0xAB; sz],
        },
    };

    // 1. Control-lane overflow accounting (max_control_msgs = 2): oldest evicted, counter increments.
    let mut router = DualLanePeerRouter::new(LaneLimits {
        max_control_msgs: 2,
        max_data_msgs: 2,
        max_data_bytes: 1024,
    });
    assert_eq!(router.control_evicted_count(2), 0);
    assert_eq!(router.control_evicted_count(99), 0);

    assert_eq!(router.enqueue(ctrl_msg(2, 1)), EnqueueOutcome::Queued);
    assert_eq!(router.enqueue(ctrl_msg(2, 2)), EnqueueOutcome::Queued);
    assert_eq!(router.control_evicted_count(2), 0);
    assert_eq!(
        router.enqueue(ctrl_msg(2, 3)),
        EnqueueOutcome::ControlEvictedOldest
    );
    assert_eq!(router.control_evicted_count(2), 1);
    assert_eq!(
        router.enqueue(ctrl_msg(2, 4)),
        EnqueueOutcome::ControlEvictedOldest
    );
    assert_eq!(router.control_evicted_count(2), 2);

    // Peer 1 receives a bulk Data frame; cross-peer Control drain MUST yield Peer 2 Control
    // strictly ahead of Peer 1 Data!
    assert_eq!(router.enqueue(data_msg(1, 500)), EnqueueOutcome::Queued);
    assert_eq!(router.peer_stats(1).2, 500);
    // Exact byte ceiling (500 + 524 == 1024) MUST be admitted; 3rd frame hits count cap.
    assert_eq!(router.enqueue(data_msg(1, 524)), EnqueueOutcome::Queued);
    assert_eq!(router.peer_stats(1).2, 1024);
    assert_eq!(
        router.enqueue(data_msg(1, 1)),
        EnqueueOutcome::DroppedSlowPeer { peer: 1 }
    );
    assert_eq!(router.peer_stats(1).3, 1);

    // Drain cross-peer Control ahead of Data (matching UnanimeReplica::take_ready).
    let peers = router.peer_ids();
    assert_eq!(peers, vec![1, 2]);
    let mut drained = Vec::new();
    for &p in &peers {
        while let Some(env) = router.pop_control(p) {
            drained.push(env);
        }
    }
    for &p in &peers {
        while let Some(env) = router.pop_data(p) {
            drained.push(env);
        }
    }
    assert_eq!(drained.len(), 4);
    assert_eq!(drained[0], ctrl_msg(2, 3));
    assert_eq!(drained[1], ctrl_msg(2, 4));
    assert_eq!(drained[2].to, 1);
    assert_eq!(drained[2].lane, Lane::Data);
    assert_eq!(drained[3].to, 1);
    assert_eq!(drained[3].lane, Lane::Data);
    assert_eq!(router.control_evicted_count(2), 2);

    // 2. Soft byte floor (oversized single frame admitted when empty) + count-only & bytes-only drops.
    let mut soft_router = DualLanePeerRouter::new(LaneLimits {
        max_control_msgs: 2,
        max_data_msgs: 3,
        max_data_bytes: 1024,
    });
    assert_eq!(
        soft_router.enqueue(data_msg(4, 2048)),
        EnqueueOutcome::Queued
    );
    assert_eq!(soft_router.peer_stats(4).2, 2048);
    assert_eq!(
        soft_router.enqueue(data_msg(4, 1)),
        EnqueueOutcome::DroppedSlowPeer { peer: 4 }
    );
    assert_eq!(soft_router.peer_stats(4).3, 1);
    assert_eq!(
        soft_router.enqueue(data_msg(4, 1)),
        EnqueueOutcome::DroppedSlowPeer { peer: 4 }
    );
    assert_eq!(soft_router.peer_stats(4).3, 2);

    // Count-only overflow while bytes stay well under max_data_bytes.
    let mut count_router = DualLanePeerRouter::new(LaneLimits {
        max_control_msgs: 2,
        max_data_msgs: 2,
        max_data_bytes: 10_000,
    });
    assert_eq!(
        count_router.enqueue(data_msg(5, 10)),
        EnqueueOutcome::Queued
    );
    assert_eq!(
        count_router.enqueue(data_msg(5, 10)),
        EnqueueOutcome::Queued
    );
    assert_eq!(
        count_router.enqueue(data_msg(5, 10)),
        EnqueueOutcome::DroppedSlowPeer { peer: 5 }
    );
    assert_eq!(count_router.peer_stats(5).3, 1);

    // Bytes-only overflow while msg count is still below max_data_msgs.
    let mut bytes_router = DualLanePeerRouter::new(LaneLimits {
        max_control_msgs: 2,
        max_data_msgs: 8,
        max_data_bytes: 1024,
    });
    assert_eq!(
        bytes_router.enqueue(data_msg(6, 500)),
        EnqueueOutcome::Queued
    );
    assert_eq!(
        bytes_router.enqueue(data_msg(6, 525)),
        EnqueueOutcome::DroppedSlowPeer { peer: 6 }
    );
    assert_eq!(bytes_router.peer_stats(6).3, 1);

    // 3. Standalone router with max_control_msgs == 0 drops immediately and counts evictions.
    let mut zero_ctrl = DualLanePeerRouter::new(LaneLimits {
        max_control_msgs: 0,
        max_data_msgs: 2,
        max_data_bytes: 1024,
    });
    assert_eq!(
        zero_ctrl.enqueue(ctrl_msg(2, 10)),
        EnqueueOutcome::ControlEvictedOldest
    );
    assert_eq!(zero_ctrl.control_evicted_count(2), 1);
    assert_eq!(
        zero_ctrl.enqueue(ctrl_msg(2, 11)),
        EnqueueOutcome::ControlEvictedOldest
    );
    assert_eq!(zero_ctrl.control_evicted_count(2), 2);
    assert!(zero_ctrl.pop_control(2).is_none());
}

#[test]
fn tcp_read_frame_validates_tag_and_fixed_control_sizes_before_allocation() {
    use std::io::Cursor;
    use unanime_net::{FRAME_HEADER_LEN, WIRE_MAGIC, WIRE_VERSION};
    use unanime_storage::crc32c;

    let make_header_only = |tag: u16, body_len: u32| -> [u8; FRAME_HEADER_LEN] {
        let mut hdr = [0u8; FRAME_HEADER_LEN];
        hdr[0..4].copy_from_slice(&WIRE_MAGIC);
        hdr[4] = WIRE_VERSION;
        hdr[5] = Lane::Control as u8;
        hdr[6..8].copy_from_slice(&1u16.to_le_bytes());
        hdr[8..10].copy_from_slice(&2u16.to_le_bytes());
        hdr[10..12].copy_from_slice(&tag.to_le_bytes());
        hdr[12..16].copy_from_slice(&body_len.to_le_bytes());
        let crc = crc32c(&hdr[0..16]);
        hdr[16..20].copy_from_slice(&crc.to_le_bytes());
        hdr
    };

    // D-42: Header-only buffers (0 body bytes!) MUST reject invalid tags and wrong fixed
    // ShadowProbe/ShadowProbeAck sizes BEFORE allocating body_len or reading the body!
    let bad_tag_hdr = make_header_only(99, DEFAULT_MAX_BODY_BYTES as u32);
    assert!(matches!(
        read_frame(&mut Cursor::new(&bad_tag_hdr[..]), DEFAULT_MAX_BODY_BYTES),
        Err(NetError::InvalidTag(99))
    ));

    let probe_short = make_header_only(2, 23);
    assert!(matches!(
        read_frame(&mut Cursor::new(&probe_short[..]), DEFAULT_MAX_BODY_BYTES),
        Err(NetError::TruncatedPayload)
    ));
    let probe_over = make_header_only(2, 25);
    assert!(matches!(
        read_frame(&mut Cursor::new(&probe_over[..]), DEFAULT_MAX_BODY_BYTES),
        Err(NetError::BodyTooLarge { len: 25, max: 24 })
    ));
    let probe_8mib = make_header_only(2, DEFAULT_MAX_BODY_BYTES as u32);
    assert!(matches!(
        read_frame(&mut Cursor::new(&probe_8mib[..]), DEFAULT_MAX_BODY_BYTES),
        Err(NetError::BodyTooLarge {
            len: DEFAULT_MAX_BODY_BYTES,
            max: 24
        })
    ));

    let ack_short = make_header_only(3, 31);
    assert!(matches!(
        read_frame(&mut Cursor::new(&ack_short[..]), DEFAULT_MAX_BODY_BYTES),
        Err(NetError::TruncatedPayload)
    ));
    let ack_over = make_header_only(3, 33);
    assert!(matches!(
        read_frame(&mut Cursor::new(&ack_over[..]), DEFAULT_MAX_BODY_BYTES),
        Err(NetError::BodyTooLarge { len: 33, max: 32 })
    ));
    let ack_8mib = make_header_only(3, DEFAULT_MAX_BODY_BYTES as u32);
    assert!(matches!(
        read_frame(&mut Cursor::new(&ack_8mib[..]), DEFAULT_MAX_BODY_BYTES),
        Err(NetError::BodyTooLarge {
            len: DEFAULT_MAX_BODY_BYTES,
            max: 32
        })
    ));

    // Exact valid ShadowProbe (24 B) and ShadowProbeAck (32 B) roundtrip cleanly via write_frame/read_frame.
    for env in [
        WireEnvelope {
            from: 2,
            to: 3,
            lane: Lane::Control,
            payload: WirePayload::ShadowProbe {
                probe_id: 7,
                sender_ts_us: 1000,
                sender_scratch_fsync_us: 250,
            },
        },
        WireEnvelope {
            from: 3,
            to: 2,
            lane: Lane::Control,
            payload: WirePayload::ShadowProbeAck {
                probe_id: 7,
                sender_ts_us: 1000,
                responder_scratch_fsync_us: 300,
                responder_commit_index: 12,
            },
        },
    ] {
        let mut buf = Vec::new();
        write_frame(&mut buf, &env).expect("write control frame");
        let got = read_frame(&mut Cursor::new(&buf), DEFAULT_MAX_BODY_BYTES)
            .expect("read valid control frame");
        assert_eq!(got, env);
    }
}

#[test]
fn bug6_dedup_ring_wire_codec_roundtrip_bandwidth_and_strict_bounds() {
    // 1. Empty ring encodes in exactly 2 bytes (saves 1,536 bytes vs fixed array!).
    let empty = DedupRingWire::empty();
    let enc_empty = encode_dedup_ring(&empty).expect("encode empty");
    assert_eq!(enc_empty.len(), 2);
    assert_eq!(enc_empty, vec![0, 0]);
    assert_eq!(decode_dedup_ring(&enc_empty).expect("decode empty"), empty);

    // 2. Partial ring (len = 7, cursor = 7): encodes only active 7 entries (2 + 7*24 = 170 B).
    let mut partial = DedupRingWire::empty();
    for i in 1..=7u64 {
        partial.record(100 + i, i * 10, i * 3);
    }
    assert_eq!(partial.len, 7);
    assert_eq!(partial.cursor, 7);
    let enc_partial = encode_dedup_ring(&partial).expect("encode partial");
    assert_eq!(enc_partial.len(), 2 + 7 * DEDUP_ENTRY_WIRE_BYTES);
    assert_eq!(
        decode_dedup_ring(&enc_partial).expect("decode partial"),
        partial
    );

    // 3. Full wrapped ring (len = 64, cursor = 19 after 83 unique inserts): max wire size 1538 B.
    let mut wrapped = DedupRingWire::empty();
    for i in 1..=83u64 {
        wrapped.record(1, i, i + 1000);
    }
    assert_eq!(wrapped.len, MAX_DEDUP_ENTRIES);
    assert_eq!(wrapped.cursor, 83 % MAX_DEDUP_ENTRIES);
    let enc_wrapped = encode_dedup_ring(&wrapped).expect("encode wrapped");
    assert_eq!(enc_wrapped.len(), MAX_DEDUP_RING_WIRE_BYTES);
    assert_eq!(
        decode_dedup_ring(&enc_wrapped).expect("decode wrapped"),
        wrapped
    );

    // 4. Out-of-bounds len (> 64), cursor (>= 64), and inconsistent partial cursor MUST fail!
    for &(bad_len, bad_cursor) in &[
        (65u8, 0u8),
        (255, 0),
        (64, 64),
        (64, 255),
        (0, 1),
        (5, 4),
        (5, 6),
        (63, 0),
    ] {
        let mut raw = vec![bad_len, bad_cursor];
        raw.extend(std::iter::repeat_n(0u8, usize::from(bad_len.min(64)) * 24));
        let err = decode_dedup_ring(&raw).expect_err("invalid bounds must be rejected");
        assert!(
            matches!(
                err,
                NetError::InvalidDedupRing { len, cursor }
                    if len == bad_len && cursor == bad_cursor
            ),
            "expected InvalidDedupRing({bad_len}, {bad_cursor}), got {err:?}"
        );
        assert!(err.to_string().contains("dedup ring"));
    }

    // 5. Encoder rejects malformed DedupRingWire without panicking.
    let mut malformed = DedupRingWire::empty();
    malformed.len = MAX_DEDUP_ENTRIES + 1;
    assert!(matches!(
        encode_dedup_ring(&malformed),
        Err(NetError::InvalidDedupRing { .. })
    ));
    malformed.len = 5;
    malformed.cursor = 2;
    assert!(matches!(
        encode_dedup_ring(&malformed),
        Err(NetError::InvalidDedupRing { len: 5, cursor: 2 })
    ));

    // 6. Truncated buffers and trailing garbage bytes MUST fail closed.
    assert!(matches!(
        decode_dedup_ring(&[]),
        Err(NetError::TruncatedPayload)
    ));
    assert!(matches!(
        decode_dedup_ring(&[0]),
        Err(NetError::TruncatedPayload)
    ));
    assert!(matches!(
        decode_dedup_ring(&enc_partial[..enc_partial.len() - 1]),
        Err(NetError::TruncatedPayload)
    ));
    let mut with_trailing = enc_partial.clone();
    with_trailing.push(0xFE);
    assert!(matches!(
        decode_dedup_ring(&with_trailing),
        Err(NetError::TrailingBytes { remaining: 1 })
    ));
}

#[test]
fn bug6_install_snapshot_wire_roundtrip_carries_dedup_ring_and_rejects_corrupt_ring() {
    use unanime_kernel::{DedupRing, SnapshotAnchor};
    use unanime_net::decode_payload;

    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);

    // 1. Partial non-empty DedupRing round-trips verbatim inside InstallSnapshot.
    let mut partial = DedupRing::new();
    partial.record(77, 1, 5);
    partial.record(77, 2, 6);
    partial.record(88, 9, 7);

    // 2. Full wrapped 64-entry DedupRing (cursor = 11) round-trips verbatim inside InstallSnapshot.
    let mut wrapped = DedupRing::new();
    for seq in 1..=(MAX_DEDUP_ENTRIES as u64 + 11) {
        wrapped.record(42, seq, 100 + seq);
    }
    assert_eq!(wrapped.len(), MAX_DEDUP_ENTRIES);
    assert_eq!(wrapped.cursor(), 11);

    for (ring, body) in [(partial, b"snap-partial".to_vec()), (wrapped, Vec::new())] {
        let env = WireEnvelope {
            from: 1,
            to: 3,
            lane: Lane::Data,
            payload: WirePayload::Consensus {
                msg: NetMsg::InstallSnapshot {
                    term: 4,
                    anchor: SnapshotAnchor {
                        index: 175,
                        term: 4,
                        entry_hash: 0xAA11,
                        parent_hash: 0xBB22,
                        state_checksum: 0xCC33,
                        last_included_ts: ClockInterval::bounded(100, 105),
                        max_compacted_ts_latest: 105,
                        membership: Membership::simple(voters),
                        dedup_ring: ring,
                    },
                },
                body,
            },
        };
        let encoded = encode_envelope(&env);
        let decoded = decode_envelope(&encoded, DEFAULT_MAX_BODY_BYTES).expect("decode snapshot");
        assert_eq!(decoded, env);
    }

    // 3. Corrupt dedup_ring bounds inside an InstallSnapshot payload MUST fail closed!
    let empty_env = WireEnvelope {
        from: 1,
        to: 3,
        lane: Lane::Data,
        payload: WirePayload::Consensus {
            msg: NetMsg::InstallSnapshot {
                term: 4,
                anchor: SnapshotAnchor {
                    index: 10,
                    term: 4,
                    entry_hash: 1,
                    parent_hash: 0,
                    state_checksum: 2,
                    last_included_ts: ClockInterval::exact(10),
                    max_compacted_ts_latest: 10,
                    membership: Membership::simple(voters),
                    dedup_ring: DedupRing::new(),
                },
            },
            body: Vec::new(),
        },
    };
    let raw = encode_envelope(&empty_env);
    let mut payload = raw[20..raw.len() - 4].to_vec();
    // Payload layout: [0]=tag(8), [1..9]=term, [9..103]=anchor fields (94 B), [103]=len, [104]=cursor, [105..109]=body_len(0)
    assert_eq!(payload[103], 0);
    assert_eq!(payload[104], 0);
    payload[103] = 65; // len > 64 -> InvalidDedupRing!
    assert!(matches!(
        decode_payload(1, &payload),
        Err(NetError::InvalidDedupRing { len: 65, cursor: 0 })
    ));

    // 4. Mutant-killing unit checks for `DedupRingWire::{is_valid, record}` (`codec.rs:114,121,127`):
    let bad_cursor = DedupRingWire {
        entries: [(0, 0, 0); MAX_DEDUP_ENTRIES],
        len: MAX_DEDUP_ENTRIES,
        cursor: MAX_DEDUP_ENTRIES,
    };
    assert!(
        !bad_cursor.is_valid(),
        "cursor == MAX_DEDUP_ENTRIES MUST be invalid!"
    );
    let mut w = DedupRingWire::empty();
    w.record(0, 1, 1); // client_id == 0 MUST be ignored
    assert_eq!(w.len, 0);
    w.record(7, 1, 10);
    w.record(7, 1, 11); // duplicate (client_id, seq_no) MUST be ignored
    assert_eq!(w.len, 1);
    w.record(7, 2, 12); // distinct seq_no MUST be recorded
    assert_eq!(w.len, 2);
    assert_eq!(w.entries[0], (7, 1, 10));
    assert_eq!(w.entries[1], (7, 2, 12));
}

#[test]
fn audit_net_canonical_bool_try_encode_and_zero_byte_data_headroom() {
    use unanime_net::{decode_payload, try_encode_envelope};

    // 1. Non-canonical bool byte (e.g. 2) MUST be rejected by `decode_payload` (canonical {0,1} only).
    let bool_msgs = [
        NetMsg::PreVoteReq {
            term: 5,
            last_log_term: 3,
            last_log_idx: 4,
            bypass_leader_stickiness: true,
        },
        NetMsg::PreVoteResp {
            term: 5,
            granted: true,
            has_active_leader: false,
            log_more_up_to_date: false,
        },
        NetMsg::VoteResp {
            term: 5,
            granted: true,
            voter_clock: 6,
        },
        NetMsg::AppendResp {
            term: 5,
            success: true,
            match_idx: 7,
            conflict_idx: 0,
            conflict_term: 0,
        },
    ];
    for msg in bool_msgs {
        let env = WireEnvelope {
            from: 1,
            to: 2,
            lane: Lane::Control,
            payload: WirePayload::Consensus {
                msg,
                body: Vec::new(),
            },
        };
        let encoded = try_encode_envelope(&env).expect("try_encode_envelope succeeds");
        assert_eq!(encoded, encode_envelope(&env));
        let mut payload = encoded[20..encoded.len() - 4].to_vec();
        // Flip the first bool byte (`1`) in the message payload to non-canonical `2`.
        let bool_pos = payload
            .iter()
            .enumerate()
            .skip(1)
            .find_map(|(i, &b)| (b == 1).then_some(i))
            .expect("encoded bool byte == 1");
        payload[bool_pos] = 2;
        assert!(
            matches!(decode_payload(1, &payload), Err(NetError::InvalidTag(2))),
            "non-canonical bool byte 2 must fail with InvalidTag(2) for {msg:?}"
        );
    }

    // 2. DualLanePeerRouter soft byte exemption applies ONLY when `q.data.is_empty()`,
    //    NOT when a 0-byte Data frame is already queued (`data_bytes == 0` but `data.len() == 1`).
    let mut router = DualLanePeerRouter::new(LaneLimits {
        max_control_msgs: 2,
        max_data_msgs: 4,
        max_data_bytes: 100,
    });
    let empty_data = WireEnvelope {
        from: 1,
        to: 2,
        lane: Lane::Data,
        payload: WirePayload::Consensus {
            msg: NetMsg::AppendReq {
                term: 1,
                prev_idx: 0,
                prev_term: 0,
                prev_hash: 0,
                entry: None,
                leader_commit: 0,
            },
            body: Vec::new(),
        },
    };
    let oversized_data = WireEnvelope {
        from: 1,
        to: 2,
        lane: Lane::Data,
        payload: WirePayload::Consensus {
            msg: NetMsg::AppendReq {
                term: 1,
                prev_idx: 0,
                prev_term: 0,
                prev_hash: 0,
                entry: None,
                leader_commit: 0,
            },
            body: vec![0xEE; 200],
        },
    };
    assert_eq!(router.enqueue(empty_data), EnqueueOutcome::Queued);
    assert_eq!(router.peer_stats(2).1, 1);
    assert_eq!(router.peer_stats(2).2, 0);
    assert_eq!(
        router.enqueue(oversized_data),
        EnqueueOutcome::DroppedSlowPeer { peer: 2 },
        "oversized data frame must NOT bypass max_data_bytes when a 0-byte data frame is already queued"
    );
}
