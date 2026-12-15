#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing
)]

use ephyra::{Gen, GenExt, gens};
use unanime_kernel::{
    ClockInterval, EntryKind, EntryMeta, NetMsg, NodeSet, failover_rank, next_owned_term,
};
use unanime_net::{
    DEFAULT_MAX_BODY_BYTES, FRAME_HEADER_LEN, Lane, NetError, WireEnvelope, WirePayload,
    decode_envelope, decode_payload, encode_envelope,
};

#[derive(Clone, Debug, PartialEq, Eq)]
struct ValidFrameSpec {
    from: u16,
    to: u16,
    is_data_lane: bool,
    term: u64,
    index: u64,
    body: Vec<u8>,
    flip_selector: u16,
}

/// Non-vacuous support predicate: valid peer IDs `1..=7`, bounded payload `<= 256`,
/// and non-zero `index`/`term`.
#[ephyra::generator]
fn is_valid_frame_spec(s: &ValidFrameSpec) -> bool {
    (1..=7).contains(&s.from)
        && (1..=7).contains(&s.to)
        && s.term >= 1
        && s.index >= 1
        && s.body.len() <= 256
}

fn frame_metrics(s: &ValidFrameSpec, _size: usize) -> Vec<(&'static str, f64)> {
    vec![
        ("body_len", s.body.len() as f64),
        ("from", f64::from(s.from)),
        ("to", f64::from(s.to)),
    ]
}

#[ephyra::generator(is_valid_frame_spec, metrics = frame_metrics)]
fn valid_frame_specs() -> impl Gen<Value = ValidFrameSpec> {
    (
        gens::int(1u16..=7u16),
        gens::int(1u16..=7u16),
        gens::bool(),
        gens::int(1u64..=10_000u64),
        gens::int(1u64..=10_000u64),
        gens::vec(gens::int(0u8..=255u8)).map(|mut v| {
            v.truncate(256);
            v
        }),
        gens::int(0u16..=4095u16),
    )
        .map(
            |(from, to, is_data_lane, term, index, body, flip_selector)| ValidFrameSpec {
                from,
                to,
                is_data_lane,
                term,
                index,
                body,
                flip_selector,
            },
        )
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct DistinctVoterPair {
    voter_count: usize,
    node_a: u16,
    node_b: u16,
    base_a: u64,
    base_b: u64,
}

/// Non-vacuous predicate: `voter_count in 2..=7` and distinct voters `node_a != node_b in 1..=voter_count`.
#[ephyra::generator]
fn is_distinct_voter_pair(p: &DistinctVoterPair) -> bool {
    (2..=7).contains(&p.voter_count)
        && (1..=(p.voter_count as u16)).contains(&p.node_a)
        && (1..=(p.voter_count as u16)).contains(&p.node_b)
        && p.node_a != p.node_b
        && p.base_a <= u64::MAX - 16
        && p.base_b <= u64::MAX - 16
}

fn voter_pair_metrics(p: &DistinctVoterPair, _size: usize) -> Vec<(&'static str, f64)> {
    vec![("voter_count", p.voter_count as f64)]
}

#[ephyra::generator(is_distinct_voter_pair, metrics = voter_pair_metrics)]
fn distinct_voter_pairs() -> impl Gen<Value = DistinctVoterPair> {
    gens::dependent(gens::int(2usize..=7usize), |&n| {
        let nu16 = n as u16;
        gens::dependent(gens::int(1u16..=nu16), move |&a| {
            (
                gens::int(1u16..=nu16 - 1),
                gens::int(0u64..=1_000_000u64),
                gens::int(0u64..=1_000_000u64),
            )
                .map(move |(raw_b, base_a, base_b)| {
                    let b = if raw_b >= a { raw_b + 1 } else { raw_b };
                    DistinctVoterPair {
                        voter_count: n,
                        node_a: a,
                        node_b: b,
                        base_a,
                        base_b,
                    }
                })
        })
    })
    .map(|(_, (_, pair))| pair)
}

fn build_envelope(s: &ValidFrameSpec) -> WireEnvelope {
    let ts = ClockInterval::exact(s.index * 10);
    let entry_hash = EntryMeta::compute_hash(s.index, s.term, 0, 0, ts, 1, s.index);
    let entry = EntryMeta {
        index: s.index,
        term: s.term,
        parent_hash: 0,
        entry_hash,
        payload_digest: 0,
        payload_bytes: s.body.len() as u32,
        ts,
        key_hint: 1,
        client_id: 1,
        seq_no: s.index,
        kind: EntryKind::Data,
    };
    WireEnvelope {
        from: s.from,
        to: s.to,
        lane: if s.is_data_lane {
            Lane::Data
        } else {
            Lane::Control
        },
        payload: WirePayload::Consensus {
            msg: NetMsg::AppendReq {
                term: s.term,
                prev_idx: s.index - 1,
                prev_term: s.term,
                prev_hash: 0,
                entry: Some(entry),
                leader_commit: s.index - 1,
            },
            body: s.body.clone(),
        },
    }
}

#[ephyra::test(gen = valid_frame_specs())]
fn ephyra_wire_roundtrip_crc_and_trailing_bytes(spec: ValidFrameSpec) {
    let env = build_envelope(&spec);
    let mut encoded = encode_envelope(&env);

    // 1. Exact round-trip.
    let decoded = decode_envelope(&encoded, DEFAULT_MAX_BODY_BYTES).unwrap();
    assert_eq!(decoded, env);

    // 2. Trailing payload bytes MUST fail closed (`D-4a`).
    let tag = u16::from_le_bytes([encoded[10], encoded[11]]);
    let body_len =
        u32::from_le_bytes([encoded[12], encoded[13], encoded[14], encoded[15]]) as usize;
    let mut with_trailing = encoded[FRAME_HEADER_LEN..FRAME_HEADER_LEN + body_len].to_vec();
    with_trailing.push(0xAA);
    assert!(matches!(
        decode_payload(tag, &with_trailing),
        Err(NetError::TrailingBytes { remaining: 1 })
    ));

    // 3. Any single-bit flip MUST be rejected.
    let total_bits = encoded.len() * 8;
    let bit_idx = usize::from(spec.flip_selector) % total_bits;
    encoded[bit_idx / 8] ^= 1u8 << (bit_idx % 8);
    assert!(decode_envelope(&encoded, DEFAULT_MAX_BODY_BYTES).is_err());
}

#[ephyra::test(gen = distinct_voter_pairs())]
fn ephyra_disjoint_term_and_failover_rank(pair: DistinctVoterPair) {
    let ta = next_owned_term(pair.node_a, pair.base_a, pair.voter_count);
    let tb = next_owned_term(pair.node_b, pair.base_b, pair.voter_count);
    assert!(ta > pair.base_a);
    assert!(tb > pair.base_b);
    assert_ne!(ta, tb, "distinct voters produced colliding terms");

    let mut voters = NodeSet::EMPTY;
    for id in 1u16..=(pair.voter_count as u16) {
        voters = voters.insert(id);
    }
    let ra = failover_rank(pair.node_a, pair.base_a, voters);
    let rb = failover_rank(pair.node_b, pair.base_a, voters);
    assert_ne!(ra, rb, "distinct voters got identical failover_rank");
}

#[test]
#[should_panic(expected = "negative control: colliding terms")]
fn neg_control_ephyra_catches_term_collision() {
    let cfg = ephyra::Config::default().seed(0xE0F1_A001).tests(32);
    let report = ephyra::check(&cfg, distinct_voter_pairs(), |pair: DistinctVoterPair| {
        let ta = pair.base_a.saturating_add(1);
        let tb = pair.base_a.saturating_add(1);
        assert_ne!(ta, tb, "negative control: colliding terms");
    });
    report.assert_passed();
}
