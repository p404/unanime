#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing
)]

use unanime_net::{
    decode_dedup_ring, decode_envelope, decode_payload, encode_dedup_ring, encode_envelope,
};

#[test]
fn fuzz_decode_envelope() {
    bolero::check!().for_each(|bytes: &[u8]| {
        if let Ok(env) = decode_envelope(bytes, 4096) {
            let reencoded = encode_envelope(&env);
            let redecoded = decode_envelope(&reencoded, 4096).unwrap();
            assert_eq!(redecoded, env);
        }
    });
}

#[test]
fn fuzz_decode_payload() {
    bolero::check!().for_each(|bytes: &[u8]| {
        if bytes.len() >= 2 {
            let tag = u16::from_le_bytes([bytes[0], bytes[1]]);
            let _ = decode_payload(tag, &bytes[2..]);
        }
    });
}

#[test]
fn fuzz_decode_dedup_ring() {
    bolero::check!().for_each(|bytes: &[u8]| {
        if let Ok(ring) = decode_dedup_ring(bytes) {
            assert!(ring.is_valid());
            let reencoded = encode_dedup_ring(&ring).unwrap();
            assert_eq!(reencoded, bytes);
            let redecoded = decode_dedup_ring(&reencoded).unwrap();
            assert_eq!(redecoded, ring);
        }
    });
}

#[test]
#[should_panic(expected = "test failed")]
fn neg_control_bolero_catches_non_canonical_bool() {
    bolero::check!().for_each(|bytes: &[u8]| {
        if let Some(&b) = bytes.first() {
            // Deliberately buggy check asserting every fuzz byte is a canonical bool {0, 1}.
            assert!(
                b <= 1,
                "negative control: bolero caught non-canonical bool byte {b}"
            );
        }
    });
}
