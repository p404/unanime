//! `unanime-net` — Zero-`protoc`, `#![forbid(unsafe_code)]` binary wire codec,
//! dual-lane control/data peer queues, fail-slow `ShadowProbe` framing, and
//! stream I/O helpers for `unanime`.

#![forbid(unsafe_code)]
#![warn(missing_docs)]

pub mod codec;
pub mod lanes;
pub mod tcp;

pub use codec::{
    DEDUP_ENTRY_WIRE_BYTES, DEFAULT_MAX_BODY_BYTES, DedupRingWire, FRAME_HEADER_LEN, Lane,
    MAX_DEDUP_RING_WIRE_BYTES, NetError, WIRE_MAGIC, WIRE_VERSION, WireEnvelope, WirePayload,
    decode_dedup_ring, decode_envelope, decode_header, decode_payload, encode_dedup_ring,
    encode_dedup_ring_into, encode_envelope, try_encode_envelope,
};
pub use lanes::{DualLanePeerRouter, EnqueueOutcome, LaneLimits};
pub use tcp::{read_frame, write_frame};
