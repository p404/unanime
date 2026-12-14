//! Binary frames and per-peer queues for Unanime.
//!
//! Use [`encode_envelope`] and [`decode_envelope`] with a transport that
//! carries complete frames. For byte streams, [`write_frame`] and
//! [`read_frame`] handle framing. Both paths use separate CRC32C checksums
//! for the header and payload.
//!
//! [`DualLanePeerRouter`] lets a sender prioritize heartbeats and votes
//! over queued log entries.

#![forbid(unsafe_code)]

pub mod codec;
pub mod lanes;
pub mod tcp;

pub use codec::{
    DEDUP_ENTRY_WIRE_BYTES, DEFAULT_MAX_BODY_BYTES, DedupRingWire, FRAME_HEADER_LEN, Lane,
    MAX_DEDUP_RING_WIRE_BYTES, NetError, WIRE_MAGIC, WIRE_VERSION, WireEnvelope, WirePayload,
    decode_dedup_ring, decode_envelope, decode_header, decode_payload, encode_dedup_ring,
    encode_dedup_ring_into, encode_envelope,
};
pub use lanes::{DualLanePeerRouter, EnqueueOutcome, LaneLimits};
pub use tcp::{read_frame, write_frame};
