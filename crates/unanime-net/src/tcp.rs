//! Stream framing helpers over any `std::io::Read` / `std::io::Write`
//! (plain TCP, TLS/mTLS streams, or in-memory test pipes).

use std::io::{Read, Write};

use unanime_storage::crc32c;

use crate::codec::{
    FRAME_HEADER_LEN, NetError, WireEnvelope, decode_header, decode_payload, try_encode_envelope,
};

/// Writes one complete CRC32C-verified binary frame to `writer`.
pub fn write_frame<W: Write>(writer: &mut W, env: &WireEnvelope) -> Result<usize, NetError> {
    let encoded = try_encode_envelope(env)?;
    writer.write_all(&encoded)?;
    Ok(encoded.len())
}

/// Fixed wire payload length for `WirePayload::ShadowProbe` (tag 2: 3 × `u64`).
const SHADOW_PROBE_BODY_LEN: usize = 24;
/// Fixed wire payload length for `WirePayload::ShadowProbeAck` (tag 3: 4 × `u64`).
const SHADOW_PROBE_ACK_BODY_LEN: usize = 32;

/// Reads and verifies one complete binary frame from `reader`, rejecting frames
/// with unknown tags, invalid fixed control sizes, or lengths larger than `max_body_bytes`
/// BEFORE allocating their body buffer.
pub fn read_frame<R: Read>(
    reader: &mut R,
    max_body_bytes: usize,
) -> Result<WireEnvelope, NetError> {
    let mut hdr = [0u8; FRAME_HEADER_LEN];
    reader.read_exact(&mut hdr)?;
    let (from, to, lane, tag, body_len) = decode_header(&hdr, max_body_bytes)?;

    match tag {
        1 => {}
        2 => {
            if body_len < SHADOW_PROBE_BODY_LEN {
                return Err(NetError::TruncatedPayload);
            }
            if body_len > SHADOW_PROBE_BODY_LEN {
                return Err(NetError::BodyTooLarge {
                    len: body_len,
                    max: SHADOW_PROBE_BODY_LEN,
                });
            }
        }
        3 => {
            if body_len < SHADOW_PROBE_ACK_BODY_LEN {
                return Err(NetError::TruncatedPayload);
            }
            if body_len > SHADOW_PROBE_ACK_BODY_LEN {
                return Err(NetError::BodyTooLarge {
                    len: body_len,
                    max: SHADOW_PROBE_ACK_BODY_LEN,
                });
            }
        }
        other => return Err(NetError::InvalidTag(other)),
    }

    let mut body = vec![0u8; body_len];
    reader.read_exact(&mut body)?;

    let mut crc_bytes = [0u8; 4];
    reader.read_exact(&mut crc_bytes)?;
    let stored_crc = u32::from_le_bytes(crc_bytes);
    if stored_crc != crc32c(&body) {
        return Err(NetError::BodyCrcMismatch);
    }

    let payload = decode_payload(tag, &body)?;
    Ok(WireEnvelope {
        from,
        to,
        lane,
        payload,
    })
}
