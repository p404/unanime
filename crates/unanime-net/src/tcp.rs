//! Read and write complete frames on streams implementing [`Read`] or [`Write`].

use std::io::{Read, Write};

use unanime_storage::crc32c;

use crate::codec::{
    FRAME_HEADER_LEN, NetError, WireEnvelope, decode_header, decode_payload, encode_envelope,
};

/// Writes one frame with header and body checksums and returns its size in bytes.
pub fn write_frame<W: Write>(writer: &mut W, env: &WireEnvelope) -> Result<usize, NetError> {
    let encoded = encode_envelope(env);
    writer.write_all(&encoded)?;
    Ok(encoded.len())
}

/// Encoded length of a `ShadowProbe` with three `u64` fields.
const SHADOW_PROBE_BODY_LEN: usize = 24;
/// Encoded length of a `ShadowProbeAck` with four `u64` fields.
const SHADOW_PROBE_ACK_BODY_LEN: usize = 32;

/// Reads and verifies one frame. The reader checks the tag, fixed probe lengths,
/// and `max_body_bytes` before allocating the payload buffer.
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
