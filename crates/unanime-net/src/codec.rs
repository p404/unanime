//! Zero-`protoc`, deterministic little-endian binary wire codec for `unanime-net`.
//!
//! Frame layout:
//! ```text
//! [0..4]   magic = b"UNAN"
//! [4]      version = 1
//! [5]      lane (0 = Control, 1 = Data)
//! [6..8]   from: u16 (LE)
//! [8..10]  to: u16 (LE)
//! [10..12] payload_tag: u16 (LE)
//! [12..16] body_len: u32 (LE)
//! [16..20] header_crc32c: u32 (LE, over [0..16])
//! [20..20+body_len] encoded payload
//! [20+body_len..24+body_len] body_crc32c: u32 (LE, over payload)
//! ```

use std::fmt;

use unanime_kernel::{
    ClockInterval, CtrlSlotStatus, DedupEntry, DedupRing, EntryKind, EntryMeta, MAX_DEDUP_ENTRIES,
    Membership, NetMsg, NodeId, SnapshotAnchor,
};
use unanime_storage::crc32c;

/// Frame magic bytes.
pub const WIRE_MAGIC: [u8; 4] = *b"UNAN";
/// Current binary wire protocol version.
pub const WIRE_VERSION: u8 = 1;
/// Fixed header size in bytes (16 bytes metadata + 4 bytes header CRC32C).
pub const FRAME_HEADER_LEN: usize = 20;
/// Default maximum single streaming WAL payload (8 MiB).
pub const DEFAULT_MAX_BODY_BYTES: usize = 8 * 1024 * 1024;
/// Encoded size of a single `(client_id, seq_no, applied_index)` dedup ring entry in bytes (`3 × u64`).
pub const DEDUP_ENTRY_WIRE_BYTES: usize = 24;
/// Maximum encoded size of a `DedupRingWire` payload (`2 + MAX_DEDUP_ENTRIES * 24 = 1538` bytes).
pub const MAX_DEDUP_RING_WIRE_BYTES: usize = 2 + MAX_DEDUP_ENTRIES * DEDUP_ENTRY_WIRE_BYTES;

/// Transport traffic priority lane (Layer 4 slow-follower isolation).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Lane {
    /// Priority control lane: heartbeats, PreVote/Vote, AppendResp, TakeoverHandoff, CTRL repair, ShadowProbe.
    Control = 0,
    /// Bulk data lane: AppendReq entries with payloads, InstallSnapshot transfers.
    Data = 1,
}

/// Wire payload carried inside a framed `WireEnvelope`.
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WirePayload {
    /// Consensus protocol message plus optional streaming WAL/snapshot payload bytes.
    Consensus {
        /// Kernel consensus protocol message.
        msg: NetMsg,
        /// Optional payload bytes (empty for control messages).
        body: Vec<u8>,
    },
    /// Avicenna/ADR follower-pair fail-slow canary probe (never routed through leader).
    ShadowProbe {
        /// Correlation nonce for matching the probe reply.
        probe_id: u64,
        /// Sender timestamp in microseconds.
        sender_ts_us: u64,
        /// Sender's measured scratch `fdatasync` latency in microseconds.
        sender_scratch_fsync_us: u64,
    },
    /// Reply to `ShadowProbe` proving follower-pair liveness and independent disk latency.
    ShadowProbeAck {
        /// Correlation nonce echoed from `ShadowProbe`.
        probe_id: u64,
        /// Sender timestamp echoed from `ShadowProbe`.
        sender_ts_us: u64,
        /// Responder's measured scratch `fdatasync` latency in microseconds.
        responder_scratch_fsync_us: u64,
        /// Responder's current `commit_index`.
        responder_commit_index: u64,
    },
}

/// Complete framed wire message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WireEnvelope {
    /// Sender replica ID.
    pub from: NodeId,
    /// Destination replica ID.
    pub to: NodeId,
    /// Priority lane for per-peer queuing.
    pub lane: Lane,
    /// Message payload.
    pub payload: WirePayload,
}

/// Compact fixed-size wire view of a `MAX_DEDUP_ENTRIES` (64-entry) client deduplication ring
/// prepared for `SnapshotAnchor` wire serialization.
///
/// Wire layout (`2..=MAX_DEDUP_RING_WIRE_BYTES` bytes, little-endian):
/// - `[0]` `len: u8` (`0..=MAX_DEDUP_ENTRIES`)
/// - `[1]` `cursor: u8` (`0..MAX_DEDUP_ENTRIES`; MUST equal `len` whenever `len < MAX_DEDUP_ENTRIES`)
/// - `[2..2 + 24 * len]` active `(client_id: u64, seq_no: u64, applied_index: u64)` tuples
///
/// Only the `len` active entries are transmitted on the wire; inactive trailing slots
/// `entries[len..MAX_DEDUP_ENTRIES]` are zero-filled deterministically on decode.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DedupRingWire {
    /// Fixed 64-entry `(client_id, seq_no, applied_index)` ring buffer.
    pub entries: [(u64, u64, u64); MAX_DEDUP_ENTRIES],
    /// Number of active entries (`0..=MAX_DEDUP_ENTRIES`).
    pub len: usize,
    /// Next write cursor (`0..MAX_DEDUP_ENTRIES`).
    pub cursor: usize,
}

impl DedupRingWire {
    /// Empty dedup ring wire view (`len == 0`, `cursor == 0`).
    pub const fn empty() -> Self {
        Self {
            entries: [(0, 0, 0); MAX_DEDUP_ENTRIES],
            len: 0,
            cursor: 0,
        }
    }

    /// Returns `true` iff `len` and `cursor` obey the fixed-size ring invariants:
    /// `len <= MAX_DEDUP_ENTRIES`, `cursor < MAX_DEDUP_ENTRIES`, and
    /// `cursor == len` whenever `len < MAX_DEDUP_ENTRIES`.
    #[inline]
    pub const fn is_valid(&self) -> bool {
        self.len <= MAX_DEDUP_ENTRIES
            && self.cursor < MAX_DEDUP_ENTRIES
            && (self.len == MAX_DEDUP_ENTRIES || self.cursor == self.len)
    }

    /// Records `(client_id, seq_no, applied_index)` using the same deterministic FIFO wrap
    /// semantics as `unanime_kernel::DedupRing::record`.
    pub fn record(&mut self, client_id: u64, seq_no: u64, applied_index: u64) {
        if client_id == 0 || !self.is_valid() {
            return;
        }
        if let Some(active) = self.entries.get(..self.len)
            && active
                .iter()
                .any(|&(c, s, _)| c == client_id && s == seq_no)
        {
            return;
        }
        if let Some(slot) = self.entries.get_mut(self.cursor) {
            *slot = (client_id, seq_no, applied_index);
        }
        self.cursor = (self.cursor + 1) % MAX_DEDUP_ENTRIES;
        if self.len < MAX_DEDUP_ENTRIES {
            self.len += 1;
        }
    }
}

impl Default for DedupRingWire {
    fn default() -> Self {
        Self::empty()
    }
}

/// Binary codec and transport error taxonomy.
#[derive(Debug)]
pub enum NetError {
    /// Underlying stream I/O error.
    Io(std::io::Error),
    /// Frame header magic did not match [`WIRE_MAGIC`].
    InvalidMagic,
    /// Frame protocol version is not supported.
    UnsupportedVersion(u8),
    /// Frame lane byte is not a valid [`Lane`].
    InvalidLane(u8),
    /// Header CRC32C verification failed.
    HeaderCrcMismatch,
    /// Body CRC32C verification failed.
    BodyCrcMismatch,
    /// Frame body exceeded the configured maximum byte length.
    BodyTooLarge {
        /// Actual body length in bytes.
        len: usize,
        /// Configured maximum length in bytes.
        max: usize,
    },
    /// Frame payload ended unexpectedly before decoding completed.
    TruncatedPayload,
    /// Extra unparsed bytes remained after decoding the payload.
    TrailingBytes {
        /// Number of unconsumed trailing bytes.
        remaining: usize,
    },
    /// Unrecognized wire message tag.
    InvalidTag(u16),
    /// Encoded client deduplication ring violated `len`/`cursor` bounds.
    InvalidDedupRing {
        /// Encoded active entry count.
        len: u8,
        /// Encoded next write cursor.
        cursor: u8,
    },
}

impl fmt::Display for NetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(e) => write!(f, "network I/O error: {e}"),
            Self::InvalidMagic => write!(f, "invalid wire magic"),
            Self::UnsupportedVersion(v) => write!(f, "unsupported wire version {v}"),
            Self::InvalidLane(l) => write!(f, "invalid wire lane {l}"),
            Self::HeaderCrcMismatch => write!(f, "wire frame header CRC32C mismatch"),
            Self::BodyCrcMismatch => write!(f, "wire frame body CRC32C mismatch"),
            Self::BodyTooLarge { len, max } => {
                write!(f, "wire body length {len} exceeds cap {max}")
            }
            Self::TruncatedPayload => write!(f, "truncated wire payload"),
            Self::TrailingBytes { remaining } => {
                write!(f, "wire payload has {remaining} unparsed trailing bytes")
            }
            Self::InvalidTag(t) => write!(f, "invalid wire message tag {t}"),
            Self::InvalidDedupRing { len, cursor } => write!(
                f,
                "invalid wire dedup ring bounds (len={len}, cursor={cursor}, max={MAX_DEDUP_ENTRIES})"
            ),
        }
    }
}

impl std::error::Error for NetError {}

impl From<std::io::Error> for NetError {
    fn from(e: std::io::Error) -> Self {
        Self::Io(e)
    }
}

/// Encodes `env` into a complete length-prefixed, CRC32C-verified binary frame,
/// returning `Err(NetError::BodyTooLarge)` if the payload or encoded frame body exceeds `u32::MAX`.
pub fn try_encode_envelope(env: &WireEnvelope) -> Result<Vec<u8>, NetError> {
    if let WirePayload::Consensus { body, .. } = &env.payload
        && u32::try_from(body.len()).is_err()
    {
        return Err(NetError::BodyTooLarge {
            len: body.len(),
            max: u32::MAX as usize,
        });
    }
    let mut payload_buf = Vec::with_capacity(128);
    let tag: u16 = match &env.payload {
        WirePayload::Consensus { msg, body } => {
            encode_net_msg(msg, &mut payload_buf);
            let body_len_u32 = u32::try_from(body.len()).map_err(|_| NetError::BodyTooLarge {
                len: body.len(),
                max: u32::MAX as usize,
            })?;
            push_u32(&mut payload_buf, body_len_u32);
            payload_buf.extend_from_slice(body);
            1
        }
        WirePayload::ShadowProbe {
            probe_id,
            sender_ts_us,
            sender_scratch_fsync_us,
        } => {
            push_u64(&mut payload_buf, *probe_id);
            push_u64(&mut payload_buf, *sender_ts_us);
            push_u64(&mut payload_buf, *sender_scratch_fsync_us);
            2
        }
        WirePayload::ShadowProbeAck {
            probe_id,
            sender_ts_us,
            responder_scratch_fsync_us,
            responder_commit_index,
        } => {
            push_u64(&mut payload_buf, *probe_id);
            push_u64(&mut payload_buf, *sender_ts_us);
            push_u64(&mut payload_buf, *responder_scratch_fsync_us);
            push_u64(&mut payload_buf, *responder_commit_index);
            3
        }
    };

    let payload_len_u32 = u32::try_from(payload_buf.len()).map_err(|_| NetError::BodyTooLarge {
        len: payload_buf.len(),
        max: u32::MAX as usize,
    })?;

    let mut frame = Vec::with_capacity(FRAME_HEADER_LEN + payload_buf.len() + 4);
    frame.extend_from_slice(&WIRE_MAGIC);
    frame.push(WIRE_VERSION);
    frame.push(env.lane as u8);
    push_u16(&mut frame, env.from);
    push_u16(&mut frame, env.to);
    push_u16(&mut frame, tag);
    push_u32(&mut frame, payload_len_u32);
    let hdr_crc = crc32c(&frame);
    push_u32(&mut frame, hdr_crc);

    let body_crc = crc32c(&payload_buf);
    frame.extend_from_slice(&payload_buf);
    push_u32(&mut frame, body_crc);
    Ok(frame)
}

/// Encodes `env` into a complete length-prefixed, CRC32C-verified binary frame.
pub fn encode_envelope(env: &WireEnvelope) -> Vec<u8> {
    try_encode_envelope(env).unwrap_or_default()
}

/// Decodes a verified 20-byte frame header into `(from, to, lane, tag, body_len)`.
pub fn decode_header(
    hdr: &[u8; FRAME_HEADER_LEN],
    max_body_bytes: usize,
) -> Result<(NodeId, NodeId, Lane, u16, usize), NetError> {
    if hdr.get(..4) != Some(&WIRE_MAGIC[..]) {
        return Err(NetError::InvalidMagic);
    }
    let ver = hdr.get(4).copied().unwrap_or(0);
    if ver != WIRE_VERSION {
        return Err(NetError::UnsupportedVersion(ver));
    }
    let stored_crc = rd_u32(hdr, 16).ok_or(NetError::TruncatedPayload)?;
    let expected_crc = crc32c(hdr.get(..16).ok_or(NetError::TruncatedPayload)?);
    if stored_crc != expected_crc {
        return Err(NetError::HeaderCrcMismatch);
    }
    let lane = match hdr.get(5).copied().unwrap_or(255) {
        0 => Lane::Control,
        1 => Lane::Data,
        other => return Err(NetError::InvalidLane(other)),
    };
    let from = rd_u16(hdr, 6).ok_or(NetError::TruncatedPayload)?;
    let to = rd_u16(hdr, 8).ok_or(NetError::TruncatedPayload)?;
    let tag = rd_u16(hdr, 10).ok_or(NetError::TruncatedPayload)?;
    let body_len = rd_u32(hdr, 12).ok_or(NetError::TruncatedPayload)? as usize;
    if body_len > max_body_bytes {
        return Err(NetError::BodyTooLarge {
            len: body_len,
            max: max_body_bytes,
        });
    }
    Ok((from, to, lane, tag, body_len))
}

/// Decodes a full frame slice (header + payload + trailing CRC32C).
/**
 * @cc [owner:p404,label:integrity] wire-canonical-crc-and-bounds
 * `decode_envelope` enforces magic, version, `max_body_bytes`, header CRC32C, exact frame length
 * with zero trailing bytes, body CRC32C, canonical boolean bytes in `{0, 1}`, and bounded
 * `DedupRing` decoding.
 */
#[allow(rustdoc::broken_intra_doc_links)]
pub fn decode_envelope(frame: &[u8], max_body_bytes: usize) -> Result<WireEnvelope, NetError> {
    if frame.len() < FRAME_HEADER_LEN + 4 {
        return Err(NetError::TruncatedPayload);
    }
    let mut hdr = [0u8; FRAME_HEADER_LEN];
    hdr.copy_from_slice(
        frame
            .get(..FRAME_HEADER_LEN)
            .ok_or(NetError::TruncatedPayload)?,
    );
    let (from, to, lane, tag, body_len) = decode_header(&hdr, max_body_bytes)?;
    if frame.len() != FRAME_HEADER_LEN + body_len + 4 {
        return Err(NetError::TruncatedPayload);
    }
    let payload_slice = frame
        .get(FRAME_HEADER_LEN..FRAME_HEADER_LEN + body_len)
        .ok_or(NetError::TruncatedPayload)?;
    let stored_body_crc =
        rd_u32(frame, FRAME_HEADER_LEN + body_len).ok_or(NetError::TruncatedPayload)?;
    if stored_body_crc != crc32c(payload_slice) {
        return Err(NetError::BodyCrcMismatch);
    }
    let payload = decode_payload(tag, payload_slice)?;
    Ok(WireEnvelope {
        from,
        to,
        lane,
        payload,
    })
}

/**
 * Decodes a framed message payload, rejecting any unparsed trailing bytes.
 * `decode_payload` consumes 100% of `bytes` and returns `Err(NetError::TrailingBytes)`
 * if any unparsed trailing bytes remain after decoding a message.
 */
pub fn decode_payload(tag: u16, bytes: &[u8]) -> Result<WirePayload, NetError> {
    let mut cur = Cursor::new(bytes);
    let payload = match tag {
        1 => {
            let msg = decode_net_msg(&mut cur)?;
            let body_len = cur.read_u32()? as usize;
            let body = cur.read_bytes(body_len)?.to_vec();
            WirePayload::Consensus { msg, body }
        }
        2 => WirePayload::ShadowProbe {
            probe_id: cur.read_u64()?,
            sender_ts_us: cur.read_u64()?,
            sender_scratch_fsync_us: cur.read_u64()?,
        },
        3 => WirePayload::ShadowProbeAck {
            probe_id: cur.read_u64()?,
            sender_ts_us: cur.read_u64()?,
            responder_scratch_fsync_us: cur.read_u64()?,
            responder_commit_index: cur.read_u64()?,
        },
        other => return Err(NetError::InvalidTag(other)),
    };
    let rem = bytes.len().saturating_sub(cur.pos);
    if rem != 0 {
        return Err(NetError::TrailingBytes { remaining: rem });
    }
    Ok(payload)
}

fn encode_net_msg(msg: &NetMsg, out: &mut Vec<u8>) {
    match *msg {
        NetMsg::PreVoteReq {
            term,
            last_log_term,
            last_log_idx,
            bypass_leader_stickiness,
        } => {
            out.push(1);
            push_u64(out, term);
            push_u64(out, last_log_term);
            push_u64(out, last_log_idx);
            out.push(u8::from(bypass_leader_stickiness));
        }
        NetMsg::PreVoteResp {
            term,
            granted,
            has_active_leader,
            log_more_up_to_date,
        } => {
            out.push(2);
            push_u64(out, term);
            out.push(u8::from(granted));
            out.push(u8::from(has_active_leader));
            out.push(u8::from(log_more_up_to_date));
        }
        NetMsg::VoteReq {
            term,
            last_log_term,
            last_log_idx,
            force_transfer,
        } => {
            out.push(3);
            push_u64(out, term);
            push_u64(out, last_log_term);
            push_u64(out, last_log_idx);
            out.push(u8::from(force_transfer));
        }
        NetMsg::VoteResp {
            term,
            granted,
            voter_clock,
        } => {
            out.push(4);
            push_u64(out, term);
            out.push(u8::from(granted));
            push_u64(out, voter_clock);
        }
        NetMsg::AppendReq {
            term,
            prev_idx,
            prev_term,
            prev_hash,
            entry,
            leader_commit,
        } => {
            out.push(5);
            push_u64(out, term);
            push_u64(out, prev_idx);
            push_u64(out, prev_term);
            push_u128(out, prev_hash);
            push_u64(out, leader_commit);
            match entry {
                None => out.push(0),
                Some(e) => {
                    out.push(1);
                    encode_entry_meta(&e, out);
                }
            }
        }
        NetMsg::AppendResp {
            term,
            success,
            match_idx,
            conflict_idx,
            conflict_term,
        } => {
            out.push(6);
            push_u64(out, term);
            out.push(u8::from(success));
            push_u64(out, match_idx);
            push_u64(out, conflict_idx);
            push_u64(out, conflict_term);
        }
        NetMsg::TakeoverHandoff {
            term,
            target,
            last_log_idx,
        } => {
            out.push(7);
            push_u64(out, term);
            push_u16(out, target);
            push_u64(out, last_log_idx);
        }
        NetMsg::InstallSnapshot { term, anchor } => {
            out.push(8);
            push_u64(out, term);
            encode_snapshot_anchor(&anchor, out);
        }
        NetMsg::CtrlRepairReq { term, index } => {
            out.push(9);
            push_u64(out, term);
            push_u64(out, index);
        }
        NetMsg::CtrlRepairResp {
            term,
            index,
            status,
        } => {
            out.push(10);
            push_u64(out, term);
            push_u64(out, index);
            match status {
                CtrlSlotStatus::Present(e) => {
                    out.push(1);
                    encode_entry_meta(&e, out);
                }
                CtrlSlotStatus::Nack => out.push(2),
                CtrlSlotStatus::Faulty => out.push(3),
                CtrlSlotStatus::Compacted => out.push(4),
            }
        }
    }
}

fn decode_net_msg(cur: &mut Cursor<'_>) -> Result<NetMsg, NetError> {
    let kind = cur.read_u8()?;
    match kind {
        1 => Ok(NetMsg::PreVoteReq {
            term: cur.read_u64()?,
            last_log_term: cur.read_u64()?,
            last_log_idx: cur.read_u64()?,
            bypass_leader_stickiness: cur.read_bool()?,
        }),
        2 => Ok(NetMsg::PreVoteResp {
            term: cur.read_u64()?,
            granted: cur.read_bool()?,
            has_active_leader: cur.read_bool()?,
            log_more_up_to_date: cur.read_bool()?,
        }),
        3 => Ok(NetMsg::VoteReq {
            term: cur.read_u64()?,
            last_log_term: cur.read_u64()?,
            last_log_idx: cur.read_u64()?,
            force_transfer: cur.read_bool()?,
        }),
        4 => Ok(NetMsg::VoteResp {
            term: cur.read_u64()?,
            granted: cur.read_bool()?,
            voter_clock: cur.read_u64()?,
        }),
        5 => {
            let term = cur.read_u64()?;
            let prev_idx = cur.read_u64()?;
            let prev_term = cur.read_u64()?;
            let prev_hash = cur.read_u128()?;
            let leader_commit = cur.read_u64()?;
            let has_entry = cur.read_bool()?;
            let entry = if has_entry {
                Some(decode_entry_meta(cur)?)
            } else {
                None
            };
            Ok(NetMsg::AppendReq {
                term,
                prev_idx,
                prev_term,
                prev_hash,
                entry,
                leader_commit,
            })
        }
        6 => Ok(NetMsg::AppendResp {
            term: cur.read_u64()?,
            success: cur.read_bool()?,
            match_idx: cur.read_u64()?,
            conflict_idx: cur.read_u64()?,
            conflict_term: cur.read_u64()?,
        }),
        7 => Ok(NetMsg::TakeoverHandoff {
            term: cur.read_u64()?,
            target: cur.read_u16()?,
            last_log_idx: cur.read_u64()?,
        }),
        8 => Ok(NetMsg::InstallSnapshot {
            term: cur.read_u64()?,
            anchor: decode_snapshot_anchor(cur)?,
        }),
        9 => Ok(NetMsg::CtrlRepairReq {
            term: cur.read_u64()?,
            index: cur.read_u64()?,
        }),
        10 => {
            let term = cur.read_u64()?;
            let index = cur.read_u64()?;
            let status = match cur.read_u8()? {
                1 => CtrlSlotStatus::Present(decode_entry_meta(cur)?),
                2 => CtrlSlotStatus::Nack,
                3 => CtrlSlotStatus::Faulty,
                4 => CtrlSlotStatus::Compacted,
                other => return Err(NetError::InvalidTag(other as u16)),
            };
            Ok(NetMsg::CtrlRepairResp {
                term,
                index,
                status,
            })
        }
        other => Err(NetError::InvalidTag(other as u16)),
    }
}

fn encode_entry_meta(e: &EntryMeta, out: &mut Vec<u8>) {
    push_u64(out, e.index);
    push_u64(out, e.term);
    push_u128(out, e.parent_hash);
    push_u128(out, e.entry_hash);
    push_u128(out, e.payload_digest);
    push_u32(out, e.payload_bytes);
    push_u64(out, e.ts.earliest);
    push_u64(out, e.ts.latest);
    push_u64(out, e.key_hint);
    push_u64(out, e.client_id);
    push_u64(out, e.seq_no);
    match e.kind {
        EntryKind::Data => out.push(0),
        EntryKind::NoOp => out.push(1),
        EntryKind::EndLease => out.push(2),
        EntryKind::EnterJoint(m) => {
            out.push(3);
            encode_membership(&m, out);
        }
        EntryKind::LeaveJoint(m) => {
            out.push(4);
            encode_membership(&m, out);
        }
    }
}

fn decode_entry_meta(cur: &mut Cursor<'_>) -> Result<EntryMeta, NetError> {
    let index = cur.read_u64()?;
    let term = cur.read_u64()?;
    let parent_hash = cur.read_u128()?;
    let entry_hash = cur.read_u128()?;
    let payload_digest = cur.read_u128()?;
    let payload_bytes = cur.read_u32()?;
    let ts_earliest = cur.read_u64()?;
    let ts_latest = cur.read_u64()?;
    let key_hint = cur.read_u64()?;
    let client_id = cur.read_u64()?;
    let seq_no = cur.read_u64()?;
    let kind = match cur.read_u8()? {
        0 => EntryKind::Data,
        1 => EntryKind::NoOp,
        2 => EntryKind::EndLease,
        3 => EntryKind::EnterJoint(decode_membership(cur)?),
        4 => EntryKind::LeaveJoint(decode_membership(cur)?),
        other => return Err(NetError::InvalidTag(other as u16)),
    };
    Ok(EntryMeta {
        index,
        term,
        parent_hash,
        entry_hash,
        payload_digest,
        payload_bytes,
        ts: ClockInterval::bounded(ts_earliest, ts_latest),
        key_hint,
        client_id,
        seq_no,
        kind,
    })
}

fn encode_membership(m: &Membership, out: &mut Vec<u8>) {
    push_u16(out, m.voters_old.raw());
    push_u16(out, m.voters_new.raw());
    push_u16(out, m.learner_bits());
}

fn decode_membership(cur: &mut Cursor<'_>) -> Result<Membership, NetError> {
    Ok(Membership::from_bits(
        cur.read_u16()?,
        cur.read_u16()?,
        cur.read_u16()?,
    ))
}

/*
 * `encode_dedup_ring_into` and `decode_dedup_ring` strictly enforce `len <= 64`,
 * `cursor < 64`, and `cursor == len` when `len < 64`, transmitting only the `len` active
 * entries on the wire and rejecting truncated or trailing bytes without panicking.
 */
/// Appends a compact, strictly validated binary encoding of `ring` into `out`.
/// Encodes only the `ring.len` active entries (`2 + 24 * ring.len` bytes total).
pub fn encode_dedup_ring_into(ring: &DedupRingWire, out: &mut Vec<u8>) -> Result<(), NetError> {
    if !ring.is_valid() {
        return Err(NetError::InvalidDedupRing {
            len: u8::try_from(ring.len).unwrap_or(u8::MAX),
            cursor: u8::try_from(ring.cursor).unwrap_or(u8::MAX),
        });
    }
    let len_u8 = u8::try_from(ring.len).map_err(|_| NetError::InvalidDedupRing {
        len: u8::MAX,
        cursor: u8::try_from(ring.cursor).unwrap_or(u8::MAX),
    })?;
    let cursor_u8 = u8::try_from(ring.cursor).map_err(|_| NetError::InvalidDedupRing {
        len: len_u8,
        cursor: u8::MAX,
    })?;
    let active = ring
        .entries
        .get(..ring.len)
        .ok_or(NetError::InvalidDedupRing {
            len: len_u8,
            cursor: cursor_u8,
        })?;
    out.reserve(2 + ring.len * DEDUP_ENTRY_WIRE_BYTES);
    out.push(len_u8);
    out.push(cursor_u8);
    for &(client_id, seq_no, applied_index) in active {
        push_u64(out, client_id);
        push_u64(out, seq_no);
        push_u64(out, applied_index);
    }
    Ok(())
}

/// Encodes `ring` into a standalone compact binary buffer (`2..=MAX_DEDUP_RING_WIRE_BYTES` bytes).
pub fn encode_dedup_ring(ring: &DedupRingWire) -> Result<Vec<u8>, NetError> {
    let mut out = Vec::new();
    encode_dedup_ring_into(ring, &mut out)?;
    Ok(out)
}

/// Decodes a standalone `DedupRingWire` buffer, rejecting out-of-bounds `len`/`cursor`,
/// truncation, and any unparsed trailing bytes.
pub fn decode_dedup_ring(bytes: &[u8]) -> Result<DedupRingWire, NetError> {
    let mut cur = Cursor::new(bytes);
    let ring = decode_dedup_ring_cursor(&mut cur)?;
    let rem = bytes.len().saturating_sub(cur.pos);
    if rem != 0 {
        return Err(NetError::TrailingBytes { remaining: rem });
    }
    Ok(ring)
}

/// Cursor-based `DedupRingWire` decoder used by `decode_dedup_ring` and `decode_snapshot_anchor`.
fn decode_dedup_ring_cursor(cur: &mut Cursor<'_>) -> Result<DedupRingWire, NetError> {
    let raw_len = cur.read_u8()?;
    let raw_cursor = cur.read_u8()?;
    let len = usize::from(raw_len);
    let cursor = usize::from(raw_cursor);
    if len > MAX_DEDUP_ENTRIES
        || cursor >= MAX_DEDUP_ENTRIES
        || (len < MAX_DEDUP_ENTRIES && cursor != len)
    {
        return Err(NetError::InvalidDedupRing {
            len: raw_len,
            cursor: raw_cursor,
        });
    }
    let mut entries = [(0u64, 0u64, 0u64); MAX_DEDUP_ENTRIES];
    for slot in entries.iter_mut().take(len) {
        let client_id = cur.read_u64()?;
        let seq_no = cur.read_u64()?;
        let applied_index = cur.read_u64()?;
        *slot = (client_id, seq_no, applied_index);
    }
    Ok(DedupRingWire {
        entries,
        len,
        cursor,
    })
}

fn dedup_ring_to_wire(ring: &DedupRing) -> DedupRingWire {
    let mut entries = [(0u64, 0u64, 0u64); MAX_DEDUP_ENTRIES];
    let len = ring.len().min(MAX_DEDUP_ENTRIES);
    let src = ring.entries();
    for (dst, e) in entries.iter_mut().zip(src.iter()).take(len) {
        *dst = (e.client_id, e.seq_no, e.applied_index);
    }
    let cursor = if len == MAX_DEDUP_ENTRIES {
        ring.cursor() % MAX_DEDUP_ENTRIES
    } else {
        len
    };
    DedupRingWire {
        entries,
        len,
        cursor,
    }
}

fn encode_snapshot_anchor(a: &SnapshotAnchor, out: &mut Vec<u8>) {
    push_u64(out, a.index);
    push_u64(out, a.term);
    push_u128(out, a.entry_hash);
    push_u128(out, a.parent_hash);
    push_u128(out, a.state_checksum);
    push_u64(out, a.last_included_ts.earliest);
    push_u64(out, a.last_included_ts.latest);
    push_u64(out, a.max_compacted_ts_latest);
    encode_membership(&a.membership, out);
    let wire_ring = dedup_ring_to_wire(&a.dedup_ring);
    let _ = encode_dedup_ring_into(&wire_ring, out);
}

fn decode_snapshot_anchor(cur: &mut Cursor<'_>) -> Result<SnapshotAnchor, NetError> {
    let index = cur.read_u64()?;
    let term = cur.read_u64()?;
    let entry_hash = cur.read_u128()?;
    let parent_hash = cur.read_u128()?;
    let state_checksum = cur.read_u128()?;
    let last_included_ts = ClockInterval::bounded(cur.read_u64()?, cur.read_u64()?);
    let max_compacted_ts_latest = cur.read_u64()?;
    let membership = decode_membership(cur)?;
    let wire_ring = decode_dedup_ring_cursor(cur)?;
    let mut entries = [DedupEntry::ZERO; MAX_DEDUP_ENTRIES];
    for (dst, &(client_id, seq_no, applied_index)) in entries
        .iter_mut()
        .zip(wire_ring.entries.iter())
        .take(wire_ring.len)
    {
        *dst = DedupEntry {
            client_id,
            seq_no,
            applied_index,
        };
    }
    let dedup_ring = DedupRing::from_parts(entries, wire_ring.len, wire_ring.cursor).ok_or(
        NetError::InvalidDedupRing {
            len: u8::try_from(wire_ring.len).unwrap_or(u8::MAX),
            cursor: u8::try_from(wire_ring.cursor).unwrap_or(u8::MAX),
        },
    )?;
    Ok(SnapshotAnchor {
        index,
        term,
        entry_hash,
        parent_hash,
        state_checksum,
        last_included_ts,
        max_compacted_ts_latest,
        membership,
        dedup_ring,
    })
}

struct Cursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn read_bytes(&mut self, len: usize) -> Result<&'a [u8], NetError> {
        let end = self.pos.saturating_add(len);
        let slice = self
            .bytes
            .get(self.pos..end)
            .ok_or(NetError::TruncatedPayload)?;
        self.pos = end;
        Ok(slice)
    }

    fn read_u8(&mut self) -> Result<u8, NetError> {
        let b = self.read_bytes(1)?;
        b.first().copied().ok_or(NetError::TruncatedPayload)
    }

    fn read_bool(&mut self) -> Result<bool, NetError> {
        match self.read_u8()? {
            0 => Ok(false),
            1 => Ok(true),
            other => Err(NetError::InvalidTag(u16::from(other))),
        }
    }

    fn read_u16(&mut self) -> Result<u16, NetError> {
        let mut arr = [0u8; 2];
        arr.copy_from_slice(self.read_bytes(2)?);
        Ok(u16::from_le_bytes(arr))
    }

    fn read_u32(&mut self) -> Result<u32, NetError> {
        let mut arr = [0u8; 4];
        arr.copy_from_slice(self.read_bytes(4)?);
        Ok(u32::from_le_bytes(arr))
    }

    fn read_u64(&mut self) -> Result<u64, NetError> {
        let mut arr = [0u8; 8];
        arr.copy_from_slice(self.read_bytes(8)?);
        Ok(u64::from_le_bytes(arr))
    }

    fn read_u128(&mut self) -> Result<u128, NetError> {
        let mut arr = [0u8; 16];
        arr.copy_from_slice(self.read_bytes(16)?);
        Ok(u128::from_le_bytes(arr))
    }
}

fn push_u16(out: &mut Vec<u8>, v: u16) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn push_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn push_u64(out: &mut Vec<u8>, v: u64) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn push_u128(out: &mut Vec<u8>, v: u128) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn rd_u16(buf: &[u8], off: usize) -> Option<u16> {
    let mut a = [0u8; 2];
    a.copy_from_slice(buf.get(off..off + 2)?);
    Some(u16::from_le_bytes(a))
}

fn rd_u32(buf: &[u8], off: usize) -> Option<u32> {
    let mut a = [0u8; 4];
    a.copy_from_slice(buf.get(off..off + 4)?);
    Some(u32::from_le_bytes(a))
}
