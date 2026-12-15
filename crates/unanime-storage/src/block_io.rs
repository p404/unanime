//! Positional `BlockDevice` abstraction (`OsFileDevice` + `FaultyMemDevice`)
//! with zero `unsafe` code and deterministic 6-class storage fault injection.

use std::fmt;
use std::fs::{File, OpenOptions};
use std::io;
use std::ops::Range;
use std::os::unix::fs::FileExt;
use std::path::{Path, PathBuf};

/// Standard storage sector / alignment granularity (4 KiB).
pub const SECTOR_SIZE: usize = 4096;

/// Sub-sector granularity for non-linear torn-write simulation (512 B).
pub const SUBSECTOR_SIZE: usize = 512;

/// Explicit storage error taxonomy (never silently ignores corruption or lost quorum).
#[derive(Debug)]
pub enum StorageError {
    /// Underlying OS I/O error.
    Io(io::Error),
    /// Requested read or write exceeded device bounds.
    OutOfBounds {
        /// Byte offset of the access.
        offset: u64,
        /// Requested byte length.
        len: usize,
        /// Device capacity in bytes.
        cap: u64,
    },
    /// Superblock write/verify failed to reach the mandatory write quorum.
    SuperblockWriteQuorumLost {
        /// Number of distinct copies verified after writing.
        verified: usize,
        /// Minimum copies required to commit.
        required: usize,
    },
    /// Superblock open failed to reach the mandatory open quorum.
    SuperblockOpenQuorumLost {
        /// Number of matching valid copies found.
        valid: usize,
        /// Minimum matching copies required to open.
        required: usize,
    },
    /// Two distinct valid superblock copies share the exact same sequence number.
    SuperblockFork {
        /// Conflicting superblock sequence number.
        sequence: u64,
    },
    /// Highest valid superblock skipped or disconnected from its parent chain.
    SuperblockParentMismatch {
        /// Sequence number where the parent chain broke.
        sequence: u64,
    },
    /// WAL segment capacity exceeded; recycle or snapshot compaction required.
    WalCapacityExceeded,
    /// Invalid binary frame or magic header.
    MalformedRecord {
        /// Static description of the malformed record condition.
        reason: &'static str,
    },
}

impl fmt::Display for StorageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(e) => write!(f, "storage I/O error: {e}"),
            Self::OutOfBounds { offset, len, cap } => {
                write!(
                    f,
                    "storage access out of bounds: offset={offset} len={len} cap={cap}"
                )
            }
            Self::SuperblockWriteQuorumLost { verified, required } => {
                write!(
                    f,
                    "superblock write-verify quorum lost: {verified}/{required}"
                )
            }
            Self::SuperblockOpenQuorumLost { valid, required } => {
                write!(f, "superblock open quorum lost: {valid}/{required}")
            }
            Self::SuperblockFork { sequence } => {
                write!(f, "superblock fork detected at sequence={sequence}")
            }
            Self::SuperblockParentMismatch { sequence } => {
                write!(
                    f,
                    "superblock parent hash chain mismatch at sequence={sequence}"
                )
            }
            Self::WalCapacityExceeded => write!(f, "WAL ring capacity exceeded"),
            Self::MalformedRecord { reason } => write!(f, "malformed storage record: {reason}"),
        }
    }
}

impl std::error::Error for StorageError {}

impl From<io::Error> for StorageError {
    fn from(e: io::Error) -> Self {
        Self::Io(e)
    }
}

/// Positional block device contract shared by real POSIX files and `FaultyMemDevice`.
pub trait BlockDevice {
    /// Reads `buf.len()` bytes starting at `offset` without mutating seek cursors.
    fn read_at(&self, offset: u64, buf: &mut [u8]) -> Result<(), StorageError>;

    /// Writes `data` starting at `offset` (may remain volatile until `sync_data()`).
    fn write_at(&mut self, offset: u64, data: &[u8]) -> Result<(), StorageError>;

    /// Flushes data durably (`fdatasync` on Linux, `fsync` on macOS).
    fn sync_data(&mut self) -> Result<(), StorageError>;

    /// Flushes parent directory metadata (`fsync(dir_fd)` after creation/rename).
    fn sync_parent_dir(&mut self) -> Result<(), StorageError>;

    /// Total byte capacity of the device/segment.
    fn len(&self) -> u64;

    /// True if capacity is 0.
    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Physically pre-zeroes `[offset, offset + len)` in bounded chunks to avoid
    /// `ext4`/`XFS` unwritten-extent `jbd2` metadata sync penalties (never raw `fallocate(0)`!).
    fn prezero_range(
        &mut self,
        offset: u64,
        len: u64,
        chunk_size: usize,
    ) -> Result<(), StorageError> {
        let step = chunk_size.max(SECTOR_SIZE);
        let zeros = vec![0u8; step];
        let mut cursor = offset;
        let Some(end) = offset.checked_add(len) else {
            return Err(StorageError::OutOfBounds {
                offset,
                len: usize::try_from(len).unwrap_or(usize::MAX),
                cap: self.len(),
            });
        };
        while cursor < end {
            let n = (end - cursor).min(step as u64) as usize;
            if let Some(slice) = zeros.get(..n) {
                self.write_at(cursor, slice)?;
            }
            cursor = cursor.saturating_add(n as u64);
        }
        self.sync_data()
    }
}

/// Real POSIX positional-I/O file device (100% `#![forbid(unsafe_code)]`).
pub struct OsFileDevice {
    file: File,
    parent_dir: PathBuf,
    size: u64,
}

impl OsFileDevice {
    /// Opens or creates a pre-zeroed segment file at `path` of exact size `size_bytes`,
    /// followed by `fdatasync(file)` + `fsync(parent_dir)`.
    pub fn open_or_create(path: &Path, size_bytes: u64) -> Result<Self, StorageError> {
        let parent_dir = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."))
            .to_path_buf();

        let existed = path.exists();
        let file = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(path)?;

        let current_len = file.metadata()?.len();
        if current_len > size_bytes {
            return Err(StorageError::MalformedRecord {
                reason: "existing segment file exceeds configured exact size",
            });
        }
        let mut dev = Self {
            file,
            parent_dir,
            size: size_bytes,
        };

        if !existed || current_len < size_bytes {
            // Physically zero the new region (never raw fallocate unwritten extents!)
            dev.prezero_range(
                current_len,
                size_bytes.saturating_sub(current_len),
                256 * 1024,
            )?;
        }
        // Always fsync parent directory on open/create so a crash after prezeroing
        // before the prior dir sync can never leave an unlinked directory entry.
        dev.sync_parent_dir()?;

        Ok(dev)
    }
}

impl BlockDevice for OsFileDevice {
    fn read_at(&self, offset: u64, buf: &mut [u8]) -> Result<(), StorageError> {
        let end = offset.checked_add(buf.len() as u64);
        if end.is_none_or(|e| e > self.size) {
            return Err(StorageError::OutOfBounds {
                offset,
                len: buf.len(),
                cap: self.size,
            });
        }
        self.file.read_exact_at(buf, offset)?;
        Ok(())
    }

    fn write_at(&mut self, offset: u64, data: &[u8]) -> Result<(), StorageError> {
        let end = offset.checked_add(data.len() as u64);
        if end.is_none_or(|e| e > self.size) {
            return Err(StorageError::OutOfBounds {
                offset,
                len: data.len(),
                cap: self.size,
            });
        }
        self.file.write_all_at(data, offset)?;
        Ok(())
    }

    fn sync_data(&mut self) -> Result<(), StorageError> {
        self.file.sync_data()?;
        Ok(())
    }

    fn sync_parent_dir(&mut self) -> Result<(), StorageError> {
        let dir = File::open(&self.parent_dir)?;
        dir.sync_all()?;
        Ok(())
    }

    fn len(&self) -> u64 {
        self.size
    }
}

/// Deterministic in-memory block device modeling ALL 6 storage fault classes:
/// 1. Silent bit-flip,
/// 2. Linear torn write,
/// 3. Non-linear torn write (scattered 512 B sectors),
/// 4. Misdirected write,
/// 5. Lost `fdatasync` + crash rollback,
/// 6. `EIO` / read-only faults.
#[derive(Clone, Debug)]
pub struct FaultyMemDevice {
    /// Volatile page-cache image (returned by reads while process is alive).
    volatile: Vec<u8>,
    /// Durable platter/NVMe image (survives `simulate_power_loss()`).
    durable: Vec<u8>,
    /// When true, `sync_data()` silently returns `Ok(())` without persisting!
    pub drop_fdatasync: bool,
    /// When true, all writes return `StorageError::Io`.
    pub read_only: bool,
    /// Optional byte range returning `EIO` on read or write.
    pub eio_write_range: Option<Range<u64>>,
    /// Optional byte range returning `EIO` on read.
    pub eio_read_range: Option<Range<u64>>,
    /// Counter of completed `sync_data()` calls (for write-amplification verification).
    pub sync_count: u64,
    /// Counter of `sync_parent_dir()` calls.
    pub dir_sync_count: u64,
}

impl FaultyMemDevice {
    /// Creates a zero-initialized in-memory block device of `size_bytes`.
    pub fn new(size_bytes: usize) -> Self {
        Self {
            volatile: vec![0u8; size_bytes],
            durable: vec![0u8; size_bytes],
            drop_fdatasync: false,
            read_only: false,
            eio_write_range: None,
            eio_read_range: None,
            sync_count: 0,
            dir_sync_count: 0,
        }
    }

    /// Simulates sudden power loss: discards all volatile bytes not flushed by `sync_data()`.
    pub fn simulate_power_loss(&mut self) {
        self.volatile.copy_from_slice(&self.durable);
    }

    /// Fault Class 1: injects a silent bit-flip directly into both durable and volatile media.
    pub fn inject_bit_flip(&mut self, offset: usize, mask: u8) {
        if let Some(b) = self.durable.get_mut(offset) {
            *b ^= mask;
        }
        if let Some(b) = self.volatile.get_mut(offset) {
            *b ^= mask;
        }
    }

    /// Fault Class 2: injects a linear torn write where only `persisted_prefix_len` bytes
    /// reached durable storage before power loss.
    pub fn inject_linear_torn_write(
        &mut self,
        offset: usize,
        full_write: &[u8],
        persisted_prefix_len: usize,
    ) {
        let n = persisted_prefix_len.min(full_write.len());
        if let (Some(dst_d), Some(dst_v), Some(src)) = (
            self.durable.get_mut(offset..offset.saturating_add(n)),
            self.volatile.get_mut(offset..offset.saturating_add(n)),
            full_write.get(..n),
        ) {
            dst_d.copy_from_slice(src);
            dst_v.copy_from_slice(src);
        }
    }

    /// Fault Class 3: injects a non-linear torn write where only the 512 B subsectors whose
    /// bit is set in `sector_mask` reached durable storage!
    pub fn inject_nonlinear_torn_write(
        &mut self,
        offset: usize,
        full_write: &[u8],
        sector_mask: u64,
    ) {
        let mut s = 0usize;
        while s * SUBSECTOR_SIZE < full_write.len() && s < 64 {
            if (sector_mask & (1u64 << s)) != 0 {
                let start = s * SUBSECTOR_SIZE;
                let end = (start + SUBSECTOR_SIZE).min(full_write.len());
                let dst_start = offset.saturating_add(start);
                let dst_end = offset.saturating_add(end);
                if let (Some(dst_d), Some(dst_v), Some(src)) = (
                    self.durable.get_mut(dst_start..dst_end),
                    self.volatile.get_mut(dst_start..dst_end),
                    full_write.get(start..end),
                ) {
                    dst_d.copy_from_slice(src);
                    dst_v.copy_from_slice(src);
                }
            }
            s += 1;
        }
    }

    /// Fault Class 4: injects a misdirected write — copies `len` bytes from `src_offset`
    /// onto `dst_offset` directly in durable storage!
    pub fn inject_misdirected_copy(&mut self, src_offset: usize, dst_offset: usize, len: usize) {
        let Some(snapshot) = self
            .durable
            .get(src_offset..src_offset.saturating_add(len))
            .map(|s| s.to_vec())
        else {
            return;
        };
        if let (Some(dst_d), Some(dst_v)) = (
            self.durable
                .get_mut(dst_offset..dst_offset.saturating_add(len)),
            self.volatile
                .get_mut(dst_offset..dst_offset.saturating_add(len)),
        ) {
            dst_d.copy_from_slice(&snapshot);
            dst_v.copy_from_slice(&snapshot);
        }
    }

    /// Direct immutable view of durable bytes (test inspection).
    pub fn durable_slice(&self) -> &[u8] {
        &self.durable
    }

    fn overlaps(range: &Option<Range<u64>>, offset: u64, len: usize) -> bool {
        if let Some(r) = range {
            let end = offset.saturating_add(len as u64);
            offset < r.end && end > r.start
        } else {
            false
        }
    }
}

impl BlockDevice for FaultyMemDevice {
    fn read_at(&self, offset: u64, buf: &mut [u8]) -> Result<(), StorageError> {
        if Self::overlaps(&self.eio_read_range, offset, buf.len()) {
            return Err(StorageError::Io(io::Error::other(format!(
                "injected storage EIO at offset={offset}"
            ))));
        }
        let src = usize::try_from(offset)
            .ok()
            .and_then(|start| start.checked_add(buf.len()).map(|end| (start, end)))
            .and_then(|(start, end)| self.volatile.get(start..end));
        let Some(src) = src else {
            return Err(StorageError::OutOfBounds {
                offset,
                len: buf.len(),
                cap: self.volatile.len() as u64,
            });
        };
        buf.copy_from_slice(src);
        Ok(())
    }

    fn write_at(&mut self, offset: u64, data: &[u8]) -> Result<(), StorageError> {
        if self.read_only || Self::overlaps(&self.eio_write_range, offset, data.len()) {
            return Err(StorageError::Io(io::Error::other(format!(
                "injected storage EIO at offset={offset}"
            ))));
        }
        let range = usize::try_from(offset)
            .ok()
            .and_then(|start| start.checked_add(data.len()).map(|end| (start, end)));
        let cap = self.volatile.len() as u64;
        let Some(dst) = range.and_then(|(start, end)| self.volatile.get_mut(start..end)) else {
            return Err(StorageError::OutOfBounds {
                offset,
                len: data.len(),
                cap,
            });
        };
        dst.copy_from_slice(data);
        Ok(())
    }

    fn sync_data(&mut self) -> Result<(), StorageError> {
        self.sync_count = self.sync_count.saturating_add(1);
        if !self.drop_fdatasync {
            self.durable.copy_from_slice(&self.volatile);
        }
        Ok(())
    }

    fn sync_parent_dir(&mut self) -> Result<(), StorageError> {
        self.dir_sync_count = self.dir_sync_count.saturating_add(1);
        Ok(())
    }

    fn len(&self) -> u64 {
        self.volatile.len() as u64
    }
}
