//! Positional storage operations and a Unix file implementation.

use std::fmt;
use std::fs::{File, OpenOptions};
use std::io;
use std::os::unix::fs::FileExt;
use std::path::{Path, PathBuf};

/// Storage sector size in bytes.
pub const SECTOR_SIZE: usize = 4096;

/// Errors reported by block devices, the superblock, and the write-ahead log.
#[derive(Debug)]
pub enum StorageError {
    /// Underlying OS I/O error.
    Io(io::Error),
    /// A read or write exceeded the device capacity.
    OutOfBounds { offset: u64, len: usize, cap: u64 },
    /// Superblock write/verify failed to reach the mandatory write quorum.
    SuperblockWriteQuorumLost { verified: usize, required: usize },
    /// Superblock open failed to reach the mandatory open quorum.
    SuperblockOpenQuorumLost { valid: usize, required: usize },
    /// Conflicting superblock records have the same sequence number.
    SuperblockFork { sequence: u64 },
    /// A superblock record is inconsistent with its parent chain.
    SuperblockParentMismatch { sequence: u64 },
    /// The prepare frame fits neither at the current cursor nor at offset zero.
    WalCapacityExceeded,
    /// The record or storage state cannot support the requested operation.
    MalformedRecord { reason: &'static str },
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

/// A fixed-capacity device with positional reads, writes, and explicit syncs.
/// Reads and writes must transfer the entire buffer to report success.
pub trait BlockDevice {
    /// Reads `buf.len()` bytes starting at `offset` without mutating seek cursors.
    fn read_at(&self, offset: u64, buf: &mut [u8]) -> Result<(), StorageError>;

    /// Writes `data` starting at `offset` (may remain volatile until `sync_data()`).
    fn write_at(&mut self, offset: u64, data: &[u8]) -> Result<(), StorageError>;

    /// Makes prior data writes durable before returning success.
    fn sync_data(&mut self) -> Result<(), StorageError>;

    /// Makes changes to the parent directory durable after creation or rename.
    fn sync_parent_dir(&mut self) -> Result<(), StorageError>;

    /// Total byte capacity of the device/segment.
    fn len(&self) -> u64;

    /// True if capacity is 0.
    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Writes zeros over `[offset, offset + len)` in chunks, then syncs the device.
    /// The buffer size is at least one sector.
    fn prezero_range(
        &mut self,
        offset: u64,
        len: u64,
        chunk_size: usize,
    ) -> Result<(), StorageError> {
        let step = chunk_size.max(SECTOR_SIZE);
        let zeros = vec![0u8; step];
        let mut cursor = offset;
        let end = offset.saturating_add(len);
        while cursor < end {
            let rem = (end - cursor) as usize;
            let n = rem.min(step);
            if let Some(slice) = zeros.get(..n) {
                self.write_at(cursor, slice)?;
            }
            cursor = cursor.saturating_add(n as u64);
        }
        self.sync_data()
    }
}

/// A Unix file accessed at explicit byte offsets.
pub struct OsFileDevice {
    file: File,
    parent_dir: PathBuf,
    size: u64,
}

impl OsFileDevice {
    /// Opens or creates a file with at least `size_bytes` of capacity.
    ///
    /// Existing contents are preserved. When creating or extending the file,
    /// this writes zeros to the new region and syncs the file and its parent.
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
        let mut dev = Self {
            file,
            parent_dir,
            size: size_bytes.max(current_len),
        };

        if !existed || current_len < size_bytes {
            dev.prezero_range(
                current_len,
                size_bytes.saturating_sub(current_len),
                256 * 1024,
            )?;
            dev.sync_parent_dir()?;
        }

        Ok(dev)
    }
}

impl BlockDevice for OsFileDevice {
    fn read_at(&self, offset: u64, buf: &mut [u8]) -> Result<(), StorageError> {
        let end = offset.saturating_add(buf.len() as u64);
        if end > self.size {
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
        let end = offset.saturating_add(data.len() as u64);
        if end > self.size {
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
