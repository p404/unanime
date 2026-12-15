//! `unanime-storage` — 100% `#![forbid(unsafe_code)]`, zero-external-dep
//! storage engine implementing:
//! - TigerBeetle-style 5-copy serial write-verify superblock (`4/5` write, `2/5` open with `>= 3/5`
//!   auto-repair on open, `copy` excluded from CRC),
//! - TigerBeetle VSR 2-ring physically separated WAL (`wal_prepares` before `wal_headers`, single `fdatasync`),
//! - Background physical pre-zeroing + in-place segment recycling,
//! - CTRL recovery classifier (5-condition `@TruncateTorn` + PR `#2711` view-mismatch `.faulty`).

#![forbid(unsafe_code)]

pub mod block_io;
pub mod checksum;
pub mod superblock;
pub mod wal;

pub use block_io::{BlockDevice, FaultyMemDevice, OsFileDevice, SECTOR_SIZE, StorageError};
pub use checksum::{crc32c, crc32c_update, payload_digest_128};
pub use superblock::{
    RepairPlan, SUPERBLOCK_COPIES, SUPERBLOCK_OPEN_QUORUM, SUPERBLOCK_OPEN_REPAIR_QUORUM,
    SUPERBLOCK_RECORD_BYTES, SUPERBLOCK_TOTAL_BYTES, SUPERBLOCK_WRITE_QUORUM, SuperblockRecord,
    SuperblockStore,
};
pub use wal::{
    HEADER_SLOT_SIZE, PREPARE_PREFIX_SIZE, TwoRingWal, WalHeaderSlot, WalRecoveryReport,
    decode_prepare_frame, encode_prepare_frame,
};
