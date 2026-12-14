//! Durable consensus metadata and a write-ahead log for Unanime.
//!
//! [`SuperblockStore`] stores the term, vote, and snapshot anchor in five sectors.
//! [`TwoRingWal`] stores entries and redundant headers on separate devices.
//! Both use [`BlockDevice`] for positional I/O and durability barriers.
//! [`OsFileDevice`] implements that interface for Unix files.

#![forbid(unsafe_code)]

pub mod block_io;
pub mod checksum;
pub mod superblock;
pub mod wal;

pub use block_io::{BlockDevice, OsFileDevice, SECTOR_SIZE, StorageError};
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
