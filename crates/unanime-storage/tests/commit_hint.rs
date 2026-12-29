//! The commit hint stored beside each superblock record.

#![allow(clippy::unwrap_used, clippy::indexing_slicing)]

use unanime_kernel::NodeSet;
use unanime_storage::{
    BlockDevice, CommitHint, FaultyMemDevice, SECTOR_SIZE, SUPERBLOCK_COPIES,
    SUPERBLOCK_RECORD_BYTES, SUPERBLOCK_TOTAL_BYTES, StorageError, SuperblockRecord,
    SuperblockStore,
};

type Store = SuperblockStore<FaultyMemDevice>;

fn hint(index: u64) -> CommitHint {
    CommitHint {
        index,
        term: 3,
        entry_hash: u128::from(index) << 70 | 7,
        learned_in_term: 4,
    }
}

fn store() -> Store {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let mut record = SuperblockRecord::bootstrap(voters);
    record.term = 4;
    SuperblockStore::format(FaultyMemDevice::new(SUPERBLOCK_TOTAL_BYTES), record).unwrap()
}

fn bytes(store: &Store) -> Vec<u8> {
    let mut raw = vec![0; SUPERBLOCK_TOTAL_BYTES];
    store.device().read_at(0, &mut raw).unwrap();
    raw
}

fn open(raw: &[u8]) -> Store {
    let mut device = FaultyMemDevice::new(raw.len());
    device.write_at(0, raw).unwrap();
    device.sync_data().unwrap();
    SuperblockStore::open(device).unwrap().0
}

/// A device that can still be read but no longer written.
struct ReadOnly(FaultyMemDevice);

impl BlockDevice for ReadOnly {
    fn read_at(&self, offset: u64, buf: &mut [u8]) -> Result<(), StorageError> {
        self.0.read_at(offset, buf)
    }
    fn write_at(&mut self, _: u64, _: &[u8]) -> Result<(), StorageError> {
        Err(StorageError::Io(std::io::Error::other("read-only")))
    }
    fn sync_data(&mut self) -> Result<(), StorageError> {
        self.0.sync_data()
    }
    fn sync_parent_dir(&mut self) -> Result<(), StorageError> {
        self.0.sync_parent_dir()
    }
    fn len(&self) -> u64 {
        self.0.len()
    }
}

fn update(store: &mut Store, hint: Option<CommitHint>) {
    let next = store.current().next_update();
    store.commit_update_with_hint(next, hint).unwrap();
}

#[test]
fn hint_survives_reopen_and_later_updates() {
    let mut store = store();
    assert_eq!(store.commit_hint(), None);
    update(&mut store, Some(hint(32)));
    assert_eq!(open(&bytes(&store)).commit_hint(), Some(hint(32)));

    // Neither an update without a hint nor a late, lower one loses it.
    store.commit_update(store.current().next_update()).unwrap();
    update(&mut store, None);
    update(&mut store, Some(hint(20)));
    assert_eq!(open(&bytes(&store)).commit_hint(), Some(hint(32)));
    update(&mut store, Some(hint(33)));
    assert_eq!(open(&bytes(&store)).commit_hint(), Some(hint(33)));
}

#[test]
fn hint_from_a_newer_term_than_the_record_is_refused() {
    let mut store = store();
    let next = store.current().next_update();
    let early = CommitHint {
        learned_in_term: 5,
        ..hint(32)
    };
    assert!(store.commit_update_with_hint(next, Some(early)).is_err());
    assert_eq!(store.commit_hint(), None);
    // The refusal happens before any write, so the store stays usable.
    store.commit_update_with_hint(next, Some(hint(32))).unwrap();
}

/// 0.1.4 reads only the record and writes zeros after it.
#[test]
fn record_bytes_are_the_same_with_and_without_a_hint() {
    let (mut with, mut without) = (store(), store());
    update(&mut with, Some(hint(32)));
    update(&mut without, None);
    let (with, without) = (bytes(&with), bytes(&without));
    let mut downgraded = with.clone();
    for copy in 0..SUPERBLOCK_COPIES {
        let sector = copy * SECTOR_SIZE..(copy + 1) * SECTOR_SIZE;
        let record = copy * SECTOR_SIZE..copy * SECTOR_SIZE + SUPERBLOCK_RECORD_BYTES;
        assert_eq!(with[record.clone()], without[record.clone()]);
        assert!(without[record.end..sector.end].iter().all(|&b| b == 0));
        downgraded[record.end..sector.end].fill(0);
    }
    assert_eq!(open(&downgraded).commit_hint(), None);
}

#[test]
fn every_torn_update_opens_with_the_old_or_the_new_hint() {
    let mut store = store();
    update(&mut store, Some(hint(10)));
    let old = bytes(&store);
    update(&mut store, Some(hint(42)));
    let new = bytes(&store);
    for copies in 0..=SUPERBLOCK_COPIES {
        for torn_sectors in 0..8 {
            let done = (copies * SECTOR_SIZE + torn_sectors * 512).min(new.len());
            let raw = [&new[..done], &old[done..]].concat();
            let opened = open(&raw);
            let expected = if opened.current().sequence == store.current().sequence {
                42
            } else {
                10
            };
            assert_eq!(
                opened.commit_hint(),
                Some(hint(expected)),
                "{copies}+{torn_sectors}"
            );
            // Opening repaired the copies, so the answer is stable.
            assert_eq!(open(&bytes(&opened)).commit_hint(), opened.commit_hint());
        }
    }
}

#[test]
fn damaged_hints_are_ignored_and_repaired() {
    let mut store = store();
    update(&mut store, Some(hint(32)));
    let mut raw = bytes(&store);
    for copy in 0..SUPERBLOCK_COPIES - 1 {
        raw[copy * SECTOR_SIZE + SUPERBLOCK_RECORD_BYTES + 20] ^= 1;
    }
    let last = (SUPERBLOCK_COPIES - 1) * SECTOR_SIZE + SUPERBLOCK_RECORD_BYTES + 20;
    let (mut opened, plan) = SuperblockStore::open(open(&raw).device().clone()).unwrap();
    assert_eq!(opened.commit_hint(), Some(hint(32)));
    opened.repair(plan).unwrap();
    let mut repaired = bytes(&opened);
    repaired[last] ^= 1;
    assert_eq!(open(&repaired).commit_hint(), Some(hint(32)));
    raw[last] ^= 1;
    assert_eq!(open(&raw).commit_hint(), None);
}

/// Losing hints costs liveness at most, so it must never stop a store from opening.
#[test]
fn store_opens_without_writing_when_only_hints_are_damaged() {
    let mut store = store();
    update(&mut store, Some(hint(32)));
    let mut raw = bytes(&store);
    for copy in 0..3 {
        raw[copy * SECTOR_SIZE + SUPERBLOCK_RECORD_BYTES + 20] ^= 1;
    }
    let mut device = FaultyMemDevice::new(raw.len());
    device.write_at(0, &raw).unwrap();
    device.sync_data().unwrap();
    let opened = SuperblockStore::open(ReadOnly(device)).unwrap().0;
    assert_eq!(opened.current(), store.current());
    assert_eq!(opened.commit_hint(), Some(hint(32)));
}
