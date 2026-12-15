#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing
)]

use unanime_storage::{
    HEADER_SLOT_SIZE, SECTOR_SIZE, SuperblockRecord, WalHeaderSlot, decode_prepare_frame,
    encode_prepare_frame,
};

#[test]
fn fuzz_decode_prepare_frame() {
    bolero::check!().for_each(|bytes: &[u8]| {
        if let Some((entry, payload, seg_gen)) = decode_prepare_frame(bytes) {
            let reencoded = encode_prepare_frame(entry, &payload, seg_gen);
            let (e2, p2, g2) = decode_prepare_frame(&reencoded).unwrap();
            assert_eq!(e2, entry);
            assert_eq!(p2, payload);
            assert_eq!(g2, seg_gen);
        }
    });
}

#[test]
fn fuzz_decode_superblock_and_wal_header() {
    bolero::check!().for_each(|bytes: &[u8]| {
        let mut hdr = [0u8; HEADER_SLOT_SIZE];
        let hlen = bytes.len().min(HEADER_SLOT_SIZE);
        hdr[..hlen].copy_from_slice(&bytes[..hlen]);
        if let Some(slot) = WalHeaderSlot::decode(&hdr) {
            let reencoded = slot.encode();
            assert_eq!(WalHeaderSlot::decode(&reencoded), Some(slot));
        }

        let mut sec = [0u8; SECTOR_SIZE];
        let slen = bytes.len().min(SECTOR_SIZE);
        sec[..slen].copy_from_slice(&bytes[..slen]);
        if let Some((rec, copy)) = SuperblockRecord::decode_sector(&sec) {
            let mut resec = [0u8; SECTOR_SIZE];
            rec.encode_sector(copy, &mut resec);
            let (rec2, copy2) = SuperblockRecord::decode_sector(&resec).unwrap();
            assert_eq!(rec2, rec);
            assert_eq!(copy2, copy);
        }
    });
}
