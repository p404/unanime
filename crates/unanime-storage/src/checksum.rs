//! Zero-dependency Castagnoli CRC32C and 128-bit payload digest primitives.
//!
//! Verified against RFC 3720 (`crc32c(b"123456789") == 0xe3069283`).

/// Castagnoli CRC32C reflected polynomial (`0x82F63B78`).
const CRC32C_POLY: u32 = 0x82F6_3B78;

/// Compile-time generated 256-entry Castagnoli CRC32C lookup table.
#[allow(clippy::indexing_slicing)]
const CRC32C_TABLE: [u32; 256] = {
    let mut table = [0u32; 256];
    let mut i = 0usize;
    while i < 256 {
        let mut crc = i as u32;
        let mut bit = 0;
        while bit < 8 {
            if (crc & 1) != 0 {
                crc = (crc >> 1) ^ CRC32C_POLY;
            } else {
                crc >>= 1;
            }
            bit += 1;
        }
        table[i] = crc;
        i += 1;
    }
    table
};

/// Computes incremental Castagnoli CRC32C starting from `seed` (`0` for fresh buffer).
#[inline]
pub fn crc32c_update(seed: u32, data: &[u8]) -> u32 {
    let mut crc = !seed;
    for &b in data {
        let idx = ((crc ^ (b as u32)) & 0xFF) as usize;
        // `idx` is masked to `0..=255`, strictly within `CRC32C_TABLE` (len 256).
        let entry = CRC32C_TABLE.get(idx).copied().unwrap_or(0);
        crc = (crc >> 8) ^ entry;
    }
    !crc
}

/// Computes Castagnoli CRC32C over `data`.
#[inline]
pub fn crc32c(data: &[u8]) -> u32 {
    crc32c_update(0, data)
}

/// Computes a deterministic 128-bit digest over arbitrary payload bytes (2-lane ARX mixer).
pub fn payload_digest_128(data: &[u8]) -> u128 {
    let mut h0: u64 = 0x9E37_79B9_7F4A_7C15 ^ (data.len() as u64);
    let mut h1: u64 = 0xBF58_476D_1CE4_E5B9 ^ ((data.len() as u64).rotate_left(17));

    let (chunks, rem) = data.as_chunks::<8>();
    for &word in chunks {
        let v = u64::from_le_bytes(word);
        h0 = mix64(h0 ^ v);
        h1 = mix64(h1.wrapping_add(v ^ h0.rotate_left(23)));
    }
    if !rem.is_empty() {
        let mut tail = [0u8; 8];
        for (dst, &src) in tail.iter_mut().zip(rem.iter()) {
            *dst = src;
        }
        let v = u64::from_le_bytes(tail);
        h0 = mix64(h0 ^ v ^ (rem.len() as u64));
        h1 = mix64(h1.wrapping_add(v ^ 0x94D0_49BB_1331_11EB));
    }

    let f0 = mix64(h0 ^ h1.rotate_right(31));
    let f1 = mix64(h1 ^ f0.rotate_left(29));
    ((f0 as u128) << 64) | (f1 as u128)
}

#[inline]
const fn mix64(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}
