//! Field-element encodings shared by the host and the guest.

use primitives::field::{F192, g_pow};

/// A count as the guest carries it: in the exponent, `g^n`.
pub(super) fn count(n: usize) -> F192 {
    F192::from(g_pow(n))
}

/// A 16-byte native value as one cell, little-endian: a word whose top limb is zero.
pub(super) fn pack_16_bytes(bytes: &[u8]) -> F192 {
    let lane = |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
    F192::new(lane(0), lane(8), 0)
}

/// A LeanDA symbol as the guest reads it: a word whose top limb is zero.
pub(super) fn symbol(s: lean_da::Symbol) -> F192 {
    F192::new(s as u64, (s >> 64) as u64, 0)
}

/// The lanes of `bytes` padded as Keccak-256 pads them, little endian, then a zero lane: a cell from the last lane on
/// reads it as its high lane.
pub(super) fn padded_lanes(bytes: &[u8]) -> Vec<u64> {
    let padded: Vec<u8> = keccak256::pad(bytes).chain([0; 8]).collect();
    let lanes = padded.as_chunks::<8>().0.iter();
    lanes.map(|lane| u64::from_le_bytes(*lane)).collect()
}

/// A run of cells as the byte string the hash takes: each cell's two low limbs little-endian, which is the order the
/// VM's hash instruction reads a memory cell in. A cell's top limb is zero.
pub(super) fn cell_bytes(cells: impl IntoIterator<Item = F192>) -> Vec<u8> {
    cells
        .into_iter()
        .flat_map(|cell| {
            assert_eq!(cell.c2, 0, "a hashed cell's top limb is zero");
            [cell.c0, cell.c1]
        })
        .flat_map(u64::to_le_bytes)
        .collect()
}

/// Words as the bytes they fill, 24 each, three limbs little-endian, zero-padded to whole cells: how the statement
/// hashes its deferred words (`pack_pair` in the guest).
pub(super) fn word_bytes(words: impl IntoIterator<Item = F192>) -> Vec<u8> {
    let mut bytes: Vec<u8> = words
        .into_iter()
        .flat_map(F192::to_limbs)
        .flat_map(u64::to_le_bytes)
        .collect();
    bytes.resize(bytes.len().next_multiple_of(16), 0);
    bytes
}
