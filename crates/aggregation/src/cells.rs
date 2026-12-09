//! Field-element encodings shared by the host and the guest.

use primitives::field::{F128, g_pow};

/// A count as the guest carries it: in the exponent, `g^n`.
pub(super) fn count(n: usize) -> F128 {
    F128::from(g_pow(n))
}

/// A 16-byte native value as one cell, little-endian.
pub(super) fn pack_16_bytes(bytes: &[u8]) -> F128 {
    u128::from_le_bytes(bytes[..16].try_into().unwrap()).into()
}

/// The lanes of `bytes` padded as Keccak-256 pads them, little endian, then a zero lane: a cell from the last lane on
/// reads it as its high lane.
pub(super) fn padded_lanes(bytes: &[u8]) -> Vec<u64> {
    let len = keccak256::permutations(bytes.len()) * keccak256::RATE;
    let mut padded = bytes.to_vec();
    padded.resize(len + 8, 0);
    padded[bytes.len()] ^= keccak256::PAD_FIRST;
    padded[len - 1] ^= keccak256::PAD_LAST;
    let lanes = padded.as_chunks::<8>().0.iter();
    lanes.map(|lane| u64::from_le_bytes(*lane)).collect()
}

/// A run of cells as the byte string the hash takes: each cell little-endian,
/// which is the order the VM's hash instruction reads a memory cell in.
pub(super) fn cell_bytes(cells: impl IntoIterator<Item = F128>) -> Vec<u8> {
    cells
        .into_iter()
        .flat_map(|cell| u128::from(cell).to_le_bytes())
        .collect()
}
