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

/// Up to eight bytes, little-endian, as a cell's low limb.
pub(super) fn low_limb(bytes: &[u8]) -> F192 {
    let mut limb = [0; 8];
    limb[..bytes.len()].copy_from_slice(bytes);
    F192::new(u64::from_le_bytes(limb), 0, 0)
}

/// At most 24 bytes as the word that holds them, little-endian, eight bytes a limb, zero past them: how a `KECCAK` reads
/// a message word of that many bytes. A 20-byte hash value is one such word.
pub(super) fn bytes_word(bytes: &[u8]) -> F192 {
    let mut limbs = [0; 24];
    limbs[..bytes.len()].copy_from_slice(bytes);
    let limb = |k: usize| u64::from_le_bytes(limbs[8 * k..8 * k + 8].try_into().unwrap());
    F192::new(limb(0), limb(1), limb(2))
}

/// A Merkle leaf as the guest's cells, two words each: two K lanes at level 0, the last cell one lane if their count is
/// odd, and two thirds of an E lane deeper.
pub(super) fn leaf_cells(leaf: &[verifier::K]) -> Vec<F192> {
    leaf.chunks(2)
        .map(|cell| F192::new(cell[0].0, cell.get(1).map_or(0, |word| word.0), 0))
        .collect()
}

/// A SHAKE256-320 digest as the guest holds it, its five words in the odd layout: `(0, d0) (d1, d2) (d3, d4)`.
pub(super) fn node_cells([d0, d1, d2, d3, d4]: [u64; 5]) -> [F192; 3] {
    [F192::new(0, d0, 0), F192::new(d1, d2, 0), F192::new(d3, d4, 0)]
}

/// A LeanDA symbol as the guest reads it: a word whose top limb is zero.
pub(super) fn symbol(s: lean_da::Symbol) -> F192 {
    F192::new(s as u64, (s >> 64) as u64, 0)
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
