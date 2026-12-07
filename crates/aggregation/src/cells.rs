//! Field-element encodings shared by the host and the guest.

use primitives::field::{F128, g_pow};

/// A count as the guest carries it: in the exponent, `g^n`.
pub(super) fn count(n: usize) -> F128 {
    F128::from(g_pow(n))
}

/// Bytes, each in the exponent: how the guest bounds a value it rebuilds
/// (`sp_from_bytes`).
pub(super) fn exponent_bytes(bytes: &[u8]) -> Vec<F128> {
    bytes.iter().map(|&b| count(b.into())).collect()
}

/// A 16-byte native value as one cell, little-endian.
pub(super) fn pack_16_bytes(bytes: &[u8]) -> F128 {
    u128::from_le_bytes(bytes[..16].try_into().unwrap()).into()
}

/// Both schemes' hash value length, the guest's `VALUE_BYTES`.
pub(super) const VALUE_BYTES: usize = lean_xmss::internals::N;
const _: () = assert!(VALUE_BYTES == lean_sphincs::internals::N && VALUE_BYTES > 16 && VALUE_BYTES <= 18);

/// A hash value as two cells: its first 16 bytes, then a cell of its last two and zeros. How a claim holds its
/// pubkey's values, and a hinted value enters the guest's place mode.
pub(super) fn value_cells(value: &[u8; VALUE_BYTES]) -> Vec<F128> {
    let mut tail = [0; 16];
    tail[..VALUE_BYTES - 16].copy_from_slice(&value[16..]);
    vec![pack_16_bytes(value), pack_16_bytes(&tail)]
}

/// A run of cells as the byte string the hash takes: each cell little-endian,
/// which is the order the VM's hash instruction reads a memory cell in.
pub(super) fn cell_bytes(cells: impl IntoIterator<Item = F128>) -> Vec<u8> {
    cells
        .into_iter()
        .flat_map(|cell| u128::from(cell).to_le_bytes())
        .collect()
}
