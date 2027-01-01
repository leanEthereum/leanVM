//! LeanDA's membership challenge, which the statement of an aggregate binds with its root.
//!
//! A blob row is a codeword iff it is orthogonal to `L(X) = prod_j (1 + z^(2^j) * Vhat_j(X))`, `Vhat_j` the
//! normalized subspace polynomial of degree `2^j` (doc/leanvm annex B). The guest builds `L` from `z`; the verifier
//! derives `z` from the root here, outside the SNARK.

use crate::field::E;
use crate::hash::keccak_hash;
use crate::transcript::Sponge;

const LABEL: &[u8] = b"leanDA/rs-membership/v1";

/// `log2(k)`, `k` the blob's symbols.
pub const LOG_BLOB_SYMBOLS: usize = 13;

/// The bytes of a root: a SHAKE256-320 digest.
pub const ROOT_BYTES: usize = 40;

/// `z`: the VM's transcript seeded with the label's hash as its IV and the root's hash as its public input, squeezed
/// once. A non-codeword passes for at most `k - 1` values of `z`, out of `2^192`.
pub fn membership_challenge(root: &[u8; ROOT_BYTES]) -> E {
    Sponge::new(keccak_hash(LABEL), keccak_hash(root)).sample()
}

/// What the statement of an aggregate carries for its DA root: Keccak-256 of `root ‖ z`, `z` as its three
/// little-endian limbs and 8 zero bytes, or zeros without a root.
pub fn digest(root: Option<[u8; ROOT_BYTES]>) -> [u8; 32] {
    root.map_or([0; 32], |root| {
        let z = membership_challenge(&root);
        keccak_hash(&[&root[..], [z.c0, z.c1, z.c2, 0].map(u64::to_le_bytes).as_flattened()].concat()).0
    })
}
