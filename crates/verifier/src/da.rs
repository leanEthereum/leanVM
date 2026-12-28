//! LeanDA's membership challenge, which the statement of an aggregate binds with its root.
//!
//! A blob row is a codeword iff it is orthogonal to `L(X) = prod_j (1 + z^(2^j) * Vhat_j(X))`, `Vhat_j` the
//! normalized subspace polynomial of degree `2^j` (doc/leanvm annex D). The guest builds `L` from `z`; the verifier
//! derives `z` from the root here, outside the SNARK.

use crate::field::E;
use crate::hash::{Digest, keccak_hash};
use crate::merkle::hash_pair;
use crate::transcript::Sponge;

const LABEL: &[u8] = b"leanDA/rs-membership/v1";

/// `log2(k)`, `k` the blob's symbols.
pub const LOG_BLOB_SYMBOLS: usize = 13;

/// `z`: the VM's transcript seeded with the label's hash as its IV and the root as its public input, squeezed once. A
/// non-codeword passes for at most `k - 1` values of `z`, out of `2^192`.
pub fn membership_challenge(root: &[u8; 32]) -> E {
    Sponge::new(keccak_hash(LABEL), Digest(*root)).sample()
}

/// What the statement of an aggregate carries for its DA root: `H(root ‖ z)`, `z` as its three little-endian limbs
/// and 8 zero bytes, or zeros without a root.
pub fn digest(root: Option<[u8; 32]>) -> [u8; 32] {
    root.map_or([0; 32], |root| {
        let z = membership_challenge(&root);
        hash_pair(&root, [z.c0, z.c1, z.c2, 0].map(u64::to_le_bytes).as_flattened()).0
    })
}
