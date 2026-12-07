//! The address and the hash functions of FIPS 205, on Keccak-256.
//!
//! `F`, `H` and `T_l` hash `pad32(PK.seed) | ADRS | M` truncated to `n = 18` bytes, with
//! FIPS 205's 32-byte address and 18-byte values zero-padded to 32 bytes (two 16-byte VM
//! cells).
//!
//! The secrets are SHAKE256, a function other than Keccak-256, of `PK.seed | ADRSc | SK.seed`,
//! one call per one-time key (`WOTS_PRF`) and per FORS tree (`FORS_PRF`); the key derivation's
//! call has type `KEYS`.

pub use keccak256::{ADRS_KEYS, ADRS_WOTS_PRF, Adrs as SecretAdrs, Hasher};

use crate::*;

pub type PkSeed = [u8; N];

/// FIPS 205's address: 32 bytes, eight big-endian words.
pub const ADRS_LEN: usize = 32;
/// The bytes before a payload: `pad32(PK.seed) | ADRS`.
pub const PREFIX_LEN: usize = PADDED_LEN + ADRS_LEN;

/// Zero-pad an 18-byte value to 32 bytes (two VM cells) for cell-aligned `Th` inputs.
pub fn pad32(value: &[u8; N]) -> [u8; PADDED_LEN] {
    let mut out = [0u8; PADDED_LEN];
    out[..N].copy_from_slice(value);
    out
}

// Address types (FIPS 205 §4.2), and WOTS+C's encoding, which FIPS 205 has none of.
pub const WOTS_HASH: u32 = 0;
pub const WOTS_PK: u32 = 1;
pub const TREE: u32 = 2;
pub const FORS_TREE: u32 = 3;
pub const FORS_ROOTS: u32 = 4;
pub const WOTS_ENC: u32 = 7;

/// Compressed address type for FORS leaf secrets in SHAKE256.
pub const ADRS_FORS_PRF: u8 = 6;

/// `b`: the height of the top tree a key keeps, all of it.
pub const KEPT_HEIGHT: u8 = LAYER_HEIGHTS[LAYERS - 1] as u8;

/// The key derivation's first `n` bytes: the scheme's name, zeros, then [`KEPT_HEIGHT`].
pub const KEYS_PREFIX: [u8; N] = {
    let mut out = [0; N];
    let mut k = 0;
    while k < SEED_TAG.len() {
        out[k] = SEED_TAG[k];
        k += 1;
    }
    out[N - 1] = KEPT_HEIGHT;
    out
};

/// `ADRS`: the layer address (bytes 0..4), the tree address (4..16), the type
/// (16..20), then three words whose meaning the type gives: the key pair
/// address, the chain address or tree height, and the hash address or tree
/// index.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Adrs([u8; ADRS_LEN]);

impl Adrs {
    /// The address of tree `tree` of hypertree layer `layer`, type `WOTS_HASH`.
    pub fn new(layer: u32, tree: u64) -> Self {
        let mut out = [0; ADRS_LEN];
        out[..4].copy_from_slice(&layer.to_be_bytes());
        out[8..16].copy_from_slice(&tree.to_be_bytes());
        Self(out)
    }

    fn word(mut self, at: usize, value: u32) -> Self {
        self.0[at..at + 4].copy_from_slice(&value.to_be_bytes());
        self
    }

    /// `setTypeAndClear`: type `t`, the last three words zero.
    pub fn with_type(mut self, t: u32) -> Self {
        self.0[20..].fill(0);
        self.word(16, t)
    }

    pub fn with_key_pair(self, i: u32) -> Self {
        self.word(20, i)
    }

    pub fn with_chain(self, i: u32) -> Self {
        self.word(24, i)
    }

    pub fn with_tree_height(self, z: u32) -> Self {
        self.word(24, z)
    }

    pub fn with_hash(self, j: u32) -> Self {
        self.word(28, j)
    }

    pub fn with_tree_index(self, j: u32) -> Self {
        self.word(28, j)
    }

    pub fn as_bytes(&self) -> &[u8; ADRS_LEN] {
        &self.0
    }
}

/// A hasher that has absorbed `pad32(PK.seed) | ADRS`.
pub fn hasher(pk_seed: &PkSeed, adrs: &Adrs) -> Hasher {
    keccak256::prefixed_hasher(&pad32(pk_seed), adrs.as_bytes())
}

/// `F`, `H` and `T_l`: `Trunc_n(H(pad32(PK.seed) | ADRS | M))`.
pub fn th(pk_seed: &PkSeed, adrs: &Adrs, m: &[u8]) -> Digest {
    keccak256::truncate(hasher(pk_seed, adrs).update(m).finalize())
}

/// [`th`] over a single cell-padded digest: a chain step or a FORS leaf.
pub fn th_digest(pk_seed: &PkSeed, adrs: &Adrs, value: &Digest) -> Digest {
    th(pk_seed, adrs, &pad32(value))
}

/// [`th`] over a concatenation of cell-padded values: a node, a one-time key or a FORS key.
pub fn th_digests(pk_seed: &PkSeed, adrs: &Adrs, values: &[Digest]) -> Digest {
    let mut h = hasher(pk_seed, adrs);
    for value in values {
        h.update(&pad32(value));
    }
    keccak256::truncate(h.finalize())
}

/// One SHAKE256 call on `PK.seed | ADRSc | SK.seed`, read to `out`.
pub(crate) fn secrets(pk_seed: &PkSeed, sk_seed: &SecretKey, a: &SecretAdrs, out: &mut [Digest]) {
    keccak256::shake256(&[pk_seed, a, sk_seed], out.as_flattened_mut());
}

/// The signed context.
pub const CONTEXT: [u8; 40] = *b"leanSPHINCS:n18:h8.8.10:k28a10:w4v72T142";
/// FIPS 205's pure framing, `0 | len(CONTEXT) | CONTEXT`.
pub const FRAME: [u8; CONTEXT.len() + 2] = keccak256::frame(&CONTEXT);

/// `PRF_msg(SK.prf, opt_rand, M) = Trunc_n(Keccak-256(SK.prf | opt_rand | FRAME | M))`, 128 bytes.
pub fn prf_msg(sk_prf: &[u8; 32], opt_rand: &[u8; N], m: &Message) -> Digest {
    keccak256::truncate(
        Hasher::new()
            .update(sk_prf)
            .update(opt_rand)
            .update(&FRAME)
            .update(m)
            .finalize(),
    )
}
const _: () = assert!(SEED_TAG.len() < N - 1 && 32 + N + FRAME.len() + MESSAGE_LEN == 128);

/// Bytes of the cell-aligned message digest input `X`: 6 cells plus `FRAME`.
pub const DIGEST_INPUT_LEN: usize = 6 * 16 + FRAME.len();
const _: () = assert!(DIGEST_INPUT_LEN == 138);

/// The cell-aligned message digest input `X`:
/// - bytes `0..16`: `R[0..16]`
/// - bytes `16..32`: `PK.seed[0..16]`
/// - bytes `32..48`: `PK.root[0..16]`
/// - bytes `48..64`: `PK.seed[16..18] | PK.root[16..18] | M[32..36] | R[16..18] | 0^6`
/// - bytes `64..96`: `M[0..32]`
/// - bytes `96..138`: `FRAME`
pub fn digest_input(r: &Digest, pk_seed: &PkSeed, pk_root: &Digest, m: &Message) -> [u8; DIGEST_INPUT_LEN] {
    let mut out = [0u8; DIGEST_INPUT_LEN];
    out[0..16].copy_from_slice(&r[..16]);
    out[16..32].copy_from_slice(&pk_seed[..16]);
    out[32..48].copy_from_slice(&pk_root[..16]);
    out[48..50].copy_from_slice(&pk_seed[16..18]);
    out[50..52].copy_from_slice(&pk_root[16..18]);
    out[52..56].copy_from_slice(&m[32..36]);
    out[56..58].copy_from_slice(&r[16..18]);
    out[64..80].copy_from_slice(&m[0..16]);
    out[80..96].copy_from_slice(&m[16..32]);
    out[96..138].copy_from_slice(&FRAME);
    out
}

/// `H_msg(R, PK.seed, PK.root, M)`: `Keccak-256(X) | Keccak-256(X | 0x01)`, whole, of which the
/// first [`DIGEST_BYTES`] are `H_msg`.
pub fn h_msg(r: &Digest, pk_seed: &PkSeed, pk_root: &Digest, m: &Message) -> [u8; 32 * DIGEST_CALLS] {
    let x = digest_input(r, pk_seed, pk_root, m);
    let mut hasher = Hasher::new();
    hasher.update(&x);
    let mut out = [0; 32 * DIGEST_CALLS];
    out[..32].copy_from_slice(&hasher.finalize());
    out[32..].copy_from_slice(&hasher.update(&[1]).finalize());
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn address_layout() {
        let adrs = Adrs::new(2, 0x0102_0304_0506)
            .with_type(FORS_TREE)
            .with_key_pair(0x0708_090a)
            .with_tree_height(0x0b0c_0d0e)
            .with_tree_index(0x0f10_1112);
        let bytes: Vec<u8> = [
            [0, 0, 0, 2],
            [0, 0, 0, 0],
            [0, 0, 1, 2],
            [3, 4, 5, 6],
            [0, 0, 0, 3],
            [7, 8, 9, 10],
            [11, 12, 13, 14],
            [15, 16, 17, 18],
        ]
        .concat();
        assert_eq!(adrs.as_bytes()[..], bytes[..]);
        assert_eq!(adrs.with_type(WOTS_PK).as_bytes()[20..], [0; 12]);
    }
}
