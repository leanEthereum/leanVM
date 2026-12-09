//! The tweakable hash `Th(P, A, x) = Truncate_n(H(P | A | x))`, `H` Keccak-256 ([`keccak256::hash`]), `A` FIPS 205's
//! 22-byte compressed address and `x` the values concatenated, no padding: value `k` of `x` starts at byte `40 + n k`.

use core::ops::RangeInclusive;

use keccak256::Hasher;

use crate::*;

/// `n`: hash value and Merkle node length, in bytes.
pub const N: usize = 18;
pub type Digest = [u8; N];

pub const PUBLIC_PARAM_LEN: usize = N;
pub type PublicParam = [u8; PUBLIC_PARAM_LEN];

/// Bytes of a compressed address `ADRSc`.
pub const ADRS_LEN: usize = 22;
pub type Adrs = [u8; ADRS_LEN];
/// Bytes of `P | A`, where the values start.
pub const PREFIX_LEN: usize = PUBLIC_PARAM_LEN + ADRS_LEN;

// Address types, FIPS 205's numbering.
pub const ADRS_CHAIN: u8 = 0;
pub const ADRS_WOTS_PK: u8 = 1;
pub const ADRS_TREE: u8 = 2;
/// A chain's secret start.
pub const ADRS_WOTS_PRF: u8 = 5;
/// A pruned key's surrogate nodes: the specification's key, over every leaf, has none.
pub const ADRS_SURROGATE: u8 = 8;
/// The public parameter (`word2 = 0`) and a signature's first randomizer (`word2 = 1`).
pub const ADRS_KEYS: u8 = 9;

/// `ADRSc = layer (1) | tree (8) | type (1) | keypair (4) | word2 (4) | word3 (4)`, big endian, at layer 0 and tree 0.
pub fn adrs(typ: u8, keypair: u32, word2: u32, word3: u32) -> Adrs {
    let mut out = [0; ADRS_LEN];
    out[9] = typ;
    out[10..14].copy_from_slice(&keypair.to_be_bytes());
    out[14..18].copy_from_slice(&word2.to_be_bytes());
    out[18..22].copy_from_slice(&word3.to_be_bytes());
    out
}

/// Permutations Keccak-256 spends on `Th` of a `payload`-byte `x`.
pub const fn blocks(payload: usize) -> usize {
    keccak256::permutations(PREFIX_LEN + payload)
}

/// A hasher that has absorbed `P | A`.
pub fn hasher(pp: &PublicParam, a: &Adrs) -> Hasher {
    keccak256::prefixed_hasher(pp, a)
}

/// `Th` over a byte payload.
pub fn th(pp: &PublicParam, a: &Adrs, payload: &[u8]) -> Digest {
    keccak256::truncate(hasher(pp, a).update(payload).finalize())
}

/// `Th` over `K` values, concatenated.
pub fn th_digests<const K: usize>(pp: &PublicParam, a: &Adrs, values: &[Digest; K]) -> Digest {
    th(pp, a, values.as_flattened())
}

/// [`th`] of many inputs at once, through the batched hash, each payload `K` fields of `L` bytes: in order.
#[cfg(feature = "std")]
pub(crate) fn th_many<const L: usize, const K: usize>(
    pp: &PublicParam,
    inputs: impl ExactSizeIterator<Item = (Adrs, [[u8; L]; K])>,
) -> Vec<Digest> {
    let len = PREFIX_LEN + K * L;
    let mut data = Vec::with_capacity(inputs.len() * len);
    for (a, values) in inputs {
        data.extend_from_slice(pp);
        data.extend_from_slice(&a);
        data.extend_from_slice(values.as_flattened());
    }
    let mut out = vec![[0; keccak256::OUT_LEN]; data.len() / len];
    keccak256::hash_many(&data, len, out.as_flattened_mut());
    out.into_iter().map(keccak256::truncate).collect()
}

/// The seed the scheme derives every secret from, [`scheme_seed`] of a key's seed:
/// its own type, so that a key's seed cannot stand in for it.
#[derive(Clone, Copy)]
pub struct SchemeSeed(pub(crate) [u8; 32]);

impl SchemeSeed {
    pub fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// The seed the scheme derives from: the hash of `SEED_TAG` then the key's seed,
/// so no other scheme derives from the same bytes.
pub fn scheme_seed(seed: &SecretKey) -> SchemeSeed {
    SchemeSeed(Hasher::new().update(SEED_TAG).update(seed).finalize())
}

/// The public parameter of the key of `seed` over `leaves`, `Th(0, ADRSc(KEYS, 0, 0, 0), S | LE_32(first) |
/// LE_32(last))`: keys of one seed over different ranges share no input of `Th`, unless their public parameters collide.
pub fn public_param(seed: &SchemeSeed, leaves: &RangeInclusive<LeafIndex>) -> PublicParam {
    keccak256::truncate(
        hasher(&[0; PUBLIC_PARAM_LEN], &adrs(ADRS_KEYS, 0, 0, 0))
            .update(seed.as_bytes())
            .update(&leaves.start().to_le_bytes())
            .update(&leaves.end().to_le_bytes())
            .finalize(),
    )
}
