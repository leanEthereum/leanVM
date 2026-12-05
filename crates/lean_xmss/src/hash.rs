//! The tweakable hash `Th(P, A, M) = Truncate_n(H(pad32(P) | A | M))`, `H` the leanVM hash
//! ([`keccak256::hash`], Keccak-256), its address and the address types.
//!
//! Every 20-byte value (`P`, digests, randomizer) is zero-padded to 32 bytes (two 16-byte VM
//! cells), and the address `A` is 16 bytes (one cell), so `pad32(P) | A` is 48 bytes and every
//! element in a hash input lies on a cell boundary. A chain step's address leaves out the chain
//! index, which follows the padded value as a 16-byte little-endian integer (`wots::chain`), so
//! a key's chains share their step addresses.
//!
//! An address's `lo` is the leaf index, or a node's index `leaf_index >> level`, its
//! level then in `hi`.

use core::ops::RangeInclusive;

use keccak256::Hasher;

use crate::*;

/// `n`: hash value and Merkle node length, in bytes (160 bits).
pub const N: usize = 20;
pub type Digest = [u8; N];
/// Byte width of a 20-byte value zero-padded to two 16-byte VM cells inside `Th`.
pub const PADDED_LEN: usize = 32;

pub const PUBLIC_PARAM_LEN: usize = 20;
pub type PublicParam = [u8; PUBLIC_PARAM_LEN];

pub const ADDRESS_LEN: usize = 16;

/// Zero-pad a 20-byte value to 32 bytes (two VM cells) for cell-aligned `Th` inputs.
pub fn pad32(value: &[u8; N]) -> [u8; PADDED_LEN] {
    let mut out = [0u8; PADDED_LEN];
    out[..N].copy_from_slice(value);
    out
}

// Hash types (the low five bits of the address's byte 7).
pub(crate) const TWEAK_PRF: u8 = 0;
pub const TWEAK_CHAIN: u8 = 1;
pub const TWEAK_LEAF: u8 = 2;
pub const TWEAK_NODE: u8 = 3;
pub(crate) const TWEAK_PARAMETER: u8 = 5;
/// A pruned key's surrogate nodes: the specification's key, over every leaf, has none.
pub(crate) const TWEAK_SURROGATE: u8 = 6;
pub(crate) const TWEAK_RANDOMIZER: u8 = 7;
pub const TWEAK_MSG: u8 = 12;

/// The address of a hash call: its type, a chain step, and two fields, `hi < 2^24`
/// and `lo`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Tweak {
    t: u8,
    step: u8,
    hi: u32,
    lo: u32,
}

pub fn tweak(t: u8, hi: u32, lo: u32) -> Tweak {
    debug_assert!(t < 32 && hi < 1 << 24);
    Tweak { t, step: 0, hi, lo }
}

impl Tweak {
    /// The same address at chain step `step < 8`.
    pub fn step(self, step: usize) -> Self {
        debug_assert!(step < 8);
        Self {
            step: step as u8,
            ..self
        }
    }
}

/// The 16 bytes that follow `pad32(P)` in a hash input: `[lo:4 | hi:3 | t + 32 step:1 | zero:8]`,
/// the fields little endian.
pub fn address(tw: &Tweak) -> [u8; ADDRESS_LEN] {
    let mut out = [0u8; ADDRESS_LEN];
    out[..4].copy_from_slice(&tw.lo.to_le_bytes());
    out[4..7].copy_from_slice(&tw.hi.to_le_bytes()[..3]);
    out[7] = tw.t | tw.step << 5;
    out
}

/// Permutations the leanVM hash spends on a hash input whose payload is
/// `payload` bytes: one per 136-byte block, the last holding the padding.
pub const fn blocks(payload: usize) -> usize {
    keccak256::permutations(PADDED_LEN + ADDRESS_LEN + payload)
}

/// A hasher that has absorbed `pad32(P) | A`.
pub fn hasher(pp: &PublicParam, tw: &Tweak) -> Hasher {
    keccak256::prefixed_hasher(&pad32(pp), &address(tw))
}

/// `Th` over a byte payload.
pub fn th(pp: &PublicParam, tw: &Tweak, payload: &[u8]) -> Digest {
    keccak256::truncate(hasher(pp, tw).update(payload).finalize())
}

/// `Th` over a concatenation of cell-padded digests: a Merkle node or a leaf.
pub(crate) fn th_digests(pp: &PublicParam, tw: &Tweak, values: &[Digest]) -> Digest {
    let mut h = hasher(pp, tw);
    for value in values {
        h.update(&pad32(value));
    }
    keccak256::truncate(h.finalize())
}

/// `Th` over many equal-sized byte payloads at once, through the batched hash.
#[cfg(feature = "std")]
pub(crate) fn th_bytes_many<const P: usize>(
    pp: &PublicParam,
    inputs: impl ExactSizeIterator<Item = (Tweak, [u8; P])>,
) -> Vec<Digest> {
    let pp32 = pad32(pp);
    let len = PADDED_LEN + ADDRESS_LEN + P;
    let mut data = Vec::with_capacity(inputs.len() * len);
    for (tw, payload) in inputs {
        data.extend_from_slice(&pp32);
        data.extend_from_slice(&address(&tw));
        data.extend_from_slice(&payload);
    }
    let mut out = vec![[0; keccak256::OUT_LEN]; data.len() / len];
    keccak256::hash_many(&data, len, out.as_flattened_mut());
    out.iter().map(|h| keccak256::truncate(*h)).collect()
}

/// `Th` over many equal-sized cell-padded digest arrays at once, through the batched hash.
#[cfg(feature = "std")]
pub(crate) fn th_digests_many<const K: usize>(
    pp: &PublicParam,
    inputs: impl ExactSizeIterator<Item = (Tweak, [Digest; K])>,
) -> Vec<Digest> {
    let pp32 = pad32(pp);
    let len = PADDED_LEN + ADDRESS_LEN + K * PADDED_LEN;
    let mut data = Vec::with_capacity(inputs.len() * len);
    for (tw, payload) in inputs {
        data.extend_from_slice(&pp32);
        data.extend_from_slice(&address(&tw));
        for digest in &payload {
            data.extend_from_slice(&pad32(digest));
        }
    }
    let mut out = vec![[0; keccak256::OUT_LEN]; data.len() / len];
    keccak256::hash_many(&data, len, out.as_flattened_mut());
    out.iter().map(|h| keccak256::truncate(*h)).collect()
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

/// The public parameter of the key of `seed` over `leaves`, `Th(0, A, S | LE_32(first) | LE_32(last))`:
/// keys of one seed over different ranges share no input of `Th`, unless their public parameters collide.
pub fn public_param(seed: &SchemeSeed, leaves: &RangeInclusive<LeafIndex>) -> PublicParam {
    keccak256::truncate(
        hasher(&[0; PUBLIC_PARAM_LEN], &tweak(TWEAK_PARAMETER, 0, 0))
            .update(seed.as_bytes())
            .update(&leaves.start().to_le_bytes())
            .update(&leaves.end().to_le_bytes())
            .finalize(),
    )
}
