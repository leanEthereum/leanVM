//! The tweakable hash `Th(P, A, M) = Truncate_n(H(P | A | M))`, `H` the leanVM hash
//! ([`keccak256::hash`], Keccak-256), its address and the address types. `P | A` is 32 bytes,
//! and every `n`-byte value in `M` sits in a 32-byte slot ([`slot`]): its bytes, then zeros.
//!
//! An address's `lo` is the leaf index, or for a node at `level` its index above the
//! [`NODE_WINDOW`]-level window it is in, the level then in `hi` and the index's bits inside the
//! window in `sub`. A secret's and a chain step's `hi` is the chain index. The address's first
//! 6 bytes hold `lo` alone: they and `P`'s last two bytes are one cell per signature or window, the
//! other 8 bytes a constant of the hash.

use core::ops::RangeInclusive;

use keccak256::Hasher;

use crate::*;

/// `n`: hash value and Merkle node length, in bytes.
pub const N: usize = 18;
pub type Digest = [u8; N];

pub const PUBLIC_PARAM_LEN: usize = N;
pub type PublicParam = [u8; PUBLIC_PARAM_LEN];

pub const ADDRESS_LEN: usize = 14;
/// Bytes of a value's slot in a hash input: the value, then zeros.
pub const SLOT_LEN: usize = 32;
const _: () = assert!(PUBLIC_PARAM_LEN + ADDRESS_LEN == SLOT_LEN && N <= SLOT_LEN);

// Hash types (the low five bits of the address's byte 10).
pub const TWEAK_PRF: u8 = 0;
pub const TWEAK_CHAIN: u8 = 1;
pub const TWEAK_LEAF: u8 = 2;
pub const TWEAK_NODE: u8 = 3;
pub const TWEAK_PARAMETER: u8 = 5;
/// A pruned key's surrogate nodes: the specification's key, over every leaf, has none.
pub const TWEAK_SURROGATE: u8 = 6;
pub const TWEAK_RANDOMIZER: u8 = 7;
pub const TWEAK_MSG: u8 = 12;

/// Levels a node's address splits its index at: the bits of the index inside the window are a constant of the
/// verifier's code, those above it one cell per window.
pub const NODE_WINDOW: usize = 8;

/// The address of a hash call: its type, a chain step, and three fields, `hi < 2^24`,
/// `sub < 2^8` and `lo`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Tweak {
    t: u8,
    step: u8,
    hi: u32,
    sub: u8,
    lo: u32,
}

pub fn tweak(t: u8, hi: u32, lo: u32) -> Tweak {
    debug_assert!(t < 32 && hi < 1 << 24);
    Tweak {
        t,
        step: 0,
        hi,
        sub: 0,
        lo,
    }
}

/// The address of node `j` at `level >= 1` of type `t`: `lo` the index above the window `level` is in, `sub` its bits
/// below, `level` in `hi`. Injective in `j` for a level, as `level` fixes the split.
pub fn node_tweak(t: u8, level: usize, j: u32) -> Tweak {
    let shift = NODE_WINDOW * level.div_ceil(NODE_WINDOW) - level;
    Tweak {
        t,
        step: 0,
        hi: level as u32,
        sub: (j & ((1 << shift) - 1)) as u8,
        lo: j >> shift,
    }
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

/// The 14 bytes that follow `P` in a hash input: `[lo:4 | zero:2 | hi:3 | sub:1 | t + 32 step:1 | zero:3]`, the
/// fields little endian.
pub fn address(tw: &Tweak) -> [u8; ADDRESS_LEN] {
    let mut out = [0u8; ADDRESS_LEN];
    out[..4].copy_from_slice(&tw.lo.to_le_bytes());
    out[6..9].copy_from_slice(&tw.hi.to_le_bytes()[..3]);
    out[9] = tw.sub;
    out[10] = tw.t | tw.step << 5;
    out
}

/// A value's slot in a hash input: its `n` bytes, then zeros to [`SLOT_LEN`].
pub fn slot(value: &Digest) -> [u8; SLOT_LEN] {
    let mut out = [0; SLOT_LEN];
    out[..N].copy_from_slice(value);
    out
}

/// Values in their slots, concatenated.
pub fn slots<const K: usize>(values: &[Digest; K]) -> [[u8; SLOT_LEN]; K] {
    values.each_ref().map(slot)
}

/// Permutations the leanVM hash spends on a hash input whose payload is
/// `payload` bytes: one per 136-byte block, the last holding the padding.
pub const fn blocks(payload: usize) -> usize {
    keccak256::permutations(PUBLIC_PARAM_LEN + ADDRESS_LEN + payload)
}

/// A hasher that has absorbed `P | A`.
pub fn hasher(pp: &PublicParam, tw: &Tweak) -> Hasher {
    keccak256::prefixed_hasher(pp, &address(tw))
}

/// `Th` over a byte payload.
pub fn th(pp: &PublicParam, tw: &Tweak, payload: &[u8]) -> Digest {
    keccak256::truncate(hasher(pp, tw).update(payload).finalize())
}

/// `Th` over a concatenation of values, each in its slot: a Merkle node or a leaf.
pub(crate) fn th_digests<const K: usize>(pp: &PublicParam, tw: &Tweak, values: &[Digest; K]) -> Digest {
    th(pp, tw, slots(values).as_flattened())
}

/// [`th`] of many inputs at once, through the batched hash, each payload `K` fields of `L` bytes: in order.
#[cfg(feature = "std")]
pub(crate) fn th_many<const L: usize, const K: usize>(
    pp: &PublicParam,
    inputs: impl ExactSizeIterator<Item = (Tweak, [[u8; L]; K])>,
) -> Vec<Digest> {
    let len = PUBLIC_PARAM_LEN + ADDRESS_LEN + K * L;
    let mut data = Vec::with_capacity(inputs.len() * len);
    for (tw, payload) in inputs {
        data.extend_from_slice(pp);
        data.extend_from_slice(&address(&tw));
        data.extend_from_slice(payload.as_flattened());
    }
    let mut out = vec![[0; keccak256::OUT_LEN]; data.len() / len];
    keccak256::hash_many(&data, len, out.as_flattened_mut());
    out.into_iter().map(keccak256::truncate).collect()
}

/// [`th_digests`] of many inputs at once, in order.
#[cfg(feature = "std")]
pub(crate) fn th_many_digests<const K: usize>(
    pp: &PublicParam,
    inputs: impl ExactSizeIterator<Item = (Tweak, [Digest; K])>,
) -> Vec<Digest> {
    th_many(pp, inputs.map(|(tw, values)| (tw, slots(&values))))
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
