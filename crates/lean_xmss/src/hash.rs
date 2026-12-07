//! The tweakable hash `Th(P, A, M) = Truncate_n(H(pad32(P) | A | M))`, `H` the leanVM hash
//! ([`keccak256::hash`], Keccak-256), its address and the address types.
//!
//! Every 18-byte value (`P`, digests) is zero-padded to 32 bytes (two 16-byte VM cells),
//! and the address `A` is 16 bytes (one cell), so `pad32(P) | A` is 48 bytes and every
//! element in a hash input lies on a cell boundary. A chain step's address leaves out the chain
//! index, which follows the padded value as a 16-byte little-endian integer (`wots::chain`), so
//! a key's chains share their step addresses.
//!
//! The secrets are SHAKE256, a function other than Keccak-256, of `P | ADRSc | S`, `S` the key's
//! seed: one call per one-time key (type `WOTS_PRF`) and per surrogate node (type `SURROGATE`);
//! the key derivation's call has type `KEYS`. Distinct Keccak-256 calls of one key have distinct
//! addresses or distinct input lengths: `Th` inputs are 96, 112 or 2352 bytes, the first
//! randomizer's input is 118 bytes, and the message digest's is 124 bytes.

use core::ops::RangeInclusive;

pub use keccak256::{ADRS_KEYS, ADRS_WOTS_PRF, Adrs, Hasher};

use crate::*;

/// `n`: hash value and Merkle node length, in bytes (144 bits).
pub const N: usize = 18;
pub type Digest = [u8; N];
/// Byte width of an 18-byte value zero-padded to two 16-byte VM cells inside `Th`.
pub const PADDED_LEN: usize = 32;

pub const PUBLIC_PARAM_LEN: usize = N;
pub type PublicParam = [u8; PUBLIC_PARAM_LEN];

pub const ADDRESS_LEN: usize = 16;

/// Zero-pad an 18-byte value to 32 bytes (two VM cells) for cell-aligned `Th` inputs.
pub fn pad32(value: &[u8; N]) -> [u8; PADDED_LEN] {
    let mut out = [0u8; PADDED_LEN];
    out[..N].copy_from_slice(value);
    out
}

// Hash types (the low five bits of the address's byte 7).
pub const TWEAK_CHAIN: u8 = 1;
pub const TWEAK_LEAF: u8 = 2;
pub const TWEAK_NODE: u8 = 3;

/// A pruned key's surrogate nodes: the specification's key, over every leaf, has none.
pub const ADRS_SURROGATE: u8 = 8;

/// [`keccak256::adrs`] at layer 0 and tree 0, for SHAKE256 secret derivation.
pub fn secret_adrs(typ: u8, keypair: u32, word2: u32, word3: u32) -> Adrs {
    keccak256::adrs(0, 0, typ, keypair, word2, word3)
}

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

/// The randomizer's secret.
pub type SkPrf = [u8; 32];

/// The public parameter and `SK.prf` of the key of `seed` over `leaves`: `P | SK.prf = SHAKE256("leanXMSS" | 0^2 |
/// BE32(first) | BE32(last) | ADRSc(KEYS) | S)`, read to `n + 32` bytes, the address otherwise zero. Keys of one seed
/// over different ranges share no input of `Th` or of the secrets' SHAKE256, unless their public parameters collide.
pub fn key_values(seed: &SecretKey, leaves: &RangeInclusive<LeafIndex>) -> (PublicParam, SkPrf) {
    let mut prefix = [0; PUBLIC_PARAM_LEN];
    prefix[..SEED_TAG.len()].copy_from_slice(SEED_TAG);
    prefix[10..14].copy_from_slice(&leaves.start().to_be_bytes());
    prefix[14..].copy_from_slice(&leaves.end().to_be_bytes());
    let mut out = [0; PUBLIC_PARAM_LEN + 32];
    keccak256::shake256(&[&prefix, &secret_adrs(ADRS_KEYS, 0, 0, 0), seed], &mut out);
    let (pp, sk_prf) = out.split_first_chunk().unwrap();
    (*pp, sk_prf.try_into().unwrap())
}
const _: () = assert!(SEED_TAG.len() + 2 == 10 && PUBLIC_PARAM_LEN == 18);

/// One SHAKE256 call on `P | ADRSc | S`, read to `out`.
pub(crate) fn secrets(pp: &PublicParam, seed: &SecretKey, a: &Adrs, out: &mut [Digest]) {
    keccak256::shake256(&[pp, a, seed], out.as_flattened_mut());
}

/// `PRF_msg`: the first randomizer of a signature of `message` at leaf index `e`,
/// `Trunc_n(Keccak-256(SK.prf | P | FRAME | M | BE32(e)))`. The leaf index makes it unpredictable from a signature of
/// the same message at another leaf index.
pub(crate) fn first_randomizer(sk_prf: &SkPrf, pp: &PublicParam, e: LeafIndex, message: &Message) -> Randomizer {
    let mut hasher = Hasher::new();
    keccak256::truncate(
        hasher
            .update(sk_prf)
            .update(pp)
            .update(&FRAME)
            .update(message)
            .update(&e.to_be_bytes())
            .finalize(),
    )
}
const _: () = assert!(32 + PUBLIC_PARAM_LEN + FRAME.len() + MESSAGE_LEN + LEAF_INDEX_SIZE == 118);
