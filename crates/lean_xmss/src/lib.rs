//! leanXMSS over Keccak-256: one XMSS tree of height 32 over WOTS+C keys, as
//! specified in the [leanXMSS specification], so a key signs at `2^32` leaf indices.
//! A public key is 36 bytes, a signature 1894, and a verification 120 permutations.
//!
//! [`key_gen`] builds the specification's key, hashing every one of its `2^32`
//! one-time keys. [`LeanXmssExpandedSecretKey::pruned`] builds a key over a range of
//! leaf indices only, for testnets and custom setups: its public key is not the
//! specification's. A key's public parameter `P` is a hash of its seed and its range: keys
//! of one seed over different ranges share the seed and, unless their `P` collide, no input
//! of `Th`.
//!
//! `Th(P, A, M) = H(P | A | M)` truncated to 18 bytes, `H` the leanVM hash, with
//! an 18-byte public parameter `P` and a 14-byte address `A`, so `P | A` is 32 bytes. In `M`
//! every 18-byte value sits in a 32-byte slot, its bytes then 14 zeros (the `hash` module).
//!
//! The default `std` feature provides the signing API. Verification works without std.
//!
//! [leanXMSS specification]: https://github.com/leanEthereum/leanVM/releases/download/doc-latest/leanXMSS.pdf

#![cfg_attr(not(any(feature = "std", test)), no_std)]
#![cfg_attr(not(feature = "std"), allow(dead_code))]
#![cfg_attr(not(test), warn(unused_crate_dependencies))]

mod hash;
mod scheme;
mod tree;
mod wots;

use hash::*;
use internals::*;
use tree::*;
use wots::*;

#[cfg(feature = "std")]
pub use scheme::{LeanXmssExpandedSecretKey, key_gen, sign};
pub use scheme::{LeanXmssPublicKey, LeanXmssSignature, verify};

/// How many bytes in a [`SecretKey`].
pub const SECRET_KEY_LEN: usize = 32;
/// The secret key
pub type SecretKey = [u8; SECRET_KEY_LEN];

/// Hashed before the seed, so no other scheme derives from the same bytes.
pub(crate) const SEED_TAG: &[u8] = b"leanXMSS";

pub(crate) type Randomizer = [u8; RANDOMIZER_LEN];

/// How many bytes in a [`Message`].
pub const MESSAGE_LEN: usize = 32;
/// The message to be signed
pub type Message = [u8; MESSAGE_LEN];

/// The XMSS tree contains 2^32 WOTS. LeafIndex is the type to index each WOTS.
pub type LeafIndex = u32;

/// Chain steps one verification walks.
pub(crate) const CHAIN_HASHES: usize = V * (CHAIN_LEN - 1) - TARGET_SUM;
/// Randomizers tried per signature.
pub(crate) const MAX_RANDOMIZER_TRIALS: u64 = 1 << 32;

/// log2 of the number of leaf indices: the tree's height.
pub const LOG_LIFETIME: usize = 32;

/// how many bytes in a [`LeanXmssPublicKey`].
pub const PUB_KEY_SIZE: usize = N + PUBLIC_PARAM_LEN;
pub(crate) const LEAF_INDEX_SIZE: usize = size_of::<LeafIndex>();
/// The leaf index, the randomizer, the chain values, then the path.
pub const SIG_SIZE: usize = LEAF_INDEX_SIZE + RANDOMIZER_LEN + V * N + LOG_LIFETIME * N;

/// The scheme's parameters and building blocks, for the aggregation guest and the tests.
/// Not the API: that is the crate root.
pub mod internals {
    pub use crate::hash::*;
    pub use crate::wots::*;
    use crate::{LOG_LIFETIME, LeanXmssPublicKey, LeanXmssSignature, Randomizer};

    /// The randomizer the message digest is computed under.
    pub const RANDOMIZER_LEN: usize = N;

    // WOTS+C
    /// `w`: digit size in bits.
    pub const W: usize = 2;
    /// `2^w`: one more than the steps of a hash chain.
    pub const CHAIN_LEN: usize = 1 << W;
    /// `v`: the chains of a one-time key, one per digit of the digest, 144 bits of base `2^w`.
    pub const V: usize = 8 * N / W;
    /// `T`: the sum of every codeword's `v` digits. Above the mean, so verification
    /// walks fewer chain steps.
    pub const TARGET_SUM: usize = 147;

    /// The public key's public parameter.
    pub fn pk_public_param(pk: &LeanXmssPublicKey) -> &PublicParam {
        &pk.public_param
    }

    /// The public key's Merkle root.
    pub fn pk_root(pk: &LeanXmssPublicKey) -> &Digest {
        &pk.merkle_root
    }

    /// The key's digest, `Keccak-256(slot(root) | slot(P))`, all 32 bytes: what an aggregation claim carries in
    /// place of the 36-byte key.
    pub fn key_digest(pk: &LeanXmssPublicKey) -> [u8; 32] {
        keccak256::Hasher::new()
            .update(&slot(&pk.merkle_root))
            .update(&slot(&pk.public_param))
            .finalize()
    }

    /// The signature's randomizer.
    pub fn sig_randomizer(sig: &LeanXmssSignature) -> &Randomizer {
        &sig.randomizer
    }

    /// The signature's chain values.
    pub fn sig_chain_values(sig: &LeanXmssSignature) -> &[Digest; V] {
        &sig.chain_values
    }

    /// The sibling of each node on the signature's path, from the leaf up.
    pub fn sig_path(sig: &LeanXmssSignature) -> &[Digest; LOG_LIFETIME] {
        &sig.path
    }
}

/// Permutations of one verification: the message digest, the chains, the one-time
/// leaf and the path.
pub(crate) const VERIFY_PERMUTATIONS: usize = blocks(SLOT_LEN + MESSAGE_LEN)
    + CHAIN_HASHES * blocks(SLOT_LEN)
    + blocks(V * SLOT_LEN)
    + LOG_LIFETIME * blocks(2 * SLOT_LEN);

const _: () = assert!(V == 72 && TARGET_SUM < V * (CHAIN_LEN - 1));
const _: () = assert!(PUB_KEY_SIZE == 36 && SIG_SIZE == 1894);
const _: () = assert!(VERIFY_PERMUTATIONS == 120);
// A leaf index is a leaf of the tree.
const _: () = assert!(LOG_LIFETIME == 8 * LEAF_INDEX_SIZE);
