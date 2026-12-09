//! leanSPHINCS over Keccak-256: the stateless scheme specified in `doc/lean_sphincs/main.tex`, SLH-DSA (FIPS 205) with
//! WOTS+C as its one-time signature and a hypertree of layers of different heights. A message digest picks a FORS
//! instance, and one leaf in each of its 16 trees. The FORS signature signs the message, and a hypertree of three
//! layers of WOTS+C keys, of heights 5, 5 and 18 from the bottom, signs the FORS public key up to the public key. A
//! public key is 36 bytes, a signature 5646, and a verification 812 Keccak-256 calls, 829 permutations.
//!
//! `F`, `H` and `T_l` are `Th(P, A, x) = Trunc_n(Keccak-256(P | A | x))`, `n = 18`, `P` = `PK.seed`, `A` FIPS 205's
//! 22-byte compressed address and `x` the values concatenated. `H_msg` is one call on `R | P | PK.root | FRAME | M`,
//! `FRAME` pure SLH-DSA's framing of a fixed context, and `PRF_msg` hashes `SK.prf | P | FRAME | M`. WOTS+C's encoding
//! hashes `P | A | M | counter` under an address type of its own (the `hash` and `wots` modules).
//!
//! A key has a pruning [`Profile`]: its signer keeps the first `2^b` leaves of the top tree, and the nodes above them
//! are surrogates, secrets of the key. `SK.seed`, 32 bytes, is the only secret: one SHAKE256 call on it, under the
//! scheme's tag, `b` and the `KEYS` address, gives `PK.seed` and a 32-byte `SK.prf`, and one call per one-time key, per
//! FORS tree and for the surrogates gives their secrets. Key generation builds the kept part of the top tree once
//! ([`key_gen`]); signing searches a randomizer whose index lands in it, then builds the FORS instance and the two trees
//! below ([`sign`]). The verifier does not depend on the profile.
//!
//! The default `std` feature provides [`key_gen`] and [`sign`]. Verification works without std, and allocates nothing.

#![cfg_attr(not(any(feature = "std", test)), no_std)]
#![cfg_attr(not(feature = "std"), allow(dead_code))]
#![cfg_attr(not(test), warn(unused_crate_dependencies))]

mod fors;
mod hash;
mod scheme;
mod wots;

use fors::*;
use hash::*;
use internals::*;
use scheme::*;
use wots::*;

#[cfg(feature = "std")]
pub use scheme::{LeanSphincsExpandedSecretKey, key_gen, sign};
pub use scheme::{LeanSphincsPublicKey, LeanSphincsSignature, verify};

use keccak256::permutations;

/// A key's pruning profile: how much of the top tree its signer keeps, and so how many messages it may sign. The
/// profile enters the key derivation, so one seed gives a different key per profile.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Profile {
    /// The first `2^10` leaves of the top tree: a fast key generation, at most 340,000 signatures.
    Standard,
    /// The whole top tree, `2^18` leaves: a key generation of about 145 million permutations, at most 32,610,000
    /// signatures.
    Automated,
}

impl Profile {
    /// `b`: the height of the subtree of the top tree that the signer keeps, its first `2^b` leaves.
    pub const fn b(self) -> usize {
        match self {
            Self::Standard => 10,
            Self::Automated => 18,
        }
    }

    /// The most messages a key may sign, to keep 143 bits of SUF security in the random-permutation model.
    pub const fn limit(self) -> u64 {
        match self {
            Self::Standard => 340_000,
            Self::Automated => 32_610_000,
        }
    }
}

/// number of bytes in a secret key
pub const SECRET_KEY_LEN: usize = 32;
/// secret key = [`SECRET_KEY_LEN`] bytes
pub type SecretKey = [u8; SECRET_KEY_LEN];

/// The start of the key derivation's input ([`keys_prefix`]), so no other scheme derives from the same bytes.
pub(crate) const SEED_TAG: &[u8] = b"leanSPHINCS";

/// number of bytes in a message
pub const MESSAGE_LEN: usize = 36;
/// message = [`MESSAGE_LEN`] bytes
pub type Message = [u8; MESSAGE_LEN];

/// The attempts of each search of the signer: the randomizer's, and each layer's encoding counter's.
pub(crate) const MAX_ATTEMPTS: u64 = 1 << 32;

/// `PK.seed | PK.root`.
pub const PUB_KEY_SIZE: usize = 2 * N;

/// number of bytes in a signature
pub const SIG_SIZE: usize = N
    + FORS_TREES * FORS_OPENING_SIZE
    + layer_sig_size(LAYER_HEIGHTS[0])
    + layer_sig_size(LAYER_HEIGHTS[1])
    + layer_sig_size(LAYER_HEIGHTS[2]);

/// The scheme's parameters and building blocks, for the aggregation guest and the test vectors. Not
/// the API: that is the crate root.
pub mod internals {
    pub use crate::fors::*;
    pub use crate::hash::*;
    #[cfg(feature = "std")]
    pub use crate::scheme::tree_levels;
    pub use crate::scheme::{ExpandedKey, LayerSignature, digest_fields, tree_fold, tree_node};
    pub use crate::wots::*;
    use crate::{LeanSphincsPublicKey, LeanSphincsSignature};

    /// `n`: the security parameter, the length of every hash value, `PK.seed` and node.
    pub const N: usize = 18;
    pub type Digest = [u8; N];

    /// The serialized width of an encoding counter.
    pub const COUNTER_LEN: usize = 4;

    // The one-time signature (WOTS+C).
    /// The bits of a digit.
    pub const W: usize = 4;
    /// `w`: the positions of a hash chain, one more than its steps.
    pub const CHAIN_LEN: usize = 1 << W;
    /// `v`: code length, one hash chain per digit.
    pub const V: usize = 36;
    /// `T`: the sum every codeword has. Above the mean `v(w - 1)/2 = 270`, so verification walks fewer chain steps and
    /// the signer grinds a counter for it.
    pub const TARGET_SUM: usize = 340;

    // The hypertree.
    /// `d`: the layers.
    pub const LAYERS: usize = 3;
    /// The height of each layer's trees, bottom first.
    pub const LAYER_HEIGHTS: [usize; LAYERS] = [5, 5, 18];
    /// `h`: the bits of an index, which names a bottom leaf and its FORS instance.
    pub const H: usize = LAYER_HEIGHTS[0] + LAYER_HEIGHTS[1] + LAYER_HEIGHTS[2];

    // The few-time signature (FORS).
    /// `k`: the trees of a FORS instance.
    pub const FORS_TREES: usize = 16;
    /// `a`: the height of a FORS tree.
    pub const FORS_HEIGHT: usize = 10;

    /// The digest's bytes that hold the FORS leaves, `a` bits a tree, most significant first; the index follows, in the
    /// next four bytes (`digest_fields`).
    pub const MD_BYTES: usize = FORS_TREES * FORS_HEIGHT / 8;

    /// One FORS tree's opening: the secret, then the path.
    pub const FORS_OPENING_SIZE: usize = N + FORS_HEIGHT * N;

    /// One layer's signature on trees of height `height`: the counter, the chain
    /// values and the path.
    pub const fn layer_sig_size(height: usize) -> usize {
        COUNTER_LEN + V * N + height * N
    }

    /// `PK.seed`.
    pub fn pk_seed(pk: &LeanSphincsPublicKey) -> &PkSeed {
        &pk.pk_seed
    }

    /// `PK.root`.
    pub fn pk_root(pk: &LeanSphincsPublicKey) -> &Digest {
        &pk.root
    }

    /// `R`.
    pub fn sig_randomizer(sig: &LeanSphincsSignature) -> &Digest {
        &sig.randomizer
    }

    pub fn sig_fors(sig: &LeanSphincsSignature) -> &ForsOpening {
        &sig.fors
    }

    /// The layers' signatures, bottom first.
    pub fn sig_layers(sig: &LeanSphincsSignature) -> &[LayerSignature; LAYERS] {
        &sig.layers
    }

    /// Layer `layer`'s path in its tree, from the leaf up.
    pub fn sig_path(sig: &LeanSphincsSignature, layer: usize) -> &[Digest] {
        sig.path(layer)
    }

    // Wrappers, with std only: making the crate-private items themselves public moves the labels of the pinned
    // verifier assembly.
    /// The key's `SK.seed` with what it derives.
    #[cfg(feature = "std")]
    pub fn expanded_key(sk: &crate::LeanSphincsExpandedSecretKey) -> &ExpandedKey {
        &sk.key
    }

    /// The top tree's path from kept leaf `leaf` up: the kept levels' siblings, then the surrogates.
    #[cfg(feature = "std")]
    pub fn top_path(sk: &crate::LeanSphincsExpandedSecretKey, leaf: u32) -> [Digest; LAYER_HEIGHTS[LAYERS - 1]] {
        sk.top_path(leaf)
    }

    /// Each chain's end, from the value at its digit's position.
    #[cfg(feature = "std")]
    pub fn chain_ends(pk_seed: &PkSeed, key: &OtsKey, x: &[u8; V], values: &[Digest; V]) -> [Digest; V] {
        crate::wots::chain_ends(pk_seed, key, x, values)
    }
}

/// Keccak-256 calls of one verification: `H_msg`, the FORS leaves and nodes, the FORS key, the encodings, the chains,
/// the one-time keys and the paths.
pub(crate) const VERIFY_CALLS: usize =
    1 + FORS_TREES * (1 + FORS_HEIGHT) + 1 + LAYERS * (1 + V * (CHAIN_LEN - 1) - TARGET_SUM + 1) + H;

/// Permutations of one verification, the same calls.
pub(crate) const VERIFY_PERMUTATIONS: usize = permutations(DIGEST_INPUT_LEN)
    + FORS_TREES * (permutations(PREFIX_LEN + N) + FORS_HEIGHT * permutations(PREFIX_LEN + 2 * N))
    + permutations(PREFIX_LEN + FORS_TREES * N)
    + LAYERS * permutations(ENCODING_INPUT_LEN)
    + LAYERS * (V * (CHAIN_LEN - 1) - TARGET_SUM + permutations(PREFIX_LEN + V * N))
    + H * permutations(PREFIX_LEN + 2 * N);

const _: () = assert!(W * V == 8 * N && 8 % W == 0);
const _: () = assert!(TARGET_SUM < V * (CHAIN_LEN - 1));
const _: () = assert!(H == 28 && MD_BYTES == 20 && MESSAGE_LEN == 36);
const _: () = assert!(Profile::Standard.b() < LAYER_HEIGHTS[2] && Profile::Automated.b() == LAYER_HEIGHTS[2]);
const _: () = assert!(PUB_KEY_SIZE == 36);
const _: () = assert!(SIG_SIZE == 5646);
const _: () = assert!(VERIFY_CALLS == 812 && VERIFY_PERMUTATIONS == 829);
