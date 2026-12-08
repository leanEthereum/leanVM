//! leanSPHINCS over Keccak-256: the stateless scheme specified in
//! `doc/lean_sphincs/main.tex`, SLH-DSA (FIPS 205) with WOTS+C as its one-time
//! signature and a hypertree of layers of different heights. A message digest
//! picks a FORS instance, and one leaf in each of its 28 trees. The FORS
//! signature signs the message, and a hypertree of three layers of WOTS+C keys,
//! of heights 8, 8 and 10 from the bottom, signs the FORS public key up to the
//! public key. A public key is 36 bytes, a signature 9930, and a verification 622
//! permutations.
//!
//! The hashes follow FIPS 205's SHAKE instances, Keccak-256 standing in for
//! SHAKE256 and its output truncated to `n = 18` bytes: `F`, `H`, `T_l` and `PRF`
//! hash `PK.seed | ADRS | M` with a 14-byte address in place of FIPS 205's 32 bytes,
//! so that `PK.seed | ADRS` is 32 bytes, and each 18-byte value of `M` in a 32-byte slot,
//! its bytes then zeros. `PRF_msg` hashes `SK.prf | opt_rand | M'`, `M'` being pure
//! SLH-DSA's framing of the message under a fixed context. `H_msg`, which needs more
//! bytes than one call gives, is two calls on `R`, `PK.seed` and `PK.root` in slots,
//! the 32-byte message unframed, and a counter, and WOTS+C's encoding hash has an
//! address type of its own (the `hash` module).
//!
//! The secret key is `SK.seed`, 32 bytes and the only secret: two hashes of it under
//! the scheme's tag give `PK.seed` and a 32-byte `SK.prf` (at the start of [`key_gen`] and [`sign`]). Key
//! generation builds the top tree, and signing builds it again for `PK.root`, then
//! the FORS instance and the two trees below it.
//!
//! The default `std` feature provides [`key_gen`] and [`sign`]. Verification works without std.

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

pub use scheme::{LeanSphincsPublicKey, LeanSphincsSignature, verify};
#[cfg(feature = "std")]
pub use scheme::{key_gen, sign};

use keccak256::permutations;

/// You should never sign more than 2^[`LOG_LIFETIME`] different messages, in order to keep
/// 143 bits of SUF security in the ROM.
pub const LOG_LIFETIME: usize = 30;

/// number of bytes in a secret key
pub const SECRET_KEY_LEN: usize = 32;
/// secret key = [`SECRET_KEY_LEN`] bytes
pub type SecretKey = [u8; SECRET_KEY_LEN];

/// Hashed before `SK.seed`, so no other scheme derives from the same bytes.
pub(crate) const SEED_TAG: &[u8] = b"leanSPHINCS";

/// number of bytes in a message
pub const MESSAGE_LEN: usize = 32;
/// message = [`MESSAGE_LEN`] bytes
pub type Message = [u8; MESSAGE_LEN];

/// `C_max`: encoding counters tried per one-time signature.
pub(crate) const MAX_ENCODING_ATTEMPTS: u64 = 1 << 32;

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
    pub use crate::scheme::{LayerSignature, digest_fields, tree_fold};
    pub use crate::wots::*;
    use crate::{LeanSphincsPublicKey, LeanSphincsSignature};

    /// `n`: the security parameter, the length of every hash value, `PK.seed` and node.
    pub const N: usize = 18;
    pub type Digest = [u8; N];

    /// The serialized width of an encoding counter.
    pub const COUNTER_LEN: usize = 4;

    // The one-time signature (WOTS+C).
    /// `w`: chunk size in bits.
    pub const W: usize = 2;
    /// `2^w`: one more than the steps of a hash chain.
    pub const CHAIN_LEN: usize = 1 << W;
    /// `v`: code length, one hash chain per chunk.
    pub const V: usize = 72;
    /// `T`: the sum every codeword has. Above the mean `v(2^w-1)/2 = 108`, so
    /// verification walks fewer chain steps and the signer grinds a counter for it.
    pub const TARGET_SUM: usize = 142;

    // The hypertree.
    /// `d`: the layers.
    pub const LAYERS: usize = 3;
    /// The height of each layer's trees, bottom first.
    pub const LAYER_HEIGHTS: [usize; LAYERS] = [8, 8, 10];
    /// `h`: the bits of an index, which names a bottom leaf and its FORS instance.
    pub const H: usize = LAYER_HEIGHTS[0] + LAYER_HEIGHTS[1] + LAYER_HEIGHTS[2];

    // The few-time signature (FORS).
    /// `k`: the trees of a FORS instance.
    pub const FORS_TREES: usize = 28;
    /// `a`: the height of a FORS tree.
    pub const FORS_HEIGHT: usize = 10;

    /// The digest's parts, in bytes (FIPS 205 Algorithm 19): the FORS message
    /// `md`, then the tree index, then the bottom leaf index.
    pub const MD_BYTES: usize = (FORS_TREES * FORS_HEIGHT).div_ceil(8);
    pub const TREE_INDEX_BYTES: usize = (H - LAYER_HEIGHTS[0]).div_ceil(8);
    pub const LEAF_INDEX_BYTES: usize = LAYER_HEIGHTS[0].div_ceil(8);
    /// `m`: the bytes `H_msg` outputs.
    pub const DIGEST_BYTES: usize = MD_BYTES + TREE_INDEX_BYTES + LEAF_INDEX_BYTES;
    /// The `H_msg` calls that give them.
    pub const DIGEST_CALLS: usize = DIGEST_BYTES.div_ceil(32);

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

    /// The key's digest, `Keccak-256(slot(PK.root) | slot(PK.seed))`, all 32 bytes: what an aggregation claim carries
    /// in place of the 36-byte key.
    pub fn key_digest(pk: &LeanSphincsPublicKey) -> [u8; 32] {
        keccak256::Hasher::new()
            .update(&slot(&pk.root))
            .update(&slot(&pk.pk_seed))
            .finalize()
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
}

/// Permutations of one verification: `H_msg`, the FORS leaves and nodes, the
/// FORS key, the encodings, the chains, the one-time keys and the paths.
pub(crate) const VERIFY_PERMUTATIONS: usize = DIGEST_CALLS * permutations(HMSG_LEN)
    + FORS_TREES * (permutations(PREFIX_LEN + SLOT_LEN) + FORS_HEIGHT * permutations(PREFIX_LEN + 2 * SLOT_LEN))
    + permutations(PREFIX_LEN + FORS_TREES * SLOT_LEN)
    + LAYERS * permutations(PREFIX_LEN + SLOT_LEN + COUNTER_LEN)
    + LAYERS * (V * (CHAIN_LEN - 1) - TARGET_SUM + permutations(PREFIX_LEN + V * SLOT_LEN))
    + H * permutations(PREFIX_LEN + 2 * SLOT_LEN);

const _: () = assert!(W * V == 8 * N && 8 % W == 0);
const _: () = assert!(TARGET_SUM < V * (CHAIN_LEN - 1));
const _: () = assert!(H == 26 && DIGEST_BYTES == 39 && DIGEST_CALLS == 2);
const _: () = assert!(PUB_KEY_SIZE == 36);
const _: () = assert!(SIG_SIZE == 9930);
const _: () = assert!(VERIFY_PERMUTATIONS == 622);
