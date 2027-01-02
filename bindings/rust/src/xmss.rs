//! leanXMSS: a synchronized many-time hash-based signature.
//!
//! It instantiates the generalized XMSS of Drake, Khovratovich, Kudinov and Wagner.
//!
//! - Paper: "Hash-Based Multi-Signatures for Post-Quantum Ethereum".
//! - Venue: IACR Communications in Cryptology 2(1), 2025.
//! - Normative source: the leanXMSS specification, <https://github.com/ethereum/lean-xmss>.
//!
//! ```text
//!     hash         Keccak-256, truncated to n = 20 bytes
//!     one-time     WOTS+C: w = 4, v = 80 chains, digit sum T = 160
//!     tree         one XMSS tree of height 32, each leaf signing one message
//!     lifetime     2^32 leaf indices
//!     verify       126 Keccak permutations
//! ```
//!
//! A leaf index plays the paper's epoch. A signature's bytes start with it.
//!
//! Strong unforgeability (Theorem 1) holds only while each leaf index signs one message.
//!
//! A second message at the same leaf index exposes chain values that let anyone forge there.

use std::fmt;
use std::num::NonZeroUsize;
use std::ops::RangeInclusive;

use eth_xmss_vrf::KeygenOptions;
use lean_xmss::{
    LeafIndex as UpstreamLeafIndex, LeanXmssPublicKey, LeanXmssSignature,
    LOG_LIFETIME as UPSTREAM_LOG_LIFETIME, SIG_SIZE,
};

use crate::{Encoding, Error, Message, PUBLIC_KEY_LEN};

/// Byte length of a seed, the whole secret material of a key.
pub const SEED_LEN: usize = eth_xmss_vrf::SEED_LEN;

/// Byte length of an encoded secret key, which is its seed.
pub const SECRET_KEY_LEN: usize = SEED_LEN;

/// Byte length of an encoded signature.
///
/// ```text
///     leaf index       4  (big-endian)
///     randomizer      20
///     chain values  1600 = 80 * 20
///     path           640 = 32 * 20
///     total         2264
/// ```
pub const SIGNATURE_LEN: usize = SIG_SIZE;

/// Position of the one-time key a signature uses: a leaf of the tree.
pub type LeafIndex = u32;

/// The seed a key is derived from.
pub type Seed = [u8; SEED_LEN];

/// Height of the tree: a key signs at `2^LOG_LIFETIME` leaf indices, every `LeafIndex` from 0 to
/// `LeafIndex::MAX`.
pub const LOG_LIFETIME: usize = UPSTREAM_LOG_LIFETIME;

// The types above are `lean_xmss`'s and `eth-xmss-vrf`'s.
const _: () = assert!(LOG_LIFETIME == LeafIndex::BITS as usize);
const _: fn(UpstreamLeafIndex) -> LeafIndex = |index| index;
const _: fn(eth_xmss_vrf::Seed) -> Seed = |seed| seed;
const _: () = assert!(SIGNATURE_LEN == eth_xmss_vrf::xmss::SIGNATURE_LEN);

/// A leanXMSS public key: a public parameter and a Merkle root.
///
/// Keys order by their encoded bytes, the order aggregate claims are sorted in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct PublicKey(pub(crate) LeanXmssPublicKey);

impl PublicKey {
    /// Decodes a public key.
    ///
    /// Every 40-byte string is a well-formed key.
    ///
    /// # Errors
    ///
    /// Fails when the input is not 40 bytes long.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        let array = bytes.try_into().map_err(|_| Error::InvalidLength {
            encoding: Encoding::XmssPublicKey,
            expected: PUBLIC_KEY_LEN,
            actual: bytes.len(),
        })?;
        Ok(Self(LeanXmssPublicKey::from_bytes(array)))
    }

    /// Encodes the key as its public parameter followed by its root.
    #[must_use]
    pub fn to_bytes(&self) -> [u8; PUBLIC_KEY_LEN] {
        self.0.to_bytes()
    }

    /// Checks a signature of a message under this key, at the signature's leaf index, with the
    /// verifier aggregation runs (`lean_xmss`).
    ///
    /// # Errors
    ///
    /// Fails, naming the leaf index, when the signature does not verify.
    pub fn verify(&self, message: &Message, signature: &Signature) -> Result<(), Error> {
        if lean_xmss::verify(&self.0, message, &signature.0) {
            Ok(())
        } else {
            Err(Error::XmssVerify {
                leaf_index: signature.leaf_index(),
            })
        }
    }
}

/// A leanXMSS secret key: `eth-xmss-vrf`'s.
///
/// - Building it is slow ([`Self::generate`]): build it once and keep its cache.
/// - It keeps the upper levels of its tree, about 20 MiB for the full key, and the last two
///   subtrees of `2^13` leaves it signed in, so that a signature next to the previous one is fast.
/// - The key holds no record of used leaf indices: the caller must keep one.
///
/// Dropping it wipes its seed, best effort.
pub struct SecretKey(eth_xmss_vrf::xmss::SecretKey);

/// Key generation on the calling thread.
fn one_thread() -> KeygenOptions<'static> {
    KeygenOptions::new().with_threads(NonZeroUsize::MIN)
}

impl SecretKey {
    /// Generates a key from the operating system's randomness.
    ///
    /// It hashes all `2^32` one-time keys, about `266 * 2^32` Keccak permutations, on the calling
    /// thread: keep the key's cache ([`Self::cache_to_bytes`]), which [`Self::from_cache_bytes`]
    /// loads in place of building it.
    ///
    /// # Panics
    ///
    /// Panics when the operating system cannot supply randomness.
    #[must_use]
    pub fn generate() -> Self {
        Self::from_seed(crate::random_seed())
    }

    /// Derives a key from its seed, deterministically, as slowly as [`Self::generate`].
    ///
    /// The seed is the whole secret: never derive a second key from it.
    #[must_use]
    #[expect(clippy::missing_panics_doc, reason = "the full key's b is 32")]
    pub fn from_seed(seed: Seed) -> Self {
        Self::pruned(seed, LeafIndex::BITS).expect("the full key")
    }

    /// A key with the leaf indices `0..2^b` only, for testnets (the specification's `keygen S b`).
    /// `b = 32` is the full key, [`Self::from_seed`]. Never use one seed with two values of `b`.
    ///
    /// # Errors
    ///
    /// Fails when `b` is above 32.
    pub fn pruned(seed: Seed, b: u32) -> Result<Self, Error> {
        eth_xmss_vrf::xmss::SecretKey::from_seed_with_options(&seed, b, one_thread())
            .map(Self)
            .map_err(|_| Error::InvalidXmssPruning { b })
    }

    /// Decodes a key from its 32-byte seed, as slowly as [`Self::generate`].
    ///
    /// This builds the full key. Restore a pruned key with [`Self::pruned`] or from its cache.
    ///
    /// # Errors
    ///
    /// Fails when the input is not 32 bytes long.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        let seed = bytes.try_into().map_err(|_| Error::InvalidLength {
            encoding: Encoding::XmssSecretKey,
            expected: SECRET_KEY_LEN,
            actual: bytes.len(),
        })?;
        Ok(Self::from_seed(seed))
    }

    /// Encodes the key as its seed.
    ///
    /// The bytes are secret key material.
    #[must_use]
    pub fn to_bytes(&self) -> [u8; SECRET_KEY_LEN] {
        self.0.to_bytes()
    }

    /// Encodes the key's cache: its range, then the nodes of level 13 of its tree, 10 MiB for the
    /// full key.
    ///
    /// The bytes hold no secret. [`Self::from_cache_bytes`] loads them in place of building
    /// the tree again.
    #[must_use]
    pub fn cache_to_bytes(&self) -> Vec<u8> {
        self.0.cache_to_bytes()
    }

    /// Loads a key, pruned or not, from its seed, its public key and the bytes of
    /// [`Self::cache_to_bytes`], building no tree.
    ///
    /// The cache is checked against the public key, cheaply. `public_key` must be authentic, never
    /// a copy stored beside the cache: nothing ties its root to the seed, and a forged root and cache
    /// make the key sign again at a one-time key it already used.
    ///
    /// # Errors
    ///
    /// Fails when the bytes are not this key's tree cache.
    pub fn from_cache_bytes(
        seed: Seed,
        public_key: &PublicKey,
        cache: &[u8],
    ) -> Result<Self, Error> {
        let public_key = eth_xmss_vrf::xmss::PublicKey::from(public_key.to_bytes());
        eth_xmss_vrf::xmss::SecretKey::from_cache_bytes(&seed, &public_key, cache)
            .map(Self)
            .map_err(|_| Error::InvalidXmssCache)
    }

    /// Returns the key's public key.
    #[must_use]
    pub fn public_key(&self) -> PublicKey {
        PublicKey(LeanXmssPublicKey::from_bytes(
            &self.0.public_key().to_bytes(),
        ))
    }

    /// The leaf indices the key signs at: `0..=2^b - 1`.
    #[must_use]
    pub fn leaf_indices(&self) -> RangeInclusive<LeafIndex> {
        self.0.leaf_indices()
    }

    /// Signs a message at a leaf index.
    ///
    /// Never sign two different messages at the same leaf index.
    ///
    /// # Errors
    ///
    /// Fails when the leaf index is outside the key's range, or when the key was loaded from a
    /// cache that does not match its seed (a forged root and cache).
    ///
    /// # Panics
    ///
    /// Panics when none of `2^32` randomizers gives an admissible encoding, which happens with
    /// probability below `exp(-2^15)`.
    pub fn sign(&self, message: &Message, leaf_index: LeafIndex) -> Result<Signature, Error> {
        if !self.leaf_indices().contains(&leaf_index) {
            return Err(Error::XmssLeafIndex { leaf_index });
        }
        let signature = self
            .0
            .sign(message, leaf_index)
            .map_err(|_| Error::InvalidXmssCache)?;
        Ok(Signature(LeanXmssSignature::from_bytes(
            &signature.to_bytes(),
        )))
    }
}

impl fmt::Debug for SecretKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Only public data: the seed must never reach a log.
        f.debug_struct("SecretKey")
            .field("public_key", &self.public_key())
            .finish_non_exhaustive()
    }
}

/// A leanXMSS signature: its leaf index, a one-time signature and the leaf's path.
#[derive(Clone, PartialEq, Eq)]
pub struct Signature(pub(crate) LeanXmssSignature);

impl Signature {
    /// Decodes a signature from its bytes ([`Self::to_bytes`]), which start with its leaf index.
    ///
    /// Every 2264-byte string decodes, and re-encodes to the same bytes.
    ///
    /// # Errors
    ///
    /// Fails when the input is not 2264 bytes long.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        let array = bytes.try_into().map_err(|_| Error::InvalidLength {
            encoding: Encoding::XmssSignature,
            expected: SIGNATURE_LEN,
            actual: bytes.len(),
        })?;
        Ok(Self(LeanXmssSignature::from_bytes(array)))
    }

    /// Encodes the signature: its leaf index ([`Self::leaf_index`]) and the rest.
    #[must_use]
    pub fn to_bytes(&self) -> [u8; SIGNATURE_LEN] {
        self.0.to_bytes()
    }

    /// Returns the leaf index the signature was made at.
    #[must_use]
    pub fn leaf_index(&self) -> LeafIndex {
        self.0.leaf_index()
    }
}

impl fmt::Debug for Signature {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // 2264 bytes would drown a log line: the leaf index identifies it.
        f.debug_struct("Signature")
            .field("leaf_index", &self.leaf_index())
            .finish_non_exhaustive()
    }
}
