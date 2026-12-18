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
use std::fs::File;
use std::io;
use std::ops::RangeInclusive;
use std::path::Path;

use lean_xmss::{
    key_gen, try_sign as xmss_try_sign, LeafIndex as UpstreamLeafIndex, LeanXmssExpandedSecretKey,
    LeanXmssPublicKey, LeanXmssSignature, SecretKey as UpstreamSecretKey,
    LOG_LIFETIME as UPSTREAM_LOG_LIFETIME, SECRET_KEY_LEN as UPSTREAM_SECRET_KEY_LEN, SIG_SIZE,
};

use crate::{Encoding, Error, Message, PUBLIC_KEY_LEN};

/// Byte length of a seed, the whole secret material of a key.
pub const SEED_LEN: usize = UPSTREAM_SECRET_KEY_LEN;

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

// The types above are `lean_xmss`'s.
const _: () = assert!(LOG_LIFETIME == LeafIndex::BITS as usize);
const _: fn(UpstreamLeafIndex) -> LeafIndex = |index| index;
const _: fn(UpstreamSecretKey) -> Seed = |seed| seed;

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

    /// Checks a signature of a message under this key, at the signature's leaf index.
    ///
    /// On Linux `x86_64` and `aarch64` this runs the proved verifier, whose wrapper uses
    /// `wrapperStackSize` bytes of stack below its entry (7344 on `x86_64`, 7216 on `aarch64`;
    /// `formal/Bridge/XmssAsm/Statement/{X64,Arm}.lean`). A caller on a small custom stack
    /// also leaves headroom for its own frames and for the conversion frames of this method, which
    /// sit outside that budget.
    ///
    /// # Errors
    ///
    /// Fails, naming the leaf index, when the signature does not verify.
    pub fn verify(&self, message: &Message, signature: &Signature) -> Result<(), Error> {
        let pk_bytes = self.0.to_bytes();
        let sig_bytes = signature.0.to_bytes();
        if proved_sphincs::xmss::verify_bytes(&pk_bytes, message, &sig_bytes) {
            Ok(())
        } else {
            Err(Error::XmssVerify {
                leaf_index: signature.leaf_index(),
            })
        }
    }
}

/// A leanXMSS secret key.
///
/// - Building it is slow ([`Self::generate`]): build it once and keep its cache.
/// - It keeps the upper levels of its tree: about 160 MiB for the specification's key, or about
///   160 KiB when loaded from its cache in a file ([`Self::from_cache_file`]).
/// - The key holds no record of used leaf indices: the caller must keep one.
///
/// Dropping it wipes its seed, best effort.
pub struct SecretKey {
    /// The seed, all of the key.
    seed: Seed,
    /// The tree derived from the seed, which makes signing fast.
    expanded: LeanXmssExpandedSecretKey,
}

impl SecretKey {
    /// Generates a key from the operating system's randomness.
    ///
    /// It hashes all `2^32` one-time keys, about `266 * 2^32` Keccak permutations: keep the key's
    /// cache ([`Self::cache_to_bytes`]), which [`Self::from_cache_bytes`] loads in place of
    /// building it.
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
    pub fn from_seed(seed: Seed) -> Self {
        // Key generation also returns the public key, which the expanded key already holds.
        let (expanded, _) = key_gen(&seed);
        Self { seed, expanded }
    }

    /// Derives a key over `leaf_indices` only, for testnets and custom setups: its public key is
    /// not the specification's, so keep the range with the seed. Building it hashes every one-time
    /// key of the range once.
    ///
    /// # Errors
    ///
    /// Fails when the range is empty.
    pub fn pruned(seed: Seed, leaf_indices: RangeInclusive<LeafIndex>) -> Result<Self, Error> {
        let (first, last) = (*leaf_indices.start(), *leaf_indices.end());
        let expanded = LeanXmssExpandedSecretKey::pruned(&seed, leaf_indices)
            .ok_or(Error::InvalidXmssRange { first, last })?;
        Ok(Self { seed, expanded })
    }

    /// Decodes a key from its 32-byte seed, as slowly as [`Self::generate`].
    ///
    /// The bytes of [`Self::to_bytes`] are the seed alone, so this builds the specification's key:
    /// a pruned key is restored by [`Self::pruned`] with its range, or from its cache.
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
        self.seed
    }

    /// Encodes the key's cache: its range, then the lowest level of its tree it stores, 80 MiB
    /// for the specification's key.
    ///
    /// The bytes hold no secret. [`Self::from_cache_bytes`] loads them in place of building
    /// the tree again.
    #[must_use]
    pub fn cache_to_bytes(&self) -> Vec<u8> {
        self.expanded.cache_to_bytes()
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
        let expanded = LeanXmssExpandedSecretKey::from_cache_bytes(&seed, &public_key.0, cache)
            .ok_or(Error::InvalidXmssCache)?;
        Ok(Self { seed, expanded })
    }

    /// Loads a key as [`Self::from_cache_bytes`] does, from the file at `path`, which holds the
    /// bytes of [`Self::cache_to_bytes`] from `offset` on. Bytes after them are ignored.
    ///
    /// The key keeps the file open. It keeps in memory only the levels of its tree from level 20
    /// up, and a signature under a node of level 20 its last signatures were not under reads the
    /// `2^10` nodes of the file under it again: [`Self::sign`] and [`Self::prepare`] fail when the
    /// file can no longer be read, or changed since the key was loaded. The file holds no secret,
    /// and a changed file gives no signature.
    ///
    /// With `next_leaf`, the key is loaded [prepared](Self::prepare) for it, from the bytes it
    /// reads to load: the first signature there reads no file and computes no level of the tree.
    ///
    /// # Errors
    ///
    /// Fails when the file cannot be opened or read, when its bytes are not this key's tree cache,
    /// and when `next_leaf` is outside the key's range.
    pub fn from_cache_file(
        seed: Seed,
        public_key: &PublicKey,
        path: impl AsRef<Path>,
        offset: u64,
        next_leaf: Option<LeafIndex>,
    ) -> Result<Self, Error> {
        let file = File::open(path).map_err(|e| cache_file_error(&e))?;
        let expanded = LeanXmssExpandedSecretKey::from_cache_file(
            &seed,
            &public_key.0,
            file,
            offset,
            next_leaf,
        )
        .map_err(|e| match (e.kind(), next_leaf) {
            (io::ErrorKind::InvalidData, _) => Error::InvalidXmssCache,
            (io::ErrorKind::InvalidInput, Some(leaf_index)) => Error::XmssLeafIndex { leaf_index },
            _ => cache_file_error(&e),
        })?;
        Ok(Self { seed, expanded })
    }

    /// Returns the key's public key.
    #[must_use]
    pub fn public_key(&self) -> PublicKey {
        PublicKey(self.expanded.public_key())
    }

    /// The leaf indices the key signs at: every one unless [`pruned`](Self::pruned).
    #[must_use]
    pub fn leaf_indices(&self) -> RangeInclusive<LeafIndex> {
        self.expanded.leaf_indices()
    }

    /// Computes and keeps what a signature at `leaf_index` needs, so that [`Self::sign`] there
    /// does the work of the message only, and reads no file. Call it for the next leaf index after
    /// signing, out of the way of the next signature: the signature is the same with or without
    /// it. The key keeps the work of its last two signatures or preparations, and signatures at
    /// consecutive leaf indices share most of it.
    ///
    /// # Errors
    ///
    /// Fails when the leaf index is outside the key's range, and for a key loaded by
    /// [`Self::from_cache_file`], when its file can no longer be read or changed.
    pub fn prepare(&self, leaf_index: LeafIndex) -> Result<(), Error> {
        // The scheme's `prepare` panics there.
        if !self.leaf_indices().contains(&leaf_index) {
            return Err(Error::XmssLeafIndex { leaf_index });
        }
        self.expanded
            .prepare(leaf_index)
            .map_err(|e| cache_file_error(&e))
    }

    /// Signs a message at a leaf index.
    ///
    /// Never sign two different messages at the same leaf index.
    ///
    /// # Errors
    ///
    /// Fails when the leaf index is outside the key's range, and for a key loaded by
    /// [`Self::from_cache_file`], when its file can no longer be read or changed.
    ///
    /// # Panics
    ///
    /// Panics when none of `2^32` randomizers gives an admissible encoding, which happens with
    /// probability below `exp(-2^15)`.
    pub fn sign(&self, message: &Message, leaf_index: LeafIndex) -> Result<Signature, Error> {
        // The scheme's `sign` panics there.
        if !self.leaf_indices().contains(&leaf_index) {
            return Err(Error::XmssLeafIndex { leaf_index });
        }
        xmss_try_sign(&self.expanded, message, leaf_index)
            .map(Signature)
            .map_err(|e| cache_file_error(&e))
    }
}

/// The error of a tree cache file that cannot be read, or changed.
fn cache_file_error(error: &io::Error) -> Error {
    Error::XmssCacheFile {
        reason: error.to_string(),
    }
}

impl Drop for SecretKey {
    fn drop(&mut self) {
        lean_xmss::internals::wipe(&mut self.seed);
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
