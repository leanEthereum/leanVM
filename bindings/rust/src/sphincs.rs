//! leanSPHINCS: a stateless hash-based signature.
//!
//! Normative source: the leanSPHINCS specification, `doc/lean_sphincs/`, which follows the
//! layout of FIPS 205 (SLH-DSA) with Keccak-256 as the hash.
//!
//! ```text
//!     hash         Keccak-256, truncated to n = 18 bytes
//!     few-time     FORS: 16 trees of height 10 sign the message
//!     one-time     WOTS+C: w = 16, v = 36 chains, digit sum T = 340
//!     hypertree    three layers of WOTS+C trees, heights 5, 5 and 18 from the bottom,
//!                  sign the FORS key up to the public key
//!     profile      standard: the signer keeps the first 2^10 leaves of the top tree
//!     limit        at most 340,000 messages per key
//!     verify       829 Keccak permutations
//! ```
//!
//! The message digest picks the FORS instance and its leaves, so no state is kept between
//! signatures.
//!
//! - The secret key is one 32-byte seed, all of the key.
//! - Keys use the standard profile, `lean_sphincs::Profile::Standard`, which enters the key
//!   derivation: the same seed gives another public key under another profile.
//! - Key generation builds the kept part of the top tree, its first `2^10` one-time keys, about
//!   565 thousand Keccak permutations, and the key keeps it.
//! - Signing searches a randomizer whose index lands in the kept part, then builds the FORS
//!   instance and the two lower trees.

use std::fmt;

use lean_sphincs::{
    key_gen, sign as sphincs_sign, LeanSphincsExpandedSecretKey, LeanSphincsPublicKey,
    LeanSphincsSignature, Profile, SecretKey as UpstreamSecretKey, PUB_KEY_SIZE,
    SECRET_KEY_LEN as UPSTREAM_SECRET_KEY_LEN, SIG_SIZE,
};

use crate::{Encoding, Error, Message, PUBLIC_KEY_LEN};

/// Byte length of a seed, which derives `PK.seed`, `SK.prf` and every secret.
pub const SEED_LEN: usize = UPSTREAM_SECRET_KEY_LEN;

/// Byte length of an encoded secret key, which is its seed.
pub const SECRET_KEY_LEN: usize = SEED_LEN;

/// Byte length of an encoded signature.
///
/// ```text
///     randomizer        18
///     FORS openings   3168 = 16 trees * (secret 18 + 10 path nodes * 18)
///     bottom layer     742 = counter 4 + 36 chain values * 18 + 5 path nodes * 18
///     middle layer     742   same layout
///     top layer        976 = counter 4 + 36 chain values * 18 + 18 path nodes * 18
///     total           5646
/// ```
pub const SIGNATURE_LEN: usize = SIG_SIZE;

/// The seed a key is derived from.
pub type Seed = [u8; SEED_LEN];

// The public key's size and the seed's type are `lean_sphincs`'s.
const _: () = assert!(PUBLIC_KEY_LEN == PUB_KEY_SIZE);
const _: fn(UpstreamSecretKey) -> Seed = |seed| seed;

/// A leanSPHINCS public key: `PK.seed`, the public parameter every hash is keyed with, and
/// `PK.root`, the root of the top tree.
///
/// Keys order by their encoded bytes, the order aggregate claims are sorted in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct PublicKey(pub(crate) LeanSphincsPublicKey);

impl PublicKey {
    /// Decodes a public key.
    ///
    /// Every 36-byte string is a well-formed key.
    ///
    /// # Errors
    ///
    /// Fails when the input is not 36 bytes long.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        let array = bytes.try_into().map_err(|_| Error::InvalidLength {
            encoding: Encoding::SphincsPublicKey,
            expected: PUBLIC_KEY_LEN,
            actual: bytes.len(),
        })?;
        Ok(Self(LeanSphincsPublicKey::from_bytes(array)))
    }

    /// Encodes the key as `PK.seed` followed by `PK.root`, the order of FIPS 205.
    #[must_use]
    pub fn to_bytes(&self) -> [u8; PUBLIC_KEY_LEN] {
        self.0.to_bytes()
    }

    /// Checks a signature of a message under this key.
    ///
    /// On Linux `x86_64` and `aarch64` this runs the proved verifier, whose wrapper uses
    /// `wrapperStackSize` bytes of stack below its entry (30176 on `x86_64`, 30032 on `aarch64`;
    /// `formal/lean_sig_asm/SphincsAsm/Statement/{X64,Arm}.lean`). A caller on a small custom stack
    /// also leaves headroom for its own frames and for the conversion frames of this method, which
    /// sit outside that budget.
    ///
    /// # Errors
    ///
    /// Fails when the signature does not verify.
    pub fn verify(&self, message: &Message, signature: &Signature) -> Result<(), Error> {
        let pk_bytes = self.0.to_bytes();
        let sig_bytes = signature.0.to_bytes();
        if proved_sphincs::verify_bytes(&pk_bytes, message, &sig_bytes) {
            Ok(())
        } else {
            Err(Error::SphincsVerify)
        }
    }
}

/// The profile of every key: the standard one, which signs at most 340,000 messages.
const PROFILE: Profile = Profile::Standard;

/// A leanSPHINCS secret key, under the standard profile.
///
/// Its memory is not zeroized on drop.
pub struct SecretKey {
    /// The seed, all of the key.
    seed: Seed,
    /// The seed's key under [`PROFILE`], kept because building it hashes the kept part of the
    /// top tree.
    key: LeanSphincsExpandedSecretKey,
}

impl SecretKey {
    /// Generates a key from the operating system's randomness.
    ///
    /// # Panics
    ///
    /// Panics when the operating system cannot supply randomness.
    #[must_use]
    pub fn generate() -> Self {
        Self::from_seed(crate::random_seed())
    }

    /// Derives a key from its seed, deterministically, under the standard profile.
    ///
    /// The seed is the whole secret. This builds the kept part of the top tree, its first `2^10`
    /// one-time keys, about 565 thousand Keccak permutations, on one thread.
    #[must_use]
    pub fn from_seed(seed: Seed) -> Self {
        let (key, _) = key_gen(&seed, PROFILE);
        Self { seed, key }
    }

    /// Decodes a key from its 32-byte seed.
    ///
    /// # Errors
    ///
    /// Fails when the input is not 32 bytes long.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        let seed = bytes.try_into().map_err(|_| Error::InvalidLength {
            encoding: Encoding::SphincsSecretKey,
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

    /// Returns the key's public key.
    #[must_use]
    pub fn public_key(&self) -> PublicKey {
        PublicKey(self.key.public_key())
    }

    /// Signs a message.
    ///
    /// Signing is deterministic: the randomizer derives from the seed and the message. A key
    /// signs at most 340,000 messages.
    ///
    /// # Panics
    ///
    /// Panics when none of `2^32` randomizers gives an index in the kept part of the top tree, or
    /// none of `2^32` encoding counters of a layer gives a codeword, each with probability below
    /// `2^-1000`.
    #[must_use]
    pub fn sign(&self, message: &Message) -> Signature {
        Signature(sphincs_sign(&self.key, message))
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

/// A leanSPHINCS signature.
#[derive(Clone, PartialEq, Eq)]
pub struct Signature(pub(crate) LeanSphincsSignature);

impl Signature {
    /// Decodes a signature.
    ///
    /// Every 5646-byte string decodes, and re-encodes to the same bytes.
    ///
    /// # Errors
    ///
    /// Fails when the input is not 5646 bytes long.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        let array = bytes.try_into().map_err(|_| Error::InvalidLength {
            encoding: Encoding::SphincsSignature,
            expected: SIGNATURE_LEN,
            actual: bytes.len(),
        })?;
        Ok(Self(LeanSphincsSignature::from_bytes(array)))
    }

    /// Encodes the signature.
    #[must_use]
    pub fn to_bytes(&self) -> [u8; SIGNATURE_LEN] {
        self.0.to_bytes()
    }
}

impl fmt::Debug for Signature {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // 5646 bytes would drown a log line.
        f.debug_struct("Signature").finish_non_exhaustive()
    }
}
