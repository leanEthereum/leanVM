//! leanSPHINCS: a stateless hash-based signature.
//!
//! Normative source: the leanSPHINCS specification, <https://github.com/ethereum/lean-sphincs>,
//! which follows the layout of FIPS 205 (SLH-DSA) with Keccak-256 as the hash.
//!
//! ```text
//!     hash         Keccak-256, truncated to n = 20 bytes
//!     few-time     FORS: 17 trees of height 10 sign the message
//!     one-time     WOTS+C: w = 16, v = 40 chains, digit sum T = 375
//!     hypertree    three layers of WOTS+C trees, heights 5, 5 and 20 from the bottom,
//!                  sign the FORS key up to the public key
//!     kept         the first 2^10 leaves of the top tree, surrogates above them
//!     limit        at most 130,687 messages per key
//!     verify       920 Keccak permutations
//! ```
//!
//! The message digest picks the FORS instance and its leaves, so no state is kept between
//! signatures.
//!
//! - The secret key is one 32-byte seed, all of the key.
//! - Key generation builds the kept part of the top tree, its first `2^10` one-time keys, about
//!   629 thousand Keccak permutations, to get the public key.
//! - Signing builds the kept part again, searches a randomizer whose index lands in it, then
//!   builds the FORS instance and the two lower trees.

use std::fmt;

use lean_sphincs::{
    key_gen, sign as sphincs_sign, LeanSphincsPublicKey, LeanSphincsSignature,
    SecretKey as UpstreamSecretKey, PUB_KEY_SIZE, SECRET_KEY_LEN as UPSTREAM_SECRET_KEY_LEN,
    SIGNATURE_LIMIT as UPSTREAM_SIGNATURE_LIMIT, SIG_SIZE,
};

use crate::{Encoding, Error, Message, PUBLIC_KEY_LEN};

/// Byte length of a seed, which derives `PK.seed`, `SK.prf` and every secret.
pub const SEED_LEN: usize = UPSTREAM_SECRET_KEY_LEN;

/// Byte length of an encoded secret key, which is its seed.
pub const SECRET_KEY_LEN: usize = SEED_LEN;

/// Byte length of an encoded signature.
///
/// ```text
///     randomizer        20
///     FORS openings   3740 = 17 trees * (secret 20 + 10 path nodes * 20)
///     bottom layer     904 = counter 4 + 40 chain values * 20 + 5 path nodes * 20
///     middle layer     904   same layout
///     top layer       1204 = counter 4 + 40 chain values * 20 + 20 path nodes * 20
///     total           6772
/// ```
pub const SIGNATURE_LEN: usize = SIG_SIZE;

/// The most messages a key may sign.
pub const SIGNATURE_LIMIT: u64 = UPSTREAM_SIGNATURE_LIMIT;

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
    /// Every 40-byte string is a well-formed key.
    ///
    /// # Errors
    ///
    /// Fails when the input is not 40 bytes long.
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
    /// `wrapperStackSize` bytes of stack below its entry (20048 on `x86_64`, 19904 on `aarch64`;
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

/// A leanSPHINCS secret key.
///
/// Dropping it wipes its seed, best effort.
pub struct SecretKey {
    /// The seed, all of the key.
    seed: Seed,
    /// The public key, kept because rebuilding it builds the kept part of the top tree.
    public_key: LeanSphincsPublicKey,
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

    /// Derives a key from its seed, deterministically.
    ///
    /// The seed is the whole secret. This builds the kept part of the top tree, its first `2^10`
    /// one-time keys, about 629 thousand Keccak permutations, on one thread.
    #[must_use]
    pub fn from_seed(seed: Seed) -> Self {
        let public_key = key_gen(&seed);
        Self { seed, public_key }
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
        PublicKey(self.public_key)
    }

    /// Signs a message.
    ///
    /// Signing is deterministic: the randomizer derives from the seed and the message. A key
    /// signs at most [`SIGNATURE_LIMIT`] messages. Each call builds the kept part of the top tree
    /// again, about 629 thousand Keccak permutations, before the signature's own.
    ///
    /// # Panics
    ///
    /// Panics when none of `2^32` randomizers gives an index in the kept part of the top tree, or
    /// none of `2^32` encoding counters of a layer gives a codeword, each with probability below
    /// `2^-1000`.
    #[must_use]
    pub fn sign(&self, message: &Message) -> Signature {
        Signature(sphincs_sign(&self.seed, message))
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

/// A leanSPHINCS signature.
#[derive(Clone, PartialEq, Eq)]
pub struct Signature(pub(crate) LeanSphincsSignature);

impl Signature {
    /// Decodes a signature.
    ///
    /// Every 6772-byte string decodes, and re-encodes to the same bytes.
    ///
    /// # Errors
    ///
    /// Fails when the input is not 6772 bytes long.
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
        // 6772 bytes would drown a log line.
        f.debug_struct("Signature").finish_non_exhaustive()
    }
}
