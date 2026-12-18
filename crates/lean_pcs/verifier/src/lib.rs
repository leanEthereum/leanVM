//! Verifier of leanPCS, a polynomial commitment scheme with honest-verifier zero knowledge and [`SECURITY_BITS`] bits
//! of security: the round-by-round error of each verifier message, and the collision resistance of its hash,
//! SHAKE256-320 ([`shake256_320`]).
//!
//! A commitment binds `2^n` words of `K`. Let `f` be the multilinear polynomial in `n` variables that takes word `i`
//! at the bits of `i`, bit 0 first. A claim states that `f` takes `value` at `point`.
//!
//! ```text
//! claim      = VERSION (1 byte) || n (1 byte) || commitment || point (n elements of E) || value (1 element of E)
//! commitment = root (40 bytes) || ood (2 elements of E)
//! ```
//!
//! An element `c_0 + c_1 y + c_2 y^2` of `E` is the big-endian integer `c_0 + c_1 2^64 + c_2 2^128` in 24 bytes, the
//! low 24 bytes of the 256-bit EVM integer.
//!
//! `root` is the Merkle root of the encoded words. `ood` holds the values of `f` at the two out-of-domain points that
//! `n` and `root` fix. The root alone leaves a short list of polynomials. Except with the knowledge-soundness error,
//! `ood` selects at most one of them, so each claim on one commitment is a claim on the same polynomial. One opening of
//! a commitment hides the words from an honest verifier, but not `value` and `ood`.
//!
//! [`verify`] checks the opening proof of a claim, which opens `value` and `ood` together. The protocol is adapted from
//! [ZOOK](https://eprint.iacr.org/2026/391), Construction 11.1.

#![forbid(unsafe_code)]

mod hash;
mod whir;

pub use hash::{DIGEST_BYTES, Digest, shake256_320};
pub use whir::{GRINDING_BITS, Level, MAX_VARIABLES, MIN_VARIABLES, SECURITY_BITS, ladder};
#[doc(hidden)]
pub use whir::{ladder_with_queries, mask_weight, to_coefficient_order};

use verifier::{E, K, Transcript, VerifierError};
use whir::verify_whir;

/// The degree of `E` over `K`, in words per element.
pub const EXT_DEG: usize = size_of::<E>() / size_of::<K>();

/// The bytes of an element of `E` in a claim.
pub const EXT_BYTES: usize = size_of::<E>();

/// The version of the claim's bytes. Version 1 commits at the rate exponent 1.
pub const VERSION: u8 = 1;

/// The rate exponent of [`VERSION`].
#[doc(hidden)]
pub const LOG_INV_RATE: usize = 1;

/// The commitment to `2^n` words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Commitment {
    /// The Merkle root of the encoded words.
    pub root: Digest,
    /// The two out-of-domain values of `f`.
    pub ood: [E; 2],
}

/// The polynomial of the `2^n` words committed in `commitment` takes `value` at `point`, which has `n` coordinates.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PcsClaim {
    pub commitment: Commitment,
    pub point: Vec<E>,
    pub value: E,
}

/// The big-endian bytes of an element of `E`.
fn element_bytes(x: E) -> [u8; EXT_BYTES] {
    let mut bytes = x.to_bytes();
    bytes.reverse();
    bytes
}

/// The element of `E` whose bytes are `bytes`, the inverse of [`element_bytes`].
fn element_of_bytes(bytes: &[u8; EXT_BYTES]) -> E {
    let [c_2, c_1, c_0] = bytes.as_chunks().0 else {
        unreachable!("three words")
    };
    E::new(
        u64::from_be_bytes(*c_0),
        u64::from_be_bytes(*c_1),
        u64::from_be_bytes(*c_2),
    )
}

impl PcsClaim {
    /// The number of coordinates `n` of the point.
    pub fn n(&self) -> usize {
        self.point.len()
    }

    /// Encodes the claim.
    pub fn encode(&self) -> Vec<u8> {
        let elements = (self.commitment.ood.iter()).chain(&self.point).chain([&self.value]);
        let mut bytes = vec![VERSION, self.n() as u8];
        bytes.extend(self.commitment.root.0);
        bytes.extend(elements.flat_map(|&x| element_bytes(x)));
        bytes
    }

    /// Decodes a claim, or returns `None` for another version, an unsupported `n` or a wrong length.
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let (&[version, n], rest) = bytes.split_first_chunk::<2>()?;
        let (&root, rest) = rest.split_first_chunk::<DIGEST_BYTES>()?;
        let (elements, []) = rest.as_chunks() else {
            return None;
        };
        if version != VERSION || ladder(n.into(), LOG_INV_RATE).is_none() || elements.len() != usize::from(n) + 3 {
            return None;
        }
        let mut elements = elements.iter().map(element_of_bytes);
        let ood = [elements.next()?, elements.next()?];
        let mut point: Vec<E> = elements.collect();
        let value = point.pop()?;
        Some(Self {
            commitment: Commitment {
                root: Digest(root),
                ood,
            },
            point,
            value,
        })
    }
}

/// The two out-of-domain points for `n` and `root`. Coordinate `b` of point `index` is the last [`EXT_BYTES`] bytes of
/// the SHAKE256-320 hash of `"leanPCS-ood" || VERSION || n || root || index || b`.
#[doc(hidden)]
pub fn ood_points(n: u8, root: &Digest) -> [Vec<E>; 2] {
    let coordinate = |index: u8, b: u8| {
        let digest = shake256_320(&[&b"leanPCS-ood"[..], &[VERSION, n], &root.0, &[index, b]].concat());
        element_of_bytes(digest.0.last_chunk().expect("a digest of 40 bytes"))
    };
    [0, 1].map(|index| (0..n).map(|b| coordinate(index, b)).collect())
}

/// The seed of the opening transcript, its IV then its public input: the five words of the SHAKE256-320 hash of the
/// encoded claim, then three zero words, which the first permutation of the sponge takes in its first eight lanes.
#[doc(hidden)]
pub fn claim_seed(claim: &PcsClaim) -> [verifier::Digest; 2] {
    let mut seed = [[0u8; 32]; 2];
    seed.as_flattened_mut()[..DIGEST_BYTES].copy_from_slice(&shake256_320(&claim.encode()).0);
    seed.map(verifier::Digest)
}

/// The evaluation claim followed by the commitment's two out-of-domain claims.
fn initial_claims(claim: &PcsClaim, ood_points: [Vec<E>; 2]) -> [(Vec<E>, E); 3] {
    let [first_value, second_value] = claim.commitment.ood;
    let [first, second] = ood_points;
    [
        (claim.point.clone(), claim.value),
        (first, first_value),
        (second, second_value),
    ]
}

/// Verifies the opening on `levels`.
///
/// # Errors
///
/// Returns the error of the first check that fails.
#[doc(hidden)]
pub fn verify_levels(claim: &PcsClaim, levels: &[Level], proof: &[u8]) -> Result<(), VerifierError> {
    let ood_points = ood_points(claim.n() as u8, &claim.commitment.root);
    let [iv, public_input] = claim_seed(claim);
    let mut transcript = Transcript::new(proof, iv, public_input, true);
    verify_whir(
        &mut transcript,
        levels,
        claim.commitment.root,
        initial_claims(claim, ood_points),
    )?;
    transcript.finish().map(drop)
}

/// Verifies the opening at the rate exponent `log_inv_rate`.
///
/// # Errors
///
/// Returns the error of the first check that fails.
#[doc(hidden)]
pub fn verify_at_rate(claim: &PcsClaim, log_inv_rate: usize, proof: &[u8]) -> Result<(), VerifierError> {
    let levels = ladder(claim.n(), log_inv_rate).ok_or(VerifierError::WhirShape)?;
    verify_levels(claim, &levels, proof)
}

/// Verifies the opening of `claim` at the rate of [`VERSION`].
pub fn verify(claim: &PcsClaim, proof: &[u8]) -> bool {
    verify_at_rate(claim, LOG_INV_RATE, proof).is_ok()
}
