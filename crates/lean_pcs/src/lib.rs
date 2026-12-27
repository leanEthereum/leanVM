//! leanPCS, a polynomial commitment scheme with [`SECURITY_BITS`] bits of security: the round-by-round error of each
//! verifier message, and the collision resistance of its hash, SHAKE256-320 ([`shake256_320`]).
//!
//! It follows [leanPCS](https://github.com/leanEthereum/leanPCS) at commit `78afe6408383550547aee57392aa265bd4aabab7`: a claim, an
//! opening and a statement have the same bytes there and here.
//!
//! A commitment binds `2^n` words of `K`. Let `f` be the multilinear polynomial in `n` variables that takes word `i`
//! at the bits of `i`, bit 0 first. A claim states that `f` takes `value` at `point`.
//!
//! ```text
//! claim      = VERSION (1 byte) || n (1 byte) || commitment || point (n elements of E) || value (1 element of E)
//! commitment = root (40 bytes) || ood (1 element of E)
//! ```
//!
//! An element `c_0 + c_1 y + c_2 y^2` of `E` is the big-endian integer `c_0 + c_1 2^64 + c_2 2^128` in 24 bytes, the
//! low 24 bytes of the 256-bit EVM integer.
//!
//! `root` is the Merkle root of the encoded words. `ood` is the value of `f` at the out-of-domain point that `n` and
//! `root` fix. The root alone leaves a short list of polynomials. Except with the knowledge-soundness error, `ood`
//! selects at most one of them, so each claim on one commitment is a claim on the same polynomial.
//!
//! [`verify`] checks the opening proof of a claim, which opens `value` and `ood` together. The protocol is leanVM's
//! WHIR opening (`verifier::verify_whir`) in a Merkle tree of SHAKE256-320, with the query counts and the fold grinds
//! of [`config`]. It is not zero knowledge: an opening proof reveals linear functions of the words.
//!
//! [`commit`] commits to the words and [`open`] proves a claim, with leanVM's WHIR prover, in the fastest CPU tier
//! (`dispatch`).

#![forbid(unsafe_code)]

mod hash;
mod params;
mod prover;
mod statement;

pub use hash::{DIGEST_BYTES, Digest, ShakePath, shake256_320};
pub use params::{
    INITIAL_REDUCTION, LOG_INV_RATE, MAX_VARIABLES, MIN_VARIABLES, SECURITY_BITS, SUBSEQUENT_FOLD, config,
};
pub use prover::{Committed, commit, open};
#[doc(hidden)]
pub use statement::tag32;
pub use statement::{CLAIM_TAG, MAX_CLAIMS_PER_STATEMENT, STATEMENT_BYTES, STATEMENT_TAG, statement};

use hash::ShakeTree;
use verifier::{
    E, INITIAL_FOLDING_FACTOR, Transcript, VerifierError, WhirConfig, eq_eval, keccak_hash, require, verify_whir,
};

/// The bytes of an element of `E` in a claim.
pub const EXT_BYTES: usize = size_of::<E>();

/// The version of the claim's bytes.
pub const VERSION: u8 = 1;

/// The commitment to `2^n` words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Commitment {
    /// The Merkle root of the encoded words.
    pub root: Digest,
    /// The out-of-domain value of `f`.
    pub ood: E,
}

/// The polynomial of the `2^n` words committed in `commitment` takes `value` at `point`, which has `n` coordinates.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeanPcsClaim {
    pub commitment: Commitment,
    pub point: Vec<E>,
    pub value: E,
}

/// `bytes` in hexadecimal.
#[cfg(test)]
pub(crate) fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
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

impl LeanPcsClaim {
    /// The number of coordinates `n` of the point.
    pub fn n(&self) -> usize {
        self.point.len()
    }

    /// Encodes the claim.
    ///
    /// The second byte is [`n`](Self::n) modulo 256. A claim of more than 255 coordinates is not a valid claim:
    /// [`verify`] refuses it, and its encoding does not give its number of coordinates.
    pub fn encode(&self) -> Vec<u8> {
        let elements = std::iter::once(&self.commitment.ood)
            .chain(&self.point)
            .chain([&self.value]);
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
        if version != VERSION || config(n.into()).is_none() || elements.len() != usize::from(n) + 2 {
            return None;
        }
        let mut elements = elements.iter().map(element_of_bytes);
        let ood = elements.next()?;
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

/// The tag of the hash that gives an out-of-domain point.
pub const OOD_TAG: &[u8] = b"leanPCS-ood";

/// The out-of-domain point for `n` and `root`. Its coordinate `b` is the last [`EXT_BYTES`] bytes of
/// `keccak256("leanPCS-ood" || VERSION || n || root || b)`.
pub(crate) fn ood_point(n: u8, root: &Digest) -> Vec<E> {
    let coordinate = |b: u8| {
        let digest = keccak_hash(&[OOD_TAG, &[VERSION, n], &root.0, &[b]].concat());
        element_of_bytes(digest.0.last_chunk().expect("a digest of 32 bytes"))
    };
    (0..n).map(coordinate).collect()
}

/// The seed of the opening proof's transcript, its IV then its public input: the five words of the SHAKE256-320 hash of
/// the encoded claim, then three zero words, which the first permutation of the sponge takes in its first eight lanes.
pub(crate) fn claim_seed(claim: &LeanPcsClaim) -> [verifier::Digest; 2] {
    let mut seed = [[0u8; 32]; 2];
    seed.as_flattened_mut()[..DIGEST_BYTES].copy_from_slice(&shake256_320(&claim.encode()).0);
    seed.map(verifier::Digest)
}

/// Verifies the opening proof on `config`, in `tree`: one WHIR opening of the claim and of the commitment's
/// out-of-domain claim, batched by a challenge `epsilon`, every lane of level 0 committed. Returns the scalars read.
fn verify_read(
    tree: &mut ShakeTree,
    claim: &LeanPcsClaim,
    config: &WhirConfig,
    proof: &[u8],
) -> Result<Vec<E>, VerifierError> {
    require(config.log_n == claim.n(), VerifierError::WhirShape)?;
    let commitment = &claim.commitment;
    let ood_point = ood_point(claim.n() as u8, &commitment.root);
    let [iv, public_input] = claim_seed(claim);
    let mut transcript = Transcript::new(proof, iv, public_input, true);
    let epsilon = transcript.sample();
    let target = claim.value + epsilon * commitment.ood;
    let weight = |x: &[E]| eq_eval(&claim.point, x) + epsilon * eq_eval(&ood_point, x);
    let lanes = 1 << INITIAL_FOLDING_FACTOR;
    verify_whir(&mut transcript, tree, config, lanes, target, commitment.root, &weight)?;
    Ok(transcript.finish()?.scalars)
}

/// Verifies the opening proof on `config`.
///
/// # Errors
///
/// Returns the error of the first check that fails.
#[doc(hidden)]
pub fn verify_with(claim: &LeanPcsClaim, config: &WhirConfig, proof: &[u8]) -> Result<(), VerifierError> {
    verify_read(&mut ShakeTree(None), claim, config, proof).map(drop)
}

/// What [`verify`] reads of an opening proof it accepts: the scalars, nonces included, in transcript order, and each
/// level's paths, one for each query, in the order sampled.
#[doc(hidden)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Replay {
    pub scalars: Vec<E>,
    pub paths: Vec<Vec<ShakePath>>,
}

/// Verifies the opening proof as [`verify`] does, and returns what it read.
///
/// # Errors
///
/// Returns the error of the first check that fails.
#[doc(hidden)]
pub fn replay(claim: &LeanPcsClaim, proof: &[u8]) -> Result<Replay, VerifierError> {
    let config = config(claim.n()).ok_or(VerifierError::WhirShape)?;
    let mut tree = ShakeTree(Some(Vec::new()));
    let scalars = verify_read(&mut tree, claim, &config, proof)?;
    let paths = tree.0.unwrap_or_default();
    Ok(Replay { scalars, paths })
}

/// Verifies the opening proof of `claim`.
pub fn verify(claim: &LeanPcsClaim, proof: &[u8]) -> bool {
    config(claim.n()).is_some_and(|config| verify_with(claim, &config, proof).is_ok())
}
