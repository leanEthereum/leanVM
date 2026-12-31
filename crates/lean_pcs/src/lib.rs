//! leanPCS, a polynomial commitment scheme with [`SECURITY_BITS`] bits of security: leanVM's WHIR opening
//! (`verifier::verify_whir`) in a Merkle tree of SHAKE256-320 ([`shake256_320`]), with the parameters of [`config`]. It
//! is not zero knowledge: an opening proof reveals linear functions of the words.
//!
//! It follows [leanPCS](https://github.com/leanEthereum/leanPCS) at commit
//! `67e63be30398cc1df4e22c23dea1b7b01f6a5ade`, except that a leaf of the commitment's tree lists its lanes from lane 0,
//! where that commit lists them from the last. The formats of a claim, an opening proof and a statement are that
//! commit's, but the same words have another root, so neither verifies the other's opening proofs.

#![forbid(unsafe_code)]

mod hash;
mod params;
mod prover;
mod statement;

pub use hash::{DIGEST_BYTES, Digest, ShakePath, shake256_320};
pub use params::{
    INITIAL_REDUCTION, LOG_INV_RATE, MAX_VARIABLES, MIN_VARIABLES, SECURITY_BITS, SUBSEQUENT_FOLD, config,
};
#[doc(hidden)]
pub use prover::options;
pub use prover::{Committed, commit, open};
#[doc(hidden)]
pub use statement::tag32;
pub use statement::{CLAIM_TAG, MAX_CLAIMS_PER_STATEMENT, STATEMENT_BYTES, STATEMENT_TAG, statement};

use hash::ShakeTree;
use verifier::{E, INITIAL_FOLDING_FACTOR, Transcript, VerifierError, WhirConfig, eq_eval, require, verify_whir};

/// The bytes of an element of `E` in a claim.
pub const EXT_BYTES: usize = size_of::<E>();

/// The version of the claim's bytes.
pub const VERSION: u8 = 1;

/// The bytes of a claim of `n` variables: `66 + 24 n`.
#[doc(hidden)]
pub const fn claim_len(n: usize) -> usize {
    2 + DIGEST_BYTES + EXT_BYTES * (n + 1)
}

/// The commitment to `2^n` words of `K`, as the multilinear polynomial `f` that takes word `i` at the bits of `i`, bit
/// 0 first. The opening proof's level 0 is analysed in the unique-decoding regime, so the root binds at most one
/// polynomial (except with the knowledge-soundness error), and each claim on one commitment is a claim on the same
/// polynomial.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Commitment {
    /// The Merkle root of the encoded words.
    pub root: Digest,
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

/// The bytes of `c_0 + c_1 y + c_2 y^2` in a claim: the big-endian integer `c_0 + c_1 2^64 + c_2 2^128`.
#[doc(hidden)]
pub fn element_bytes(x: E) -> [u8; EXT_BYTES] {
    let mut bytes = x.to_bytes();
    bytes.reverse();
    bytes
}

/// The element of `E` whose bytes are `bytes`, the inverse of [`element_bytes`].
#[doc(hidden)]
pub fn element_of_bytes(bytes: &[u8; EXT_BYTES]) -> E {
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

    /// Encodes the claim: `VERSION || n || root || point || value`, a byte each for `VERSION` and `n`. The byte `n` is
    /// [`n`](Self::n) modulo 256: [`verify`] refuses a claim of more than 255 coordinates.
    pub fn encode(&self) -> Vec<u8> {
        let elements = self.point.iter().chain([&self.value]);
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
        if version != VERSION || config(n.into()).is_none() || elements.len() != usize::from(n) + 1 {
            return None;
        }
        let mut point: Vec<E> = elements.iter().map(element_of_bytes).collect();
        let value = point.pop()?;
        Some(Self {
            commitment: Commitment { root: Digest(root) },
            point,
            value,
        })
    }
}

/// The seed of the opening proof's transcript, its IV then its public input: the SHAKE256-320 hash of the encoded
/// claim, then 24 zero bytes.
#[doc(hidden)]
pub fn claim_seed(claim: &LeanPcsClaim) -> [verifier::Digest; 2] {
    let mut seed = [[0u8; 32]; 2];
    seed.as_flattened_mut()[..DIGEST_BYTES].copy_from_slice(&shake256_320(&claim.encode()).0);
    seed.map(verifier::Digest)
}

/// Verifies the opening proof on `config`, in `tree`: one WHIR opening of the claim, every lane of level 0 committed.
/// Returns the scalars read.
fn verify_read(
    tree: &mut ShakeTree,
    claim: &LeanPcsClaim,
    config: &WhirConfig,
    proof: &[u8],
) -> Result<Vec<E>, VerifierError> {
    require(config.log_n == claim.n(), VerifierError::WhirShape)?;
    let [iv, public_input] = claim_seed(claim);
    let mut transcript = Transcript::new(proof, iv, public_input, true);
    let weight = |x: &[E]| eq_eval(&claim.point, x);
    let lanes = 1 << INITIAL_FOLDING_FACTOR;
    let root = claim.commitment.root;
    verify_whir(&mut transcript, tree, config, lanes, claim.value, root, &weight)?;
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
