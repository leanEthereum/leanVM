//! The prover of leanPCS. [`commit`] commits to `2^n` words of `K`. [`open`] proves the value of their multilinear
//! extension at a point of `E^n`, a [`PcsClaim`]. The commitment and the opening are leanVM's WHIR prover (`pcs`), in
//! a Merkle tree of SHAKE256-320.

#[cfg(test)]
mod tests;

use std::mem::MaybeUninit;

use fiat_shamir_prover::ProverState;
use pcs::stack_open::{StackClaim, open_points};
use pcs::whir::{ProverData, TreeHash, commit_oracle};
use primitives::field::F192;
use primitives::hash::{STATE_LANES, shake256_320_hash_many_from_state_uninit};
use primitives::multilinear::mle_eval_par;
use verifier::{E, WhirConfig};

use crate::{Commitment, DIGEST_BYTES, Digest, LOG_INV_RATE, PcsClaim, claim_seed, config, ood_point};

/// The words [`commit`] takes.
pub use primitives::field::F64;

/// The hash of leanPCS's trees, SHAKE256-320.
struct Shake256_320;

// SAFETY: `shake256_320_hash_many_from_state_uninit` writes every byte of `out`, or panics on inputs of the wrong
// length.
#[allow(unsafe_code)]
unsafe impl TreeHash<DIGEST_BYTES> for Shake256_320 {
    fn hash_many(data: &[u8], len: usize, state: &[u64; STATE_LANES], out: &mut [MaybeUninit<u8>]) {
        shake256_320_hash_many_from_state_uninit(data, len, state, out);
    }

    /// A root travels as two scalars: its first three words, then its last two and a zero word.
    fn add_root(ps: &mut ProverState, root: &[u8; DIGEST_BYTES]) {
        let [w0, w1, w2, w3, w4] = Digest(*root).words();
        ps.add_scalars(&[F192::new(w0, w1, w2), F192::new(w3, w4, 0)]);
    }
}

/// A point of `E^n` in the prover's field.
fn field_point(point: &[E]) -> Vec<F192> {
    point.iter().map(|&x| F192::from(x)).collect()
}

/// The committed words and the prover's state for [`open`].
pub struct Committed {
    commitment: Commitment,
    config: WhirConfig,
    words: Vec<F64>,
    oracle: ProverData<DIGEST_BYTES, Shake256_320>,
}

impl Committed {
    /// Returns the public commitment.
    pub fn commitment(&self) -> Commitment {
        self.commitment
    }
}

/// Commits to `2^n` words at rate `1/2`, for `16 <= n <= 32`. The process's thread pool starts here, if nothing started
/// it: set its thread count first (`lean_vm::setup`).
///
/// # Panics
///
/// If the length is not an admitted power of two.
pub fn commit(words: Vec<F64>) -> Committed {
    let _span = tracing::info_span!("Commit").entered();
    assert!(words.len().is_power_of_two(), "2^n words");
    let n = words.len().trailing_zeros() as usize;
    let config = config(n).expect("a supported number of words");
    let oracle: ProverData<DIGEST_BYTES, Shake256_320> = commit_oracle(&words, n, LOG_INV_RATE);
    let root = Digest(oracle.root());
    let ood_point = field_point(&ood_point(n as u8, &root));
    let ood = tracing::info_span!("OOD").in_scope(|| mle_eval_par(&words, &ood_point));
    Committed {
        commitment: Commitment {
            root,
            ood: E::from(ood),
        },
        config,
        words,
        oracle,
    }
}

/// Opens the committed polynomial at `point` and returns the evaluation claim and its proof: one WHIR opening of the
/// claim and of the commitment's out-of-domain claim, batched by a challenge. A commitment opens once: commit again
/// for another point.
///
/// # Panics
///
/// If `point` does not have `n` coordinates, or if a grind finds no nonce below [`fiat_shamir_prover::GRIND_TRIES`].
pub fn open(committed: Committed, point: &[E]) -> (PcsClaim, Vec<u8>) {
    let Committed {
        commitment,
        config,
        words,
        oracle,
    } = committed;
    assert_eq!(point.len(), config.log_n, "a point of n coordinates");
    let low_point = field_point(point);
    let value = tracing::info_span!("Evaluate").in_scope(|| mle_eval_par(&words, &low_point));
    let ood_point = field_point(&ood_point(config.log_n as u8, &commitment.root));
    let claim = PcsClaim {
        commitment,
        point: point.to_vec(),
        value: E::from(value),
    };
    let [iv, public_input] = claim_seed(&claim).map(|half| half.words());
    let mut ps = ProverState::new(iv, public_input);
    let epsilon = ps.sample();
    let claims =
        [(low_point, value), (ood_point, F192::from(commitment.ood))].map(|(low_point, value)| StackClaim::Point {
            offset: 0,
            low_point,
            value,
        });
    open_points(&mut ps, &config, oracle, words, &claims, &[F192::ONE, epsilon]).expect("a grind finds a nonce");
    (claim, ps.into_proof())
}
