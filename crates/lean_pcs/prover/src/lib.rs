//! Prover of leanPCS. [`commit`] commits to `2^n` words of `K`. [`open`] proves the value of their multilinear
//! extension at a point of `E^n`, a [`PcsClaim`]. The commitment and the opening are leanVM's WHIR prover (`pcs`), in
//! a Merkle tree of SHAKE256-320.

pub mod zk;

#[cfg(test)]
mod tests;

use std::mem::MaybeUninit;

use fiat_shamir_prover::ProverState;
use lean_pcs_verifier::{Commitment, DIGEST_BYTES, Digest, LOG_INV_RATE, PcsClaim, claim_seed, config, ood_point};
use pcs::stack_open::{StackClaim, open_points};
use pcs::whir::{ProverData, TreeHash, commit_oracle};
use primitives::field::{F64, F192};
use primitives::hash::{STATE_LANES, shake256_hash_many_from_state_uninit};
use primitives::multilinear::mle_eval_par;
use verifier::{E, WhirConfig};

/// The trees of leanPCS, of SHAKE256-320.
struct ShakeTree;

// SAFETY: `shake256_hash_many_from_state_uninit` writes every byte of `out`, or panics on inputs of the wrong length.
unsafe impl TreeHash<DIGEST_BYTES> for ShakeTree {
    fn hash_many(data: &[u8], len: usize, state: &[u64; STATE_LANES], out: &mut [MaybeUninit<u8>]) {
        shake256_hash_many_from_state_uninit(data, len, state, out, DIGEST_BYTES);
    }

    /// A root travels as two scalars: its first three words, then its last two and a zero word.
    fn add_root(ps: &mut ProverState, root: &[u8; DIGEST_BYTES]) {
        let [w0, w1, w2, w3, w4] = Digest(*root).words();
        ps.add_scalars(&[F192::new(w0, w1, w2), F192::new(w3, w4, 0)]);
    }
}

/// The committed words and the prover's state for [`open`].
pub struct Committed {
    commitment: Commitment,
    config: WhirConfig,
    words: Vec<F64>,
    /// The out-of-domain point of the commitment.
    ood_point: Vec<F192>,
    oracle: ProverData<DIGEST_BYTES, ShakeTree>,
}

impl Committed {
    /// Returns the public commitment.
    pub fn commitment(&self) -> Commitment {
        self.commitment
    }
}

/// Commits to `2^n` words at rate `1/2`, for `16 <= n <= 32`.
///
/// # Panics
///
/// If the length is not an admitted power of two.
pub fn commit(words: Vec<F64>) -> Committed {
    commit_at_rate(words, LOG_INV_RATE)
}

/// Commits at rate `2^-log_inv_rate`.
///
/// # Panics
///
/// If the size or rate is unsupported.
#[doc(hidden)]
pub fn commit_at_rate(words: Vec<F64>, log_inv_rate: usize) -> Committed {
    let _span = tracing::info_span!("Commit").entered();
    assert!(words.len().is_power_of_two(), "2^n words");
    let n = words.len().trailing_zeros() as usize;
    let config = config(n, log_inv_rate).expect("a supported number of words");
    let oracle: ProverData<DIGEST_BYTES, ShakeTree> = commit_oracle(&words, n, log_inv_rate);
    let root = Digest(oracle.root());
    let ood_point: Vec<F192> = ood_point(n as u8, &root).into_iter().map(F192::from).collect();
    let ood = tracing::info_span!("OOD").in_scope(|| mle_eval_par(&words, &ood_point));
    Committed {
        commitment: Commitment {
            root,
            ood: E::from(ood),
        },
        config,
        words,
        ood_point,
        oracle,
    }
}

/// Opens the committed polynomial at `point` and returns the evaluation claim and its proof: one WHIR opening of the
/// claim and of the commitment's out-of-domain claim, batched by a challenge.
///
/// # Panics
///
/// If `point` does not have `n` coordinates, or if a grind finds no nonce below [`fiat_shamir_prover::GRIND_TRIES`].
pub fn open(committed: Committed, point: &[E]) -> (PcsClaim, Vec<u8>) {
    let Committed {
        commitment,
        config,
        words,
        ood_point,
        oracle,
    } = committed;
    assert_eq!(point.len(), ood_point.len(), "a point of n coordinates");
    let field_point: Vec<F192> = point.iter().map(|&x| F192::from(x)).collect();
    let value = tracing::info_span!("Evaluate").in_scope(|| mle_eval_par(&words, &field_point));
    let claim = PcsClaim {
        commitment,
        point: point.to_vec(),
        value: E::from(value),
    };
    let [iv, public_input] = claim_seed(&claim).map(|half| half.words());
    let mut ps = ProverState::new(iv, public_input);
    let epsilon = ps.sample();
    let claims =
        [(field_point, value), (ood_point, F192::from(commitment.ood))].map(|(low_point, value)| StackClaim::Point {
            offset: 0,
            low_point,
            value,
        });
    open_points(&mut ps, &config, oracle, words, &claims, &[F192::ONE, epsilon]).expect("a grind finds a nonce");
    (claim, ps.into_proof())
}
