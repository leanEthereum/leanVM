//! The prover of leanPCS. [`commit`] commits to `2^n` words of `K`. [`open`] proves the value of their multilinear
//! extension at a point of `E^n`, a [`LeanPcsClaim`]. Committing and opening are leanVM's WHIR prover, in a
//! Merkle tree of SHAKE256-320, in the fastest CPU tier (`dispatch::TieredProver`).

#[cfg(test)]
mod tests;

use dispatch::{ShakeOracle, TieredProver};
use verifier::{E, WhirConfig};

use crate::{Commitment, Digest, LOG_INV_RATE, LeanPcsClaim, claim_seed, config, ood_point};

/// The committed words and the prover's state for [`open`].
pub struct Committed {
    commitment: Commitment,
    config: WhirConfig,
    words: Vec<u64>,
    oracle: ShakeOracle,
}

impl Committed {
    /// Returns the public commitment.
    pub fn commitment(&self) -> Commitment {
        self.commitment
    }
}

/// Commits to `2^n` words at rate `1/2`, for `n` from [`MIN_VARIABLES`](crate::MIN_VARIABLES) to
/// [`MAX_VARIABLES`](crate::MAX_VARIABLES). Bit `i` of a word is its coefficient of `x^i`. The process's thread pool
/// starts here, if nothing started it: set its thread count first (`lean_vm::setup`).
///
/// # Panics
///
/// If the length is not an admitted power of two.
pub fn commit(words: Vec<u64>) -> Committed {
    let _span = tracing::info_span!("Commit").entered();
    assert!(words.len().is_power_of_two(), "2^n words");
    let n = words.len().trailing_zeros() as usize;
    let config = config(n).expect("a supported number of words");
    let (oracle, root) = TieredProver::commit_shake(&words, LOG_INV_RATE);
    let root = Digest(root);
    let ood = tracing::info_span!("OOD").in_scope(|| TieredProver::mle_eval(&words, &ood_point(n as u8, &root)));
    Committed {
        commitment: Commitment { root, ood },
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
/// If `point` does not have `n` coordinates, or if a grind finds no nonce below `fiat_shamir_prover::GRIND_TRIES`.
pub fn open(committed: Committed, point: &[E]) -> (LeanPcsClaim, Vec<u8>) {
    let Committed {
        commitment,
        config,
        words,
        oracle,
    } = committed;
    assert_eq!(point.len(), config.log_n, "a point of n coordinates");
    let value = tracing::info_span!("Evaluate").in_scope(|| TieredProver::mle_eval(&words, point));
    let ood_point = ood_point(config.log_n as u8, &commitment.root);
    let claim = LeanPcsClaim {
        commitment,
        point: point.to_vec(),
        value,
    };
    let seed = claim_seed(&claim).map(|half| half.words());
    let proof = oracle.open(words, &config, seed, [(point, value), (&ood_point, commitment.ood)]);
    (claim, proof)
}
