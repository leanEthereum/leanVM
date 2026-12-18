//! Prover of leanPCS. [`commit`] commits to `2^n` words of `K`. [`open`] proves the value of their multilinear
//! extension at a point of `E^n`, a [`PcsClaim`].

mod whir;

#[cfg(test)]
mod tests;

use lean_pcs_verifier::{Commitment, Digest, LOG_INV_RATE, Level, PcsClaim, claim_seed, ladder, ood_points};
use primitives::field::{Acc8, F64, F64x8, F192, F192x8, dot};
use primitives::multilinear::eq_table;
use primitives::transcript::ProverState;
use rand::CryptoRng;
use verifier::E;
use whir::{Oracle, prove_whir, sample_lane_randomness};

/// The committed words and the prover's state for [`open`].
pub struct Committed {
    commitment: Commitment,
    levels: Vec<Level>,
    words: Vec<F64>,
    /// The seed and mask cells of the lanes of level 0.
    seed_mask: Vec<F64>,
    /// The evaluations of the lanes of level 0 at the last `main_vars` coordinates of each out-of-domain point.
    ood_lane_evals: [Vec<F192>; 2],
    oracle: Oracle,
}

impl Committed {
    /// Returns the public commitment.
    pub fn commitment(&self) -> Commitment {
        self.commitment
    }
}

/// Evaluates each lane of level 0 at the main coordinates `point[fold..]`, then the polynomial at `point`. Word `i` is
/// cell `i >> fold` of lane `i mod 2^fold`.
fn evaluate_lanes(words: &[F64], point: &[F192], fold: usize) -> (Vec<F192>, F192) {
    let lanes = 1 << fold;
    let lo = (point.len() - fold) / 2;
    let (low, high) = (eq_table(&point[fold..][..lo]), eq_table(&point[fold + lo..]));
    let lane_evals = parallel::map_reduce(
        high.len(),
        || vec![F192::ZERO; lanes],
        |k| {
            let mut acc = vec![Acc8::ZERO; lanes / 8];
            for (j, &eq) in low.iter().enumerate() {
                let (cell, scale) = (&words[(k << lo | j) * lanes..][..lanes], F192x8::splat(eq));
                for (acc, cell) in acc.iter_mut().zip(cell.as_chunks::<8>().0) {
                    *acc += scale.mul_base_unreduced(F64x8::from_array(cell));
                }
            }
            let sums = acc.into_iter().flat_map(|acc| acc.reduce().to_array());
            sums.map(|sum| high[k] * sum).collect()
        },
        |x, y| x.iter().zip(&y).map(|(&a, &b)| a + b).collect(),
    );
    let eval = dot(&lane_evals, &eq_table(&point[..fold]));
    (lane_evals, eval)
}

/// Commits to `2^n` words at rate `1/2`, for `16 <= n <= 32`.
///
/// Use fresh randomness for each commitment. The honest-verifier zero-knowledge statement does not hide the number of
/// words or the commitment's two evaluations.
///
/// # Panics
///
/// If the length is not an admitted power of two.
pub fn commit(words: Vec<F64>, rng: &mut impl CryptoRng) -> Committed {
    commit_at_rate(words, LOG_INV_RATE, rng)
}

/// Commits at rate `2^-log_inv_rate` with the randomness requirements of [`commit`].
///
/// # Panics
///
/// If the size or rate is unsupported.
#[doc(hidden)]
pub fn commit_at_rate(words: Vec<F64>, log_inv_rate: usize, rng: &mut impl CryptoRng) -> Committed {
    let _span = tracing::info_span!("Commit").entered();
    assert!(words.len().is_power_of_two(), "2^n words");
    let n = words.len().trailing_zeros() as u8;
    let levels = ladder(n.into(), log_inv_rate).expect("a supported number of words");
    let level = &levels[0];
    let seed_mask: Vec<F64> = sample_lane_randomness(level, rng);
    let oracle = Oracle::encode_initial(level, &words, &seed_mask);
    let root = Digest(oracle.tree.root());
    let evaluations = tracing::info_span!("OOD").in_scope(|| {
        ood_points(n, &root).map(|ood_point| {
            let ood_point: Vec<F192> = ood_point.into_iter().map(F192::from).collect();
            evaluate_lanes(&words, &ood_point, level.fold)
        })
    });
    let ood = evaluations.each_ref().map(|&(_, value)| E::from(value));
    Committed {
        commitment: Commitment { root, ood },
        levels,
        words,
        seed_mask,
        ood_lane_evals: evaluations.map(|(lane_evals, _)| lane_evals),
        oracle,
    }
}

/// Opens the committed polynomial at `point` and returns the evaluation claim and its proof.
///
/// Use fresh randomness for each opening. The opening takes the commitment by value, because the honest-verifier
/// zero-knowledge statement covers one opening per commitment.
///
/// # Panics
///
/// If `point` does not have `n` coordinates or all the pad weights of a code switch are zero.
pub fn open(committed: Committed, point: &[E], rng: &mut impl CryptoRng) -> (PcsClaim, Vec<u8>) {
    let level = &committed.levels[0];
    let n = level.main_vars + level.fold;
    assert_eq!(point.len(), n, "a point of n coordinates");
    let claim_point = point.to_vec();
    let point: Vec<F192> = point.iter().map(|&x| F192::from(x)).collect();
    let (lane_evals, value) =
        tracing::info_span!("Lanes").in_scope(|| evaluate_lanes(&committed.words, &point, level.fold));
    let claim = PcsClaim {
        commitment: committed.commitment,
        point: claim_point,
        value: E::from(value),
    };
    let [iv, public_input] = claim_seed(&claim).map(|half| half.words());
    let mut ps = ProverState::new(iv, public_input);
    prove_whir(&mut ps, committed, point, lane_evals, rng);
    (claim, ps.into_proof())
}
