//! The shift sumcheck (`verifier`'s `verify_shift`): the `KECCAK` table's claims at its point on the output words and
//! on the previous row's output lanes become one claim on the output words at a fresh point.

use primitives::field::{F64, F128};
use primitives::hash::STATE_LANES;
use primitives::multilinear::{eq_table, mle_eval_par, product_sumcheck};
use primitives::transcript::ProverState;
use verifier::SHIFT_WORD_BITS;
use verifier::keccak::OUTPUT_WORDS;

/// Prove `sum_r eq(tau, r) O(r) + next(r, tau) P(r)` for the weighted sums `O` of the output words `out` and `P` of
/// their lanes, `next(r, tau)` being 1 at `tau = r + 1`, and return the point it ends at with the output words there.
pub(crate) fn prove_shift(ps: &mut ProverState, tau: &[F128], out: &[&[F64]]) -> (Vec<F128>, [F128; OUTPUT_WORDS]) {
    assert_eq!(out.len(), OUTPUT_WORDS);
    let n = 1usize << tau.len();
    let weights = eq_table(&ps.sample_vec(SHIFT_WORD_BITS));
    let half = 1 << (SHIFT_WORD_BITS - 1);
    // Rows of two: eq(tau, .) and its shift down a row, against the two weighted sums of the words.
    let eq = eq_table(tau);
    let a = parallel::map_collect(n, |r| [eq[r], if r + 1 < n { eq[r + 1] } else { F128::ZERO }]);
    let b = parallel::map_collect(n, |r| {
        let own: F128 = (0..OUTPUT_WORDS).map(|w| weights[w].mul_base(out[w][r])).sum();
        let previous: F128 = (0..STATE_LANES).map(|w| weights[half + w].mul_base(out[w][r])).sum();
        [own, previous]
    });
    let (_, _, point) = product_sumcheck(ps, a.into_flattened(), b.into_flattened(), 2, F128::ONE);
    let words: [F128; OUTPUT_WORDS] = std::array::from_fn(|w| mle_eval_par(out[w], &point));
    ps.add_scalars(&words);
    (point, words)
}
