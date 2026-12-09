//! The shift sumcheck (`verifier`'s `verify_shift`): the `KECCAK` table's claims at its point on the output words, the
//! input words and the previous row's words become claims on the output and input words at a fresh point.

use primitives::field::{F64, F128};
use primitives::multilinear::{eq_table, mle_eval_par, product_sumcheck};
use primitives::transcript::ProverState;
use verifier::keccak::{INPUT_WORDS, OUTPUT_WORDS, PREV_WORDS};
use verifier::{SHIFT_INPUT_BASE, SHIFT_PREV_BASE, SHIFT_WORD_BITS};

/// Prove `sum_r eq(tau, r) O(r) + next(r, tau) P(r)` for the weighted sums `O` of the output words `out` and the input
/// words `inputs` and `P` of the previous row's words, `next(r, tau)` being 1 at `tau = r + 1`, and return the point
/// it ends at with the output and input words there.
pub(crate) fn prove_shift(
    ps: &mut ProverState,
    tau: &[F128],
    out: &[&[F64]],
    inputs: &[&[F64]],
) -> (Vec<F128>, Vec<F128>, Vec<F128>) {
    assert!(out.len() == OUTPUT_WORDS && inputs.len() == INPUT_WORDS);
    let n = 1usize << tau.len();
    let weights = eq_table(&ps.sample_vec(SHIFT_WORD_BITS));
    // The previous row's weight on each output word.
    let mut prev_weights = vec![F128::ZERO; OUTPUT_WORDS];
    for (p, &w) in PREV_WORDS.iter().enumerate() {
        prev_weights[w] += weights[SHIFT_PREV_BASE + p];
    }
    // Rows of two: eq(tau, .) and its shift down a row, against the two weighted sums of the words.
    let eq = eq_table(tau);
    let a = parallel::map_collect(n, |r| [eq[r], if r + 1 < n { eq[r + 1] } else { F128::ZERO }]);
    let b = parallel::map_collect(n, |r| {
        let own: F128 = (0..OUTPUT_WORDS).map(|w| weights[w].mul_base(out[w][r])).sum::<F128>()
            + (0..INPUT_WORDS)
                .map(|v| weights[SHIFT_INPUT_BASE + v].mul_base(inputs[v][r]))
                .sum::<F128>();
        let previous: F128 = (0..OUTPUT_WORDS).map(|w| prev_weights[w].mul_base(out[w][r])).sum();
        [own, previous]
    });
    let (_, _, point) = product_sumcheck(ps, a.into_flattened(), b.into_flattened(), 2, F128::ONE);
    let words: Vec<F128> = out.iter().map(|w| mle_eval_par(w, &point)).collect();
    ps.add_scalars(&words);
    let input_words: Vec<F128> = inputs.iter().map(|w| mle_eval_par(w, &point)).collect();
    ps.add_scalars(&input_words);
    (point, words, input_words)
}
