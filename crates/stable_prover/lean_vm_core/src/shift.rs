//! The shift sumcheck (`verifier`'s `verify_shift`): the `KECCAK` table's claims at its point on the output words, the
//! input words and the previous row's words become a claim on the output and one on the input words at a fresh point.

use primitives::field::{F64, F128};
use primitives::multilinear::{eq_table, mle_eval_par, product_sumcheck};
use primitives::transcript::ProverState;
use verifier::keccak::{BITS, INPUT_WORDS, OUTPUT_WORDS, PREV_WORDS, Window, input_word_windows, output_word_windows};
use verifier::{SHIFT_INPUT_BASE, SHIFT_PREV_BASE, SHIFT_WORD_BITS};

use crate::keccak::SLOT_LOG;

/// Prove `sum_r eq(tau, r) O(r) + next(r, tau) P(r)` for the weighted sums `O` of the output words `out` and the input
/// words `inputs` and `P` of the previous row's words, `next(r, tau)` being 1 at `tau = r + 1`, and send the input
/// words' share at the point it ends at. Returns the two claims there: the Keccak reduction's claim on the output, a
/// weight per bit, and its claim on the committed block, a weight per slot and bit.
pub(crate) fn prove_shift(
    ps: &mut ProverState,
    tau: &[F128],
    out: &[&[F64]],
    inputs: &[&[F64]],
) -> keccak_gkr::OutputClaim {
    assert!(out.len() == OUTPUT_WORDS && inputs.len() == INPUT_WORDS);
    let n = 1usize << tau.len();
    let weights = eq_table(&ps.sample_vec(SHIFT_WORD_BITS));
    // The previous row's weight on each output word.
    let mut prev_weights = vec![F128::ZERO; OUTPUT_WORDS];
    for (p, &w) in PREV_WORDS.iter().enumerate() {
        prev_weights[w] += weights[SHIFT_PREV_BASE + p];
    }
    let input_weights = &weights[SHIFT_INPUT_BASE..][..INPUT_WORDS];
    // Rows of two: eq(tau, .) and its shift down a row, against the two weighted sums of the words.
    let eq = eq_table(tau);
    let a = parallel::map_collect(n, |r| [eq[r], if r + 1 < n { eq[r + 1] } else { F128::ZERO }]);
    let b = parallel::map_collect(n, |r| {
        let own: F128 = (0..OUTPUT_WORDS).map(|w| weights[w].mul_base(out[w][r])).sum::<F128>()
            + (0..INPUT_WORDS)
                .map(|v| input_weights[v].mul_base(inputs[v][r]))
                .sum::<F128>();
        let previous: F128 = (0..OUTPUT_WORDS).map(|w| prev_weights[w].mul_base(out[w][r])).sum();
        [own, previous]
    });
    // The rows' factors end at `eq(tau, point)` and `next(point, tau)`.
    let (factors, _, point) = product_sumcheck(ps, a.into_flattened(), b.into_flattened(), 2, F128::ONE);
    let input_value: F128 = (0..INPUT_WORDS)
        .map(|v| input_weights[v] * mle_eval_par(inputs[v], &point))
        .sum();
    ps.add_scalar(input_value);
    let words: Vec<F128> = (0..OUTPUT_WORDS)
        .map(|w| factors[0] * weights[w] + factors[1] * prev_weights[w])
        .collect();
    let value = (0..OUTPUT_WORDS).map(|w| words[w] * mle_eval_par(out[w], &point)).sum();
    keccak_gkr::OutputClaim {
        instance: point,
        weights: bit_weights(&words, output_word_windows, BITS),
        value,
        block_weights: bit_weights(input_weights, input_word_windows, 64 << SLOT_LOG),
        block_value: input_value,
    }
}

/// The weights on `len` bits of a combination of words by `words`, word `k` the runs `windows(k)`: bit `z` of a word
/// weighs `x^z`.
fn bit_weights(words: &[F128], windows: fn(usize) -> &'static [Window], len: usize) -> Vec<F128> {
    let mut weights = vec![F128::ZERO; len];
    for (k, &weight) in words.iter().enumerate() {
        for win in windows(k) {
            for z in 0..win.len {
                weights[64 * win.slot + win.from + z] += weight * F128::new(1 << (win.to + z), 0);
            }
        }
    }
    weights
}
