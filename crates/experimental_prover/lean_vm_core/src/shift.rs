//! The shift sumcheck (`verifier`'s `verify_shift`): the `KECCAK` table's claims at its point on the output words, the
//! input words and the previous row's words become a claim on the output and one on the input words at a fresh point.

use crate::transcript::ProverState;
use primitives::field::{F64, F128, F128Unreduced};
use primitives::multilinear::{eq_table, interp};
use verifier::keccak::{INPUT_WORDS, OUTPUT_WORDS, PREV_WORDS, input_word_windows, output_weights};
use verifier::{SHIFT_INPUT_BASE, SHIFT_PREV_BASE, SHIFT_WORD_BITS};

use crate::cpu::{from_scalar, to_scalar};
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
    // Row by row: eq(tau, .), the weighted sum of the words, eq's shift down a row, the weighted sum of the lanes, then
    // the input words' share of the second, which the rounds fold to its value at the end point.
    let eq = eq_table(tau);
    let mut tables: Vec<[F128; 5]> = parallel::map_collect(n, |r| {
        let (mut own, mut previous, mut input) = (F128Unreduced::ZERO, F128Unreduced::ZERO, F128Unreduced::ZERO);
        for (w, column) in out.iter().enumerate() {
            own ^= weights[w].mul_base_unreduced(column[r]);
            previous ^= prev_weights[w].mul_base_unreduced(column[r]);
        }
        for (v, column) in inputs.iter().enumerate() {
            input ^= input_weights[v].mul_base_unreduced(column[r]);
        }
        let next = if r + 1 < n { eq[r + 1] } else { F128::ZERO };
        let input = input.reduce();
        [eq[r], own.reduce() + input, next, previous.reduce(), input]
    });
    drop(eq);
    // Each round folds `tables` into `folded`, then the two swap.
    let mut folded = vec![[F128::ZERO; 5]; n / 2];
    let mut point = Vec::with_capacity(tau.len());
    for len in (0..tau.len()).map(|k| n >> k) {
        let rows = &tables[..len];
        let (zero, infinity) = parallel::map_reduce(
            len / 2,
            || (F128::ZERO, F128::ZERO),
            |j| {
                let (a, b) = (rows[2 * j], rows[2 * j + 1]);
                let d: [F128; 4] = std::array::from_fn(|k| a[k] + b[k]);
                (a[0] * a[1] + a[2] * a[3], d[0] * d[1] + d[2] * d[3])
            },
            |x, y| (x.0 + y.0, x.1 + y.1),
        );
        // The linear coefficient follows from the claim and is not sent.
        ps.add_round_poly(&[zero, F128::ZERO, infinity], false);
        let c = ps.sample();
        point.push(c);
        parallel::fill(&mut folded[..len / 2], |j| {
            std::array::from_fn(|k| interp(rows[2 * j][k], rows[2 * j + 1][k], c))
        });
        std::mem::swap(&mut tables, &mut folded);
    }
    // The row left: `eq(tau, point)`, `O` there, `next(point, tau)`, `P` there and the input words' share of `O`.
    let [eq, own, next, previous, input_value] = tables[0];
    drop((tables, folded));
    ps.add_scalar(input_value);
    let words: Vec<F128> = (0..OUTPUT_WORDS)
        .map(|w| eq * weights[w] + next * prev_weights[w])
        .collect();
    keccak_gkr::OutputClaim {
        instance: point,
        weights: output_weights(&words.iter().map(to_scalar).collect::<Vec<_>>())
            .into_iter()
            .map(from_scalar)
            .collect(),
        value: eq * (own + input_value) + next * previous,
        block_weights: block_weights(input_weights),
    }
}

/// The committed block's weights, per slot and bit, of a claim combining the input words by `input_weights`: bit `z`
/// of a word weighs `x^z`.
fn block_weights(input_weights: &[F128]) -> Vec<F128> {
    let mut weights = vec![F128::ZERO; 64 << SLOT_LOG];
    for (v, &weight) in input_weights.iter().enumerate() {
        for win in input_word_windows(v) {
            for z in 0..win.len {
                weights[64 * win.slot + win.from + z] += weight * F128::new(1 << (win.to + z), 0);
            }
        }
    }
    weights
}
