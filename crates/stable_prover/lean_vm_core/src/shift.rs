//! The shift sumcheck (`verifier`'s `verify_shift`): the `KECCAK` table's claims at its point on the output words and
//! on the previous row's output lanes become one claim on the output words at a fresh point.

use primitives::field::{F64, F128};
use primitives::hash::STATE_LANES;
use primitives::multilinear::{eq_table, interp, mle_eval_par, poly_eval};
use primitives::transcript::ProverState;
use verifier::keccak::OUTPUT_WORDS;

/// Variables of the word index that batches the claims (`verifier::SHIFT_WORD_BITS`).
const WORD_BITS: usize = 6;

/// Prove `sum_r eq(tau, r) O(r) + next(r, tau) P(r)` for the weighted sums `O` of the output words `out` and `P` of
/// their lanes, `next(r, tau)` being 1 at `tau = r + 1`, and return the point it ends at with the output words there.
pub(crate) fn prove_shift(ps: &mut ProverState, tau: &[F128], out: &[&[F64]]) -> (Vec<F128>, [F128; OUTPUT_WORDS]) {
    assert_eq!(out.len(), OUTPUT_WORDS);
    let n = 1usize << tau.len();
    let weights = eq_table(&ps.sample_vec(WORD_BITS));
    let half = 1 << (WORD_BITS - 1);
    // Per row: eq(tau, .), its shift down a row, and the two weighted sums of the words.
    let eq = eq_table(tau);
    let mut tables: Vec<[F128; 4]> = parallel::map_collect(n, |r| {
        let own: F128 = (0..OUTPUT_WORDS).map(|w| weights[w].mul_base(out[w][r])).sum();
        let previous: F128 = (0..STATE_LANES).map(|w| weights[half + w].mul_base(out[w][r])).sum();
        let next = if r + 1 < n { eq[r + 1] } else { F128::ZERO };
        [eq[r], own, next, previous]
    });
    let mut value: F128 = tables.iter().map(|t| t[0] * t[1] + t[2] * t[3]).sum();
    let mut point = Vec::with_capacity(tau.len());
    for _ in 0..tau.len() {
        let (mut zero, mut infinity) = (F128::ZERO, F128::ZERO);
        for pair in tables.as_chunks::<2>().0 {
            let d: [F128; 4] = std::array::from_fn(|k| pair[0][k] + pair[1][k]);
            zero += pair[0][0] * pair[0][1] + pair[0][2] * pair[0][3];
            infinity += d[0] * d[1] + d[2] * d[3];
        }
        let coeffs = [zero, value + infinity, infinity];
        ps.add_round_poly(&coeffs, false);
        let c = ps.sample();
        value = poly_eval(&coeffs, c);
        point.push(c);
        tables = tables
            .as_chunks::<2>()
            .0
            .iter()
            .map(|pair| std::array::from_fn(|k| interp(pair[0][k], pair[1][k], c)))
            .collect();
    }
    let words: [F128; OUTPUT_WORDS] = std::array::from_fn(|w| mle_eval_par(out[w], &point));
    ps.add_scalars(&words);
    (point, words)
}
