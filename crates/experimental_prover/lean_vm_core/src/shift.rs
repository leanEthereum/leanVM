//! The shift sumcheck (`verifier`'s `verify_shift`): the `KECCAK` table's claims at its point on the output words and
//! on the previous row's output lanes become one claim on the output words at a fresh point.

use crate::transcript::ProverState;
use primitives::field::{F64, F128, F128Unreduced};
use primitives::hash::STATE_LANES;
use primitives::multilinear::{eq_table, interp, mle_eval_par};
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
    // The four tables, row by row: eq(tau, .), its shift down a row, and the two weighted sums.
    let eq = eq_table(tau);
    let sums: Vec<(F128, F128)> = parallel::map_collect(n, |r| {
        let (mut own, mut previous) = (F128Unreduced::ZERO, F128Unreduced::ZERO);
        for (w, column) in out.iter().enumerate() {
            own ^= weights[w].mul_base_unreduced(column[r]);
            if w < STATE_LANES {
                previous ^= weights[half + w].mul_base_unreduced(column[r]);
            }
        }
        (own.reduce(), previous.reduce())
    });
    let mut tables: Vec<[F128; 4]> = (0..n)
        .map(|r| {
            let next = if r + 1 < n { eq[r + 1] } else { F128::ZERO };
            [eq[r], sums[r].0, next, sums[r].1]
        })
        .collect();
    drop((eq, sums));
    let mut value: F128 = tables.iter().map(|t| t[0] * t[1] + t[2] * t[3]).sum();
    let mut point = Vec::with_capacity(tau.len());
    for _ in 0..tau.len() {
        let (zero, infinity) = parallel::map_reduce(
            tables.len() / 2,
            || (F128::ZERO, F128::ZERO),
            |j| {
                let (a, b) = (tables[2 * j], tables[2 * j + 1]);
                let d: [F128; 4] = std::array::from_fn(|k| a[k] + b[k]);
                (a[0] * a[1] + a[2] * a[3], d[0] * d[1] + d[2] * d[3])
            },
            |x, y| (x.0 + y.0, x.1 + y.1),
        );
        let coeffs = [zero, value + infinity, infinity];
        ps.add_round_poly(&coeffs, false);
        let c = ps.sample();
        value = primitives::multilinear::poly_eval(&coeffs, c);
        point.push(c);
        tables = parallel::map_collect(tables.len() / 2, |j| {
            std::array::from_fn(|k| interp(tables[2 * j][k], tables[2 * j + 1][k], c))
        });
    }
    let words: [F128; OUTPUT_WORDS] = std::array::from_fn(|w| mle_eval_par(out[w], &point));
    ps.add_scalars(&words);
    (point, words)
}
