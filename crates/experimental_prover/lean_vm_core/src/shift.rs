//! The shift sumcheck (`verifier`'s `verify_shift`): the `KECCAK` table's claims at its point on the output words and
//! on the previous row's output lanes become one claim on the output words at a fresh point.

use crate::transcript::ProverState;
use primitives::field::{F64, F128, F128Unreduced};
use primitives::hash::STATE_LANES;
use primitives::multilinear::{eq_table, interp, mle_evals_par};
use verifier::SHIFT_WORD_BITS;
use verifier::keccak::OUTPUT_WORDS;

/// Prove `sum_r eq(tau, r) O(r) + next(r, tau) P(r)` for the weighted sums `O` of the output words `out` and `P` of
/// their lanes, `next(r, tau)` being 1 at `tau = r + 1`, and return the point it ends at with the output words there.
pub(crate) fn prove_shift(ps: &mut ProverState, tau: &[F128], out: &[&[F64]]) -> (Vec<F128>, [F128; OUTPUT_WORDS]) {
    let out: [&[F64]; OUTPUT_WORDS] = out.try_into().expect("the output words");
    let n = 1usize << tau.len();
    let weights = eq_table(&ps.sample_vec(SHIFT_WORD_BITS));
    let half = 1 << (SHIFT_WORD_BITS - 1);
    // Row by row: eq(tau, .), the weighted sum of the words, eq's shift down a row, the weighted sum of the lanes.
    let eq = eq_table(tau);
    let mut tables: Vec<[F128; 4]> = parallel::map_collect(n, |r| {
        let (mut own, mut previous) = (F128Unreduced::ZERO, F128Unreduced::ZERO);
        for (w, column) in out.iter().enumerate() {
            own ^= weights[w].mul_base_unreduced(column[r]);
            if w < STATE_LANES {
                previous ^= weights[half + w].mul_base_unreduced(column[r]);
            }
        }
        let next = if r + 1 < n { eq[r + 1] } else { F128::ZERO };
        [eq[r], own.reduce(), next, previous.reduce()]
    });
    drop(eq);
    // Each round folds `tables` into `folded`, then the two swap.
    let mut folded = vec![[F128::ZERO; 4]; n / 2];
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
    drop((tables, folded));
    let words = mle_evals_par(out, &point);
    ps.add_scalars(&words);
    (point, words)
}
