// CREDIT: https://github.com/succinctlabs/flock (`build_eq`), MIT OR Apache-2.0.
//! Multilinear helpers: one-variable interpolation and folding, the equality polynomial and its tables, the evaluation
//! of a committed table's multilinear extension. A table is indexed little-endian: variable `k` is bit `k` of the index.
//! Committed data is `K`-valued ([`F64`]) and randomness `E`-valued ([`F192`]).
//!
//! The sumcheck of a product of two tables binds their rows with the fold.

use crate::field::{F64, F192, F192Unreduced};
use crate::transcript::ProverState;

/// Multilinear interpolation in one variable: `lo + t·(lo+hi)`, the characteristic-2 form of `(1−t)·lo + t·hi`.
#[inline]
pub fn interp(lo: F192, hi: F192, t: F192) -> F192 {
    lo + t * (lo + hi)
}

/// `table`, rows of `width`, with the row index's lowest variable bound at `challenge`.
pub fn fold(table: &[F192], width: usize, challenge: F192) -> Vec<F192> {
    table
        .chunks_exact(2 * width)
        .flat_map(|pair| (0..width).map(move |j| interp(pair[j], pair[width + j], challenge)))
        .collect()
}

/// The sumcheck of `scale * sum of a * b` over the row index, rows of `width`, its lowest variable first, down to one
/// row of each: returns those rows and the point. A round sends its constant and `X^2` coefficients; the running claim
/// fixes the linear one.
pub fn product_sumcheck(
    ps: &mut ProverState,
    mut a: Vec<F192>,
    mut b: Vec<F192>,
    width: usize,
    scale: F192,
) -> (Vec<F192>, Vec<F192>, Vec<F192>) {
    let mut point = Vec::new();
    while a.len() > width {
        let (mut zero, mut infinity) = (F192::ZERO, F192::ZERO);
        for (a, b) in a.chunks_exact(2 * width).zip(b.chunks_exact(2 * width)) {
            for j in 0..width {
                zero += a[j] * b[j];
                infinity += (a[j] + a[width + j]) * (b[j] + b[width + j]);
            }
        }
        ps.add_round_poly(&[scale * zero, F192::ZERO, scale * infinity], false);
        let challenge = ps.sample();
        point.push(challenge);
        a = fold(&a, width, challenge);
        b = fold(&b, width, challenge);
    }
    (a, b, point)
}

/// `eq(r, x) = ∏_i (1 + r_i + x_i)`: for Boolean `r` the indicator of `x = r`, for any `r` the multilinear
/// interpolation weight of `x`.
pub fn eq_eval(r: &[F192], x: &[F192]) -> F192 {
    debug_assert_eq!(r.len(), x.len());
    r.iter().zip(x).map(|(&ri, &xi)| F192::ONE + ri + xi).product()
}

/// Tables of at least this many variables are built in parallel.
const EQ_PAR_VARS: usize = 16;

/// The variables of the row factor of a large `eq` table.
const EQ_LOW_VARS: usize = 10;

/// The `eq(r, ·)` table over `r.len()` variables.
///
/// A small one is [`eq_table_serial`]. A large one is a tensor product, each entry written once, in parallel:
///
/// ```text
///     eq[h * 2^L + l] = high[h] * low[l],    low = eq(r[..L]),  high = eq(r[L..])
/// ```
///
/// A caller inside a dispatch must use [`eq_table_serial`].
pub fn eq_table(r: &[F192]) -> Vec<F192> {
    if r.len() < EQ_PAR_VARS {
        return eq_table_serial(r);
    }
    let (low, high) = (eq_table_serial(&r[..EQ_LOW_VARS]), eq_table(&r[EQ_LOW_VARS..]));
    parallel::map_collect(1 << r.len(), |i| high[i >> EQ_LOW_VARS] * low[i % low.len()])
}

/// The `eq(r, ·)` table, built on the calling thread a level at a time: each level writes the high half from the low
/// half, then rewrites the low half. In characteristic 2 the low child is the high child plus the parent, so each
/// pair costs one product.
pub fn eq_table_serial(r: &[F192]) -> Vec<F192> {
    let mut eq = vec![F192::ZERO; 1 << r.len()];
    eq[0] = F192::ONE;
    for (i, &rk) in r.iter().enumerate() {
        let (lo, hi) = eq[..2 << i].split_at_mut(1 << i);
        for (l, h) in lo.iter_mut().zip(hi) {
            *h = *l * rk;
            *l += *h;
        }
    }
    eq
}

/// Marginalize the highest variable out of an `eq` table, in place, for a sumcheck that binds the top variable
/// first: `eq(r, 0) + eq(r, 1) = 1`, so summing the two halves drops it without a product.
pub fn shrink_eq_high(table: &mut Vec<F192>) {
    let half = table.len() / 2;
    let (lo, hi) = table.split_at_mut(half);
    for (l, h) in lo.iter_mut().zip(&*hi) {
        *l += *h;
    }
    table.truncate(half);
}

/// A polynomial at `point`, by Horner over its coefficients, constant first.
#[inline]
pub fn poly_eval(coeffs: &[F192], point: F192) -> F192 {
    coeffs.iter().rev().fold(F192::ZERO, |acc, &c| acc * point + c)
}

/// The variables of the low `eq` table of an MLE evaluation.
const MLE_LOW_VARS: usize = 10;

/// Below this many entries, an evaluation stays on the calling thread.
const MLE_PAR_LEN: usize = 1 << 12;

/// The MLE of a `K`-valued table at an `E`-point of `log2(table.len())` coordinates.
///
/// The `eq` weights factor into a low and a high table, so the evaluation is one dot product per row of `2^L` entries,
/// each reduced once:
///
/// ```text
///     f(point) = sum_h eq(point_high, h) * sum_l eq(point_low, l) * f[h * 2^L + l]
/// ```
pub fn mle_eval(table: &[F64], point: &[F192]) -> F192 {
    assert_eq!(table.len(), 1 << point.len());
    let low_vars = point.len().min(MLE_LOW_VARS);
    let low = eq_table_serial(&point[..low_vars]);
    let high = eq_table_serial(&point[low_vars..]);
    table
        .chunks_exact(low.len())
        .zip(high)
        .map(|(row, h)| h * dot(&low, row))
        .sum()
}

/// [`mle_eval`] with the rows spread over the pool. A shorter `table` is zero past its end, which must be a whole
/// number of rows. A caller inside a dispatch must use [`mle_eval`].
pub fn mle_eval_par(table: &[F64], point: &[F192]) -> F192 {
    assert!(table.len() <= 1 << point.len());
    if table.len() == 1 << point.len() && table.len() < MLE_PAR_LEN {
        return mle_eval(table, point);
    }
    let low_vars = point.len().min(MLE_LOW_VARS);
    let low = eq_table_serial(&point[..low_vars]);
    let high = eq_table(&point[low_vars..]);
    assert!(table.len().is_multiple_of(low.len()));
    let eval = |row: usize| high[row] * dot(&low, &table[row * low.len()..][..low.len()]);
    parallel::map_reduce(table.len() / low.len(), || F192::ZERO, eval, |a, b| a + b)
}

/// `sum_i w_i * k_i`, reduced once.
fn dot(w: &[F192], k: &[F64]) -> F192 {
    w.iter()
        .zip(k)
        .fold(F192Unreduced::ZERO, |acc, (w, &k)| acc ^ w.mul_base_unreduced(k))
        .reduce()
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{Rng, SeedableRng, rngs::StdRng};

    /// The evaluation by folding one variable at a time, lowest first.
    fn folded(table: &[F64], point: &[F192]) -> F192 {
        let table = table.iter().map(|&k| F192::from(k)).collect();
        point.iter().fold(table, |t: Vec<F192>, &p| fold(&t, 1, p))[0]
    }

    #[test]
    fn mle_matches_folding() {
        for n in [0, 1, 2, 3, 4, 5, 9, 11, 12, 13, 16] {
            let table: Vec<_> = (0..1 << n)
                .map(|i: u64| F64(i.wrapping_mul(0x9E37_79B9_7F4A_7C15)))
                .collect();
            let point: Vec<_> = (0..n).map(|i| F192::new(17 + i, 231 + 3 * i, 5 * i + 2)).collect();
            assert_eq!(mle_eval(&table, &point), folded(&table, &point));
            assert_eq!(mle_eval_par(&table, &point), folded(&table, &point));
            assert_eq!(mle_eval_par(&[], &point), F192::ZERO);
            let point: Vec<_> = (0..n).map(|i| F192::from(F64(i % 2))).collect();
            assert_eq!(mle_eval(&table, &point), folded(&table, &point));
            assert_eq!(mle_eval_par(&table, &point), folded(&table, &point));
        }
    }

    /// The tensor form against the level-by-level one, on both sides of the parallel threshold.
    #[test]
    fn parallel_eq_table_matches_serial() {
        let mut rng = StdRng::seed_from_u64(21);
        for n in [0, 1, 6, EQ_PAR_VARS - 1, EQ_PAR_VARS, EQ_PAR_VARS + 1] {
            let point: Vec<F192> = (0..n).map(|_| rng.random()).collect();
            assert_eq!(eq_table(&point), eq_table_serial(&point), "n = {n}");
        }
    }
}
