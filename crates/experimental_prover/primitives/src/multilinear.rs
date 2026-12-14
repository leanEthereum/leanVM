// CREDIT: https://github.com/succinctlabs/flock (`build_eq`), MIT OR Apache-2.0.
//! Multilinear-extension utilities: the equality polynomial, single-variable folding, and MLE evaluation. Truth
//! tables are indexed little-endian (variable `k` is bit `k`). Committed data is `K`-valued (`F64`) while randomness
//! is `E`-valued (`F192`), so the first fold of a committed table also lifts it into `E`.

use core::mem::MaybeUninit;

use crate::field::{F64, F192, Weights8, dot_base, mul4};

/// Multilinear interpolation in one variable over `E`: `lo + t·(lo+hi)`, the
/// char-2 form of `(1−t)·lo + t·hi`.
#[inline]
pub fn interp(lo: F192, hi: F192, t: F192) -> F192 {
    lo + t * (lo + hi)
}

/// Mixed interpolation: two `K` endpoints against an `E` parameter, one
/// `mul_base` (`lo + t·(lo+hi)` with `lo, hi ∈ K`).
#[inline]
pub fn interp_k(lo: F64, hi: F64, t: F192) -> F192 {
    F192::from(lo) + t.mul_base(lo + hi)
}

/// `eq(r, x) = ∏_i (1 + r_i + x_i)`. For Boolean `r`, this is the indicator
/// of `x = r`; for arbitrary `r`, it is the multilinear interpolation weight.
pub fn eq_eval(r: &[F192], x: &[F192]) -> F192 {
    debug_assert_eq!(r.len(), x.len());
    r.iter().zip(x).map(|(&ri, &xi)| F192::ONE + ri + xi).product()
}

/// The `eq(r, ·)` table over `n = r.len()` variables. See [`fill_eq_table`].
pub fn eq_table(r: &[F192]) -> Vec<F192> {
    // SAFETY: the fill writes every element before it reads any.
    unsafe { crate::filled_vec(1usize << r.len(), |eq| fill_eq_table(r, F192::ONE, eq)) }
}

/// The `eq(r, ·)` table, built on the calling thread.
pub fn eq_table_serial(r: &[F192]) -> Vec<F192> {
    // SAFETY: the fill writes every element before it reads any.
    unsafe { crate::filled_vec(1usize << r.len(), |eq| fill_eq_doubling(r, F192::ONE, eq)) }
}

/// Fill `out` with `seed * eq(r, .)`, in LSB-first order, writing every element.
///
/// A small table doubles a level at a time on the calling thread.
///
/// A large one is a tensor product, written in one parallel pass:
///
/// ```text
///     out[h * 2^L + l] = high[h] * low[l],    low = eq(r[..L]),  high = seed * eq(r[L..])
/// ```
///
/// `low` stays in L1, so each entry costs one product and one store, with no level-by-level rereads.
/// A caller inside a dispatch must keep the table below `EQ_PAR_LEN`.
pub fn fill_eq_table(r: &[F192], seed: F192, out: &mut [MaybeUninit<F192>]) {
    assert_eq!(out.len(), 1usize << r.len(), "out must have length 2^r.len()");
    if out.len() < EQ_PAR_LEN {
        return fill_eq_doubling(r, seed, out);
    }
    let (r_low, r_high) = r.split_at(EQ_LOW_VARS);
    let low = eq_table(r_low);
    // SAFETY: the fill writes every element before it reads any.
    let high = unsafe { crate::filled_vec(1usize << r_high.len(), |high| fill_eq_table(r_high, seed, high)) };
    let rows = parallel::recommended_chunk_size(high.len());
    parallel::chunks_mut(out, rows * low.len(), |c, chunk| {
        for (row, &w) in chunk.chunks_exact_mut(low.len()).zip(&high[c * rows..]) {
            for (dst, src) in row.as_chunks_mut::<4>().0.iter_mut().zip(low.as_chunks::<4>().0) {
                let p = mul4([w; 4], *src);
                *dst = p.map(MaybeUninit::new);
            }
        }
    });
}

/// The first `out.len()` entries of [`fill_eq_table`]'s `seed * eq(r, .)`, at most `2^r.len()`: a large table's
/// rows of `high[h] * low[l]` only as far as `out` reaches.
pub fn fill_eq_prefix(r: &[F192], seed: F192, out: &mut [MaybeUninit<F192>]) {
    let full = 1usize << r.len();
    assert!(out.len() <= full, "out must have length at most 2^r.len()");
    if out.len() == full {
        return fill_eq_table(r, seed, out);
    }
    if full < EQ_PAR_LEN {
        // SAFETY: the fill writes every element before it reads any.
        let table = unsafe { crate::filled_vec(full, |t| fill_eq_doubling(r, seed, t)) };
        for (o, &v) in out.iter_mut().zip(&table) {
            o.write(v);
        }
        return;
    }
    let (r_low, r_high) = r.split_at(EQ_LOW_VARS);
    let low = eq_table(r_low);
    // SAFETY: the fill writes every element before it reads any.
    let high = unsafe { crate::filled_vec(1usize << r_high.len(), |high| fill_eq_table(r_high, seed, high)) };
    let rows = parallel::recommended_chunk_size(out.len().div_ceil(low.len()));
    parallel::chunks_mut(out, rows * low.len(), |c, chunk| {
        for (row, &w) in chunk.chunks_mut(low.len()).zip(&high[c * rows..]) {
            let (dst4, dst_rest) = row.as_chunks_mut::<4>();
            let (src4, src_rest) = low[..dst4.len() * 4 + dst_rest.len()].as_chunks::<4>();
            for (dst, src) in dst4.iter_mut().zip(src4) {
                *dst = mul4([w; 4], *src).map(MaybeUninit::new);
            }
            for (dst, &src) in dst_rest.iter_mut().zip(src_rest) {
                dst.write(w * src);
            }
        }
    });
}

/// Tables below this size are built on the calling thread.
const EQ_PAR_LEN: usize = 1 << 16;

/// The variables of the L1-resident factor of a large `eq` table.
const EQ_LOW_VARS: usize = 10;

/// The level-by-level `eq` build: each level writes the high half from the low half, then rewrites the low half.
///
/// In characteristic 2 the low child is the high child plus the parent, so each pair costs one product.
fn fill_eq_doubling(r: &[F192], seed: F192, out: &mut [MaybeUninit<F192>]) {
    out[0].write(seed);
    for (i, &rk) in r.iter().enumerate() {
        let half = 1usize << i;
        let (lo, hi) = out[..2 * half].split_at_mut(half);
        // SAFETY: `out[0]` and the levels before this one wrote `lo`, the first `half` elements.
        let lo = unsafe { lo.assume_init_mut() };
        let (lo4, lo_tail) = lo.as_chunks_mut::<4>();
        let (hi4, hi_tail) = hi.as_chunks_mut::<4>();
        for (l, h) in lo4.iter_mut().zip(hi4) {
            let p = mul4([rk; 4], *l);
            *h = p.map(MaybeUninit::new);
            for (l, p) in l.iter_mut().zip(p) {
                *l += p;
            }
        }
        for (l, h) in lo_tail.iter_mut().zip(hi_tail) {
            let p = *l * rk;
            h.write(p);
            *l += p;
        }
    }
}

/// Below this a parallel dispatch costs more than the fold it replaces.
const PAR_THRESHOLD: usize = 1 << 12;

/// The mixed fold: bind the lowest variable of a `K`-table to an
/// `E`-challenge, producing the `E`-table the remaining rounds fold. One
/// `mul_base` per output entry.
fn fold_low_k(table: &[F64], chi: F192) -> Vec<F192> {
    debug_assert_eq!(table.len() % 2, 0);
    (0..table.len() / 2)
        .map(|i| interp_k(table[2 * i], table[2 * i + 1], chi))
        .collect()
}

/// A polynomial at `point`, by Horner over its coefficients, constant first.
#[inline]
pub fn poly_eval(coeffs: &[F192], point: F192) -> F192 {
    coeffs.iter().rev().fold(F192::ZERO, |acc, &c| acc * point + c)
}

/// Evaluate the MLE of a `K`-valued truth table at an `E`-point (length `log2(len)`).
///
/// The `eq` weights factor into a low and a high table:
///
/// ```text
///     f(point) = sum_h eq(point_high, h) * sum_l eq(point_low, l) * f[h * 2^L + l]
/// ```
///
/// Each row's inner sum is one [`dot_base`] against the packed low table, reduced once.
/// The table is read once and never lifted into `E`.
pub fn mle_eval(table: &[F64], point: &[F192]) -> F192 {
    assert_eq!(table.len(), 1 << point.len());
    if point.len() < 3 {
        return match point.split_first() {
            None => F192::from(table[0]),
            Some((&p0, rest)) => fold_ladder(fold_low_k(table, p0), rest),
        };
    }
    let low_vars = point.len().min(MLE_LOW_VARS);
    let low = packed_eq(&point[..low_vars]);
    let rows = table
        .chunks_exact(1 << low_vars)
        .map(|row| dot_base(&low, row).reduce())
        .collect();
    fold_ladder(rows, &point[low_vars..])
}

/// [`mle_eval`] with the rows spread over the worker pool. A shorter `table` is zero past its end, which must be a
/// whole number of rows.
/// A caller already inside a dispatch must use [`mle_eval`] to avoid nesting.
pub fn mle_eval_par(table: &[F64], point: &[F192]) -> F192 {
    assert!(table.len() <= 1 << point.len());
    if table.len() == 1 << point.len() && table.len() < PAR_THRESHOLD {
        return mle_eval(table, point);
    }
    // Below three variables a whole number of rows is the full table, taken above, or none.
    if table.is_empty() {
        return F192::ZERO;
    }
    let low_vars = point.len().min(MLE_LOW_VARS);
    assert!(low_vars >= 3 && table.len().is_multiple_of(1 << low_vars));
    let low = packed_eq(&point[..low_vars]);
    let high = eq_table(&point[low_vars..]);
    let eval = |row: usize| high[row] * dot_base(&low, &table[row << low_vars..(row + 1) << low_vars]).reduce();
    parallel::map_reduce(table.len() >> low_vars, || F192::ZERO, eval, |a, b| a + b)
}

/// [`mle_eval_par`] of several tables at one point, in one dispatch that builds the `eq` tables once: each task
/// takes one row of every table.
pub fn mle_eval_many_par(tables: &[&[F64]], point: &[F192]) -> Vec<F192> {
    for table in tables {
        assert_eq!(table.len(), 1 << point.len());
    }
    if 1usize << point.len() < PAR_THRESHOLD {
        return tables.iter().map(|t| mle_eval(t, point)).collect();
    }
    let low_vars = point.len().min(MLE_LOW_VARS);
    let low = packed_eq(&point[..low_vars]);
    let high = eq_table(&point[low_vars..]);
    parallel::fold_reduce(
        high.len(),
        || vec![F192::ZERO; tables.len()],
        |acc, row| {
            for (a, table) in acc.iter_mut().zip(tables) {
                *a += high[row] * dot_base(&low, &table[row << low_vars..(row + 1) << low_vars]).reduce();
            }
        },
        |mut a, b| {
            for (x, y) in a.iter_mut().zip(b) {
                *x += y;
            }
            a
        },
    )
}

/// The variables of the L1-resident low `eq` table of an MLE evaluation.
const MLE_LOW_VARS: usize = 10;

/// `eq(r, .)` packed eight weights at a time for [`dot_base`]. Needs `r.len() >= 3`.
pub fn packed_eq(r: &[F192]) -> Vec<Weights8> {
    eq_table(r).as_chunks::<8>().0.iter().map(Weights8::new).collect()
}

/// Bind the remaining variables of a half-folded `E`-table, LSB-first.
fn fold_ladder(mut cur: Vec<F192>, point: &[F192]) -> F192 {
    let mut len = cur.len();
    for &p in point {
        len /= 2;
        for i in 0..len {
            cur[i] = interp(cur[2 * i], cur[2 * i + 1], p);
        }
    }
    cur[0]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parallel_mle_matches_folding() {
        for n in [0, 1, 2, 3, 4, 5, 9, 11, 12, 13, 16] {
            let table: Vec<_> = (0..1 << n)
                .map(|i: u64| F64(i.wrapping_mul(0x9E37_79B9_7F4A_7C15)))
                .collect();
            // The plain fold, one variable at a time, is the reference.
            let fold = |point: &[F192]| match point.split_first() {
                None => F192::from(table[0]),
                Some((&p0, rest)) => fold_ladder(fold_low_k(&table, p0), rest),
            };
            let point: Vec<_> = (0..n).map(|i| F192::new(17 + i, 231 + 3 * i, 5 + 7 * i)).collect();
            assert_eq!(mle_eval(&table, &point), fold(&point));
            assert_eq!(mle_eval_par(&table, &point), fold(&point));
            let shifted: Vec<_> = table.iter().map(|&v| v + F64(3)).collect();
            let shifted_fold = mle_eval(&shifted, &point);
            assert_eq!(
                mle_eval_many_par(&[&table, &shifted], &point),
                [fold(&point), shifted_fold]
            );
            assert_eq!(mle_eval_par(&[], &point), F192::ZERO);
            let point: Vec<_> = (0..n).map(|i| F192::from(F64(i % 2))).collect();
            assert_eq!(mle_eval(&table, &point), fold(&point));
            assert_eq!(mle_eval_par(&table, &point), fold(&point));
        }
    }

    #[test]
    fn an_eq_prefix_is_the_tables_start() {
        let seed = F192::new(3, 5, 7);
        for n in [0usize, 1, 3, 15, 16, 17] {
            let point: Vec<_> = (0..n as u64)
                .map(|i| F192::new(17 + i, 231 + 3 * i, 5 + 7 * i))
                .collect();
            // SAFETY: the fill writes every element.
            let full = unsafe { crate::filled_vec(1 << n, |out| fill_eq_table(&point, seed, out)) };
            for len in [0, 1, 5, (1 << n) / 3 + 1, (1 << n) - 1, 1 << n] {
                let len = len.min(1 << n);
                // SAFETY: the fill writes every element.
                let prefix = unsafe { crate::filled_vec(len, |out| fill_eq_prefix(&point, seed, out)) };
                assert_eq!(prefix, full[..len], "n {n}, length {len}");
            }
        }
    }
}
