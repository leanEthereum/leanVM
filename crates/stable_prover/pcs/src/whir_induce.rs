// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
// Copyright (c) 2026 Bain Capital Crypto, LP and Ron Rothblum
// Modifications copyright 2026 Succinct Labs, Benedikt Bunz, William Wang
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The LCH novel basis over `K` (standard basis `v_i = x^i`), and the induction of a level's query weights onto the
//! message's coefficients.

use primitives::field::{Acc8, F64, F64x8, F192, F192x8};
use verifier::Subspace;

/// `basis_poly[j] = sum_i w_i X_j(q_i)` over the `2^log_msg_cols` coefficients `j`: the queries' column weights,
/// batched by `weights`.
///
/// `X_j` is the product of `What_k` over the bits `k` of `j`, so it splits into a factor `L(j_lo)` on the low bits
/// and `H(j_hi)` on the high ones, and a run of coefficients that share `j_hi` is `sum_i (w_i H_i(j_hi)) L_i(j_lo)`.
pub(crate) fn induce_basis(log_msg_cols: usize, queries: &[usize], weights: &[F192]) -> Vec<F192> {
    induce_prefix(log_msg_cols, 1 << log_msg_cols, queries, weights)
}

/// `induce_basis` over the first `len <= 2^log_msg_cols` coefficients.
pub fn induce_prefix(log_msg_cols: usize, len: usize, queries: &[usize], weights: &[F192]) -> Vec<F192> {
    assert_eq!(queries.len(), weights.len());
    let lo = log_msg_cols / 2;
    let subspace = Subspace::new(log_msg_cols);
    let tables = parallel::map_collect(queries.len(), |i| {
        let what = novel_basis_at(&subspace, queries[i]);
        let mut low = tensor(&what[..lo]);
        // Whole lanes of eight, zero past the table.
        low.resize(low.len().next_multiple_of(8), F64::ZERO);
        (low, tensor(&what[lo..log_msg_cols]))
    });
    let mut basis = parallel::filled(len, F192::ZERO);
    parallel::chunks_mut(&mut basis, 1 << lo, |j_hi, out| {
        let mut acc = vec![Acc8::ZERO; out.len().div_ceil(8)];
        for ((low, high), &w) in tables.iter().zip(weights) {
            let scale = F192x8::splat(w.mul_base(high[j_hi]));
            for (acc, low) in acc.iter_mut().zip(low.as_chunks::<8>().0) {
                *acc += scale.mul_base_unreduced(F64x8::from_array(low));
            }
        }
        for (o, acc) in out.chunks_mut(8).zip(acc) {
            o.copy_from_slice(&acc.reduce().to_array()[..o.len()]);
        }
    });
    basis
}

/// `t[j] = prod_k s[k]^(bit k of j)`.
fn tensor(s: &[F64]) -> Vec<F64> {
    let mut t = vec![F64::ONE];
    for &x in s {
        t.extend_from_within(..);
        let half = t.len() / 2;
        t[half..].iter_mut().for_each(|v| *v *= x);
    }
    t
}

/// `What_i(x)` for `i <= mu`, `subspace` being `Subspace::new(mu)`, at the domain point `x`, the integer's `K`
/// element.
pub(crate) fn novel_basis_at(subspace: &Subspace, x: usize) -> Vec<F64> {
    subspace
        .at(verifier::K(x as u64))
        .into_iter()
        .map(|k| F64(k.0))
        .collect()
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use primitives::field::powers;
    use rand::{Rng, SeedableRng, rngs::StdRng};

    /// `X_c(x)` from `what = What_i(x)` for every bit `i` of `c`.
    fn novel_x_c(c: usize, what: &[F64]) -> F64 {
        (0..usize::BITS as usize)
            .filter(|&i| (c >> i) & 1 == 1)
            .map(|i| what[i])
            .product()
    }

    /// `sum_j p[j] X_j(x)`, from `what = What_i(x)` for every bit `i` of the indices: the polynomial of novel-basis
    /// coefficients `p` at `x`.
    pub(crate) fn novel_sum_at(p: &[F192], what: &[F64]) -> F192 {
        p.iter().enumerate().map(|(j, &v)| v.mul_base(novel_x_c(j, what))).sum()
    }

    /// The induced basis is the query weights times each coefficient's basis polynomial at the query, written out,
    /// repeated positions included.
    #[test]
    fn induce_matches_the_basis_written_out() {
        let mut rng = StdRng::seed_from_u64(9);
        for (log_msg_cols, log_inv_rate, n_queries) in [(0usize, 1usize, 3usize), (6, 2, 40), (7, 3, 40), (12, 2, 30)] {
            let block_len = 1usize << (log_msg_cols + log_inv_rate);
            let mut queries: Vec<usize> = (0..n_queries).map(|_| rng.random_range(0..block_len)).collect();
            queries.push(queries[0]);
            let weights = powers(rng.random(), queries.len());
            let what: Vec<Vec<F64>> = queries
                .iter()
                .map(|&q| novel_basis_at(&Subspace::new(log_msg_cols), q))
                .collect();
            let want: Vec<F192> = (0..1usize << log_msg_cols)
                .map(|j| {
                    what.iter()
                        .zip(&weights)
                        .map(|(what, &w)| w.mul_base(novel_x_c(j, what)))
                        .sum()
                })
                .collect();
            assert_eq!(
                induce_basis(log_msg_cols, &queries, &weights),
                want,
                "log_msg_cols={log_msg_cols}, rate={log_inv_rate}"
            );
        }
    }
}
