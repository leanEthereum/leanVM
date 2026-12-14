// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
// CREDIT: https://github.com/binius-zk/binius64, Apache-2.0.
// Copyright 2025 The Binius Developers
// Copyright 2025 Irreducible, Inc.
// Modifications copyright 2026 Succinct Labs, Benedikt Bunz, William Wang
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// The rectangular (f = 64, e = 192) generalization of binius64's DP24 ring switch, and a port of its
// `crates/math/src/tensor_algebra.rs`.

//! Ring switching (Annex A): a claim on the bits of the packed witness, at an `E`-point, becomes a claim on the
//! packed `K` words against a transparent `E`-valued weight.
//!
//! A claim on an aligned slice of the stack (`q_keccak`, or a link pointer column), `2^n` words of 64 bits each, is its
//! 64 bit slices at a suffix point `r`,
//! `s_hat_v[i] = sum_y eq(r, y) bit_i(q[y])`, which the caller has sent and checked. Their tensor-algebra transpose is
//! 192 `K` elements `t_w` (`transpose_s_hat`). After the challenges of an F_2-linear map `Phi: E -> E`
//! (`coordinate_weights`), the claim is
//!
//! ```text
//!     sum_y Phi(eq(r, y)) q[y] = sum_w Phi(b_w) t_w
//! ```
//!
//! over the coordinate basis `b_w` of `E`: a weighted claim on the packed words, which the stacked opening proves. A
//! nonzero error in the slices survives with probability at most `2 / |E|` (`coordinate_weights`).

use primitives::field::{F64, F192};

/// The degree of `E` over F_2.
pub(crate) const DEGREE_E: usize = 192;

/// The challenges of the batching map: `f_0..f_7`, then `g_0..g_7`.
pub(crate) const MAP_CHALLENGES: usize = 16;

/// `Phi(b_w)` for every coordinate basis element `b_w = x^i y^j` of `E`, `w = 64 j + i` (the order of
/// [`transpose_s_hat`]), where
///
/// ```text
///     Psi(v) = sum_(b<8) g_b v^(2^b),    Phi(v) = sum_(p<8) f_p Psi(v)^(2^(8p)).
/// ```
///
/// `Phi` is F_2-linear, so `sum_w Phi(b_w) t_w = sum_j x^j Phi(y_j)` for the row view `y` and the column view `t` of
/// the same tensor-algebra element: a verifier evaluates the batched claim from the sixteen challenges, as the
/// recursion guest does. Expanding puts one term at every Frobenius exponent below 64:
/// `Phi(v) = sum_(k<64) C_k v^(2^k)` with `C_(8p+b) = f_p g_b^(2^(8p))`.
///
/// A nonzero error on the transposed slices survives the batched check with probability at most `2 / |E|` (Annex A,
/// `rs:map`).
///
/// With `scale`, the weights are those of `v -> Phi(scale v)`: a claim that joins a merged ring switch as `scale` times
/// itself, `Phi` not being `E`-linear.
pub(crate) fn coordinate_weights(challenges: &[F192; MAP_CHALLENGES], scale: F192) -> [F192; DEGREE_E] {
    std::array::from_fn(|w| apply_map(scale * F192::unit(w), challenges))
}

/// `Phi(value)` of [`coordinate_weights`], stage by stage.
fn apply_map(value: F192, challenges: &[F192; MAP_CHALLENGES]) -> F192 {
    let (f, g) = challenges.split_at(MAP_CHALLENGES / 2);
    let mut frobenius = value;
    let mut psi = F192::ZERO;
    for &g_b in g {
        psi += g_b * frobenius;
        frobenius = frobenius.square();
    }
    let mut phi = F192::ZERO;
    for &f_p in f {
        phi += f_p * psi;
        for _ in 0..8 {
            psi = psi.square();
        }
    }
    phi
}

/// The rectangular tensor-algebra transpose: the row view `s_hat_v` of a `K (x) E` element, 64 `E` elements, to its
/// column view, 192 `K` elements: bit `i` of `s_hat_u[w]` is bit `w` of `s_hat_v[i]`.
pub(crate) fn transpose_s_hat(s_hat_v: &[F192; 64]) -> [F64; DEGREE_E] {
    let mut s_hat_u = [F64::ZERO; DEGREE_E];
    for (i, elem) in s_hat_v.iter().enumerate() {
        for w in set_bits(*elem) {
            s_hat_u[w].0 |= 1u64 << i;
        }
    }
    s_hat_u
}

/// The positions `w = 64 j + i` of the set bits of an `E` element in the basis `x^i y^j`, ascending.
fn set_bits(value: F192) -> impl Iterator<Item = usize> {
    value.to_limbs().into_iter().enumerate().flat_map(|(j, mut limb)| {
        std::iter::from_fn(move || {
            (limb != 0).then(|| {
                let i = limb.trailing_zeros() as usize;
                limb &= limb - 1;
                64 * j + i
            })
        })
    })
}

/// `Phi(value)`, for an F_2-linear `Phi` given by its images `phi` of the coordinate basis.
pub(crate) fn apply(phi: &[F192; DEGREE_E], value: F192) -> F192 {
    set_bits(value).map(|w| phi[w]).sum()
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{Rng, SeedableRng, rngs::StdRng};

    #[test]
    fn rect_transpose_bit_relation() {
        let mut rng = StdRng::seed_from_u64(1);
        let s_hat_v = rng.random();
        let s_hat_u = transpose_s_hat(&s_hat_v);
        for i in 0..64 {
            for w in 0..DEGREE_E {
                assert_eq!(
                    (s_hat_u[w].0 >> i) & 1,
                    s_hat_v[i].bit(w),
                    "bit ({i}, {w}) not transposed"
                );
            }
        }
    }

    /// The contract between the native opener and every verifier that batches from `Phi`'s challenges (the recursion
    /// guest, the Lean verifier): weighting the column view by [`coordinate_weights`] equals applying `Phi` to the row
    /// view and combining with `x^j`.
    #[test]
    fn column_weights_match_the_row_side_linearized_map() {
        let mut rng = StdRng::seed_from_u64(0xF00D_BEEF_1234_5678);
        for _ in 0..4 {
            let challenges = rng.random();
            let s_hat_v: [F192; 64] = rng.random();
            let weights = coordinate_weights(&challenges, F192::ONE);
            let lhs: F192 = transpose_s_hat(&s_hat_v)
                .iter()
                .zip(weights)
                .map(|(&t, w)| w.mul_base(t))
                .sum();
            let x = F192::new(2, 0, 0);
            let (mut rhs, mut x_pow) = (F192::ZERO, F192::ONE);
            for y in &s_hat_v {
                rhs += x_pow * apply_map(*y, &challenges);
                x_pow *= x;
            }
            assert_eq!(lhs, rhs, "column weights and row-side Phi disagree");
        }
    }

    /// The two-stage evaluation against the expanded form `sum_k C_k v^(2^k)` with `C_(8p+b) = f_p g_b^(2^(8p))`, the
    /// coefficient table a verifier builds.
    #[test]
    fn map_expands_to_its_coefficients() {
        let mut rng = StdRng::seed_from_u64(0x1234_5678_9abc_def0);
        for _ in 0..4 {
            let challenges: [F192; MAP_CHALLENGES] = rng.random();
            let (f, g) = challenges.split_at(MAP_CHALLENGES / 2);
            let value = rng.random();
            let (mut expanded, mut frobenius) = (F192::ZERO, value);
            for k in 0..64 {
                let mut g_b = g[k % 8];
                for _ in 0..8 * (k / 8) {
                    g_b = g_b.square();
                }
                expanded += f[k / 8] * g_b * frobenius;
                frobenius = frobenius.square();
            }
            assert_eq!(apply_map(value, &challenges), expanded);
        }
    }

    /// The scaled weights are the map of the scaled basis: weighting the column view by them applies `Phi` to `scale`
    /// times each slice, so a claim merged as `rho^j` times itself takes `coordinate_weights(.., rho^j)`.
    #[test]
    fn scaled_weights_map_the_scaled_slices() {
        let mut rng = StdRng::seed_from_u64(0x5CA1_E000_0000_0001);
        for _ in 0..4 {
            let challenges: [F192; MAP_CHALLENGES] = rng.random();
            let scale: F192 = rng.random();
            let weights = coordinate_weights(&challenges, scale);
            for (w, &weight) in weights.iter().enumerate() {
                assert_eq!(weight, apply_map(scale * F192::unit(w), &challenges), "coordinate {w}");
            }
            let s_hat_v: [F192; 64] = rng.random();
            let lhs: F192 = transpose_s_hat(&s_hat_v)
                .iter()
                .zip(weights)
                .map(|(&t, w)| w.mul_base(t))
                .sum();
            let x = F192::new(2, 0, 0);
            let (mut rhs, mut x_pow) = (F192::ZERO, F192::ONE);
            for &y in &s_hat_v {
                rhs += x_pow * apply_map(scale * y, &challenges);
                x_pow *= x;
            }
            assert_eq!(lhs, rhs);
        }
    }
}
