// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
// CREDIT: https://github.com/binius-zk/binius64, Apache-2.0.
// Copyright 2025 The Binius Developers
// Copyright 2025 Irreducible, Inc.
// Modifications copyright 2026 Succinct Labs, Benedikt Bunz, William Wang
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// The module is the rectangular (f = 64, e = 192) generalization of binius64's
// DP24 ring switch (Annex A).

//! Ring-switching reduction for the 64-bit transition: F_2 to K = GF(2^64)
//! packing, opened over E = GF(2^192) = K\[y\]/(y^3 + y + 1) ([`F192`]).
//!
//! With f = 64 (packing degree over F_2) and e = 192 (opening degree), this
//! converts one evaluation claim on
//! the bit-witness MLE at an E-point into a WHIR sumcheck claim on the
//! packed multilinear (a `Vec<F64>`, one word per 64 bits, see
//! [`super::pack`]) against a transparent E-valued weight vector
//! `rs_eq_ind`.
//!
//! ## Rectangular shape
//!
//! - `s_hat_v` has 64 entries (one per packing bit), each an E element; its
//!   tensor-algebra transpose `s_hat_u = (t_i)` has 192 K-entries. A random
//!   `F_2`-linear map batches all coordinates directly.
//! - **No "7 = 6 + 1" prefix split**: with 64-bit packing the packed prefix
//!   is exactly the 6-bit skip domain, so every coordinate outside it is an
//!   ordinary suffix coordinate of the packed witness (which has `2^(m-6)`
//!   words).
//! - **The 64 slices come in bound**: `s_hat_v[i] = sum_y eq(r_suffix, y) *
//!   bit_i(packed[y])`, the MLE of the i-th bit-slice at the suffix point, is
//!   supplied by the caller on both sides, which is where it was transmitted
//!   and checked (the Keccak reduction or the link sends them and checks them
//!   against its last claim). This module therefore reads nothing from the proof and
//!   only has to bind the slices to the commitment.
//!
//! ## Protocol (prover)
//!
//! 1. Take the caller's bound `s_hat_v`.
//! 2. Sample sixteen challenges `f_0..f_7, g_0..g_7` in E and define
//!    `Psi(v) = sum_b g_b v^(2^b)` and `Phi(v) = sum_p f_p Psi(v)^(2^(8p))`.
//!    For the coordinate basis `(b_i)`, define `coord_weights[i] = Phi(b_i)`. Transpose
//!    `s_hat_v` to `t_i = s_hat_u[i] in K` (see
//!    `super::tensor_algebra::transpose_s_hat`); the batched target is
//!    `sumcheck_claim = sum_i Phi(b_i) * t_i` (K x E via `mul_base`).
//! 3. Both sides define the transparent weights
//!    `rs_eq_ind[y] = Phi(eq(r_suffix, y))` where `Phi : E -> E` is the
//!    map above. Completeness:
//!    `sum_y rs_eq_ind[y] * packed[y] == sumcheck_claim`, which is exactly
//!    the claim shape [`super::stack_open::open`] proves (with the weight
//!    `rs_eq_ind`; the prover's messages never read the claim's value).
//!    A nonzero discrepancy survives each stage with probability `1 / |E|`, so
//!    the check misses it with probability at most `2 / |E|` before the WHIR
//!    list-size factor.
//!
//! ## Building `rs_eq_ind`
//!
//! The prover keeps each claim as its point and its map, and the opening's
//! basis (`stack_open::basis`) folds them into its terms, so no dense weight is
//! ever built, per claim or combined. A verifier never
//! builds the vector at all: it evaluates its MLE at the WHIR final point from
//! `Phi`'s challenges.

use primitives::bit_fold::{BLOCK, BitFold};
use primitives::field::xor_into8;
use primitives::field::{F192, mul4};

use super::pack::PACKING_WIDTH;
use super::tensor_algebra::DEGREE_E;
use primitives::multilinear::eq_table_serial;

/// The batching map's challenges: `f_0..f_7`, then `g_0..g_7`.
pub(crate) const MAP_CHALLENGES: usize = 16;

/// The coordinate batching weights: `weights[w] = Phi(b_w)`, where `b_w = x^i·y^j` (`w = 64j + i`)
/// is the `w`-th `F_2`-coordinate basis element of `E` (the order `transpose_s_hat` produces), and
///
/// ```text
/// Psi(v) = sum_{b<8} g_b · v^(2^b),    Phi(v) = sum_{p<8} f_p · Psi(v)^(2^(8p)).
/// ```
///
/// The result is `F_2`-linear, so
/// `sum_w weights[w]·t_w = sum_j x^j·Phi(y_j)` for the row
/// view `y` and the column view `t` of the same tensor-algebra element. That
/// identity is what lets a verifier evaluate the batched claim from `Phi`'s
/// sixteen challenges instead of the 192 weights; the recursion guest does exactly
/// that. Expanding puts one term at every Frobenius exponent `0..64`:
/// `Phi(v) = sum_{k<64} C_k·v^(2^k)` with `C_{8p+b} = f_p·g_b^(2^(8p))`.
///
/// ## Soundness
///
/// Let `delta != 0` be the prover's error on the transposed columns, fixed
/// before the challenges (`s_hat_v` is bound first). The check misses it iff
/// `sum_w Phi(b_w)·delta_w = sum_{k<64} C_k·V_k = 0` with
/// `V_k = sum_w b_w^(2^k)·delta_w`. Writing `w = 64j + i` and `b_w = x^i·Y^j`,
///
/// ```text
/// V_k = R_{0,k} + Y^(2^k)·R_{1,k} + Y^(2^(k+1))·R_{2,k},   R_{j,k} = sum_{i<64} x^(i·2^k)·delta_{64j+i} in K.
/// ```
///
/// Squaring is a field automorphism fixing `K`, and `{1, Y, Y^2}` is a `K`-basis (`[E:K] = 3`), so
/// `{1, Y^(2^k), Y^(2^(k+1))}` is one too: `V_k = 0` forces every `R_{j,k} = 0`. At fixed `j` those 64 equations say that the polynomial
/// `D_j(U) = sum_{i<64} delta_{64j+i}·U^i`, of degree at most 63, vanishes at
/// `x, x^2, x^4, ..., x^(2^63)`. Those are 64 distinct points, since `x` has
/// degree 64 over `F_2`, so `D_j = 0` and `delta = 0`. Hence some `V_k != 0`.
/// Grouped by `p`, the discrepancy is `sum_p f_p·M_p` with
/// `M_p = sum_b g_b^(2^(8p))·V_{8p+b} = (sum_b g_b·V_{8p+b}^(2^(-8p)))^(2^(8p))`. The Frobenius is a bijection, so for
/// a `p` with some `V_{8p+b} != 0` the inner form is a nonzero linear form in the `g_b`, zero with probability
/// `1 / |E|`, and otherwise the outer one is nonzero in the `f_p`, zero with probability `1 / |E|`:
/// `2 / |E|` in all, which the WHIR parameter search adds to the batching numerator (`RING_SWITCH_ERROR_NUMERATOR`,
/// `crates/verifier/tests/whir_table`).
///
/// The 64 terms are also the floor: the weights must separate any nonzero
/// error on the 192 transposed `K`-columns, which is `|S|` `E`-equations, i.e.
/// `3·|S|` `K`-equations, in `192` `K`-unknowns, and with `3·|S| < 192` a
/// nonzero error lies in the kernel for EVERY coefficient choice and passes
/// with probability one.
///
/// With `scale`, the weights are those of `v -> Phi(scale v)`, for a claim that joins a merged ring switch as `scale`
/// times itself.
pub(crate) fn build_coordinate_weights(challenges: &[F192; MAP_CHALLENGES], scale: F192) -> [F192; DEGREE_E] {
    std::array::from_fn(|w| apply_map(scale * coordinate_basis(w), challenges))
}

/// `Phi(value)` of [`build_coordinate_weights`], stage by stage.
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

// ---------------------------------------------------------------------------
// Building blocks
// ---------------------------------------------------------------------------

/// Compute `rs_eq_ind`, the transparent E-valued weight vector over the
/// suffix domain: `rs_eq_ind[y] = Phi(suffix_tensor[y])` where `Phi` sends
/// E-basis bit w to `coordinate_weights[w]`, i.e.
///
/// `rs_eq_ind[y] = sum_w bit_w(suffix_tensor[y]) * coordinate_weights[w]`
///
/// Naive reference: a per-position bit-scan.
#[cfg(test)]
pub fn fold_ext_elems_naive(suffix_tensor: &[F192], coordinate_weights: &[F192; DEGREE_E]) -> Vec<F192> {
    parallel::map_collect(suffix_tensor.len(), |i| {
        let mut acc = F192::ZERO;
        for (limb, mut bits) in suffix_tensor[i].to_limbs().into_iter().enumerate() {
            while bits != 0 {
                acc += coordinate_weights[64 * limb + bits.trailing_zeros() as usize];
                bits &= bits - 1;
            }
        }
        acc
    })
}

/// `Phi(eq(point, y))` over a claim's suffix domain, for an F_2-linear `Phi` given by its
/// value on every coordinate basis element of `E`.
#[derive(Clone)]
pub(crate) struct RingWeight {
    weights: [F192; DEGREE_E],
    point: Vec<F192>,
}

/// A [`RingWeight`] ready to fill its values: the factored `eq(point, ·)` and `Phi` as bit folds.
pub(crate) struct RingFold {
    eq_lo: Vec<F192>,
    eq_hi: Vec<F192>,
    /// The weights of a product's 192 bits, its first 128 then its last 64, to fold 64 products at a time.
    fold: (BitFold, BitFold),
}

/// The `w`-th `F_2`-coordinate basis element of `E`: bits 0..64 are K's power
/// basis, bits 64..128 shift it by Y, and bits 128..192 by Y^2.
pub(crate) fn coordinate_basis(w: usize) -> F192 {
    let mut limbs = [0; 3];
    limbs[w / 64] = 1 << (w % 64);
    F192::from_limbs(limbs)
}

impl RingWeight {
    pub(crate) fn new(weights: [F192; DEGREE_E], point: Vec<F192>) -> Self {
        Self { weights, point }
    }

    /// The tables that fill the weight's values.
    pub(crate) fn fold(&self) -> RingFold {
        let (eq_lo, eq_hi) = build_eq_split_ext(&self.point);
        RingFold {
            eq_lo,
            eq_hi,
            fold: (BitFold::new(&self.weights[..128]), BitFold::new(&self.weights[128..])),
        }
    }

    /// `Phi(value)`.
    pub(crate) fn apply(&self, value: F192) -> F192 {
        apply(&self.weights, value)
    }
}

/// `Phi(value)` for the map `weights` ([`build_coordinate_weights`]): the weights of `value`'s bits.
pub(crate) fn apply(weights: &[F192; DEGREE_E], value: F192) -> F192 {
    let mut acc = F192::ZERO;
    for (limb, word) in value.to_limbs().into_iter().enumerate() {
        let mut bits = word;
        while bits != 0 {
            acc += weights[limb * PACKING_WIDTH + bits.trailing_zeros() as usize];
            bits &= bits - 1;
        }
    }
    acc
}

impl RingFold {
    /// `out[j] += Phi(eq(point, start + j))`.
    pub(crate) fn add_chunk(&self, start: usize, out: &mut [F192]) {
        let block_len = self.eq_lo.len();
        assert!(start + out.len() <= block_len * self.eq_hi.len());
        let mut done = 0;
        while done < out.len() {
            let index = start + done;
            let lo = index % block_len;
            let len = (block_len - lo).min(out.len() - done);
            let e_hi = self.eq_hi[index / block_len];
            self.fold_products(&self.eq_lo[lo..lo + len], e_hi, &mut out[done..done + len]);
            done += len;
        }
    }

    /// `out[j] += Phi(e_lo[j] * e_hi)`, 64 products at a time through the bit fold.
    #[inline]
    fn fold_products(&self, e_lo: &[F192], e_hi: F192, out: &mut [F192]) {
        debug_assert_eq!(e_lo.len(), out.len());
        let mut rows = [[0u64; 3]; BLOCK];
        let mut folded = [F192::ZERO; BLOCK];
        let (mut head, mut tail) = ([[0u8; 16]; BLOCK], [[0u8; 8]; BLOCK]);
        for (e_lo, out) in e_lo.chunks(BLOCK).zip(out.chunks_mut(BLOCK)) {
            let n = e_lo.len();
            let (lo4, lo_r) = e_lo.as_chunks::<4>();
            for (k, e_lo) in lo4.iter().enumerate() {
                for (j, p) in mul4(*e_lo, [e_hi; 4]).into_iter().enumerate() {
                    rows[4 * k + j] = p.to_limbs();
                }
            }
            for (j, &e_lo) in lo_r.iter().enumerate() {
                rows[4 * lo4.len() + j] = (e_lo * e_hi).to_limbs();
            }
            let bytes = primitives::cast_slice::<[u64; 3], [u8; 24]>(&rows[..n]);
            for ((row, h), t) in bytes.iter().zip(&mut head).zip(&mut tail) {
                (*h, *t) = (
                    *row.first_chunk().expect("24 bytes"),
                    *row.last_chunk().expect("24 bytes"),
                );
            }
            let (head_fold, tail_fold) = &self.fold;
            head_fold.fold_block_pair(tail_fold, &head[..n], &tail[..n], &mut folded);
            let (out8, out_r) = out.as_chunks_mut::<8>();
            for (o, f) in out8.iter_mut().zip(folded.as_chunks::<8>().0) {
                xor_into8(o, f);
            }
            for (o, f) in out_r.iter_mut().zip(&folded[8 * out8.len()..]) {
                *o += *f;
            }
        }
    }
}

/// Split point for the factored eq build: low half sized ~n/2 (min 4, the
/// point where two factor tables beat one full build).
fn split_n_lo(n: usize) -> usize {
    (n / 2).clamp(4.min(n), n)
}

/// Factored eq tensor: `eq(point, y) = eq_lo[y & (2^n_lo - 1)] * eq_hi[y >> n_lo]`
/// (LSB-first indexing, matching `eq_table_serial`). Materializes
/// `2^n_lo + 2^(n - n_lo)` entries instead of `2^n`; field multiplication is
/// exact, so the reconstructed entries are bit-identical to the full build.
fn build_eq_split_ext(point: &[F192]) -> (Vec<F192>, Vec<F192>) {
    let n_lo = split_n_lo(point.len());
    (eq_table_serial(&point[..n_lo]), eq_table_serial(&point[n_lo..]))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tensor_algebra::transpose_s_hat;
    use crate::whir::inner_product_base_ext;
    use rand::{Rng, SeedableRng, rngs::StdRng};

    /// A ring weight's fold writes `Phi(eq(point, y))`, the map applied to the dense `eq` table.
    #[test]
    fn ring_fold_writes_phi_of_eq() {
        let mut rng = StdRng::seed_from_u64(0xdec0_de01_2345_6789);
        let point: Vec<F192> = (0..10).map(|_| rng.random()).collect();
        let weights = rng.random();
        let mut folded = vec![F192::ZERO; 1 << point.len()];
        RingWeight::new(weights, point.clone()).fold().add_chunk(0, &mut folded);
        assert_eq!(folded, fold_ext_elems_naive(&eq_table_serial(&point), &weights));
    }

    /// The contract between the native opener and every verifier that batches
    /// from `Phi`'s coefficients (the recursion guest, the Lean
    /// verifier): weighting the COLUMN view by `build_coordinate_weights` must
    /// equal applying `Phi` to the ROW view and combining with `x^j`. If this
    /// drifts, the guest computes a different opening target than the prover.
    #[test]
    fn column_weights_match_the_row_side_linearized_map() {
        let mut rng = StdRng::seed_from_u64(0xF00D_BEEF_1234_5678);
        for _ in 0..4 {
            let challenges = rng.random();
            let s_hat_v: [F192; PACKING_WIDTH] = rng.random();

            // Column side: sum_w weights[w] * t_w over the transposed K columns.
            let columns = transpose_s_hat(&s_hat_v);
            let lhs = inner_product_base_ext(&columns, &build_coordinate_weights(&challenges, F192::ONE));

            // Row side: sum_j x^j * Phi(y_j), the guest's loop.
            let x = F192::new(2, 0, 0);
            let mut rhs = F192::ZERO;
            let mut x_pow = F192::ONE;
            for y in &s_hat_v {
                let phi = apply_map(*y, &challenges);
                rhs += x_pow * phi;
                x_pow *= x;
            }
            assert_eq!(lhs, rhs, "column weights and row-side Phi disagree");
        }
    }

    /// The scaled weights are the map of the scaled basis: weighting the column view by them applies `Phi` to `scale`
    /// times each slice, so a claim merged as `rho^j` times itself takes `build_coordinate_weights(.., rho^j)`.
    #[test]
    fn scaled_weights_map_the_scaled_slices() {
        let mut rng = StdRng::seed_from_u64(0x5CA1_E000_0000_0001);
        for _ in 0..4 {
            let challenges: [F192; MAP_CHALLENGES] = rng.random();
            let scale: F192 = rng.random();
            let weights = build_coordinate_weights(&challenges, scale);
            for (w, &weight) in weights.iter().enumerate() {
                assert_eq!(
                    weight,
                    apply_map(scale * coordinate_basis(w), &challenges),
                    "coordinate {w}"
                );
            }
            let s_hat_v: [F192; PACKING_WIDTH] = rng.random();
            let lhs = inner_product_base_ext(&transpose_s_hat(&s_hat_v), &weights);
            let x = F192::new(2, 0, 0);
            let (mut rhs, mut x_pow) = (F192::ZERO, F192::ONE);
            for &y in &s_hat_v {
                rhs += x_pow * apply_map(scale * y, &challenges);
                x_pow *= x;
            }
            assert_eq!(lhs, rhs);
        }
    }

    /// The two-stage evaluation against the expanded form `sum_k C_k·v^(2^k)` with
    /// `C_{8p+b} = f_p·g_b^(2^(8p))`, the coefficient table a verifier builds.
    #[test]
    fn map_expands_to_its_coefficients() {
        let mut rng = StdRng::seed_from_u64(0x1234_5678_9abc_def0);
        for _ in 0..4 {
            let challenges: [F192; MAP_CHALLENGES] = rng.random();
            let (f, g) = challenges.split_at(MAP_CHALLENGES / 2);
            let coefficients: [F192; PACKING_WIDTH] = std::array::from_fn(|k| {
                let mut g_b = g[k % 8];
                for _ in 0..8 * (k / 8) {
                    g_b = g_b.square();
                }
                f[k / 8] * g_b
            });
            let value = rng.random();
            let mut expanded = F192::ZERO;
            let mut frobenius = value;
            for coefficient in coefficients {
                expanded += coefficient * frobenius;
                frobenius = frobenius.square();
            }
            assert_eq!(apply_map(value, &challenges), expanded);
        }
    }
}
