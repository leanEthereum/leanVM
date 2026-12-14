//! Step 3's first [`SKIP`] rounds, over the sixteen packs of a group (half a block position), from one pass over
//! the witness.
//!
//! A round reads the summand at `0`, `1` and infinity in its variable, so the four together read it at every point
//! `p` of `{0, 1, infinity}^4`, summed over the groups `g`, the half, block and segment:
//!
//! ```text
//!     sums[p] = sum over g of eq(point[4..], g) * Q(p, g)
//!     Q(p, g) = sum over positions j of weights[j] * (kappa S[j] + (kappa + S[j + 1]) S[j + 2])
//! ```
//!
//! where `S[j]` is group `g`'s packs at position `j` at `s`, multilinear in `p`, a coordinate at infinity being the
//! sum of the two others. At a binary point, a pack, that is the pack's part of `U` at `s`, which the product pass
//! kept. At a mixed point only `weights[j] * S[j + 1] * S[j + 2]` is left, the rest being of degree one in a
//! coordinate at infinity, and its two extended embeddings multiply in one carry-less product. Written as a
//! polynomial in `s` ([`AtS`]), the weight multiplies it in three more, so a block's sums are binary polynomials,
//! evaluated at `s` once per point.

use primitives::bit_fold::BitFold;
use primitives::field::lanes::Wide8;
use primitives::field::{F192, F192Unreduced, clmul8_low, powers};
use primitives::hash::positions::row_positions;
use primitives::multilinear::{eq_table, poly_eval};
use primitives::transcript::ProverState;
use verifier::keccak::PRODUCT_BITS;

use crate::kernels::{PACKS, Run, embed_run, xor};
use crate::layer::{Layer, Sumcheck};
use crate::protocol::Claim;

/// The rounds the skip proves, and the packs of a group they bind.
pub const SKIP: usize = 4;
const GROUP: usize = 1 << SKIP;
/// The points of `{0, 1, infinity}^SKIP`, infinity as digit 2 and variable `k` the `k`-th digit, and those with a
/// digit at infinity.
const TERNARY: usize = 3usize.pow(SKIP as u32);
const MIXED: usize = TERNARY - GROUP;
/// A block's mixed points, both groups'.
const SLOTS: usize = 2 * MIXED;

/// The point of `{0, 1, infinity}^SKIP` of a pack of a group.
const fn ternary(q: usize) -> usize {
    (q & 1) + 3 * (q >> 1 & 1) + 9 * (q >> 2 & 1) + 27 * (q >> 3 & 1)
}

/// The mixed points in increasing order, each with the points at `0` and `1` along its lowest digit at infinity,
/// whose values sum to its own.
const MIXED_POINTS: [[usize; 3]; MIXED] = {
    let mut out = [[0; 3]; MIXED];
    let (mut i, mut t) = (0, 0);
    while t < TERNARY {
        let (mut k, mut step) = (0, 1);
        while k < SKIP && t / step % 3 != 2 {
            k += 1;
            step *= 3;
        }
        if k < SKIP {
            out[i] = [t, t - 2 * step, t - step];
            i += 1;
        }
        t += 1;
    }
    out
};

/// The summand at every point of `{0, 1, infinity}^SKIP`, by its ternary digits. `per_pack` are the packs' parts of
/// `U` from the product pass.
pub(crate) fn sums(layer: &Layer, claim: &Claim, s: F192, per_pack: &[[F192; PRODUCT_BITS]]) -> Vec<F192> {
    let at = AtS::new(s);
    // Word `k` of each position's weight as a polynomial in `s`, at `words[k][j]`.
    let polys: Vec<[u64; 3]> = claim.weights.iter().map(|&w| at.poly(w).to_limbs()).collect();
    let words = [0, 1, 2].map(|k| polys.iter().map(|p| p[k]).collect::<Vec<u64>>());
    // Each task's weight, for each half: the groups of a block alternate.
    let eq = eq_table(&claim.point[SKIP..]);
    let groups = [0, 1].map(|half| layer.task_weights(&eq.iter().skip(half).step_by(2).copied().collect::<Vec<_>>()));
    // Each worker's scratch rides beside its sums.
    let scratch = || (vec![[[0; 8]; SLOTS]; 5], vec![[Wide8::ZERO; 3]; SLOTS]);
    let (_, mixed) = parallel::fold_reduce(
        layer.n_tasks(),
        || (scratch(), [F192Unreduced::ZERO; TERNARY]),
        |((extended, block), sums), task| {
            block_sums(layer.task(task), &words, extended, block);
            for (half, groups) in groups.iter().enumerate() {
                for (i, &[t, ..]) in MIXED_POINTS.iter().enumerate() {
                    let product = block[MIXED * half + i].map(Wide8::sum);
                    sums[t] ^= at.eval(product).mul_unreduced(groups[task]);
                }
            }
        },
        |(kept, mut a), (_, b)| {
            for (a, b) in a.iter_mut().zip(b) {
                *a ^= b;
            }
            (kept, a)
        },
    );
    let mut sums: Vec<F192> = mixed.iter().map(|s| s.reduce()).collect();
    let half = claim.point[SKIP];
    for q in 0..GROUP {
        sums[ternary(q)] = (F192::ONE + half) * poly_eval(&per_pack[q], s) + half * poly_eval(&per_pack[GROUP + q], s);
    }
    sums
}

/// A block's sums at the mixed points of each group: slot `MIXED * half + i` holds `sum over positions j of
/// weights[j] * S[j + 1] * S[j + 2]` at mixed point `i` of group `half`, as its three partial products with the words
/// of the weights. Lane `i` of a slot holds the positions `z + i` of every run: a row of five runs, which `chi`
/// mixes, has eight consecutive positions' weights per run.
fn block_sums(block: &[u64], words: &[Vec<u64>; 3], extended: &mut [[Run; SLOTS]], out: &mut [[Wide8; 3]]) {
    out.fill([Wide8::ZERO; 3]);
    for r in 0..5 {
        for z in (0..64).step_by(8) {
            let js = row_positions(r, z);
            for (extended, &j) in extended.iter_mut().zip(&js) {
                extend(&embed_run(block, j), extended);
            }
            let w: [[Run; 3]; 5] = js.map(|j| words.each_ref().map(|w| w[j..][..8].try_into().expect("a run")));
            for (p, out) in out.iter_mut().enumerate() {
                let mut sum = [Wide8::ZERO; 3];
                for (x, w) in w.iter().enumerate() {
                    let product = clmul8_low(extended[(x + 1) % 5][p], extended[(x + 2) % 5][p]);
                    for (sum, &w) in sum.iter_mut().zip(w) {
                        *sum += Wide8::mul(product, w);
                    }
                }
                for (out, sum) in out.iter_mut().zip(sum) {
                    *out += sum;
                }
            }
        }
    }
}

/// A run's packs at the mixed points of each group, by slot: along a variable, the value at infinity is the sum of
/// the two others.
fn extend(packs: &[Run; PACKS], out: &mut [Run; SLOTS]) {
    // Both groups at once, group `half` in bits `32 * half ..` of each value.
    let mut values = [[0u64; 8]; TERNARY];
    for q in 0..GROUP {
        values[ternary(q)] = std::array::from_fn(|i| packs[q][i] | packs[GROUP + q][i] << 32);
    }
    for &[t, zero, one] in &MIXED_POINTS {
        values[t] = xor(values[zero], values[one]);
    }
    for half in 0..2 {
        for (i, &[t, ..]) in MIXED_POINTS.iter().enumerate() {
            out[MIXED * half + i] = values[t].map(|v| v >> (32 * half) & 0xffff_ffff);
        }
    }
}

/// Send the skip's rounds from the summand at every point they read.
pub(crate) fn prove_rounds(ps: &mut ProverState, claim: &Claim, mut sums: Vec<F192>, sumcheck: &mut Sumcheck) {
    for i in 0..SKIP {
        // The round's values at `0`, `1` and infinity, summed over the later variables' binary points.
        let later = eq_table(&claim.point[i + 1..SKIP]);
        let at = |d: usize| -> F192 {
            later
                .iter()
                .enumerate()
                .map(|(b, &eq)| eq * sums[d + 3 * ternary(b)])
                .sum()
        };
        let c = sumcheck.round(ps, at(0), Some(at(1)), at(2), claim.point[i]);
        // At `c`, a value along the variable is `v0 + c (v0 + v1) + (c^2 + c) v_infinity`.
        sums = sums
            .as_chunks::<3>()
            .0
            .iter()
            .map(|v| v[0] + c * (v[0] + v[1]) + (c.square() + c) * v[2])
            .collect();
    }
}

/// Coefficients a polynomial [`AtS::eval`] reads may have: a weight's 192 and a product's 47, in whole words.
const COEFFS: usize = 256;

/// Field elements as binary polynomials at `s`.
struct AtS {
    /// An element's coordinates to the polynomial of degree below 192 whose value at `s` is the element.
    unit: BitFold,
    /// A polynomial's coefficients, [`COEFFS`] of them, to its value at `s`.
    powers: BitFold,
}

impl AtS {
    fn new(s: F192) -> Self {
        // Gauss-Jordan on the powers of `s` below 192, each tagged with its exponent: the reduced rows are the unit
        // vectors, tagged with their polynomials.
        let powers = powers(s, COEFFS);
        let mut rows: Vec<(F192, F192)> = (0..192).map(|i| (powers[i], F192::unit(i))).collect();
        for k in 0..192 {
            let pivot = (k..192)
                .find(|&r| rows[r].0.bit(k) == 1)
                .expect("a layer's point generates `E` (`verifier::keccak::layer_point`)");
            rows.swap(k, pivot);
            let (value, tag) = rows[k];
            for (r, row) in rows.iter_mut().enumerate() {
                if r != k && row.0.bit(k) == 1 {
                    *row = (row.0 + value, row.1 + tag);
                }
            }
        }
        let unit: Vec<F192> = rows.iter().map(|row| row.1).collect();
        Self {
            unit: BitFold::new(&unit),
            powers: BitFold::new(&powers),
        }
    }

    /// The polynomial of degree below 192 whose value at `s` is `w`, its three words as an element's limbs.
    fn poly(&self, w: F192) -> F192 {
        self.unit.fold_row(&w.to_le_bytes())
    }

    /// `p_0 + x^64 p_1 + x^128 p_2` at `s`, for the three partial products of a weight's words.
    fn eval(&self, [p0, p1, p2]: [u128; 3]) -> F192 {
        let (lo, hi) = (|p: u128| p as u64, |p: u128| (p >> 64) as u64);
        let words = [lo(p0), hi(p0) ^ lo(p1), hi(p1) ^ lo(p2), hi(p2)];
        self.powers.fold_row(words.map(u64::to_le_bytes).as_flattened())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use primitives::field::gf2_64::mul_wide;
    use rand::{Rng, SeedableRng, rngs::StdRng};

    /// At a random point, and at the points of challenges in `K` and in `GF(2^96)` (a norm `u^(2^96 + 1)`).
    #[test]
    fn polynomials_take_their_values_at_s() {
        let mut rng = StdRng::seed_from_u64(41);
        let u: F192 = rng.random();
        let norm = u * (0..96).fold(u, |v, _| v.square());
        let challenges = [F192::ZERO, F192::ONE, F192::new(rng.random(), 0, 0), norm];
        let points = challenges.map(|t| verifier::keccak::layer_point(t.into()).into());
        for s in [rng.random()].into_iter().chain(points) {
            check_at(&mut rng, s);
        }
    }

    fn check_at(rng: &mut StdRng, s: F192) {
        let at = AtS::new(s);
        let eval = |words: &[u64]| -> F192 {
            let powers = powers(s, 64 * words.len());
            (0..64 * words.len())
                .filter(|&i| words[i / 64] >> (i % 64) & 1 == 1)
                .map(|i| powers[i])
                .sum()
        };
        for _ in 0..20 {
            let w = rng.random();
            let p = at.poly(w).to_limbs();
            assert_eq!(eval(&p), w);
            let product = rng.random::<u64>() >> 17;
            let partial = p.map(|p| mul_wide(product, p));
            assert_eq!(at.eval(partial), w * eval(&[product]));
        }
    }
}
