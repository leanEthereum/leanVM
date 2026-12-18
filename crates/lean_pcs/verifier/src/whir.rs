//! WHIR opening of ZOOK Construction 11.1. Level `i` is stage `i + 1`.
//!
//! A lane is a row of ZOOK's interleaved code, and a cell is one entry of a lane, cell `c` of lane `u`. A leaf holds
//! the code of each lane at one domain point. The weight order of a lane is `[f | r | s | v]`: its main, seed, mask and
//! aux cells. The sumcheck, the fold and the weights read the cells in this order. The coefficient order
//! `[r | s | f | v]` is the order in which the code takes the cells as the coefficients of the lane polynomial in the
//! novel basis.

use std::iter::repeat_n;
use std::rc::Rc;

use verifier::{
    E, INITIAL_FOLDING_FACTOR, K, MAX_LOG_INV_RATE, MIN_LOG_INV_RATE, QUERY_GRINDING_BITS, RESIDUAL_MAX_LOG,
    RS_DOMAIN_INITIAL_REDUCTION_FACTOR, RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR, SUBSEQUENT_FOLDING_FACTOR, Subspace,
    Transcript, VerifierError, dot, eq_eval, eq_kernel, ext_row, multilinear_eval, poly_eval, powers, require,
    sample_queries, sumcheck,
};

use crate::EXT_DEG;
use crate::hash::{Digest, next_root, open};

/// Round-by-round target (bits): the error of every verifier message is at most `2^-SECURITY_BITS`, a ground
/// message's after its grind.
pub const SECURITY_BITS: u32 = 160;

/// The least number of variables `n`.
pub const MIN_VARIABLES: usize = 16;

/// The largest number of variables `n`.
pub const MAX_VARIABLES: usize = 32;

/// `ell_0`, level 0's fold count, which leaves at least `2^12` main cells in a lane.
fn first_fold(n: usize) -> usize {
    (n - 12).min(INITIAL_FOLDING_FACTOR)
}

/// The public shape of a commitment: `2^n` words at the rate exponent `log_inv_rate`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Shape {
    n: usize,
    log_inv_rate: usize,
}

impl Shape {
    /// `16 <= n <= 32` and `1 <= log_inv_rate <= 4`.
    fn is_valid(&self) -> bool {
        (MIN_VARIABLES..=MAX_VARIABLES).contains(&self.n)
            && (MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE).contains(&self.log_inv_rate)
    }
}

/// Query counts by rate exponent and number of variables, one for each level, pinned by `whir_table`.
#[rustfmt::skip]
const WHIR_QUERIES: [[&[usize]; MAX_VARIABLES - MIN_VARIABLES + 1]; MAX_LOG_INV_RATE - MIN_LOG_INV_RATE + 1] = [
    [&[322,82,63], &[322,82,63], &[322,82,63], &[303,77,53], &[295,74,47,47], &[291,73,44,40], &[289,73,43,36], &[288,72,42,33], &[288,72,42,31,30], &[288,72,42,30,27], &[288,72,42,30,25], &[288,72,41,29,24], &[289,72,41,29,23,22], &[289,72,41,29,23,21], &[290,72,42,29,23,20], &[291,72,42,29,23,19], &[292,72,42,29,23,19,18]],
    [&[147,62,50], &[147,62,50], &[147,62,50], &[146,60,44], &[145,59,40,39], &[144,58,38,34], &[144,58,37,31], &[144,58,37,29], &[144,58,37,28,27], &[144,58,36,27,25], &[144,58,36,27,23], &[144,58,36,27,22], &[144,58,36,27,22,21], &[145,58,36,27,21,20], &[145,58,36,27,21,19], &[145,58,36,27,21,18], &[146,58,37,27,21,18,17]],
    [&[97,51,41], &[97,51,41], &[97,51,41], &[96,49,37], &[96,49,35,34], &[96,49,34,30], &[96,48,33,28], &[96,48,33,26], &[96,48,33,26,24], &[96,48,32,25,23], &[96,48,32,25,22], &[96,48,32,25,21], &[96,48,32,25,20,19], &[97,48,32,25,20,18], &[97,49,33,25,20,18], &[97,49,33,25,20,17], &[97,49,33,25,20,17,16]],
    [&[73,43,36], &[73,43,36], &[73,43,36], &[72,42,33], &[72,42,31,30], &[72,42,30,27], &[72,42,30,25], &[72,41,29,24], &[72,41,29,23,22], &[72,41,29,23,21], &[72,42,29,23,20], &[72,42,29,23,19], &[72,42,29,23,19,18], &[73,42,29,23,19,17], &[73,42,29,23,19,17], &[73,42,29,23,19,17], &[73,42,30,23,19,19,17]],
];

/// The bits of the proof of work before each fold challenge of a level, and before `gamma_star` at the last one, by
/// rate exponent and number of variables, one for each level, pinned by `whir_table`, whose parameter search gives
/// them.
#[rustfmt::skip]
const WHIR_FOLD_GRINDING: [[&[u32]; MAX_VARIABLES - MIN_VARIABLES + 1]; MAX_LOG_INV_RATE - MIN_LOG_INV_RATE + 1] = [
    [&[15,4,11], &[15,4,11], &[15,4,11], &[12,3,1], &[11,10,10,0], &[12,7,11,1], &[13,4,3,0], &[14,11,6,2], &[14,10,4,6,3], &[14,10,4,7,8], &[15,11,5,4,13], &[16,12,16,13,9], &[15,12,16,11,16,12], &[16,13,16,11,9,9], &[16,14,8,12,9,10], &[16,15,9,12,9,15], &[16,16,10,13,10,12,13]],
    [&[15,5,0], &[15,5,0], &[15,5,0], &[6,3,0], &[7,3,4,4], &[11,9,7,8], &[11,6,8,6], &[11,6,4,7], &[12,7,4,6,4], &[13,8,13,10,5], &[14,9,13,7,11], &[15,9,13,7,12], &[16,10,13,7,8,7], &[14,11,14,8,15,9], &[15,12,15,9,13,11], &[16,13,16,10,13,13], &[15,14,11,11,13,14,13]],
    [&[7,1,4], &[7,1,4], &[7,1,4], &[15,12,6], &[10,3,3,1], &[10,3,3,9], &[10,11,5,5], &[11,11,4,15], &[12,11,4,5,13], &[13,12,14,8,6], &[14,13,14,7,7], &[15,14,14,7,8], &[16,15,15,8,12,13], &[13,16,16,9,11,15], &[14,11,10,10,12,13], &[15,12,11,11,13,14], &[16,13,12,12,14,16,15]],
    [&[4,3,0], &[4,3,0], &[4,3,0], &[10,6,2], &[10,4,6,3], &[10,4,7,8], &[11,5,4,13], &[12,16,13,9], &[12,16,11,16,12], &[13,16,11,9,9], &[14,8,12,9,10], &[15,9,12,9,15], &[16,10,13,10,12,13], &[13,11,14,11,13,15], &[14,12,15,12,14,15], &[15,13,16,13,15,16], &[16,14,12,14,16,16,16]],
];

/// One level of the opening, with `2^fold` lanes. A lane holds four kinds of cells.
///
/// - `f` is its `2^main_vars` main cells.
/// - `r` is its `queries + 1` seed cells.
/// - `s` is its `mask_len` mask cells.
/// - `v` is its `aux_len` aux cells.
///
/// ```text
/// weight order       [ f | r | s | v ]
/// coefficient order  [ r | s | f | v ]
/// ```
///
/// The fold of the lanes is one lane of the same length. Before the last level, its main cells are the main cells of
/// the next level, and its seed, mask and aux cells, then `pad_len` random cells, the pad, are the carried cells: the
/// aux cells of the next level.
///
/// The message of the level is the cells its lanes take from the level before, the words at level 0. Its entry
/// `c 2^fold + u` belongs to lane `u`. The entries with `c < 2^main_vars` are the main cells of the lanes, and the
/// later ones are their aux cells.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Level {
    /// `ell_i`, the number of fold rounds.
    pub fold: usize,
    /// `nu_i`, the log of the number of domain points per main cell.
    pub log_inv_rate: usize,
    /// `omega_i`, the number of queries.
    pub queries: usize,
    /// `d_i`, the number of variables of the main cells of a lane.
    pub main_vars: usize,
    /// `p_i`, the number of mask cells of a lane.
    pub mask_len: usize,
    /// `a_i`, the number of aux cells of a lane, zero at level 0.
    pub aux_len: usize,
    /// The number of pad cells, zero at the last level.
    pub pad_len: usize,
    /// The bits of the proof of work before each of its fold challenges, and before `gamma_star` at the last level.
    pub fold_grinding_bits: u32,
}

impl Level {
    /// `omega_i + 1`, the number of seed cells. The extra seed allows unsalted Merkle leaves (ZOOK Section 11 and
    /// Appendix B).
    pub fn seed_len(&self) -> usize {
        self.queries + 1
    }

    /// `omega_i + 1 + p_i`, the number of seed and mask cells, the coefficient index of the first main cell.
    pub fn seed_mask_len(&self) -> usize {
        self.seed_len() + self.mask_len
    }

    /// `omega_i + 1 + p_i + a_i`, the number of cells of a lane after its main cells.
    pub fn seed_mask_aux_len(&self) -> usize {
        self.seed_mask_len() + self.aux_len
    }

    /// `2^d_i + omega_i + 1 + p_i + a_i`, the number of cells of a lane.
    pub fn lane_len(&self) -> usize {
        (1 << self.main_vars) + self.seed_mask_aux_len()
    }

    /// `ceil(log2(lane_len))`, the number of coordinates of the out-of-domain point.
    pub fn log_lane_len(&self) -> usize {
        self.lane_len().next_power_of_two().ilog2() as usize
    }

    /// `d_i + nu_i`, the log of the domain of the code of a lane.
    pub fn log_domain(&self) -> usize {
        self.main_vars + self.log_inv_rate
    }
}

/// The pairs `(ell_i, nu_i)` of the levels of `2^n` words. Level 1's rate exponent is `log_inv_rate + 3` at every `n`.
fn ladder_shape(n: usize, log_inv_rate: usize) -> Vec<(usize, usize)> {
    let first = first_fold(n);
    let mut shape = vec![(first, log_inv_rate)];
    let (mut remaining, mut previous_fold, mut previous_rate) = (n - first, INITIAL_FOLDING_FACTOR, log_inv_rate);
    let mut reduction = RS_DOMAIN_INITIAL_REDUCTION_FACTOR;
    while remaining > RESIDUAL_MAX_LOG {
        let rate = previous_rate + previous_fold - reduction;
        let fold = SUBSEQUENT_FOLDING_FACTOR.min(remaining);
        shape.push((fold, rate));
        (remaining, previous_fold, previous_rate) = (remaining - fold, fold, rate);
        reduction = RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR;
    }
    shape
}

/// The levels from `index`, with `main_vars_before` variables before its folds and `aux_len` aux cells per lane, until
/// a list ends, each with the fold grind of its entry of `fold_grinding_bits`. The mask has `2 * 3` cells of `K` at
/// level 0 and 2 cells of `E` after (ZOOK Definition 6.1). The pad fills the next row of the next level's lanes with at
/// least one cell (ZOOK equation (13)).
fn levels_from(
    index: usize,
    main_vars_before: usize,
    aux_len: usize,
    shape: &[(usize, usize)],
    queries: &[usize],
    fold_grinding_bits: &[u32],
) -> Vec<Level> {
    let ([(fold, log_inv_rate), rest @ ..], [queries, more_queries @ ..], [fold_grinding_bits, more_bits @ ..]) =
        (shape, queries, fold_grinding_bits)
    else {
        return Vec::new();
    };
    let mask_len = if index == 0 { 2 * EXT_DEG } else { 2 };
    let seed_mask_aux_len = queries + 1 + mask_len + aux_len;
    let (next_aux_len, pad_len) = match rest {
        [(next_fold, _), ..] => {
            let next_aux_len = (seed_mask_aux_len + (1 << next_fold)) >> next_fold;
            (next_aux_len, (next_aux_len << next_fold) - seed_mask_aux_len)
        }
        [] => (0, 0),
    };
    let level = Level {
        fold: *fold,
        log_inv_rate: *log_inv_rate,
        queries: *queries,
        main_vars: main_vars_before - fold,
        mask_len,
        aux_len,
        pad_len,
        fold_grinding_bits: *fold_grinding_bits,
    };
    let mut levels = vec![level];
    levels.extend(levels_from(
        index + 1,
        main_vars_before - fold,
        next_aux_len,
        rest,
        more_queries,
        more_bits,
    ));
    levels
}

/// The levels of `2^n` words at the rate exponent `log_inv_rate` with `queries[i]` queries and fold grinds of
/// `fold_grinding_bits[i]` at level `i`, until a list ends.
#[doc(hidden)]
pub fn ladder_with_queries(n: usize, log_inv_rate: usize, queries: &[usize], fold_grinding_bits: &[u32]) -> Vec<Level> {
    levels_from(0, n, 0, &ladder_shape(n, log_inv_rate), queries, fold_grinding_bits)
}

/// The levels of `2^n` words at the rate exponent `log_inv_rate`, or `None` for an unsupported shape or a table
/// without one query count and one fold grind a level.
pub fn ladder(n: usize, log_inv_rate: usize) -> Option<Vec<Level>> {
    if !(Shape { n, log_inv_rate }).is_valid() {
        return None;
    }
    let shape = ladder_shape(n, log_inv_rate);
    let (rate, size) = (log_inv_rate - MIN_LOG_INV_RATE, n - MIN_VARIABLES);
    let (queries, fold_grinding_bits) = (WHIR_QUERIES[rate][size], WHIR_FOLD_GRINDING[rate][size]);
    (shape.len() == queries.len() && shape.len() == fold_grinding_bits.len())
        .then(|| levels_from(0, n, 0, &shape, queries, fold_grinding_bits))
}

/// A lane of `lane_len` cells in the coefficient order from the lane in the weight order.
#[doc(hidden)]
pub fn to_coefficient_order<T: Copy>(level: &Level, lane: &[T]) -> Vec<T> {
    let (main, rest) = lane.split_at(1 << level.main_vars);
    let (seed_mask, aux) = rest.split_at(level.seed_mask_len());
    [seed_mask, main, aux].concat()
}

/// `What_b(K(x))` for `b < log_lane_len` at leaf `x`, the normalized subspace polynomials (Annex D, `lem:subspace`).
fn subspace_at_leaf(level: &Level) -> impl Fn(u64) -> Vec<K> {
    let subspace = Subspace::new(level.log_lane_len() - 1);
    move |x| subspace.at(K(x))
}

/// The generators `1, y, y^2` of `E` over `K`.
const GENERATORS: [E; EXT_DEG] = [E::new(1, 0, 0), E::new(0, 1, 0), E::new(0, 0, 1)];

/// The mask weight `sl_U(alpha, m)` of ZOOK Definition 6.1 on `mask_len` cells, 6 or 2, `sum = sum_b alpha_b` and `m`
/// the first `mask_len / 2` generators. The first half weighs `m_b` and the second half `m_b sum`.
#[doc(hidden)]
pub fn mask_weight(mask_len: usize, sum: E) -> Vec<E> {
    let generators = &GENERATORS[..mask_len / 2];
    let summed = generators.iter().map(|&generator| generator * sum);
    generators.iter().copied().chain(summed).collect()
}

type WeightAt = Box<dyn Fn(&[E]) -> E>;

/// A term of the running weight on the main cells.
struct GluedClaim {
    /// `epsilon^h` for initial claim `h`, or `lam` or `lam^2`, times the `epsilon` of each sumcheck after it is added.
    scalar: E,
    /// The number of fold challenges sampled before the claim.
    fold_start: usize,
    /// Its weight at the terminal point from `fold_start` on.
    weight_at: WeightAt,
}

/// The weight on the aux cells of a level, folded at its `alphas`: a function of `alphas` and `eq(alphas, .)`.
type AuxWeightAt = Box<dyn FnOnce(&[E], &[E]) -> Vec<E>>;

/// The state before the rounds of a level: the running claim `mu` and its weight.
struct WhirState {
    claim: E,
    /// Every fold challenge so far.
    alphas: Vec<E>,
    /// The weight on the main cells.
    glued: Vec<GluedClaim>,
    /// The weight on the aux cells.
    aux_weight_at: AuxWeightAt,
}

/// The state after the rounds of a level. The rounds fold the lanes of the level into one lane `F` at `alphas`, and
/// the claim becomes `mu' = <W', F>` for the folded weight `W'`.
struct Folded {
    claim: E,
    alphas: Vec<E>,
    /// `W'` on the main cells of `F`.
    glued: Vec<GluedClaim>,
    /// `W'` on the carried cells `[r | s | v]` of `F`, before the pad.
    carried_weight: Vec<E>,
    /// `eq(alphas, .)` at the `alphas` of the level, which folds an opened leaf.
    eqs: Vec<E>,
}

/// `lam eq(ood_point, 2^d_i + k)` for each carried cell `k < omega_i + 1 + p_i + a_i` before the pad: the low
/// `low_bits <= d_i` bits of `2^d_i + k` are `k`, and the others are `2^(d_i - low_bits)`.
fn carried_ood_weight(level: &Level, ood_point: &[E], lam: E) -> Vec<E> {
    let low_bits = level.seed_mask_aux_len().next_power_of_two().ilog2() as usize;
    let high: E = (ood_point.iter().enumerate().skip(low_bits))
        .map(|(b, &coordinate)| {
            if b == level.main_vars {
                coordinate
            } else {
                E::ONE + coordinate
            }
        })
        .product();
    let lam_high = lam * high;
    (eq_kernel(&ood_point[..low_bits]).into_iter())
        .take(level.seed_mask_aux_len())
        .map(|eq| lam_high * eq)
        .collect()
}

/// `X_index(x)` from `what = What_b(x)`, the product of `What_b` over the set bits `b` of `index < 2^|what|`.
fn novel_at(index: usize, what: &[K]) -> K {
    (0..what.len())
        .filter(|b| index >> b & 1 == 1)
        .fold(K::ONE, |product, b| product * what[b])
}

/// Adds `value X_j(x)` to `out[j]` for each `j`, from `what = What_b(x)`, by `X_(2^b + j) = What_b X_j` for `j < 2^b`.
fn novel_spread(out: &mut [E], value: E, what: &[K]) {
    if let [out] = out {
        *out += value;
    } else if out.len() > 1 {
        let b = (out.len() - 1).ilog2() as usize;
        let (low, high) = out.split_at_mut(1 << b);
        novel_spread(low, value, what);
        novel_spread(high, value * what[b], what);
    }
}

/// `sum_j coefficients[j] X_j(x)` from `what = What_b(x)`, by `X_(2^b + j) = What_b X_j` for `j < 2^b`.
fn novel_eval(coefficients: &[E], what: &[K]) -> E {
    match coefficients {
        [] => E::ZERO,
        [coefficient] => *coefficient,
        _ => {
            let b = (coefficients.len() - 1).ilog2() as usize;
            let (low, high) = coefficients.split_at(1 << b);
            novel_eval(low, what) + novel_eval(high, what) * what[b]
        }
    }
}

/// The weight at `point` of the queries `x_q`, with the weights `w_q`, on the main cells, main cell `c` at the
/// coefficient `start + c`, for `start < 2^|point|`. `whats[q]` holds `What_b(x_q)` for `b <= |point|`.
///
/// ```text
/// induced_weight = sum_q w_q sum_c eq(point, c) X_(start + c)(x_q)        over c < 2^|point|
/// ```
fn induced_weight(start: usize, whats: &[Vec<K>], query_weights: &[E], point: &[E]) -> E {
    // The sum over `c` runs over its bits, lowest first, with the sums `(no_carry, carry)` of the terms without and
    // with a carry into the next bit of `start + c`.
    let weight_at = |what: &[K]| {
        let (mut no_carry, mut carry) = (E::ONE, E::ZERO);
        for (b, &coordinate) in point.iter().enumerate() {
            let (p_no_carry, p_carry) = (coordinate * no_carry, coordinate * carry);
            (no_carry, carry) = if start >> b & 1 == 1 {
                (
                    (no_carry + p_no_carry) * what[b],
                    p_no_carry + carry + p_carry + p_carry * what[b],
                )
            } else {
                (
                    no_carry + p_no_carry + (p_no_carry + carry + p_carry) * what[b],
                    p_carry,
                )
            };
        }
        no_carry + carry * what[point.len()]
    };
    (query_weights.iter().zip(whats))
        .map(|(&weight, what)| weight * weight_at(what))
        .sum()
}

/// The weight of the queries `x_q` of the code switch of `level`, with the weights `w_q`, on the aux cells of the next
/// level after its rounds, with the challenges `alphas` and `eqs = eq(alphas, .)`. `whats[q]` holds `What_b(x_q)`.
///
/// Carried cell `k = h lanes + u`, `lanes = 2^|alphas|`, is aux cell `h` of lane `u` at the next level. In the code of
/// `level` it is a seed or mask cell at the coefficient `k`, an aux cell at the coefficient `2^d_i + k`, where
/// `X_(2^d_i + k) = What_(d_i) X_k`, or a pad cell, which is not in the code. Its factor `phi_k` is 1, `What_(d_i)` or
/// 0, and
///
/// ```text
/// induced_aux_weight[h] = sum_q w_q sum_u eq(alphas, u) phi_k(x_q) X_k(x_q)
/// ```
///
/// With `middle = h lanes + lanes / 2`, aux cell `h` takes `phi_middle` for the whole row. With
/// `X_k = X_h(What_(|alphas| + .)) X_u` and `sum_u eq(alphas, u) X_u = prod_b (1 + alpha_b (1 + What_b))`, it weighs
/// `w_q phi_middle X_h prod_b (..)`, and each of its cells of another factor adds
/// `w_q eq(alphas, u) (phi_k + phi_middle) X_k`.
fn induced_aux_weight(level: &Level, whats: &[Vec<K>], query_weights: &[E], alphas: &[E], eqs: &[E]) -> Vec<E> {
    let lanes = eqs.len();
    let next_aux_len = (level.seed_mask_aux_len() + level.pad_len) / lanes;
    // The factor of carried cell `k` is `[1, What_(d_i), 0][kind(k)]`.
    let kind = |k: usize| usize::from(k >= level.seed_mask_len()) + usize::from(k >= level.seed_mask_aux_len());
    let middle_kind = |h: usize| kind(h * lanes + lanes / 2);
    // Aux cell `h` takes the factor 1 below `one_end`, `What_(d_i)` below `top_end` and 0 after.
    let one_end = (0..next_aux_len).take_while(|&h| middle_kind(h) == 0).count();
    let top_end = (0..next_aux_len).take_while(|&h| middle_kind(h) <= 1).count();
    let corrections: Vec<(usize, usize, usize)> = (0..next_aux_len * lanes)
        .filter(|&k| kind(k) != middle_kind(k / lanes))
        .map(|k| (k, kind(k), middle_kind(k / lanes)))
        .collect();
    let (mut total, mut correction_sums) = (vec![E::ZERO; next_aux_len], vec![E::ZERO; corrections.len()]);
    for (&weight, what) in query_weights.iter().zip(whats) {
        let top = what[level.main_vars];
        let factors = [K::ONE, top, K::ZERO];
        let lane_sum = (alphas.iter().zip(what))
            .map(|(&alpha, &value)| E::ONE + alpha * (K::ONE + value))
            .fold(weight, |product, factor| product * factor);
        let aux_what = &what[alphas.len()..];
        novel_spread(&mut total[..one_end], lane_sum, aux_what);
        let top_lane_sum = lane_sum * top;
        for h in one_end..top_end {
            total[h] += top_lane_sum * novel_at(h, aux_what);
        }
        for (sum, &(k, cell_kind, middle_kind)) in correction_sums.iter_mut().zip(&corrections) {
            let (factor, basis) = (factors[cell_kind] + factors[middle_kind], novel_at(k, what));
            *sum += weight * if factor == K::ONE { basis } else { factor * basis };
        }
    }
    for (&(k, _, _), sum) in corrections.iter().zip(correction_sums) {
        total[k / lanes] += eqs[k % lanes] * sum;
    }
    total
}

/// The state of level 0 at its `epsilon`: the three initial claims `(point, value)` batched with the powers of
/// `epsilon`, each point glued with the weight `eq(point, .)`.
fn initial_state(epsilon: E, claims: [(Vec<E>, E); 3]) -> WhirState {
    let scalars = powers(epsilon, claims.len());
    let claim = (scalars.iter().zip(&claims))
        .map(|(&scalar, &(_, value))| scalar * value)
        .sum();
    let glued = (scalars.into_iter().zip(claims))
        .map(|(scalar, (point, _))| GluedClaim {
            scalar,
            fold_start: 0,
            weight_at: Box::new(move |x| eq_eval(&point, x)),
        })
        .collect();
    WhirState {
        claim,
        alphas: Vec::new(),
        glued,
        aux_weight_at: Box::new(|_, _| Vec::new()),
    }
}

/// `rounds` sumcheck rounds of degree 2 on `claim`, each challenge after a grind of `grinding_bits`: the challenges and
/// the claim at them.
fn ground_sumcheck(
    transcript: &mut Transcript,
    mut claim: E,
    rounds: usize,
    grinding_bits: u32,
) -> Result<(Vec<E>, E), VerifierError> {
    let mut point = Vec::with_capacity(rounds);
    for _ in 0..rounds {
        let message = transcript.sumcheck_round_poly(3, claim, None)?;
        transcript.grind_check(grinding_bits)?;
        let challenge = transcript.sample();
        point.push(challenge);
        claim = poly_eval(&message, challenge);
    }
    Ok((point, claim))
}

/// Step 3 at the mask sum `mu~` and the batching challenge `epsilon` of steps 1 and 2: `ell_i` sumcheck rounds on
/// `mu~ + epsilon mu`, lowest lane bit first, each `alpha` after a grind. The weight becomes `epsilon` times the weight
/// folded at `alphas`, and `sl_U(alphas, m)` on the mask cells (ZOOK equation (12)).
fn sumcheck_rounds(
    transcript: &mut Transcript,
    level: &Level,
    mask_sum: E,
    epsilon: E,
    mut state: WhirState,
) -> Result<Folded, VerifierError> {
    let (alphas, claim) = ground_sumcheck(
        transcript,
        mask_sum + epsilon * state.claim,
        level.fold,
        level.fold_grinding_bits,
    )?;
    let eqs = eq_kernel(&alphas);
    let aux_weight = (state.aux_weight_at)(&alphas, &eqs);
    for glued in &mut state.glued {
        glued.scalar *= epsilon;
    }
    state.alphas.extend(&alphas);
    Ok(Folded {
        claim,
        alphas: state.alphas,
        glued: state.glued,
        carried_weight: repeat_n(E::ZERO, level.seed_len())
            .chain(mask_weight(level.mask_len, alphas.iter().copied().sum()))
            .chain(aux_weight.into_iter().map(|weight| epsilon * weight))
            .collect(),
        eqs,
    })
}

/// Step 4, the code switch from `level`. The claim becomes `mu' + lam ood_value + lam^2 sum_q lam^q P_F(x_q)`, `P_F(x)`
/// the lanes of leaf `x` folded by `eq(alphas, .)`. The out-of-domain claim and the queries are glued on the main
/// cells. The carried cells before the pad gain their out-of-domain weight, the pad weighs `lam betas`, and the
/// queries weigh `lam^2` times `induced_aux_weight` on the aux cells of the next level.
fn code_switch(
    transcript: &mut Transcript,
    index: usize,
    level: &Level,
    root: Digest,
    folded: Folded,
) -> Result<(WhirState, Digest), VerifierError> {
    let next_root = next_root(transcript)?;
    let ood_point = transcript.samples(level.log_lane_len());
    let betas = transcript.samples(level.pad_len);
    let ood_value = transcript.next_scalar()?;
    transcript.grind_check(QUERY_GRINDING_BITS)?;
    let queries = sample_queries(transcript, level.log_domain(), level.queries);
    let lam = transcript.sample();
    let query_weights = Rc::new(powers(lam, queries.len()));
    let subspace_at_leaf = subspace_at_leaf(level);
    let whats: Rc<Vec<Vec<K>>> = Rc::new(queries.iter().map(|&x| subspace_at_leaf(x)).collect());
    let leaf_words = if index == 0 { 1 } else { EXT_DEG } << level.fold;
    let leaves = open(transcript, root, level.log_domain(), &queries, leaf_words, |_, _| ())?;
    let lanes_of = |leaf: &[K]| -> Vec<E> {
        if index == 0 {
            leaf.iter().map(|&word| E::from(word)).collect()
        } else {
            ext_row(leaf)
        }
    };
    let batched: E = (leaves.iter().zip(query_weights.iter()))
        .map(|(leaf, &query_weight)| query_weight * dot(&folded.eqs, &lanes_of(leaf)))
        .sum();
    // The weight on the carried cells and the pad, which are the aux cells of the lanes of the next level.
    let aux_weight: Vec<E> = (folded
        .carried_weight
        .iter()
        .zip(carried_ood_weight(level, &ood_point, lam)))
    .map(|(&weight, ood)| weight + ood)
    .chain(betas.iter().map(|&beta| lam * beta))
    .collect();
    let (lam_sqr, fold_start, start, level) = (lam * lam, folded.alphas.len(), level.seed_mask_len(), *level);
    let mut glued = folded.glued;
    glued.push(GluedClaim {
        scalar: lam,
        fold_start,
        weight_at: Box::new(move |point: &[E]| {
            let zeros = repeat_n(E::ZERO, ood_point.len() - point.len());
            eq_eval(&ood_point, &point.iter().copied().chain(zeros).collect::<Vec<E>>())
        }),
    });
    glued.push(GluedClaim {
        scalar: lam_sqr,
        fold_start,
        weight_at: Box::new({
            let (whats, query_weights) = (whats.clone(), query_weights.clone());
            move |point: &[E]| induced_weight(start, &whats, &query_weights, point)
        }),
    });
    let state = WhirState {
        claim: folded.claim + lam * ood_value + lam_sqr * batched,
        alphas: folded.alphas,
        glued,
        // Each aux cell: its weights on the lanes folded by `eqs`, plus `lam^2` times the weight of the queries.
        aux_weight_at: Box::new(move |alphas, eqs| {
            let queries = induced_aux_weight(&level, &whats, &query_weights, alphas, eqs);
            (aux_weight.chunks_exact(eqs.len()).zip(queries))
                .map(|(cell, query)| dot(eqs, cell) + lam_sqr * query)
                .collect()
        }),
    };
    Ok((state, next_root))
}

/// Step 5, the base case at the folded lane `F`, its weight `W'`, the claim `mu' = <W', F>` and a mask lane `g`. It
/// reads `mu* = <W', g>` from the prover, samples `gamma*` after a grind, and checks
/// `<W', answer> = mu* + gamma* mu'` for `answer = g + gamma* F`, and the Merkle path of each opened leaf `x` with
/// `P_g(x) = P_answer(x) + gamma* P_F(x)` at its end.
fn base_case(transcript: &mut Transcript, level: &Level, root: Digest, folded: Folded) -> Result<(), VerifierError> {
    let mu_star = transcript.next_scalar()?;
    transcript.grind_check(level.fold_grinding_bits)?;
    let gamma_star = transcript.sample();
    let answer = transcript.next_scalars(level.lane_len())?;
    transcript.grind_check(QUERY_GRINDING_BITS)?;
    let queries = sample_queries(transcript, level.log_domain(), level.queries);
    let main = 1 << level.main_vars;
    // The known contribution of the seed, mask and aux cells to `<W', answer>` goes into the target. The sumcheck
    // checks the main part.
    let target = mu_star + gamma_star * folded.claim + dot(&folded.carried_weight, &answer[main..]);
    let (tail, claim) = sumcheck(transcript, target, 3, &vec![None; level.main_vars])?;
    // The last claim is the glued weight at the terminal point times the main cells of `answer` at `tail`.
    let point = [&folded.alphas[..], &tail].concat();
    let weight: E = (folded.glued.iter())
        .map(|glued| glued.scalar * (glued.weight_at)(&point[glued.fold_start..]))
        .sum();
    require(
        weight * multilinear_eval(&answer[..main], &tail)? == claim,
        VerifierError::WhirTerminal,
    )?;
    let (coefficients, subspace_at_leaf) = (to_coefficient_order(level, &answer), subspace_at_leaf(level));
    let row_words = EXT_DEG << level.fold;
    // The proof does not hold `P_g(x)`, so the verifier adds it to the end of each opened leaf.
    open(transcript, root, level.log_domain(), &queries, row_words, |x, row| {
        let g_at_leaf = novel_eval(&coefficients, &subspace_at_leaf(x)) + gamma_star * dot(&folded.eqs, &ext_row(row));
        row.extend([g_at_leaf.c0, g_at_leaf.c1, g_at_leaf.c2].map(K));
    })?;
    Ok(())
}

/// Level `index` at `root` from step 3 and the levels after it, at the `mask_sum` and `epsilon` of level `index` and
/// from `state`.
fn whir_levels(
    transcript: &mut Transcript,
    index: usize,
    levels: &[Level],
    root: Digest,
    mask_sum: E,
    epsilon: E,
    state: WhirState,
) -> Result<(), VerifierError> {
    let [level, rest @ ..] = levels else {
        return Err(VerifierError::WhirNoTerminalLevel);
    };
    let folded = sumcheck_rounds(transcript, level, mask_sum, epsilon, state)?;
    if rest.is_empty() {
        return base_case(transcript, level, root, folded);
    }
    let (state, next_root) = code_switch(transcript, index, level, root, folded)?;
    // Step 1 and step 2 of the next level.
    let mask_sum = transcript.next_scalar()?;
    let epsilon = transcript.sample();
    whir_levels(transcript, index + 1, rest, next_root, mask_sum, epsilon, state)
}

/// Verifies the opening at `root` of the three initial claims `(point_j, value_j)`, batched by the powers of level 0's
/// `epsilon` and each glued with the weight `eq(point_j, .)`.
pub(crate) fn verify_whir(
    transcript: &mut Transcript,
    levels: &[Level],
    root: Digest,
    claims: [(Vec<E>, E); 3],
) -> Result<(), VerifierError> {
    // Steps 1 and 2 of level 0. Its `epsilon` batches the initial claims before step 3.
    let mask_sum = transcript.next_scalar()?;
    let epsilon = transcript.sample();
    whir_levels(
        transcript,
        0,
        levels,
        root,
        mask_sum,
        epsilon,
        initial_state(epsilon, claims),
    )
}

#[cfg(test)]
mod tests {
    use std::array::from_fn;
    use std::iter::repeat_n;

    use verifier::{E, K, MAX_LOG_INV_RATE, MIN_LOG_INV_RATE, Subspace, eq_eval, eq_kernel};

    use crate::whir::*;

    fn test_elements() -> impl FnMut() -> E {
        let mut state = 0x2545_F491_4F6C_DD1Du64;
        move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let [c0, c1, c2] = from_fn(|b| state.rotate_left(23 * b as u32));
            E::new(c0, c1, c2)
        }
    }

    /// The shapes `(n, log_inv_rate)` and their levels.
    fn shapes() -> impl Iterator<Item = (usize, usize, Vec<Level>)> {
        (MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE).flat_map(|log_inv_rate| {
            (MIN_VARIABLES..=MAX_VARIABLES).map(move |n| (n, log_inv_rate, ladder(n, log_inv_rate).unwrap()))
        })
    }

    fn ladders() -> impl Iterator<Item = Vec<Level>> {
        shapes().map(|(_, _, levels)| levels)
    }

    /// `What_b(x)` at `count >= 3` leaves of `level`, the first two leaf indices equal and the third zero.
    fn subspace_values_at_leaves(level: &Level, count: usize) -> Vec<Vec<K>> {
        let what_at = subspace_at_leaf(level);
        let mut leaves: Vec<u64> = (0..count as u64)
            .map(|q| (q + 1) * 0x9E37_79B9 % (1 << level.log_domain()))
            .collect();
        (leaves[1], leaves[2]) = (leaves[0], 0);
        leaves.iter().map(|&x| what_at(x)).collect()
    }

    /// Every shape has at least three levels, the first fold `min(n - 12, 6)` at the rate exponent `log_inv_rate`,
    /// level 1 at `log_inv_rate + 3`, and the folds plus the main variables of the last level sum to `n`. Each lane is
    /// shorter than its domain, and each code switch pads its carried cells to the aux cells of the next level, which
    /// fit below `2^d_i`.
    #[test]
    fn every_shape_has_levels() {
        for (n, log_inv_rate, levels) in shapes() {
            assert!(levels.len() >= 3);
            assert_eq!(
                (levels[0].fold, levels[0].log_inv_rate),
                ((n - 12).min(6), log_inv_rate)
            );
            assert_eq!(levels[1].log_inv_rate, log_inv_rate + 3);
            let folds: usize = levels.iter().map(|level| level.fold).sum();
            assert_eq!(folds + levels[levels.len() - 1].main_vars, n);
            assert_eq!(levels[levels.len() - 1].pad_len, 0);
            for level in &levels {
                assert!(level.lane_len() < 1 << level.log_domain(), "{level:?}");
            }
            for pair in levels.windows(2) {
                let carried = pair[0].seed_mask_aux_len() + pair[0].pad_len;
                assert!(pair[0].pad_len >= 1);
                assert!(pair[0].seed_mask_len() < 1 << pair[0].main_vars, "{:?}", pair[0]);
                assert_eq!(carried, pair[1].aux_len << pair[1].fold);
                assert!(carried <= 1 << pair[0].main_vars, "{:?}", pair[0]);
            }
        }
        assert_eq!(ladder(MIN_VARIABLES - 1, 1), None);
        assert_eq!(ladder(MAX_VARIABLES + 1, 1), None);
        assert_eq!(ladder(MIN_VARIABLES, MAX_LOG_INV_RATE + 1), None);
        assert_eq!(ladder(MIN_VARIABLES, MIN_LOG_INV_RATE - 1), None);
    }

    /// `sum_q w_q sum_c eq(point, c) X_(start + c)(x_q)`, with the stock novel basis.
    fn induced_weight_written_out(start: usize, whats: &[Vec<K>], query_weights: &[E], point: &[E]) -> E {
        let coefficients: Vec<E> = repeat_n(E::ZERO, start).chain(eq_kernel(point)).collect();
        (query_weights.iter().zip(whats))
            .map(|(&query_weight, what)| query_weight * verifier::novel_eval(&coefficients, what))
            .sum()
    }

    /// The weight of the queries on the main cells matches the sum written out, at small starts and at the start
    /// `omega_i + 1 + p_i` of every code switch with at most 22 main variables. The latter cases include the first
    /// coordinates 0 and 1 with the last coordinate 1.
    #[test]
    fn the_induced_weight_matches_the_sum_written_out() {
        let mut next = test_elements();
        let subspace = Subspace::new(8);
        let whats: Vec<Vec<K>> = [77, 77, 0].map(|x| subspace.at(K(x))).to_vec();
        let query_weights: Vec<E> = (0..3).map(|_| next()).collect();
        for start in [0, 1, 5, 7, 13, 31, 45, 100] {
            let mut point: Vec<E> = (0..7).map(|_| next()).collect();
            for _ in 0..2 {
                assert_eq!(
                    induced_weight(start, &whats, &query_weights, &point),
                    induced_weight_written_out(start, &whats, &query_weights, &point),
                    "start {start}"
                );
                point[5] = E::ZERO;
            }
        }
        for levels in ladders() {
            for level in levels[..levels.len() - 1].iter().filter(|level| level.main_vars <= 22) {
                let whats = subspace_values_at_leaves(level, 3);
                let query_weights: Vec<E> = (0..3).map(|_| next()).collect();
                let mut point: Vec<E> = (0..level.main_vars).map(|_| next()).collect();
                for first in [None, Some(E::ZERO), Some(E::ONE)] {
                    if let Some(first) = first {
                        (point[0], point[level.main_vars - 1]) = (first, E::ONE);
                    }
                    let start = level.seed_mask_len();
                    assert_eq!(
                        induced_weight(start, &whats, &query_weights, &point),
                        induced_weight_written_out(start, &whats, &query_weights, &point),
                        "{level:?}"
                    );
                }
            }
        }
    }

    /// `sum_q w_q sum_u eq(alphas, u) X_j(x_q)` on each aux cell `h` of the next level, `j` the coefficient of carried
    /// cell `h 2^|alphas| + u` in the code of `level`, and zero for a pad cell.
    fn induced_aux_weight_written_out(level: &Level, whats: &[Vec<K>], query_weights: &[E], alphas: &[E]) -> Vec<E> {
        let (lanes, eqs) = (1 << alphas.len(), eq_kernel(alphas));
        let coefficient = |k: usize| match k {
            k if k < level.seed_mask_len() => Some(k),
            k if k < level.seed_mask_aux_len() => Some((1 << level.main_vars) + k),
            _ => None,
        };
        let cell = |k: usize| -> E {
            let Some(j) = coefficient(k) else {
                return E::ZERO;
            };
            let basis = |what: &[K]| -> K {
                (0..what.len())
                    .filter(|b| j >> b & 1 == 1)
                    .fold(K::ONE, |product, b| product * what[b])
            };
            (query_weights.iter().zip(whats))
                .map(|(&query_weight, what)| query_weight * basis(what))
                .sum()
        };
        (0..(level.seed_mask_aux_len() + level.pad_len) / lanes)
            .map(|h| (0..lanes).map(|u| eqs[u] * cell(h * lanes + u)).sum())
            .collect()
    }

    fn check_induced_aux_weight(level: &Level, alphas: &[E], next: &mut impl FnMut() -> E) {
        let whats = subspace_values_at_leaves(level, level.queries);
        let query_weights: Vec<E> = whats.iter().map(|_| next()).collect();
        assert_eq!(
            induced_aux_weight(level, &whats, &query_weights, alphas, &eq_kernel(alphas)),
            induced_aux_weight_written_out(level, &whats, &query_weights, alphas),
            "{level:?}, alphas {alphas:?}"
        );
    }

    /// The weight of the queries on the aux cells matches the sum written out at every code switch, at random
    /// challenges and with the first and last challenges 0 and 1, and at small code switches whose rows have a middle
    /// cell of each factor beside cells of another factor.
    #[test]
    fn the_induced_aux_weight_matches_the_sum_written_out() {
        let mut next = test_elements();
        for levels in ladders() {
            for pair in levels.windows(2) {
                let mut alphas: Vec<E> = (0..pair[1].fold).map(|_| next()).collect();
                check_induced_aux_weight(&pair[0], &alphas, &mut next);
                (alphas[0], alphas[pair[1].fold - 1]) = (E::ZERO, E::ONE);
                check_induced_aux_weight(&pair[0], &alphas, &mut next);
            }
        }
        for fold in 1..=4 {
            let mut level = Level {
                fold: 4,
                log_inv_rate: 1,
                queries: 3,
                main_vars: 5,
                mask_len: 2,
                aux_len: 1,
                pad_len: 0,
                fold_grinding_bits: 0,
            };
            let aux_len = (level.seed_mask_aux_len() >> fold) + 1;
            level.pad_len = (aux_len << fold) - level.seed_mask_aux_len();
            let alphas: Vec<E> = (0..fold).map(|_| next()).collect();
            check_induced_aux_weight(&level, &alphas, &mut next);
        }
    }

    /// Before the pad, carried cell `k` has the out-of-domain weight `lam eq(ood_point, 2^d_i + k)`.
    #[test]
    fn the_carried_ood_weight_is_eq_before_the_pad() {
        let mut next = test_elements();
        for levels in ladders() {
            for level in &levels[..levels.len() - 1] {
                let ood_point: Vec<E> = (0..level.log_lane_len()).map(|_| next()).collect();
                let lam = next();
                let bits = |index: usize| -> Vec<E> {
                    (0..ood_point.len())
                        .map(|b| if index >> b & 1 == 1 { E::ONE } else { E::ZERO })
                        .collect()
                };
                let written_out: Vec<E> = (0..level.seed_mask_aux_len())
                    .map(|k| lam * eq_eval(&ood_point, &bits((1 << level.main_vars) + k)))
                    .collect();
                assert_eq!(carried_ood_weight(level, &ood_point, lam), written_out, "{level:?}");
            }
        }
    }
}
