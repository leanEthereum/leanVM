//! WHIR opening of ZOOK Construction 11.1. Level `i` is stage `i + 1`. In a table of the `2^ell_i` lanes of a level,
//! cell `e` of lane `u` is at `e 2^ell_i + u`.

use std::iter::repeat_n;
use std::ops::Add;

use lean_pcs_verifier::{EXT_DEG, Level, mask_weight, ood_points};
use pcs::ntt::{self, AdditiveNttF64};
use pcs::{Dense, MerkleTree, collect_chunks, dot_par, fold_rounds, induce_prefix, sample_queries};
use primitives::field::{Acc8, F64, F64x8, F192, F192x8, dot, powers};
use primitives::hash::{OUT_LEN, hash_many};
use primitives::multilinear::{eq_table, product_sumcheck};
use primitives::transcript::ProverState;
use rand::{CryptoRng, Rng};
use verifier::{E, K, QUERY_GRINDING_BITS};

use crate::Committed;

/// A field whose elements the prover draws uniformly, `K` for the coins of `commit` and `E` for those of `open`.
pub(crate) trait Uniform: Copy + Add<Output = Self> {
    fn uniform(rng: &mut impl CryptoRng) -> Self;
}

impl Uniform for F64 {
    fn uniform(rng: &mut impl CryptoRng) -> Self {
        Self(rng.random())
    }
}

impl Uniform for F192 {
    fn uniform(rng: &mut impl CryptoRng) -> Self {
        Self::new(rng.random(), rng.random(), rng.random())
    }
}

/// Draws the seeds, then `sigma_0, ..., sigma_ell_i`, each of `p_i` cells. Returns the seed cells `r_u`, then the mask
/// cells `s_u`.
pub(crate) fn sample_lane_randomness<T: Uniform>(level: &Level, rng: &mut impl CryptoRng) -> Vec<T> {
    let lanes = 1 << level.fold;
    let seeds: Vec<T> = (0..level.seed_len() * lanes).map(|_| T::uniform(rng)).collect();
    let sigma: Vec<Vec<T>> = (0..=level.fold)
        .map(|_| (0..level.mask_len).map(|_| T::uniform(rng)).collect())
        .collect();
    let masks = (0..level.mask_len * lanes).map(|k| lane_mask(level.fold, k % lanes, &sigma, k / lanes));
    seeds.into_iter().chain(masks).collect()
}

/// Mask cell `h` of lane `u` of `2^fold` lanes, `sigma_fold[h] + sum_t sigma_t[h]` over the `t < fold` for which bits
/// `t` to `fold - 1` of `u` are all one (ZOOK Definition 6.1, `X_1` the lowest lane bit).
fn lane_mask<T: Uniform>(fold: usize, u: usize, sigma: &[Vec<T>], h: usize) -> T {
    let mask_indices = (0..fold).filter(|&t| u >> t == (1 << (fold - t)) - 1);
    mask_indices.fold(sigma[fold][h], |mask, t| mask + sigma[t][h])
}

/// The mask weight `sl_U(u, m)` of lane `u` ([`mask_weight`]). In `K` the sum of the bits of `u` is their parity.
fn lane_mask_weight(level: &Level, u: usize) -> Vec<E> {
    mask_weight(level.mask_len, E::from(K(u64::from(u.count_ones() % 2))))
}

/// The oracle of a level, one Merkle leaf of `leaf_words` words of `K` at each domain point.
pub(crate) struct Oracle {
    codeword: Vec<F64>,
    leaf_words: usize,
    pub(crate) tree: MerkleTree,
    /// The mask lane `g` of the base case, empty before the last level.
    base_case_mask: Vec<F192>,
}

impl Oracle {
    /// Encodes the lanes in the coefficient order. `cells(w, out)` writes from word `w` of the cells in the weight
    /// order, `leaf_words` words across all lanes at each cell index.
    fn encode(level: &Level, leaf_words: usize, cells: impl Fn(usize, &mut [F64]) + Sync) -> Self {
        let (log_domain, log_lane_len) = (level.log_domain(), level.log_lane_len());
        let (main, aux) = (1 << level.main_vars, level.seed_mask_len() + (1 << level.main_vars));
        // Runs `(first coefficient, first cell in the weight order)`. Coefficients from `lane_len` on are zero.
        let runs = [
            (0, Some(main)),
            (level.seed_mask_len(), Some(0)),
            (aux, Some(aux)),
            (level.lane_len(), None),
            (1 << log_lane_len, None),
        ];
        let mut leaves = parallel::filled(1 << log_domain, [0u8; OUT_LEN]);
        let codeword = tracing::info_span!("NTT", log_domain, leaf_words).in_scope(|| {
            // The transform starts from cyclic copies of the coefficients.
            let period = leaf_words << log_lane_len;
            let mut data = ntt::written(leaf_words << log_domain, |w, mut out| {
                let mut at = w % period;
                while !out.is_empty() {
                    let k = runs.partition_point(|&(start, _)| start * leaf_words <= at);
                    let ((start, cell), end) = (runs[k - 1], runs[k].0);
                    let n = out.len().min(end * leaf_words - at);
                    let (piece, rest) = std::mem::take(&mut out).split_at_mut(n);
                    match cell {
                        Some(cell) => cells(cell * leaf_words + at - start * leaf_words, piece),
                        None => piece.fill(F64::ZERO),
                    }
                    (out, at) = (rest, (at + piece.len()) % period);
                }
            });
            AdditiveNttF64::standard(log_domain).transform(
                &mut data,
                leaf_words,
                log_domain - log_lane_len,
                &mut leaves,
                |block, out| hash_many(primitives::cast_slice(block), 8 * leaf_words, out.as_flattened_mut()),
            );
            data
        });
        let tree = tracing::info_span!("Merkle").in_scope(|| MerkleTree::from_leaves(leaves));
        Self {
            codeword,
            leaf_words,
            tree,
            base_case_mask: Vec::new(),
        }
    }

    /// Level 0's oracle. Leaf `x` holds the code of each lane at `K(x)`, one word of `K` a lane.
    pub(crate) fn encode_first(level: &Level, words: &[F64], seed_mask: &[F64]) -> Self {
        Self::encode(level, 1 << level.fold, |w, out| {
            for (word, k) in out.iter_mut().zip(w..) {
                *word = match k.checked_sub(words.len()) {
                    None => words[k],
                    Some(k) => seed_mask[k],
                };
            }
        })
    }

    /// A later level's oracle, three words of `K` a lane in each leaf. At the last level leaf `x` ends with `P_g(x)`.
    fn encode_next(level: &Level, lanes: &[F192], base_case_mask: Vec<F192>) -> Self {
        let words: &[F64] = primitives::cast_slice(lanes);
        let cells_with_mask: Vec<F64> = (words.chunks_exact(EXT_DEG << level.fold))
            .zip(
                primitives::cast_slice::<_, F64>(&base_case_mask)
                    .as_chunks::<EXT_DEG>()
                    .0,
            )
            .flat_map(|(lane_cells, mask_cell)| [lane_cells, mask_cell].concat())
            .collect();
        let cells = if cells_with_mask.is_empty() {
            words
        } else {
            &cells_with_mask
        };
        let leaf_words = cells.len() / level.lane_len();
        let oracle = Self::encode(level, leaf_words, |w, out| {
            out.copy_from_slice(&cells[w..][..out.len()])
        });
        Self {
            base_case_mask,
            ..oracle
        }
    }

    /// The leaf at the domain point `x`.
    fn leaf(&self, x: usize) -> &[F64] {
        &self.codeword[x * self.leaf_words..][..self.leaf_words]
    }

    /// The Merkle opening of the leaves at `queries`, without `P_g(x)` at the last level, which the verifier computes.
    fn open(&self, queries: &[usize]) -> Vec<u8> {
        let mask_words = if self.base_case_mask.is_empty() { 0 } else { EXT_DEG };
        self.tree
            .open(queries, |x| &self.leaf(x)[..self.leaf_words - mask_words])
    }
}

/// Reads the coefficients `[r | s | f | v]` at the cell indices of `[f | r | s | v]`.
fn to_weight_order<T: Copy + Sync>(level: &Level, coefficients: &[T]) -> impl Fn(usize) -> T + Sync {
    let (main, seed_mask_len) = (1 << level.main_vars, level.seed_mask_len());
    move |e| match e {
        e if e < main => coefficients[seed_mask_len + e],
        e if e < main + seed_mask_len => coefficients[e - main],
        e => coefficients[e],
    }
}

/// The weight `sum_h scalars[h] eq(points[h], .)` of the input claims on the main cells of the folded lane. Each `eq`
/// splits into a low and a high table on the bits of a cell.
fn folded_input_weights(points: [&[F192]; 3], scalars: [F192; 3]) -> Vec<F192> {
    let main_vars = points[0].len();
    let lo = main_vars / 2;
    let tables = points.map(|point| (eq_table(&point[..lo]), eq_table(&point[lo..])));
    let mut out = parallel::filled(1 << main_vars, F192::ZERO);
    parallel::chunks_mut(&mut out, 1 << lo, |k, out| {
        let mut acc = vec![Acc8::ZERO; out.len() / 8];
        for ((low, high), scalar) in tables.iter().zip(scalars) {
            let scale = F192x8::splat(scalar * high[k]);
            for (acc, low) in acc.iter_mut().zip(low.as_chunks::<8>().0) {
                *acc += scale.mul_unreduced(F192x8::from_array(low));
            }
        }
        for (out, acc) in out.as_chunks_mut::<8>().0.iter_mut().zip(acc) {
            *out = acc.reduce().to_array();
        }
    });
    out
}

/// The weight of the next message after the code switch of `level`. Cell `e` of the folded lane weighs
/// `weight[e] + lam eq(ood_point, e) + sum_q lam^(q + 2) X_j(x_q)`, `j` the coefficient index of cell `e`, and the pad
/// weighs `lam betas`. `eq_ood` is `eq(ood_point, .)`.
fn message_weight(
    level: &Level,
    weight: Vec<F192>,
    eq_ood: Vec<F192>,
    betas: &[F192],
    lam: F192,
    queries: &[usize],
) -> Vec<F192> {
    let query_weights = powers(lam, queries.len() + 2).split_off(2);
    let induced = tracing::info_span!("Induce")
        .in_scope(|| induce_prefix(level.log_lane_len(), level.lane_len(), queries, &query_weights));
    let induced_at = to_weight_order(level, &induced);
    let mut next = parallel::map_collect(weight.len(), |e| weight[e] + lam * eq_ood[e] + induced_at(e));
    next.extend(betas.iter().map(|&beta| lam * beta));
    next
}

/// The folded lane and its weight after the rounds (ZOOK equation (12)).
///
/// ```text
/// lane    [ fbar | rbar | sbar            | vbar ]
/// weight  [ c'   | 0    | sl_U(alphas, m) | d'   ]
/// ```
struct Folded {
    lane: Vec<F192>,
    weight: Vec<F192>,
}

/// The folded lane `sum_u eqs[u] (f_u, r_u, s_u)` of level 0, eight lanes at a time.
fn fold_lanes(committed: &Committed, eqs: &[F192]) -> Vec<F192> {
    let level = &committed.levels[0];
    let (lanes, main_words) = (eqs.len(), committed.words.len());
    let eqs: Vec<F192x8> = eqs.as_chunks().0.iter().map(F192x8::from_array).collect();
    collect_chunks((1 << level.main_vars) + level.seed_mask_aux_len(), |k| {
        std::array::from_fn::<_, 8, _>(|t| {
            let w = (8 * k + t) * lanes;
            let cell = match w.checked_sub(main_words) {
                None => &committed.words[w..][..lanes],
                Some(at) => committed.seed_mask.get(at..).unwrap_or_default(),
            };
            let mut acc = Acc8::ZERO;
            for (eq, words) in eqs.iter().zip(cell.as_chunks::<8>().0) {
                acc += eq.mul_base_unreduced(F64x8::from_array(words));
            }
            acc.sum()
        })
    })
}

/// The lanes that the rounds of a level fold, and what their weight needs.
enum Lanes<'a> {
    /// Level 0: the committed words, the three points, and each lane's value at the main coordinates of each point.
    First {
        committed: &'a Committed,
        points: [Vec<F192>; 3],
        lane_values: [&'a [F192]; 3],
    },
    /// Level `i >= 1`: the cells of its lanes and the weight on the cells of its message.
    Next {
        i: usize,
        lanes: Vec<F192>,
        weight: Vec<F192>,
    },
}

/// Sends `mu~ = sum_u <sl_U(u, m), s_u>`. Returns the mask weights and the challenge `epsilon`.
fn mask_sum<T: Copy + Into<F192>>(ps: &mut ProverState, level: &Level, masks: &[T]) -> (Vec<F192>, F192) {
    let lanes = 1 << level.fold;
    let lane_weights: Vec<Vec<E>> = (0..lanes).map(|u| lane_mask_weight(level, u)).collect();
    let mask_weights: Vec<F192> = (0..level.mask_len * lanes)
        .map(|k| F192::from(lane_weights[k % lanes][k / lanes]))
        .collect();
    let mask_sum: F192 = (mask_weights.iter().zip(masks))
        .map(|(&weight, &cell)| weight * cell.into())
        .sum();
    ps.add_scalar(mask_sum);
    (mask_weights, ps.sample())
}

/// Steps 1 to 3: the mask sum, `epsilon`, and `ell_i` sumcheck rounds, lowest lane bit first, on the weight
/// `epsilon W_u` of lane `u` plus `sl_U(u, m)` on its mask cells. At level 0 each `eq` of the claims' weight splits at
/// the lane bits, so only [`fold_lanes`] reads the main cells.
fn sumcheck_rounds(ps: &mut ProverState, level: &Level, lanes: Lanes) -> Folded {
    let (fold, lane_count) = (level.fold, 1 << level.fold);
    match lanes {
        Lanes::First {
            committed,
            points,
            lane_values,
        } => {
            let seed_mask = &committed.seed_mask;
            let (mask_weights, epsilon) = mask_sum(ps, level, &seed_mask[level.seed_len() * lane_count..]);
            let lane_eqs = points.each_ref().map(|point| eq_table(&point[..fold]));
            // Claim `h` weighs `epsilon^h` in `mu`, so `epsilon^(h + 1)` in `mu~ + epsilon mu`.
            let scales = powers(epsilon, 4);
            let (mut weights, mut values) = (Vec::new(), Vec::new());
            for u in 0..lane_count {
                weights.extend((0..3).map(|h| scales[h + 1] * lane_eqs[h][u]));
                weights.extend((0..level.mask_len).map(|e| mask_weights[e * lane_count + u]));
                values.extend(lane_values.map(|lane_values| lane_values[u]));
                let masks = level.seed_len()..level.seed_mask_len();
                values.extend(masks.map(|e| F192::from(seed_mask[e * lane_count + u])));
            }
            let (weight, _, alphas) = product_sumcheck(ps, weights, values, 3 + level.mask_len, F192::ONE);
            let main_points = points.each_ref().map(|point| &point[fold..]);
            Folded {
                lane: fold_lanes(committed, &eq_table(&alphas)),
                weight: folded_input_weights(main_points, [weight[0], weight[1], weight[2]])
                    .into_iter()
                    .chain(repeat_n(F192::ZERO, level.seed_len()))
                    .chain(weight[3..].iter().copied())
                    .collect(),
            }
        }
        Lanes::Next { i, lanes, weight } => {
            let (main, seeds) = (1 << (level.main_vars + fold), level.seed_len() << fold);
            let masks = &lanes[main + seeds..][..level.mask_len << fold];
            let (mask_weights, epsilon) = mask_sum(ps, level, masks);
            let mut weights = parallel::map_collect(weight.len(), |k| epsilon * weight[k]);
            drop(weight);
            weights.splice(main..main, repeat_n(F192::ZERO, seeds).chain(mask_weights));
            let mut dense = Dense { f: lanes, w: weights };
            fold_rounds(ps, &mut dense, i, fold);
            Folded {
                lane: dense.f,
                weight: dense.w,
            }
        }
    }
}

/// The next level's oracle and the input of its rounds.
struct Switched {
    oracle: Oracle,
    /// The cells of the next level's lanes, the main cells, the seed and mask cells, then the aux cells.
    lanes: Vec<F192>,
    /// The weight on the cells of the next message.
    weight: Vec<F192>,
}

/// Step 4, the code switch from `level` to `next`. The next message is the folded lane, then the pad `r_ood`. Its aux
/// cells are `[rbar | sbar | vbar | r_ood]`, which ZOOK equation (13) orders `[vbar | sbar | rbar | r_ood]`. Draws the
/// pad, the seeds and `sigma` of `next`, then `g` if `next` is the last level.
fn code_switch(
    ps: &mut ProverState,
    level: &Level,
    next: &Level,
    folded: Folded,
    oracle: &Oracle,
    rng: &mut impl CryptoRng,
) -> Switched {
    let mut lanes = folded.lane;
    lanes.extend((0..level.pad_len).map(|_| F192::uniform(rng)));
    let main = 1 << level.main_vars;
    lanes.splice(main..main, sample_lane_randomness::<F192>(next, rng));
    let base_case_mask: Vec<F192> = match next.pad_len {
        0 => (0..next.lane_len()).map(|_| F192::uniform(rng)).collect(),
        _ => Vec::new(),
    };
    let next_oracle = Oracle::encode_next(next, &lanes, base_case_mask);
    ps.add_root(&next_oracle.tree.root());
    let ood_point = ps.sample_vec(level.log_lane_len());
    let betas = ps.sample_vec(level.pad_len);
    assert!(betas.iter().any(|beta| !beta.is_zero()), "a nonzero pad weight");
    let eq_ood = eq_table(&ood_point);
    let next_aux = &lanes[main + (next.seed_mask_len() << next.fold)..];
    let (cells, pad) = next_aux.split_at(next_aux.len() - level.pad_len);
    let ood_value =
        dot_par(&eq_ood[..main], &lanes[..main]) + dot(&eq_ood[main..][..cells.len()], cells) + dot(&betas, pad);
    ps.add_scalar(ood_value);
    tracing::info_span!("Grind").in_scope(|| ps.grind(QUERY_GRINDING_BITS));
    let queries = sample_queries(ps, 1 << level.log_domain(), level.queries);
    let lam = ps.sample();
    ps.add_merkle_opening(oracle.open(&queries));
    Switched {
        oracle: next_oracle,
        lanes,
        weight: message_weight(level, folded.weight, eq_ood, &betas, lam, &queries),
    }
}

/// Step 5: sends `mu* = <weight, g>`, discloses `answer = g + gamma* folded_lane`, proves its inner product with the
/// weight on the main cells with a sumcheck, and opens the queried leaves.
fn base_case(ps: &mut ProverState, level: &Level, folded: Folded, oracle: &Oracle) {
    let _span = tracing::info_span!("Base case").entered();
    let Folded {
        lane: folded_lane,
        weight,
    } = folded;
    let mu_star = dot(&weight, &oracle.base_case_mask);
    ps.add_scalar(mu_star);
    let gamma_star = ps.sample();
    let answer: Vec<F192> = (oracle.base_case_mask.iter())
        .zip(folded_lane)
        .map(|(&mask_cell, cell)| mask_cell + gamma_star * cell)
        .collect();
    ps.add_scalars(&answer);
    tracing::info_span!("Grind").in_scope(|| ps.grind(QUERY_GRINDING_BITS));
    let queries = sample_queries(ps, 1 << level.log_domain(), level.queries);
    let main = 1 << level.main_vars;
    product_sumcheck(ps, weight[..main].to_vec(), answer[..main].to_vec(), 1, F192::ONE);
    ps.add_merkle_opening(oracle.open(&queries));
}

/// The levels from `lanes` at `first_oracle`: the rounds, then the code switch, or the base case at the last level.
fn whir_levels(
    ps: &mut ProverState,
    levels: &[Level],
    mut lanes: Lanes,
    first_oracle: &Oracle,
    rng: &mut impl CryptoRng,
) {
    let mut oracle = None;
    for (i, level) in levels.iter().enumerate() {
        let current = oracle.as_ref().unwrap_or(first_oracle);
        let folded = tracing::info_span!("Level", level = i).in_scope(|| sumcheck_rounds(ps, level, lanes));
        let Some(next) = levels.get(i + 1) else {
            return base_case(ps, level, folded, current);
        };
        let switched = tracing::info_span!("Code switch", level = i)
            .in_scope(|| code_switch(ps, level, next, folded, current, rng));
        lanes = Lanes::Next {
            i: i + 1,
            lanes: switched.lanes,
            weight: switched.weight,
        };
        oracle = Some(switched.oracle);
    }
}

/// The WHIR opening of the claim at `point` and of the commitment's two out-of-domain claims, `lane_values` the values
/// of the lanes of level 0 at the main coordinates of `point`.
pub(crate) fn prove_whir(
    ps: &mut ProverState,
    committed: &Committed,
    point: Vec<F192>,
    lane_values: &[F192],
    rng: &mut impl CryptoRng,
) {
    let [ood_0, ood_1] = ood_points(point.len() as u8, &committed.commitment.root)
        .map(|ood_point| ood_point.into_iter().map(F192::from).collect());
    let lanes = Lanes::First {
        committed,
        points: [point, ood_0, ood_1],
        lane_values: [
            lane_values,
            &committed.ood_lane_values[0],
            &committed.ood_lane_values[1],
        ],
    };
    whir_levels(ps, &committed.levels, lanes, &committed.oracle, rng);
}

#[cfg(test)]
mod tests {
    use lean_pcs_verifier::{LOG_INV_RATE, PcsClaim, claim_iv, ladder, to_coefficient_order, verify_at_rate};
    use rand::{SeedableRng, rngs::StdRng};
    use verifier::{Subspace, VerifierError, novel_eval};

    use crate::tests::{point, words};
    use crate::whir::*;
    use crate::{commit, lane_values};

    /// The prover changes one cell of the last folded lane before the base case. A changed main cell fails the final
    /// sumcheck, and a changed seed cell, of weight zero, fails the Merkle paths of the queries.
    #[test]
    fn a_changed_main_or_seed_cell_fails_its_base_case_check() {
        let levels = ladder(17, LOG_INV_RATE).unwrap();
        let last = &levels[levels.len() - 1];
        for (cell, error) in [
            (0, VerifierError::WhirTerminal),
            (1 << last.main_vars, VerifierError::MerkleRootMismatch),
        ] {
            let mut rng = StdRng::seed_from_u64(7);
            let committed = commit(words(17, &mut rng), &mut rng);
            let point = point(17, &mut rng);
            let field_point: Vec<F192> = point.iter().map(|&x| F192::from(x)).collect();
            let (lane_values, value) = lane_values(&committed.words, &field_point, levels[0].fold);
            let claim = PcsClaim {
                commitment: committed.commitment,
                point,
                value: E::from(value),
            };
            let mut ps = ProverState::new(claim_iv(&claim).words(), [0; 4]);
            let [ood_0, ood_1] =
                ood_points(17, &claim.commitment.root).map(|ood_point| ood_point.into_iter().map(F192::from).collect());
            let mut lanes = Lanes::First {
                committed: &committed,
                points: [field_point, ood_0, ood_1],
                lane_values: [
                    &lane_values,
                    &committed.ood_lane_values[0],
                    &committed.ood_lane_values[1],
                ],
            };
            let mut oracle = None;
            for (i, pair) in levels.windows(2).enumerate() {
                let folded = sumcheck_rounds(&mut ps, &pair[0], lanes);
                let previous = oracle.as_ref().unwrap_or(&committed.oracle);
                let switched = code_switch(&mut ps, &pair[0], &pair[1], folded, previous, &mut rng);
                lanes = Lanes::Next {
                    i: i + 1,
                    lanes: switched.lanes,
                    weight: switched.weight,
                };
                oracle = Some(switched.oracle);
            }
            let mut folded = sumcheck_rounds(&mut ps, last, lanes);
            folded.lane[cell] += F192::ONE;
            base_case(&mut ps, last, folded, &oracle.unwrap());
            assert_eq!(verify_at_rate(&claim, LOG_INV_RATE, &ps.into_proof()), Err(error));
        }
    }

    /// Compares the committed leaves with direct evaluation in the novel basis, the last level's mask lane included.
    #[test]
    fn the_oracle_evaluates_the_lanes() {
        let mut rng = StdRng::seed_from_u64(3);
        for (n, rate) in [(16, 1), (16, 2), (17, 4)] {
            let levels = ladder(n, rate).unwrap();
            for (i, level) in levels.iter().enumerate() {
                let lanes = 1 << level.fold;
                let lane_len = level.lane_len();
                let last = i + 1 == levels.len();
                let count = lanes + usize::from(last);
                let cells: Vec<F192> = (0..count * lane_len)
                    .map(|_| {
                        if i == 0 {
                            F192::from(F64::uniform(&mut rng))
                        } else {
                            F192::uniform(&mut rng)
                        }
                    })
                    .collect();
                let interleaved: Vec<F192> = (0..lane_len)
                    .flat_map(|c| (0..lanes).map(move |u| c + u * lane_len))
                    .map(|k| cells[k])
                    .collect();
                let oracle = if i == 0 {
                    let words: Vec<F64> = interleaved.iter().map(|&x| F64(E::from(x).c0)).collect();
                    let (main, rest) = words.split_at(lanes << level.main_vars);
                    Oracle::encode_first(level, main, rest)
                } else {
                    Oracle::encode_next(level, &interleaved, cells[lanes * lane_len..].to_vec())
                };
                let subspace = Subspace::new(level.log_domain());
                for x in [0, 1, 77, (1 << level.log_domain()) - 1] {
                    let leaf = oracle.leaf(x);
                    let words: Vec<K> = leaf.iter().map(|&w| K(w.0)).collect();
                    let values: Vec<E> = if i == 0 {
                        words.into_iter().map(E::from).collect()
                    } else {
                        verifier::ext_row(&words)
                    };
                    assert_eq!(values.len(), count);
                    for (u, &value) in values.iter().enumerate() {
                        let lane: Vec<E> = cells[u * lane_len..][..lane_len].iter().map(|&c| E::from(c)).collect();
                        assert_eq!(
                            value,
                            novel_eval(&to_coefficient_order(level, &lane), &subspace.at(K(x as u64))),
                            "level {i}, x {x}, lane {u}"
                        );
                    }
                }
            }
        }
    }
}
