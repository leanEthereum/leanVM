// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
// Copyright (c) 2026 Bain Capital Crypto, LP and Ron Rothblum
// Modifications copyright 2026 Succinct Labs, Benedikt Bunz, William Wang
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! WHIR (Annex B, protocol `fig:protocol`): the commitment to a stack of `K` words, and the opening of one weighted
//! claim on it.
//!
//! Level 0 commits `K` words; every challenge, round message, weight and folded polynomial is `E`, and a deeper level
//! commits its `E` lanes as three `K` words each. The encoding domains and their twiddles lie in `K`.
//!
//! The opening runs Annex B's levels. Level `i`
//!
//! 1. folds its lanes `ell_i` times (`FoldRounds`), each fold a degree-2 sumcheck round on the weight times the
//!    polynomial: level 0 on the weight's terms (`whir_lanes`), the deeper levels in the clear (`Dense`);
//! 2. below the last level, commits the folded polynomial as the next level's message, sends its value at an OOD point,
//!    draws the queries and `lambda`, opens its own oracle at the queries, and adds the OOD and query claims' weights
//!    to the weight, the queries' by `induce_basis`;
//! 3. at the last level, sends the folded polynomial, opens its oracle at the queries, and closes with the tail
//!    sumcheck.

use std::marker::PhantomData;

use primitives::field::{Acc8, F64, F192, F192x8, dot, powers};
use primitives::hash::{OUT_LEN, hash_many};
use primitives::multilinear::{eq_table, product_sumcheck};
use primitives::transcript::ProverState;

use crate::merkle::{LeafHasher, MerkleTree};
use crate::ntt::AdditiveNttF64;
use crate::whir_induce::induce_basis;
use crate::whir_lanes::LaneRounds;
use verifier::{INITIAL_FOLDING_FACTOR, MIN_LOG_INV_RATE, QUERY_GRINDING_BITS, WhirConfig};

/// Elements a task of a parallel pass takes.
const CHUNK: usize = 1 << 12;

/// The pairs `(v[2q], v[2q + 1])` for the eight `q` from `q`, as their first and their second elements, zero past `v`.
fn pairs8(v: &[F192], q: usize) -> (F192x8, F192x8) {
    let at = |i: usize| v.get(i).copied().unwrap_or(F192::ZERO);
    let first = core::array::from_fn(|j| at(2 * (q + j)));
    let second = core::array::from_fn(|j| at(2 * (q + j) + 1));
    (F192x8::from_array(&first), F192x8::from_array(&second))
}

/// `interp(x[2q], x[2q + 1], r)` for every pair: the pooled SIMD form of [`fold`](primitives::multilinear::fold)
/// `(x, 1, r)`, for the large weight table.
fn fold_pairs(x: &[F192], r: F192) -> Vec<F192> {
    let r = F192x8::splat(r);
    crate::collect_chunks(x.len() / 2, |k| {
        let (lo, hi) = pairs8(x, 8 * k);
        (lo + r * (lo + hi)).to_array()
    })
}

/// [`dot`] with the pool.
fn dot_par(a: &[F192], b: &[F192]) -> F192 {
    assert_eq!(a.len(), b.len());
    let chunk = |t: usize| t * CHUNK..((t + 1) * CHUNK).min(a.len());
    parallel::map_reduce(
        a.len().div_ceil(CHUNK),
        || F192::ZERO,
        |t| dot(&a[chunk(t)], &b[chunk(t)]),
        |a, v| a + v,
    )
}

/// The Merkle trees of the oracles, of `N`-byte digests: the hash of their leaves and nodes, and how a root is sent.
pub trait TreeHash<const N: usize> {
    /// Hashes rows into leaf digests, a leaf being `zeros(leaf_words - row_words) ‖ row`.
    fn leaves(row_words: usize, leaf_words: usize) -> impl Fn(&[F64], &mut [[u8; N]]) + Sync;

    /// The digest of each `len`-byte input of `data`, into `out`: a node from its two children.
    fn nodes(data: &[u8], len: usize, out: &mut [u8]);

    /// Sends a root, which binds it.
    fn add_root(ps: &mut ProverState, root: &[u8; N]);
}

/// leanVM's trees, of Keccak-256.
pub struct Keccak256;

impl TreeHash<OUT_LEN> for Keccak256 {
    fn leaves(row_words: usize, leaf_words: usize) -> impl Fn(&[F64], &mut [[u8; OUT_LEN]]) + Sync {
        let hasher = LeafHasher::new(row_words, leaf_words);
        move |rows, out| hasher.hash(rows, out)
    }

    fn nodes(data: &[u8], len: usize, out: &mut [u8]) {
        hash_many(data, len, out);
    }

    fn add_root(ps: &mut ProverState, root: &[u8; OUT_LEN]) {
        ps.add_root(root);
    }
}

/// A committed oracle: its codeword, kept whole, a row per domain point, and the Merkle tree over the rows.
pub struct ProverData<const N: usize = OUT_LEN, H = Keccak256> {
    codeword: Vec<F64>,
    /// The row's width. A level-0 leaf is `2^ell_0` `K` words, the last lane first: the committed lanes' row behind
    /// the others' zeros. A deeper level's row is its leaf: `E` lanes, lane 0 first, three words each.
    row_words: usize,
    tree: MerkleTree<N>,
    hash: PhantomData<H>,
}

impl<const N: usize, H: TreeHash<N>> ProverData<N, H> {
    /// The oracle of `codeword`, rows of `row_words` words, with the leaf digests `leaves`.
    fn new(codeword: Vec<F64>, row_words: usize, leaves: Vec<[u8; N]>) -> Self {
        let tree = tracing::info_span!("Merkle").in_scope(|| MerkleTree::from_leaves(leaves, H::nodes));
        Self {
            codeword,
            row_words,
            tree,
            hash: PhantomData,
        }
    }

    fn row(&self, q: usize) -> &[F64] {
        &self.codeword[q * self.row_words..][..self.row_words]
    }

    fn block_len(&self) -> usize {
        self.codeword.len() / self.row_words
    }

    pub fn root(&self) -> [u8; N] {
        self.tree.root()
    }

    /// The Merkle opening of the rows at `queries`.
    fn open(&self, queries: &[usize]) -> Vec<u8> {
        self.tree.open(queries, |q| self.row(q))
    }
}

/// Commit to the `K` message of a `2^log_n`-word stack: its leading lane blocks of
/// `2^(log_n - INITIAL_FOLDING_FACTOR)` words, zero past them, one codeword per lane, and a Merkle leaf per domain point
/// across the `2^INITIAL_FOLDING_FACTOR` lanes.
///
/// Only the lanes that carry data are encoded. The others' codewords are zero, and lane `t` of a row is message block
/// `n_lanes - 1 - t`, so the absent lanes' zeros lead the leaf, where their whole blocks of zeros are one sponge state
/// every leaf shares (Annex B, `sec:pcs-opt`).
pub fn commit<const N: usize, H: TreeHash<N>>(message: &[F64], log_n: usize, log_inv_rate: usize) -> ProverData<N, H> {
    assert!(log_inv_rate >= MIN_LOG_INV_RATE && log_n > INITIAL_FOLDING_FACTOR);
    let log_rows = log_n - INITIAL_FOLDING_FACTOR;
    let n_lanes = message.len() >> log_rows;
    assert!(
        message.len() == n_lanes << log_rows && (1..=1 << INITIAL_FOLDING_FACTOR).contains(&n_lanes),
        "the message is whole lane blocks of the stack"
    );
    let log_domain = log_rows + log_inv_rate;
    let hash = H::leaves(n_lanes, 1 << INITIAL_FOLDING_FACTOR);
    let mut leaves = parallel::filled(1 << log_domain, [0u8; N]);
    let codeword = tracing::info_span!("NTT", kind = "base encode", log_domain, lanes = n_lanes).in_scope(|| {
        AdditiveNttF64::standard(log_domain).encode_lane_major(message, n_lanes, log_inv_rate, &mut leaves, hash)
    });
    ProverData::new(codeword, n_lanes, leaves)
}

/// Commit to a deeper level's `E` message, `2^log_msg_cols` rows of `2^log_lanes` lanes.
fn commit_ext<const N: usize, H: TreeHash<N>>(
    message: &[F192],
    log_msg_cols: usize,
    log_lanes: usize,
    log_inv_rate: usize,
) -> ProverData<N, H> {
    assert_eq!(message.len(), 1 << (log_msg_cols + log_lanes));
    let (log_domain, row_words) = (log_msg_cols + log_inv_rate, 3 << log_lanes);
    let hash = H::leaves(row_words, row_words);
    let mut leaves = parallel::filled(1 << log_domain, [0u8; N]);
    let codeword =
        tracing::info_span!("NTT", kind = "extension encode", log_domain, lanes = 1 << log_lanes).in_scope(|| {
            let words = primitives::cast_slice(message);
            AdditiveNttF64::standard(log_domain).encode_rows(words, row_words, log_inv_rate, &mut leaves, hash)
        });
    ProverData::new(codeword, row_words, leaves)
}

/// A level's fold rounds: round `j` binds lane variable `j`, pairing the lanes `2m` and `2m + 1`, which become
/// `(1 + alpha) v_2m + alpha v_(2m+1)`, and so does the weight.
pub(crate) trait FoldRounds {
    /// The round polynomial of the weight times the lanes, summed over the pairs: its value at zero and its coefficient
    /// of `X^2`.
    fn message(&mut self) -> [F192; 2];
    fn fold(&mut self, alpha: F192);
}

/// Level `level`'s `k` fold rounds: each round's polynomial, a grind of `grinding_bits`, then its challenge.
fn fold_rounds(ps: &mut ProverState, lanes: &mut impl FoldRounds, level: usize, k: usize, grinding_bits: u32) {
    for round in 0..k {
        let _span = tracing::info_span!("Fold round", level, round).entered();
        let [zero, infinity] = lanes.message();
        ps.add_round_poly(&[zero, F192::ZERO, infinity], false);
        if grinding_bits > 0 {
            tracing::info_span!("Grind").in_scope(|| ps.grind(grinding_bits));
        }
        lanes.fold(ps.sample());
    }
}

/// A deeper level's polynomial and weight in the clear, a round's lanes their low index bits: a round's pair `q` is
/// `(f[2q], f[2q + 1])` under the weights `(w[2q], w[2q + 1])`.
pub(crate) struct Dense {
    pub(crate) f: Vec<F192>,
    pub(crate) w: Vec<F192>,
}

impl FoldRounds for Dense {
    fn message(&mut self) -> [F192; 2] {
        let pairs = self.f.len() / 2;
        parallel::map_reduce(
            pairs.div_ceil(CHUNK),
            || [F192::ZERO; 2],
            |t| {
                let mut acc = [Acc8::ZERO; 2];
                for q in (t * CHUNK..((t + 1) * CHUNK).min(pairs)).step_by(8) {
                    let ((f0, f1), (w0, w1)) = (pairs8(&self.f, q), pairs8(&self.w, q));
                    acc[0] += w0.mul_unreduced(f0);
                    acc[1] += (w0 + w1).mul_unreduced(f0 + f1);
                }
                acc.map(Acc8::sum)
            },
            |a, b| [a[0] + b[0], a[1] + b[1]],
        )
    }

    fn fold(&mut self, alpha: F192) {
        (self.f, self.w) = (fold_pairs(&self.f, alpha), fold_pairs(&self.w, alpha));
    }
}

/// `count` query positions in `0..block_len` in transcript order, duplicates kept: each challenge `c_0 + c_1 y +
/// c_2 y^2`, as the integer `c_0 + 2^64 c_1 + 2^128 c_2`, gives `floor(192 / log_2(block_len))` of them, its runs of
/// `log_2(block_len)` bits from the low end, as `verifier`'s `whir.rs` reads them.
fn sample_queries(ps: &mut ProverState, block_len: usize, count: usize) -> Vec<usize> {
    let d = block_len.trailing_zeros() as usize;
    let mut out = Vec::with_capacity(count);
    while out.len() < count {
        let limbs = ps.sample().to_limbs();
        for j in 0..(192 / d).min(count - out.len()) {
            let (limb, shift) = (j * d / 64, j * d % 64);
            let high = limbs.get(limb + 1).map_or(0, |&l| u128::from(l) << 64);
            let window = (u128::from(limbs[limb]) | high) >> shift;
            out.push(window as usize & (block_len - 1));
        }
    }
    out
}

/// Prove the weighted claim `<W, f>` on the stack `f` committed in `committed`, `level0` holding its lanes and the
/// weight `W` as terms. The caller has bound the commitment and every claim the weight batches.
pub(crate) fn open<const N: usize, H: TreeHash<N>>(
    ps: &mut ProverState,
    config: &WhirConfig,
    mut level0: LaneRounds,
    committed: ProverData<N, H>,
) {
    let levels = config.folds.len();
    fold_rounds(ps, &mut level0, 0, config.folds[0], config.fold_grinding_bits[0]);
    // `p`: the folded polynomial; `w`: the weight.
    let (mut p, mut w) = level0.finish();
    let mut oracle = committed;
    for level in 0..levels {
        if level > 0 {
            let mut dense = Dense { f: p, w };
            fold_rounds(
                ps,
                &mut dense,
                level,
                config.folds[level],
                config.fold_grinding_bits[level],
            );
            (p, w) = (dense.f, dense.w);
        }
        let mu = w.len().ilog2() as usize;
        let block_len = oracle.block_len();

        if level == levels - 1 {
            let _span = tracing::info_span!("Final level").entered();
            ps.add_scalars(&p);
            ps.grind(QUERY_GRINDING_BITS);
            let queries = sample_queries(ps, block_len, config.queries[level]);
            ps.add_merkle_opening(oracle.open(&queries));
            tracing::info_span!("Tail").in_scope(|| product_sumcheck(ps, p, w, 1, F192::ONE));
            return;
        }

        // (commit) The folded polynomial is the next level's message.
        let k = config.folds[level + 1];
        let next: ProverData<N, H> = tracing::info_span!("Commit", level = level + 1)
            .in_scope(|| commit_ext(&p, mu - k, k, config.log_inv_rates[level + 1]));
        H::add_root(ps, &next.root());

        // (ood) The message's value at a point the next level's list is bound by.
        let eq = eq_table(&ps.sample_vec(mu));
        ps.add_scalar(dot_par(&p, &eq));

        // (query) The queries and lambda, one message; then the oracle's rows there.
        ps.grind(QUERY_GRINDING_BITS);
        let queries = sample_queries(ps, block_len, config.queries[level]);
        let lambda = ps.sample();
        ps.add_merkle_opening(oracle.open(&queries));
        oracle = next;

        // (next level) `W += lambda eq(z, .) + sum_q lambda^(q+2) W_(x_q)`.
        let scalars = &powers(lambda, queries.len() + 2)[2..];
        let induced = tracing::info_span!("Induce", level).in_scope(|| induce_basis(mu, &queries, scalars));
        parallel::chunks_mut(&mut w, CHUNK, |i, w| {
            let at = i * CHUNK;
            for (j, w) in w.iter_mut().enumerate() {
                *w += lambda * eq[at + j] + induced[at + j];
            }
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stack_open::{RingSwitchOpen, StackClaim, commit, open};
    use crate::whir_induce::novel_basis_at;
    use crate::whir_induce::tests::novel_sum_at;
    use primitives::multilinear::fold;
    use rand::{Rng, SeedableRng, rngs::StdRng};
    use verifier::Subspace;

    /// Committing only the lanes that carry data is indistinguishable from committing the whole `2^log_n` witness
    /// with an explicit zero tail: the same transcript, root included. Only the level-0 rows differ, by those lanes.
    #[test]
    fn truncated_lanes_match_an_explicit_zero_tail() {
        for (log_n, lanes) in [(16usize, &[1usize, 5, 64][..]), (18, &[5, 64][..])] {
            let lane_vars = log_n - INITIAL_FOLDING_FACTOR;
            let lane_block = 1usize << lane_vars;
            for &n_lanes in lanes {
                let mut rng = StdRng::seed_from_u64(0x5AFE + n_lanes as u64);
                let used = n_lanes * lane_block;
                let mut witness: Vec<F64> = (0..1usize << log_n).map(|_| rng.random()).collect();
                witness[used..].fill(F64::ZERO);
                // The first and the last committed lane, and the whole stack, whose weight reaches past them.
                let claims: Vec<_> = [(0, lane_vars), (used - lane_block, lane_vars), (0, log_n)]
                    .into_iter()
                    .map(|(offset, vars)| StackClaim {
                        offset,
                        low_point: (0..vars).map(|_| rng.random()).collect(),
                    })
                    .collect();
                let ring = RingSwitchOpen {
                    offset: 0,
                    points: Vec::new(),
                };
                let prove = |msg: &[F64]| {
                    let mut ps = ProverState::from_label(b"whir-test");
                    let committed = commit(&mut ps, msg, log_n, MIN_LOG_INV_RATE);
                    open(&mut ps, committed, msg.to_vec(), &claims, &ring);
                    ps.sample()
                };
                assert_eq!(prove(&witness[..used]), prove(&witness), "n_lanes = {n_lanes}");
            }
        }
    }

    /// A dense round sends the two inner products over the pairs, written out, and its fold interpolates both tables
    /// at `alpha` pair by pair.
    #[test]
    fn dense_round_matches_the_direct_inner_products() {
        let mut rng = StdRng::seed_from_u64(0xF01D);
        for n in [1usize, 3, 4, 12, 16] {
            let mut dense = Dense {
                f: (0..2 << n).map(|_| rng.random()).collect(),
                w: (0..2 << n).map(|_| rng.random()).collect(),
            };
            let alpha: F192 = rng.random();
            let pairs = |v: &[F192]| v.as_chunks::<2>().0.to_vec();
            let (f, w) = (pairs(&dense.f), pairs(&dense.w));
            let zero = f.iter().zip(&w).map(|([f0, _], [w0, _])| *f0 * *w0).sum();
            let infinity = f
                .iter()
                .zip(&w)
                .map(|([f0, f1], [w0, w1])| (*f0 + *f1) * (*w0 + *w1))
                .sum();
            assert_eq!(dense.message(), [zero, infinity], "n {n}");
            dense.fold(alpha);
            assert_eq!(dense.f, fold(&f.concat(), 1, alpha), "lanes, n {n}");
            assert_eq!(dense.w, fold(&w.concat(), 1, alpha), "weight, n {n}");
        }
    }

    /// After a level's folds, the folded polynomial at a domain point is the codeword's row there folded by the level's
    /// challenges.
    #[test]
    fn folded_lane_matches_the_folded_codeword_rows() {
        let mut rng = StdRng::seed_from_u64(0xC0DE);
        for (k, mu, log_inv_rate) in [(1usize, 4usize, 1usize), (2, 6, 2), (4, 8, 1), (4, 10, 3)] {
            let f: Vec<F192> = (0..1 << (mu + k)).map(|_| rng.random()).collect();
            let oracle: ProverData = commit_ext(&f, mu, k, log_inv_rate);
            let mut dense = Dense {
                f,
                w: (0..1 << (mu + k)).map(|_| rng.random()).collect(),
            };
            let alphas: Vec<F192> = (0..k).map(|_| rng.random()).collect();
            for &alpha in &alphas {
                dense.fold(alpha);
            }
            let p = dense.f;
            assert_eq!(p.len(), 1 << mu);
            for q in (0..20).map(|_| rng.random_range(0..oracle.block_len())) {
                // The row's lanes, lane 0 first, three words each, folded pairwise round by round.
                let lanes = oracle.row(q).as_chunks::<3>().0.iter();
                let mut vals: Vec<F192> = lanes.map(|&[c0, c1, c2]| F192::new(c0.0, c1.0, c2.0)).collect();
                for &alpha in &alphas {
                    vals = fold(&vals, 1, alpha);
                }
                let want = novel_sum_at(&p, &novel_basis_at(&Subspace::new(mu), q));
                assert_eq!(vals, [want], "k {k}, mu {mu}, position {q}");
            }
        }
    }
}
