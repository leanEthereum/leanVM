// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
// CREDIT: https://github.com/bcc-research/bolt-rs (`whir_recursive.rs`), MIT.
// Copyright (c) 2026 Bain Capital Crypto, LP and Ron Rothblum
// Modifications copyright 2026 Succinct Labs, Benedikt Bunz, William Wang
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The WHIR parameter search: the round-by-round soundness analysis of the affine-combiner WHIR opening, whose query
//! counts `verifier`'s table records.
//!
//! The fold is the affine combiner `G + (alpha + beta X) F` of \[CWYZ26\], and its mutual correlated agreement is the
//! finite bound of their Theorem 4.10 (`affine_mca`). A level has block length `n`, honest lane degree
//! `d_0 = 2^log_msg_cols - 1` and `k` fold rounds. Round `j = 1..=k` is analysed at the level's final degree
//! `d = d_0 + k`, so a fold's two halves both stay within it, and at agreement `t_j = t_end - (k - j)`; the level
//! starts at `t_0 = t_end - k`. The search picks the smallest `t_end` that clears every term below, which minimises
//! the queries. Per verifier message, with `q = |E|` and `ell` the Johnson list (Lemma 3.2 \[CWYZ26\]) at degree `d`
//! and the message's agreement:
//!
//! - `(alpha, beta)` of a fold round: `eps_aff + 2 ell / q`, after [`FOLD_GRINDING_BITS`];
//! - level 0's batching `lambda` with the ring switch's map: `(J_0 + 1) ell / q`, after [`BATCH_GRINDING_BITS`];
//! - the OOD point after each commitment, level 0's (the provers' `ood.rs`) included: `C(ell, 2) mu / q`, after
//!   [`OOD_GRINDING_BITS`];
//! - a level's queries, with the next level's batching `lambda` in the same message: `((t_end - 1) / n)^omega +
//!   (J - 1) ell' / q` with `J = omega + 2` claims (the running one, the OOD one, the queries), `ell'` the next level's
//!   list and zero at the final level, after [`QUERY_GRINDING_BITS`];
//! - tail sumcheck rounds: `2 / q`, after the grind of a degree-2 round (`verifier::grinding_bits(2)`).
//!
//! Round-by-round soundness means every entry individually clears [`verifier::SECURITY_BITS`]: the Fiat-Shamir error
//! per random-oracle query is the maximum of the entries, not their sum. Every entry is compared with its budget
//! exactly, in integers.

use crate::affine_mca::{self, AffineWitness, LOG_Q_BITS};
use verifier::{
    BATCH_GRINDING_BITS, FOLD_GRINDING_BITS, INITIAL_FOLDING_FACTOR, MAX_STACKED_CLAIMS, OOD_GRINDING_BITS,
    QUERY_GRINDING_BITS, RESIDUAL_MAX_LOG, RS_DOMAIN_INITIAL_REDUCTION_FACTOR, RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR,
    SUBSEQUENT_FOLDING_FACTOR,
};

const SECURITY_BITS: usize = verifier::SECURITY_BITS as usize;

/// The ring switch's map misses a nonzero error with probability at most this many over `|E|`, one per stage (the
/// provers' `ring_switch.rs`). The batching numerator adds it.
const RING_SWITCH_ERROR_NUMERATOR: usize = 2;

/// Upper bound on level 0's list `ell(t_0, d)`: the extractor's price is budgeted for at most this many candidates.
const MAX_LIST_0: u128 = 166;

/// The largest count `c` with `c / q <= 2^-(SECURITY_BITS - grind)`.
const fn budget(grind: usize) -> u128 {
    match 1u128.checked_shl(LOG_Q_BITS.saturating_sub(SECURITY_BITS.saturating_sub(grind)) as u32) {
        Some(budget) => budget,
        None => u128::MAX,
    }
}

// Each tail sumcheck round: a degree-2 polynomial, then its grind.
const _: () = assert!(2 <= budget(verifier::grinding_bits(2) as usize));

/// The grinds the tests vary; the OOD and query grinds are the protocol's.
#[derive(Clone, Copy, Debug)]
struct Grinding {
    fold: usize,
    batch: usize,
}

const PRODUCTION_GRINDING: Grinding = Grinding {
    fold: FOLD_GRINDING_BITS as usize,
    batch: BATCH_GRINDING_BITS as usize,
};

/// One level of the ladder and the parameters its analysis found.
pub(crate) struct WhirLevelConfig {
    /// Code rate `2^-log_inv_rate`.
    pub(crate) log_inv_rate: usize,
    /// Log of the coefficients per lane; `log_msg_cols + log_inv_rate = log2(n)`.
    pub(crate) log_msg_cols: usize,
    /// Fold rounds at this level, the log of the lanes per Merkle leaf.
    pub(crate) k: usize,
    /// The agreement `t_end` at the level's last fold round.
    pub(crate) agreement: u128,
    /// Theorem 4.10's witness for each fold round `j = 1..=k`.
    pub(crate) rounds: Vec<AffineWitness>,
    /// Query count `omega`, the least that clears the query message.
    pub(crate) queries: usize,
}

impl WhirLevelConfig {
    fn block_len(&self) -> u128 {
        1 << (self.log_msg_cols + self.log_inv_rate)
    }

    fn degree(&self) -> u128 {
        degree(self.log_msg_cols, self.k)
    }

    /// Slack above the Johnson radius at the level's last round, `t_end / n - sqrt(d / n)`.
    fn eta(&self) -> f64 {
        let n = self.block_len() as f64;
        self.agreement as f64 / n - (self.degree() as f64 / n).sqrt()
    }

    /// `ell(t_0, d)`, the list the level's batching and OOD terms union over.
    fn list_bound(&self) -> Option<u128> {
        affine_mca::johnson_list(self.block_len(), self.agreement - self.k as u128, self.degree())
    }
}

/// The level ladder, `(log_inv_rate, log_msg_cols, k)` per level: L0 folds [`INITIAL_FOLDING_FACTOR`] lanes, every
/// later level [`SUBSEQUENT_FOLDING_FACTOR`] variables until at most [`RESIDUAL_MAX_LOG`] remain. The RS domain loses
/// [`RS_DOMAIN_INITIAL_REDUCTION_FACTOR`] bits after the initial fold, then [`RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR`]
/// per later fold, so a fold of `k` variables raises the inverse-rate logarithm by `k` minus that reduction.
fn derive_ladder(log_n: usize, log_inv_rate: usize) -> Vec<(usize, usize, usize)> {
    let mut cols = log_n - INITIAL_FOLDING_FACTOR;
    let mut ladder = vec![(log_inv_rate, cols, INITIAL_FOLDING_FACTOR)];
    let mut reduction = RS_DOMAIN_INITIAL_REDUCTION_FACTOR;
    while cols > RESIDUAL_MAX_LOG {
        let (rate, _, fold) = ladder[ladder.len() - 1];
        let k = SUBSEQUENT_FOLDING_FACTOR.min(cols);
        cols -= k;
        // `verifier`'s const asserts keep a fold at least its reduction.
        ladder.push((rate + fold - reduction, cols, k));
        reduction = RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR;
    }
    ladder
}

/// The degree every round of a level is analysed at, `d = d_0 + k` with `d_0 = 2^log_msg_cols - 1`.
fn degree(log_msg_cols: usize, k: usize) -> u128 {
    (1 << log_msg_cols) - 1 + k as u128
}

/// Whether the error `count / q` is within the budget after `grind`; `None` is a count past `u128`.
fn within(count: Option<u128>, grind: usize) -> bool {
    count.is_some_and(|count| count <= budget(grind))
}

/// The batching row's count: `(J - 1) ell` out of `q`, `J` claims batched by the powers of one challenge over a list
/// of `ell` candidates.
fn batching_count(claims: u128, ell: u128) -> Option<u128> {
    (claims - 1).checked_mul(ell)
}

/// The terms that depend only on `ell(t_0, d)`: at L0 (`level0`) the list cap [`MAX_LIST_0`] and the outer batching
/// over the stacked claims and the ring switch's map, and at every level the commitment's OOD point
/// (`C(ell, 2) mu / q`, Lemma lem:ood: its point has `mu` coordinates, and after it every later challenge faces a
/// single list member).
fn list_terms_hold(n: u128, d: u128, a0: u128, mu: usize, level0: bool, g: Grinding) -> bool {
    let Some(ell) = affine_mca::johnson_list(n, a0, d) else {
        return false;
    };
    let claims = (MAX_STACKED_CLAIMS + RING_SWITCH_ERROR_NUMERATOR) as u128;
    let ood = ell
        .checked_mul(ell.saturating_sub(1))
        .and_then(|pairs| (pairs / 2).checked_mul(mu as u128));
    (!level0 || (ell <= MAX_LIST_0 && within(batching_count(claims, ell), g.batch)))
        && within(ood, OOD_GRINDING_BITS as usize)
}

/// A natural number as little-endian 64-bit limbs, for the query message's exact check.
#[derive(Clone)]
struct Big(Vec<u64>);

impl Big {
    fn new(x: u128) -> Self {
        let mut limbs = vec![x as u64, (x >> 64) as u64];
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
        Big(limbs)
    }

    /// `self * m`, `m` nonzero.
    fn mul_small(&mut self, m: u64) {
        let mut carry = 0u128;
        for limb in &mut self.0 {
            let p = *limb as u128 * m as u128 + carry;
            (*limb, carry) = (p as u64, p >> 64);
        }
        if carry != 0 {
            self.0.push(carry as u64);
        }
    }

    /// `self * 2^bits`.
    fn shl(&self, bits: usize) -> Self {
        if self.0.is_empty() {
            return self.clone();
        }
        let (words, bits) = (bits / 64, bits % 64);
        let mut limbs = vec![0; words];
        let mut carry = 0;
        for &limb in &self.0 {
            limbs.push(limb << bits | carry);
            carry = if bits == 0 { 0 } else { limb >> (64 - bits) };
        }
        if carry != 0 {
            limbs.push(carry);
        }
        Big(limbs)
    }

    fn le(&self, other: &Self) -> bool {
        self.0.len() < other.0.len()
            || (self.0.len() == other.0.len() && self.0.iter().rev().cmp(other.0.iter().rev()).is_le())
    }
}

/// The fewest queries `omega` whose message clears its budget `2^c / q`, exactly. Each query passes with probability
/// at most `(t_end - 1) / n` (a word whose candidate's encoding left the list agrees with it on at most `t_end - 1`
/// positions), and the next level's batching row, over `J = omega + 2` claims and a list of `next_list` (zero at the
/// final level), rides the same message. With `n = 2^log_n`:
///
/// ```text
///     (t_end - 1)^omega 2^128 <= (2^c - (omega + 1) next_list) n^omega
/// ```
fn query_count(log_n: usize, t_end: u128, next_list: u128) -> Option<usize> {
    let base = u64::try_from(t_end - 1).ok()?;
    let mut power = Big::new(1);
    for omega in 1..=1usize << log_n {
        power.mul_small(base);
        // The batching row grows with the count: once it alone fills the budget, no count clears it.
        let room = budget(QUERY_GRINDING_BITS as usize)
            .checked_sub(batching_count(omega as u128 + 2, next_list)?)
            .filter(|&room| room > 0)?;
        if power.shl(LOG_Q_BITS).le(&Big::new(room).shl(omega * log_n)) {
            return Some(omega);
        }
    }
    None
}

/// A witness for every fold round of a level ending at `t_end`, when every round clears its budget.
fn fold_witnesses(n: u128, d: u128, k: usize, t_end: u128, g: Grinding) -> Option<Vec<AffineWitness>> {
    (1..=k as u128)
        .map(|j| {
            let a = t_end - (k as u128 - j);
            let (w, _) = affine_mca::find_witness(n, d, a)?;
            (affine_mca::combiner_within(n, d, a, &w, budget(g.fold)) == Some(true)).then_some(w)
        })
        .collect()
}

/// The smallest `t_end` (hence the fewest queries) for which every term of the level clears its budget, with the fold
/// rounds' witnesses.
fn search_level(
    log_msg_cols: usize,
    log_inv_rate: usize,
    k: usize,
    level0: bool,
    g: Grinding,
) -> Option<(u128, Vec<AffineWitness>)> {
    let (n, d) = (1u128 << (log_msg_cols + log_inv_rate), degree(log_msg_cols, k));
    let feasible = |t_end: u128| {
        list_terms_hold(n, d, t_end - k as u128, log_msg_cols + k, level0, g)
            .then(|| fold_witnesses(n, d, k, t_end, g))?
    };
    feasible(n)?;
    let (mut lo, mut hi) = ((n * d).isqrt() + 1, n);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if feasible(mid).is_some() {
            hi = mid
        } else {
            lo = mid + 1
        }
    }
    Some((hi, feasible(hi)?))
}

/// The levels of a `2^log_n`-word stack at L0 rate `2^-log_inv_rate`: every error term clears its budget, with the
/// fewest queries per level. `None` when some level has no threshold or query count that does.
fn derive_with(log_n: usize, log_inv_rate: usize, g: Grinding) -> Option<Vec<WhirLevelConfig>> {
    let mut levels = derive_ladder(log_n, log_inv_rate)
        .into_iter()
        .enumerate()
        .map(|(i, (log_inv_rate, log_msg_cols, k))| {
            let (agreement, rounds) = search_level(log_msg_cols, log_inv_rate, k, i == 0, g)?;
            Some(WhirLevelConfig {
                log_inv_rate,
                log_msg_cols,
                k,
                agreement,
                rounds,
                queries: 0,
            })
        })
        .collect::<Option<Vec<_>>>()?;
    // A level's queries share their message with the next level's batching, over the next level's list.
    for i in 0..levels.len() {
        let next_list = match levels.get(i + 1) {
            Some(next) => next.list_bound()?,
            None => 0,
        };
        let lv = &levels[i];
        let queries = query_count(lv.log_msg_cols + lv.log_inv_rate, lv.agreement, next_list)?;
        levels[i].queries = queries;
    }
    Some(levels)
}

/// The production levels of a shape in the window.
pub(crate) fn levels(log_n: usize, log_inv_rate: usize) -> Vec<WhirLevelConfig> {
    derive_with(log_n, log_inv_rate, PRODUCTION_GRINDING)
        .unwrap_or_else(|| panic!("rate {log_inv_rate}, log_n {log_n}: no config clears {SECURITY_BITS} bits"))
}

/// Every shape's query counts under some grinding, `None` where no config clears the target.
fn queries_with(g: Grinding) -> Vec<Option<Vec<usize>>> {
    crate::shapes()
        .map(|(rate, log_n)| derive_with(log_n, rate, g).map(|levels| levels.iter().map(|lv| lv.queries).collect()))
        .collect()
}

/// The fold grinding is the least that leaves every query count where unlimited fold grinding would, and one bit less
/// of batching grinding costs queries. The batching and OOD grinds are chosen, not derived: one bit less costs
/// queries, and more would let the search lower level 0's threshold, its list toward [`MAX_LIST_0`]; the OOD grind
/// also bounds the prover's grinding at the later levels.
#[test]
fn fold_grinding_is_the_least_that_costs_no_queries() {
    let best = queries_with(PRODUCTION_GRINDING);
    let unlimited = Grinding {
        fold: SECURITY_BITS,
        ..PRODUCTION_GRINDING
    };
    assert_eq!(queries_with(unlimited), best);
    for less in [
        Grinding {
            batch: PRODUCTION_GRINDING.batch - 1,
            ..PRODUCTION_GRINDING
        },
        Grinding {
            fold: PRODUCTION_GRINDING.fold - 1,
            ..PRODUCTION_GRINDING
        },
    ] {
        assert_ne!(queries_with(less), best, "{less:?} costs no queries either");
    }
}

/// One shape's levels, from `WHIR_NUM_VARS` (default 22) and `WHIR_LOG_INV_RATE` (default 2):
/// `cargo test --release -p verifier --test whir_table print_whir_query_counts -- --ignored --nocapture`
#[test]
#[ignore = "manual parameter report; configure it through environment variables"]
fn print_whir_query_counts() {
    let env_usize = |name: &str, default: usize| {
        std::env::var(name).map_or(default, |v| {
            v.parse::<usize>()
                .unwrap_or_else(|_| panic!("{name} must be a non-negative integer"))
        })
    };
    let (log_inv_rate, num_vars) = (env_usize("WHIR_LOG_INV_RATE", 2), env_usize("WHIR_NUM_VARS", 22));
    println!("num_vars={num_vars}, rate=1/{}", 1usize << log_inv_rate);
    for (level, lv) in levels(num_vars, log_inv_rate).iter().enumerate() {
        println!(
            "L{level}: rate=1/{}, queries={}, eta={:.3e}, list={}, m={:?}",
            1usize << lv.log_inv_rate,
            lv.queries,
            lv.eta(),
            lv.list_bound().unwrap(),
            lv.rounds.iter().map(|w| w.m).collect::<Vec<_>>(),
        );
    }
}
