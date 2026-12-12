// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
// CREDIT: https://github.com/bcc-research/bolt-rs (`whir_recursive.rs`), MIT.
// Copyright (c) 2026 Bain Capital Crypto, LP and Ron Rothblum
// Modifications copyright 2026 Succinct Labs, Benedikt Bunz, William Wang
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The WHIR parameter search: the round-by-round soundness analysis of the WHIR opening (the PCS annex, Theorem
//! `thm:rbr`), whose query counts `verifier`'s table records.
//!
//! Level `i` commits an interleaved word of `RS[E, D_i, 2^kappa_i]`, block length `n_i = 2^(kappa_i + R_i)`, and folds
//! `k_i` of its `mu_i = kappa_i + k_i` variables. Its analysis sits at the Johnson radius minus a slack `eta_i`: with the
//! reduced rate `rho_i = (2^kappa_i - 1) / n_i`, the radius is `gamma_i = 1 - sqrt(rho_i) - eta_i`, the list
//! `L_i = 1 / (2 eta_i sqrt(rho_i))` (Johnson bound) and the MCA error `a_i / q` (\[BCHKS25\] Thm 4.6, parameter
//! `theta_i = max(ceil(sqrt(rho_i) / eta_i), 3)`). Per verifier message, with `q = |E| = 2^192`:
//!
//! - a message outside the PCS, each candidate of level 0's list facing it: `OUTER_ERROR_NUMERATOR L_0 / q`;
//! - level 0's ring-switching map and batching `lambda` over the stacked claims, one message: `(MAX_STACKED_CLAIMS - 1
//!   + RING_SWITCH_ERROR_NUMERATOR) L_0 / q`;
//! - each fold round's `alpha` at level `i`: `(2 L_i + a_i) / q`;
//! - the OOD point entering level `i >= 1`: `C(L_i, 2) mu_i / q`, at most `L_i^2 mu_i / (2 q)`;
//! - level `i`'s queries, with level `i + 1`'s batching `lambda` in the same message: `(1 - gamma_i)^t_i + (t_i + 1)
//!   L_(i+1) / q`, after [`QUERY_GRINDING_BITS`]; at the final level, whose rows are checked against the final
//!   polynomial, `(1 - gamma_i)^t_i`;
//! - each tail sumcheck round: `2 / q`.
//!
//! Round-by-round soundness means every entry individually clears [`verifier::SECURITY_BITS`]: the Fiat-Shamir error
//! per random-oracle query is the maximum of the entries, not their sum. The entries are compared in `log2`, in
//! floating point, each with [`ROUNDING_BITS`] to spare.

use verifier::{
    INITIAL_FOLDING_FACTOR, MAX_STACKED_CLAIMS, QUERY_GRINDING_BITS, RESIDUAL_MAX_LOG,
    RS_DOMAIN_INITIAL_REDUCTION_FACTOR, RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR, SUBSEQUENT_FOLDING_FACTOR,
};

const SECURITY_BITS: f64 = verifier::SECURITY_BITS as f64;

/// What a query message must clear on its own, the grind paying the rest.
const QUERY_BITS: f64 = SECURITY_BITS - QUERY_GRINDING_BITS as f64;

/// `log2 |E|`.
const LOG_Q: f64 = 192.0;

/// The ring-switching map misses a nonzero error with probability at most this many over `|E|`, one per stage of its
/// two.
const RING_SWITCH_ERROR_NUMERATOR: f64 = 2.0;

/// The largest numerator of a verifier message outside the PCS: the bus fingerprint's `2^mu`, `mu <= 38` under the
/// announced sizes' caps.
const OUTER_ERROR_NUMERATOR: f64 = (1u64 << 39) as f64;

/// The level-0 message of the ring-switching map and the stacked batching `lambda`.
const LEVEL0_BATCH_NUMERATOR: f64 = (MAX_STACKED_CLAIMS - 1) as f64 + RING_SWITCH_ERROR_NUMERATOR;

/// What every entry keeps above its budget, past anything `f64` rounding of the entries can hide.
const ROUNDING_BITS: f64 = 1e-9;

/// The largest MCA parameter `theta` the search tries; the fold term fails far below it.
const MAX_THETA: usize = 4096;

// Each tail sumcheck round: a degree-2 polynomial.
const _: () = assert!(LOG_Q - 1.0 >= SECURITY_BITS);

/// Whether an entry clearing `bits` stays within a budget of `target` bits.
fn clears(bits: f64, target: f64) -> bool {
    bits >= target + ROUNDING_BITS
}

/// One level's code at its Johnson slack: what the error table reads.
#[derive(Clone, Copy)]
struct Code {
    log_inv_rate: usize,
    log_msg_cols: usize,
    eta: f64,
}

impl Code {
    fn block_len(&self) -> f64 {
        ((self.log_msg_cols + self.log_inv_rate) as f64).exp2()
    }

    /// `rho = (2^kappa - 1) / n`: \[BCHKS25\] bound the degree, `2^kappa - 1`, not the dimension.
    fn rho(&self) -> f64 {
        ((self.log_msg_cols as f64).exp2() - 1.0) / self.block_len()
    }

    /// The radius `gamma = 1 - sqrt(rho) - eta`.
    fn gamma(&self) -> f64 {
        1.0 - self.rho().sqrt() - self.eta
    }

    /// `theta = max(ceil(sqrt(rho) / eta), 3)`, \[BCHKS25\] Thm 4.6's `m` (list form, twice the non-list Thm 1.5's).
    fn theta(&self) -> usize {
        ((self.rho().sqrt() / self.eta).ceil() as usize).max(3)
    }

    /// The Johnson list `L = 1 / (2 eta sqrt(rho))` of the interleaved code at radius `gamma`.
    fn list(&self) -> f64 {
        1.0 / (2.0 * self.eta * self.rho().sqrt())
    }

    /// The MCA numerator `a = (2 (theta + 1/2)^5 + 3 (theta + 1/2) gamma rho) n / (3 rho^(3/2)) + (theta + 1/2) /
    /// sqrt(rho)` (\[BCHKS25\] Thm 4.6), the same for every fold round of the level (\[Jo26\] Thm 4.4).
    fn mca_numerator(&self) -> f64 {
        let (rho, half) = (self.rho(), self.theta() as f64 + 0.5);
        (2.0 * half.powi(5) + 3.0 * half * self.gamma() * rho) / (3.0 * rho.powf(1.5)) * self.block_len()
            + half / rho.sqrt()
    }

    /// Bits a fold round's `alpha` clears: `(2 L + a) / q`.
    fn fold_bits(&self) -> f64 {
        LOG_Q - (2.0 * self.list() + self.mca_numerator()).log2()
    }

    /// Bits the OOD point entering the level clears: `C(L, 2) mu / q <= L^2 mu / (2 q)`.
    fn ood_bits(&self, mu: usize) -> f64 {
        LOG_Q - (self.list().powi(2) / 2.0 * mu as f64).log2()
    }

    /// Bits a challenge clears whose error is `count` over `q` per list member.
    fn list_bits(&self, count: f64) -> f64 {
        LOG_Q - (count * self.list()).log2()
    }

    /// Bits `t` queries clear, the batching of `t + 2` claims over a list `next_list` (zero at the final level) in the
    /// same message: `(1 - gamma)^t + (t + 1) next_list / q`.
    fn query_bits(&self, t: usize, next_list: f64) -> f64 {
        let queries = t as f64 * -(1.0 - self.gamma()).log2();
        if next_list == 0.0 {
            return queries;
        }
        let batching = LOG_Q - ((t + 1) as f64 * next_list).log2();
        let (low, high) = (queries.min(batching), queries.max(batching));
        low - (1.0 + (low - high).exp2()).log2()
    }
}

/// One level of the ladder and the parameters its analysis found.
pub(crate) struct WhirLevelConfig {
    /// Code rate `2^-log_inv_rate`.
    pub(crate) log_inv_rate: usize,
    /// Fold rounds at this level, the log of the lanes per Merkle leaf.
    pub(crate) k: usize,
    code: Code,
    /// Variables of the committed multilinear, `kappa + k`.
    mu: usize,
    /// Query count `t`, the least that clears the query message.
    pub(crate) queries: usize,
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

/// The least `eta` with `theta = m`, the largest radius at that parameter.
fn eta_for_theta(log_inv_rate: usize, log_msg_cols: usize, m: usize) -> Code {
    let mut code = Code {
        log_inv_rate,
        log_msg_cols,
        eta: 0.0,
    };
    code.eta = code.rho().sqrt() / m as f64;
    // The division may land just below the boundary.
    while code.theta() > m {
        code.eta = f64::from_bits(code.eta.to_bits() + 1);
    }
    code
}

/// The slack with the fewest queries, ties to the smallest `theta`, among those whose level-local entries (the fold
/// rounds, and level 0's batching and outer messages or a later level's OOD point) clear the target, with that count
/// before the next level's batching joins the query message.
fn search_level(log_inv_rate: usize, log_msg_cols: usize, k: usize, level0: bool) -> Option<(Code, usize)> {
    let mut best: Option<(Code, usize)> = None;
    for m in 3..=MAX_THETA {
        let code = eta_for_theta(log_inv_rate, log_msg_cols, m);
        if code.gamma() <= 0.0 {
            continue;
        }
        // `a` and `L` grow with `theta`: once the fold rounds fail, every larger parameter does.
        if !clears(code.fold_bits(), SECURITY_BITS) {
            break;
        }
        let queries = (QUERY_BITS / -(1.0 - code.gamma()).log2()).ceil() as usize;
        let local = if level0 {
            clears(code.list_bits(OUTER_ERROR_NUMERATOR), SECURITY_BITS)
                && clears(code.list_bits(LEVEL0_BATCH_NUMERATOR), SECURITY_BITS)
        } else {
            clears(code.ood_bits(log_msg_cols + k), SECURITY_BITS)
        };
        if local && queries as f64 <= code.block_len() && best.is_none_or(|(_, q)| queries < q) {
            best = Some((code, queries));
        }
    }
    best
}

/// The levels of a `2^log_n`-word stack at L0 rate `2^-log_inv_rate`: every entry clears its budget, with the fewest
/// queries per level. `None` when some level has no slack or query count that does.
fn derive(log_n: usize, log_inv_rate: usize) -> Option<Vec<WhirLevelConfig>> {
    let mut levels = derive_ladder(log_n, log_inv_rate)
        .into_iter()
        .enumerate()
        .map(|(i, (log_inv_rate, log_msg_cols, k))| {
            let (code, queries) = search_level(log_inv_rate, log_msg_cols, k, i == 0)?;
            Some(WhirLevelConfig {
                log_inv_rate,
                k,
                code,
                mu: log_msg_cols + k,
                queries,
            })
        })
        .collect::<Option<Vec<_>>>()?;
    // A level's queries share their message with the next level's batching, over the next level's list.
    for i in 0..levels.len() {
        let next_list = levels.get(i + 1).map_or(0.0, |next| next.code.list());
        let lv = &mut levels[i];
        while !clears(lv.code.query_bits(lv.queries, next_list), QUERY_BITS) {
            lv.queries += 1;
            if lv.queries as f64 > lv.code.block_len() {
                return None;
            }
        }
    }
    Some(levels)
}

/// The production levels of a shape in the window.
pub(crate) fn levels(log_n: usize, log_inv_rate: usize) -> Vec<WhirLevelConfig> {
    derive(log_n, log_inv_rate)
        .unwrap_or_else(|| panic!("rate {log_inv_rate}, log_n {log_n}: no config clears {SECURITY_BITS} bits"))
}

/// One shape's levels and the bits each entry clears, from `WHIR_NUM_VARS` (default 22) and `WHIR_LOG_INV_RATE`
/// (default 2):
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
    let levels = levels(num_vars, log_inv_rate);
    for (i, lv) in levels.iter().enumerate() {
        let next_list = levels.get(i + 1).map_or(0.0, |next| next.code.list());
        let entry = if i == 0 {
            format!(
                "outer {:.2}, batching {:.2}",
                lv.code.list_bits(OUTER_ERROR_NUMERATOR),
                lv.code.list_bits(LEVEL0_BATCH_NUMERATOR)
            )
        } else {
            format!("ood {:.2}", lv.code.ood_bits(lv.mu))
        };
        println!(
            "L{i}: rate=1/{}, queries={}, theta={}, eta={:.6e}, list={:.1}, fold {:.4}, {entry}, queries {:.4} + {QUERY_GRINDING_BITS}",
            1usize << lv.log_inv_rate,
            lv.queries,
            lv.code.theta(),
            lv.code.eta,
            lv.code.list(),
            lv.code.fold_bits(),
            lv.code.query_bits(lv.queries, next_list),
        );
    }
}
