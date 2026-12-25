// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
// CREDIT: https://github.com/bcc-research/bolt-rs (`whir_recursive.rs`), MIT.
// Copyright (c) 2026 Bain Capital Crypto, LP and Ron Rothblum
// Modifications copyright 2026 Succinct Labs, Benedikt Bunz, William Wang
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The WHIR parameter search of leanPCS: the round-by-round soundness analysis of leanVM's WHIR opening (the PCS
//! annex, Theorem `thm:rbr`) at leanPCS's target, whose query counts `WHIR_QUERIES` records, and whose fold grinds
//! `WHIR_FOLD_GRINDING`.
//!
//! Level `i` commits to an interleaved Reed-Solomon code of block length `n_i` whose lanes have `D_i = 2^kappa_i`
//! cells, folds `ell_i` of its `mu_i = kappa_i + ell_i` variables and has `omega_i` queries. Its analysis sits at the
//! Johnson radius minus a slack `eta_i`: with the reduced rate `rho_i = (D_i - 1) / n_i` and the agreement threshold
//! `A_i = ceil((sqrt(rho_i) + eta_i) n_i)`, the radius is `gamma_i = 1 - (A_i - 1) / n_i`, the list `L_i` the Johnson
//! bound at `A_i` and the MCA error `exc_i / q` (\[DKT26\] Thm 4.4). Per verifier message, with `q = |E| = 2^192`:
//!
//! - the OOD point entering level `i`, level 0's the commitment's: `C(L_i, 2) mu_i / q`, at most
//!   `L_i^2 mu_i / (2 q)`;
//! - level 0's batching `epsilon` of the evaluation and the OOD claim: `L_0 / q`;
//! - each fold round's `alpha` at level `i`: `(2 L_i + exc_i) / q`, after the level's fold grind;
//! - level `i`'s queries, with level `i + 1`'s batching `lambda` in the same message:
//!   `(1 - gamma_i)^omega_i + (omega_i + 1) L_(i+1) / q`, after the query grind; at the final level, whose rows are
//!   checked against the final polynomial, `(1 - gamma_i)^omega_i`;
//! - each tail sumcheck round: `2 / q`.
//!
//! Round-by-round soundness means every entry individually clears [`lean_pcs_verifier::SECURITY_BITS`], a ground
//! message with its grind: the Fiat-Shamir error per random-oracle query is the maximum of the entries, not their
//! sum. The search compares the negative `log2` of the entries in floating point.
//!
//! The queries grind [`QUERY_GRINDING_BITS`]. A level's fold rounds grind the fewest bits that clear the target, at
//! most [`MAX_FOLD_GRINDING_BITS`]: a level takes the largest slack that its queries allow, which has the least grind,
//! and the fewest queries at which that grind is within the cap.

use lean_pcs_verifier::{INITIAL_REDUCTION, LOG_INV_RATE, SUBSEQUENT_FOLD};
use verifier::{INITIAL_FOLDING_FACTOR, QUERY_GRINDING_BITS, RESIDUAL_MAX_LOG, RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR};

const SECURITY_BITS: f64 = lean_pcs_verifier::SECURITY_BITS as f64;

/// What a query message must clear on its own, the grind paying the rest.
const QUERY_BITS: f64 = SECURITY_BITS - QUERY_GRINDING_BITS as f64;

/// `log2 |E|`.
const LOG_Q: f64 = 192.0;

/// The margin in bits that [`clears`] adds to a budget.
const ROUNDING_BITS: f64 = 1e-9;

/// The most grinding bits before a fold round's `alpha`.
const MAX_FOLD_GRINDING_BITS: u32 = 16;

// The prover's tries (`fiat_shamir_prover::GRIND_TRIES`) are sized for the queries' grind: no fold grinds more.
const _: () = assert!(MAX_FOLD_GRINDING_BITS <= QUERY_GRINDING_BITS);

/// The denominator of the bracket of `sqrt(rho)`, the Lean model's `sqrtDen`.
const SQRT_DEN: u128 = 1 << 40;

/// The denominator of the slack, the Lean model's `slackDen`.
const SLACK_DEN: u128 = 1 << 22;

// Each tail sumcheck round: a degree-2 polynomial.
const _: () = assert!(LOG_Q - 1.0 >= SECURITY_BITS);

/// Whether an entry clearing `bits` stays within a budget of `target` bits.
fn clears(bits: f64, target: f64) -> bool {
    bits >= target + ROUNDING_BITS
}

/// One level's code at its Johnson slack: what the error table reads. Its bounds are in natural numbers, as in the Lean
/// model of leanVM's WHIR (`Cert` in `formal/Proofs/lean_vm/LeanVM/Protocol/Whir/Params/Cert.lean`).
#[derive(Clone, Copy)]
struct Code {
    log_block_len: usize,
    degree: usize,
    /// The numerator of the slack `eta = e / 2^22`.
    e: u128,
}

impl Code {
    fn block_len(&self) -> u128 {
        1 << self.log_block_len
    }

    /// The largest `s` with `s / 2^40 <= sqrt(rho)`, `rho = (D - 1) / n`: the bounds take the degree, `D - 1`, not the
    /// dimension.
    fn sqrt_rho(&self) -> u128 {
        (self.degree as u128 * SQRT_DEN * SQRT_DEN / self.block_len()).isqrt()
    }

    /// `ceil((s / 2^40 + eta) n)`.
    fn threshold(&self, s: u128) -> u128 {
        ((s * SLACK_DEN + self.e * SQRT_DEN) * self.block_len()).div_ceil(SQRT_DEN * SLACK_DEN)
    }

    /// The agreement threshold `A`, `sqrt(rho)` rounded up (the Lean model's `thrHi`).
    fn agreement(&self) -> u128 {
        self.threshold(self.sqrt_rho() + 1)
    }

    /// The radius `gamma = 1 - (A - 1) / n`.
    fn gamma(&self) -> f64 {
        1.0 - (self.agreement() - 1) as f64 / self.block_len() as f64
    }

    /// `theta = max(ceil(sqrt(rho) / (2 eta)), 3)`, `sqrt(rho)` rounded up (the Lean model's `mHi`).
    fn theta(&self) -> u128 {
        ((self.sqrt_rho() + 1) * SLACK_DEN)
            .div_ceil(2 * self.e * SQRT_DEN)
            .max(3)
    }

    /// The Johnson list `L = floor(n (A - D + 1) / (A^2 - n (D - 1)))` of the interleaved code at radius `gamma` (the
    /// Lean model's `jl`).
    fn list(&self) -> f64 {
        let (n, degree, agreement) = (self.block_len(), self.degree as u128, self.agreement());
        (n * (agreement - degree) / (agreement * agreement - n * degree)) as f64
    }

    /// The MCA numerator `exc` (\[DKT26\] Thm 4.4, as ArkLib's `johnsonExceptionCount`), the same for every fold round
    /// of the level (\[Jo26\] Thm 4.4). It is the Lean model's `excHi`, over its `muHi`, `hHi` and `thrLo`. The
    /// products stay below `2^128` for `n <= 2^30`.
    fn mca_numerator(&self) -> f64 {
        assert!(self.log_block_len <= 30);
        let (n, degree, s, theta) = (self.block_len(), self.degree as u128, self.sqrt_rho(), self.theta());
        let mu = ((2 * theta + 1) * SQRT_DEN).div_ceil(2 * s) - 1;
        let h = ((2 * theta + 1).pow(2) * n).div_ceil(12 * degree) - 1;
        let gap = self.threshold(s) - degree;
        let exc =
            (((2 * mu - 1) * h + (n - degree - 1) * mu) * gap + (n - degree) * (h + mu + 4 * degree * mu * h)) / gap;
        exc as f64
    }

    /// Bits a fold round's `alpha` clears: `(2 L + exc) / q`.
    fn fold_bits(&self) -> f64 {
        LOG_Q - (2.0 * self.list() + self.mca_numerator()).log2()
    }

    /// The least grind after which a fold round's `alpha` clears the target.
    fn fold_grinding_bits(&self) -> u32 {
        (SECURITY_BITS + ROUNDING_BITS - self.fold_bits()).ceil().max(0.0) as u32
    }

    /// Bits the OOD point entering the level clears: `C(L, 2) mu / q <= L^2 mu / (2 q)`.
    fn ood_bits(&self, mu: usize) -> f64 {
        LOG_Q - (self.list().powi(2) / 2.0 * mu as f64).log2()
    }

    /// Bits level 0's batching `epsilon` clears: `L / q`.
    fn batching_bits(&self) -> f64 {
        LOG_Q - self.list().log2()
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
    /// `ell_i`, the number of fold rounds.
    pub(crate) fold: usize,
    /// `nu_i`, the rate exponent.
    pub(crate) log_inv_rate: usize,
    pub(crate) queries: usize,
    /// The bits of the proof of work before each of its fold challenges.
    pub(crate) fold_grinding_bits: u32,
    code: Code,
    /// `mu_i`, the variables of the committed message.
    mu: usize,
}

/// The level ladder, `(log_inv_rate, kappa, fold)` per level, as `WhirConfig::new` on leanPCS's [`INITIAL_REDUCTION`]
/// and [`SUBSEQUENT_FOLD`]: level 0 folds [`INITIAL_FOLDING_FACTOR`] variables, every later level `SUBSEQUENT_FOLD`
/// until at most [`RESIDUAL_MAX_LOG`] remain, and a fold raises the rate exponent by its size minus the domain's
/// reduction.
fn derive_ladder(log_n: usize, log_inv_rate: usize) -> Vec<(usize, usize, usize)> {
    let mut kappa = log_n - INITIAL_FOLDING_FACTOR;
    let mut ladder = vec![(log_inv_rate, kappa, INITIAL_FOLDING_FACTOR)];
    let mut reduction = INITIAL_REDUCTION;
    while kappa > RESIDUAL_MAX_LOG {
        let (rate, _, fold) = ladder[ladder.len() - 1];
        let next_fold = SUBSEQUENT_FOLD.min(kappa);
        kappa -= next_fold;
        ladder.push((rate + fold - reduction, kappa, next_fold));
        reduction = RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR;
    }
    ladder
}

/// The largest slack numerator below `2^22` at which `holds`, zero if there is none, for a predicate that holds up to
/// one numerator and at none after it.
fn last_slack(holds: impl Fn(u128) -> bool) -> u128 {
    (0..SLACK_DEN.ilog2())
        .rev()
        .fold(0, |e, bit| if holds(e | 1 << bit) { e | 1 << bit } else { e })
}

/// The level `(log_inv_rate, kappa, fold)` with `queries` queries, before a level of list `next_list` (zero at the
/// final level), at the largest slack at which its queries clear: `exc` and `L` fall as the slack grows. `None` if
/// one of its entries does not clear.
fn configure(
    (log_inv_rate, kappa, fold): (usize, usize, usize),
    level0: bool,
    queries: usize,
    next_list: f64,
) -> Option<WhirLevelConfig> {
    let code = |e| Code {
        log_block_len: kappa + log_inv_rate,
        degree: (1 << kappa) - 1,
        e,
    };
    let code = code(last_slack(|e| {
        clears(code(e).query_bits(queries, next_list), QUERY_BITS)
    }));
    let mu = kappa + fold;
    let clear = code.e > 0
        && code.fold_grinding_bits() <= MAX_FOLD_GRINDING_BITS
        && clears(code.ood_bits(mu), SECURITY_BITS)
        && (!level0 || clears(code.batching_bits(), SECURITY_BITS));
    clear.then(|| WhirLevelConfig {
        fold,
        log_inv_rate,
        queries,
        fold_grinding_bits: code.fold_grinding_bits(),
        code,
        mu,
    })
}

/// The production levels of a shape in the window: from the last level back, each level with the fewest queries at
/// which its entries clear.
pub(crate) fn levels(log_n: usize) -> Vec<WhirLevelConfig> {
    let ladder = derive_ladder(log_n, LOG_INV_RATE);
    let mut next_list = 0.0;
    let mut levels = Vec::new();
    for (i, &shape) in ladder.iter().enumerate().rev() {
        let (rate, kappa, _) = shape;
        let level = (1..=1 << (kappa + rate))
            .find_map(|queries| configure(shape, i == 0, queries, next_list))
            .unwrap_or_else(|| panic!("log_n {log_n}: no config clears {SECURITY_BITS} bits"));
        next_list = level.code.list();
        levels.insert(0, level);
    }
    levels
}

/// Prints each level's query count and its fold, OOD, batching and query bounds in bits, from `WHIR_NUM_VARS` (default
/// 22):
/// `cargo test --release -p lean_pcs_verifier --test whir_table print_whir_query_counts -- --ignored --nocapture`
#[test]
#[ignore = "manual parameter report; configure it through environment variables"]
fn print_whir_query_counts() {
    let env_usize = |name: &str, default: usize| {
        std::env::var(name).map_or(default, |v| {
            v.parse::<usize>()
                .unwrap_or_else(|_| panic!("{name} must be a non-negative integer"))
        })
    };
    let num_vars = env_usize("WHIR_NUM_VARS", 22);
    println!("num_vars={num_vars}");
    let levels = levels(num_vars);
    for (i, lv) in levels.iter().enumerate() {
        let next_list = levels.get(i + 1).map_or(0.0, |next| next.code.list());
        let mut entry = format!("ood {:.2}", lv.code.ood_bits(lv.mu));
        if i == 0 {
            entry += &format!(", batching {:.2}", lv.code.batching_bits());
        }
        println!(
            "L{i}: rate=1/{}, queries={}, theta={}, e={}, list={:.1}, fold {:.4} + {}, {entry}, query_bits {:.4} + {}",
            1usize << lv.log_inv_rate,
            lv.queries,
            lv.code.theta(),
            lv.code.e,
            lv.code.list(),
            lv.code.fold_bits(),
            lv.fold_grinding_bits,
            lv.code.query_bits(lv.queries, next_list),
            QUERY_GRINDING_BITS,
        );
    }
}
