// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
// CREDIT: https://github.com/bcc-research/bolt-rs (`whir_recursive.rs`), MIT.
// Copyright (c) 2026 Bain Capital Crypto, LP and Ron Rothblum
// Modifications copyright 2026 Succinct Labs, Benedikt Bunz, William Wang
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The WHIR parameter search's common part, shared by leanVM's (`crates/verifier`) and leanPCS's
//! (`crates/lean_pcs`): a level's code at its Johnson slack, its round-by-round entries in bits, and the search of a
//! ladder's levels. Its bounds at a slack are those of the Lean level certificate (`Cert` in
//! `formal/Proofs/lean_vm/LeanVM/Protocol/Whir/Params/Cert.lean`), in natural numbers.
//!
//! Level `i` commits an interleaved word of `RS[E, D_i, 2^kappa_i]`, block length `n_i = 2^(kappa_i + R_i)`, and folds
//! `k_i` of its `mu_i = kappa_i + k_i` variables. Its analysis sits at the Johnson radius minus a slack
//! `eta_i = e_i / 2^22`: with the reduced rate `rho_i = (2^kappa_i - 1) / n_i` and the agreement threshold
//! `A_i = ceil((sqrt(rho_i) + eta_i) n_i)`, the list `L_i` is the Johnson bound at `A_i` and the MCA error
//! `exc_i / q` (\[DKT26\] Thm 4.4, ArkLib's Johnson exception count), `q = |E| = 2^192`. A word outside the list
//! agrees with each member on at most `A_i - 1` points, so `t` queries miss with probability at most
//! `((A_i - 1) / n_i)^t`, the PCS annex's query entry, which the Lean check states.
//!
//! A search may analyse level 0 in the unique-decoding regime instead (leanPCS's, [`levels`]'s `unique_level0`), a zero
//! slack naming it: the radius is `floor((d_min - 1) / 2) / n_0` for the distance `d_min = n_0 - 2^kappa_0 + 1`, the
//! list is one codeword and the correlated-agreement error is `n_0 / q` (\[BCIKS20\] Thm 4.1, for the interleaved code
//! too). The root then binds one codeword, and no out-of-domain point follows it.

use verifier::{INITIAL_FOLDING_FACTOR, RESIDUAL_MAX_LOG, RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR};

/// `log2 |E|`.
pub(crate) const LOG_Q: f64 = 192.0;

/// What every entry keeps above its budget, past anything `f64` rounding of the entries can hide.
pub(crate) const ROUNDING_BITS: f64 = 1e-9;

/// The denominator of the bracket of `sqrt(rho)`, the Lean model's `sqrtDen`.
const SQRT_DEN: u128 = 1 << 40;

/// The denominator of the slack, the Lean model's `slackDen`.
const SLACK_DEN: u128 = 1 << 22;

/// Whether an entry clearing `bits` stays within a budget of `target` bits.
pub(crate) fn clears(bits: f64, target: f64) -> bool {
    bits >= target + ROUNDING_BITS
}

/// One level's code at its Johnson slack: what the error table reads.
#[derive(Clone, Copy)]
pub(crate) struct Code {
    /// `kappa`, the message variables after the level's folds.
    pub(crate) kappa: usize,
    /// The rate exponent `R`.
    pub(crate) log_inv_rate: usize,
    /// The numerator of the slack `eta = e / 2^22`; zero names the unique-decoding regime.
    pub(crate) e: u128,
}

impl Code {
    /// Whether the code is analysed in the unique-decoding regime rather than at a Johnson slack.
    pub(crate) fn unique(&self) -> bool {
        self.e == 0
    }

    fn block_len(&self) -> u128 {
        1 << (self.kappa + self.log_inv_rate)
    }

    /// The degree bound `d = 2^kappa - 1`.
    fn degree(&self) -> u128 {
        (1 << self.kappa) - 1
    }

    /// The largest `s` with `s / 2^40 <= sqrt(rho)`, `rho = d / n` (the Lean certificate's `s`).
    pub(crate) fn sqrt_rho(&self) -> u128 {
        (self.degree() * SQRT_DEN * SQRT_DEN / self.block_len()).isqrt()
    }

    /// `ceil((s / 2^40 + eta) n)`.
    fn threshold(&self, s: u128) -> u128 {
        ((s * SLACK_DEN + self.e * SQRT_DEN) * self.block_len()).div_ceil(SQRT_DEN * SLACK_DEN)
    }

    /// The agreement threshold `A`, `sqrt(rho)` rounded up (the Lean model's `thrHi`).
    fn agreement(&self) -> u128 {
        self.threshold(self.sqrt_rho() + 1)
    }

    /// `(A - 1) / n`, the most a word outside the list agrees with a member on, a fraction of the domain; in the
    /// unique-decoding regime `1 - floor((d_min - 1) / 2) / n`, the distance `d_min = n - d`.
    fn outside_agreement(&self) -> f64 {
        if self.unique() {
            let radius = (self.block_len() - self.degree() - 1) / 2;
            return 1.0 - radius as f64 / self.block_len() as f64;
        }
        (self.agreement() - 1) as f64 / self.block_len() as f64
    }

    /// `theta = max(ceil(sqrt(rho) / (2 eta)), 3)`, `sqrt(rho)` rounded up (the Lean model's `mHi`).
    pub(crate) fn theta(&self) -> u128 {
        ((self.sqrt_rho() + 1) * SLACK_DEN)
            .div_ceil(2 * self.e * SQRT_DEN)
            .max(3)
    }

    /// The Johnson list `L = floor(n (A - d) / (A^2 - n d))` of the interleaved code at the threshold `A` (the Lean
    /// model's `jl`).
    pub(crate) fn list(&self) -> f64 {
        if self.unique() {
            return 1.0;
        }
        let (n, degree, agreement) = (self.block_len(), self.degree(), self.agreement());
        (n * (agreement - degree) / (agreement * agreement - n * degree)) as f64
    }

    /// The MCA numerator `exc` (\[DKT26\] Thm 4.4, as ArkLib's `johnsonExceptionCount`) of a two-lane word. It is the
    /// Lean model's `excHi`, over its `muHi`, `hHi` and `thrLo`; infinite past `u128`, at slacks no table takes.
    fn mca_numerator(&self) -> f64 {
        if self.unique() {
            // The unique-decoding regime's correlated agreement: `n / q` (\[BCIKS20\] Thm 4.1).
            return self.block_len() as f64;
        }
        let (n, degree, s, theta) = (self.block_len(), self.degree(), self.sqrt_rho(), self.theta());
        let exc = || {
            let mu = ((2 * theta + 1).checked_mul(SQRT_DEN)?).div_ceil(2 * s) - 1;
            let h = (2 * theta + 1).checked_pow(2)?.checked_mul(n)?.div_ceil(12 * degree) - 1;
            let gap = self.threshold(s) - degree;
            let first = (2 * mu - 1)
                .checked_mul(h)?
                .checked_add((n - degree - 1).checked_mul(mu)?)?
                .checked_mul(gap)?;
            let second = (n - degree).checked_mul(
                h.checked_add(mu)?
                    .checked_add((4 * degree).checked_mul(mu.checked_mul(h)?)?)?,
            )?;
            Some(first.checked_add(second)? / gap)
        };
        exc().map_or(f64::INFINITY, |exc| exc as f64)
    }

    /// Bits a fold round's `alpha` clears, folding to at most `2^(fold - 1)` lanes: `(2 L + 2^(fold - 1) exc) / q`,
    /// a union over the lanes, as the Lean check states it. \[Jo26\] Thm 4.4 drops the factor: `fold = 1` takes it.
    pub(crate) fn fold_bits(&self, fold: usize) -> f64 {
        LOG_Q - (2.0 * self.list() + (fold as f64 - 1.0).exp2() * self.mca_numerator()).log2()
    }

    /// Bits the OOD point entering the level clears: `C(L, 2) mu / q <= L^2 mu / (2 q)`.
    pub(crate) fn ood_bits(&self, mu: usize) -> f64 {
        LOG_Q - (self.list().powi(2) / 2.0 * mu as f64).log2()
    }

    /// Bits `t` queries clear, the batching of `t + 2` claims over a list `next_list` (zero at the final level) in the
    /// same message: `((A - 1) / n)^t + (t + 1) next_list / q`.
    pub(crate) fn query_bits(&self, t: usize, next_list: f64) -> f64 {
        let queries = t as f64 * -self.outside_agreement().log2();
        if next_list == 0.0 {
            return queries;
        }
        let batching = LOG_Q - ((t + 1) as f64 * next_list).log2();
        let (low, high) = (queries.min(batching), queries.max(batching));
        low - (1.0 + (low - high).exp2()).log2()
    }
}

/// One level of a ladder and the parameters its analysis found.
pub(crate) struct Level {
    /// `k`, the fold rounds, the log of the lanes per Merkle leaf.
    pub(crate) fold: usize,
    /// `mu = kappa + k`, the variables of the committed multilinear.
    pub(crate) mu: usize,
    /// `t`, the least query count that clears the query message.
    pub(crate) queries: usize,
    pub(crate) code: Code,
}

/// The level ladder, `(log_inv_rate, kappa, fold)` per level: level 0 folds [`INITIAL_FOLDING_FACTOR`] lanes, every
/// later level `subsequent_fold` variables until at most [`RESIDUAL_MAX_LOG`] remain. The RS domain loses
/// `initial_reduction` bits after the initial fold, then [`RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR`] per later fold, so
/// a fold of `k` variables raises the inverse-rate logarithm by `k` minus that reduction.
pub(crate) fn derive_ladder(
    log_n: usize,
    log_inv_rate: usize,
    initial_reduction: usize,
    subsequent_fold: usize,
) -> Vec<(usize, usize, usize)> {
    let mut kappa = log_n - INITIAL_FOLDING_FACTOR;
    let mut ladder = vec![(log_inv_rate, kappa, INITIAL_FOLDING_FACTOR)];
    let mut reduction = initial_reduction;
    while kappa > RESIDUAL_MAX_LOG {
        let (rate, _, fold) = ladder[ladder.len() - 1];
        let next_fold = subsequent_fold.min(kappa);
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

/// The levels of `ladder` at the target `security_bits`, from the last level back: each with the fewest queries at
/// which its entries clear, at the largest slack at which its queries clear (`exc` and `L` fall as the slack grows),
/// or level 0 in the unique-decoding regime if `unique_level0`. Every level's queries are checked here, `query_bits`
/// the queries' budget after their grind, and the OOD point of every level at a slack; `checks` adds a level's own,
/// given its code, its fold count and whether it is level 0. `None` if a level clears at no count.
pub(crate) fn levels(
    ladder: &[(usize, usize, usize)],
    security_bits: f64,
    query_bits: f64,
    unique_level0: bool,
    checks: impl Fn(&Code, usize, bool) -> bool,
) -> Option<Vec<Level>> {
    let mut next_list = 0.0;
    let mut levels = Vec::new();
    for (i, &(log_inv_rate, kappa, fold)) in ladder.iter().enumerate().rev() {
        let unique = unique_level0 && i == 0;
        let configure = |queries: usize| {
            let at = |e| Code { kappa, log_inv_rate, e };
            let code = if unique {
                at(0)
            } else {
                at(last_slack(|e| clears(at(e).query_bits(queries, next_list), query_bits)))
            };
            let mu = kappa + fold;
            let clear = if unique {
                clears(code.query_bits(queries, next_list), query_bits)
            } else {
                code.e > 0 && clears(code.ood_bits(mu), security_bits)
            } && checks(&code, fold, i == 0);
            clear.then_some(Level {
                fold,
                mu,
                queries,
                code,
            })
        };
        let level = (1..=1 << (kappa + log_inv_rate)).find_map(configure)?;
        next_list = level.code.list();
        levels.push(level);
    }
    levels.reverse();
    Some(levels)
}

/// The value of the environment variable `name`, a natural number, `default` if it is unset: a report's knob.
pub(crate) fn env_usize(name: &str, default: usize) -> usize {
    std::env::var(name).map_or(default, |v| {
        v.parse::<usize>()
            .unwrap_or_else(|_| panic!("{name} must be a non-negative integer"))
    })
}
