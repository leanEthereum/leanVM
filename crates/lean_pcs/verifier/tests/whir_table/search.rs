// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
// CREDIT: https://github.com/bcc-research/bolt-rs (`whir_recursive.rs`), MIT.
// Copyright (c) 2026 Bain Capital Crypto, LP and Ron Rothblum
// Modifications copyright 2026 Succinct Labs, Benedikt Bunz, William Wang
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The WHIR parameter search of leanPCS: `verifier`'s search (the round-by-round soundness analysis of the PCS annex,
//! Theorem `thm:rbr`) on the levels of the opening of ZOOK Construction 11.1, whose query counts `WHIR_QUERIES`
//! records, and whose grinds `WHIR_EXTRA_GRINDING`.
//!
//! Level `i` commits to an interleaved Reed-Solomon code of block length `n_i` whose lanes have `D_i` cells (main, aux,
//! mask and seed cells), folds `ell_i` variables and has `omega_i` queries. `mu_i` is the number of coordinates of the
//! OOD point that enters it. Its analysis sits at the Johnson radius minus a slack
//! `eta_i`: with the reduced rate `rho_i = (D_i - 1) / n_i`, the radius is `gamma_i = 1 - sqrt(rho_i) - eta_i`, the
//! list `L_i = 1 / (2 eta_i sqrt(rho_i))` (Johnson bound) and the MCA error `a_i / q` (\[BCHKS25\] Thm 4.6, parameter
//! `theta_i = max(ceil(sqrt(rho_i) / eta_i), 3)`). Per verifier message, with `q = |E| = 2^192`:
//!
//! - the OOD point and pad weights entering level `i`: `C(L_i, 2) (mu_i + 1) / q`, at most `L_i^2 (mu_i + 1) / (2 q)`,
//!   the `+ 1` for the pad weights (ZOOK Lemma 9.4 and Theorem 9.8). Level 0 has the commitment's two points
//!   and no pad, and its error `C(L_0, 2) (mu_0 / q)^2` is below this entry;
//! - level `i`'s batching `epsilon` of its mask sum and claims: `3 L_0 / q` at level 0, over the evaluation and the
//!   two OOD claims, and `L_i / q` after it (ZOOK Theorem 6.3);
//! - each fold round's `alpha` at level `i`: `(2 L_i + a_i) / q`, after the shape's `grinding_bits`;
//! - level `i`'s queries, with level `i + 1`'s batching `lambda` in the same message:
//!   `(1 - gamma_i)^omega_i + (omega_i + 1) L_(i+1) / q`, after `grinding_bits`; at the final level, whose rows are
//!   checked against the disclosed answer, `(1 - gamma_i)^omega_i`;
//! - the final level's `gamma_star`, which combines the folded lane with the mask lane: `(L_i + a_i) / q` (ZOOK Lemma
//!   7.4), below a fold round's, after `grinding_bits`;
//! - each tail sumcheck round: `2 / q`.
//!
//! Round-by-round soundness means every entry individually clears [`lean_pcs_verifier::SECURITY_BITS`], a ground
//! message with its grind: the Fiat-Shamir error per random-oracle query is the maximum of the entries, not their
//! sum. The search compares the negative `log2` of the entries in floating point. The queries set the seed cells, so
//! the lane lengths: the search raises the counts until no level needs more, from those of the Johnson radius at the
//! level's rate exponent, `ceil(2 ground_bits / nu_i)`, which no slack goes below.
//!
//! A shape grinds [`GRINDING_BITS`] where this search reaches the target with them. Elsewhere it takes the first
//! `grinding_bits` above them at which the search does, then each bit fewer at which the search reaches the target from
//! the counts found: a longer lane lowers the error of its fold rounds.

use lean_pcs_verifier::{GRINDING_BITS, Level, MAX_VARIABLES, ladder_with_queries};

const SECURITY_BITS: f64 = lean_pcs_verifier::SECURITY_BITS as f64;

/// What a message of `level` ground by its `grinding_bits` must clear on its own, the grind paying the rest.
fn ground_bits(level: &Level) -> f64 {
    SECURITY_BITS - level.grinding_bits as f64
}

/// `log2 |E|`.
const LOG_Q: f64 = 192.0;

/// The numerator of level 0's batching error `3 L_0 / q`, over the evaluation and the two OOD claims.
const LEVEL0_BATCH_NUMERATOR: f64 = 3.0;

/// The margin in bits that [`clears`] adds to a budget.
const ROUNDING_BITS: f64 = 1e-9;

/// The largest MCA parameter `theta` that the search tries.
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
    log_block_len: usize,
    degree: usize,
    eta: f64,
}

impl Code {
    fn block_len(&self) -> f64 {
        (self.log_block_len as f64).exp2()
    }

    /// `rho = (D - 1) / n`: \[BCHKS25\] bound the degree, `D - 1`, not the dimension.
    fn rho(&self) -> f64 {
        self.degree as f64 / self.block_len()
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

    /// Bits the OOD point and pad weights entering the level clear: `C(L, 2) (mu + 1) / q <= L^2 (mu + 1) / (2 q)`.
    fn ood_bits(&self, mu: usize) -> f64 {
        LOG_Q - (self.list().powi(2) / 2.0 * (mu + 1) as f64).log2()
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
    /// The level's folds, rate, lanes and grinds, the lanes for `level.queries` queries.
    pub(crate) level: Level,
    code: Code,
    /// Variables of the committed message, the log of its length rounded up.
    mu: usize,
    /// Query count `t`, the larger of `level.queries` and the least that clears the query message.
    queries: usize,
}

/// The slack `eta = sqrt(rho) / m`, rounded up if necessary to keep `theta <= m`.
fn eta_for_theta(level: &Level, m: usize) -> Code {
    let mut code = Code {
        log_block_len: level.log_domain(),
        degree: level.lane_len() - 1,
        eta: 0.0,
    };
    code.eta = code.rho().sqrt() / m as f64;
    // The division may land just below the boundary.
    while code.theta() > m {
        code.eta = f64::from_bits(code.eta.to_bits() + 1);
    }
    code
}

/// The least slack above `sqrt(rho) / 3` whose list clears the OOD point and the batching `epsilon`, or `None` if
/// `sqrt(rho) / 3` clears them. There `theta` stays 3, and as the slack grows the list shrinks and the queries grow.
fn slack_for_list(level: &Level, mu: usize, batch_numerator: f64) -> Option<Code> {
    let mut code = eta_for_theta(level, 3);
    let clears_list = |code: &Code| {
        clears(code.ood_bits(mu), SECURITY_BITS) && clears(code.list_bits(batch_numerator), SECURITY_BITS)
    };
    if clears_list(&code) {
        return None;
    }
    // `L = 1 / (2 eta sqrt(rho))` is at most `budget / batch_numerator` and `sqrt(2 budget / (mu + 1))`.
    let budget = (LOG_Q - SECURITY_BITS).exp2();
    let list = (budget / batch_numerator).min((2.0 * budget / (mu + 1) as f64).sqrt());
    code.eta = 1.0 / (2.0 * list * code.rho().sqrt());
    // The margin of `clears`.
    while !clears_list(&code) {
        code.eta *= 1.0 + 1e-10;
    }
    Some(code)
}

/// The slack with the fewest queries before the next level's batching joins the query message, ties to the smallest
/// `theta`, among those whose level-local entries (the fold rounds, the OOD point and the batching `epsilon`) clear
/// their targets: `sqrt(rho) / m` for each `m >= 3`, and [`slack_for_list`].
fn search_level(level: &Level, mu: usize, level0: bool) -> Option<(Code, usize)> {
    let mut best: Option<(Code, usize)> = None;
    let batch_numerator = if level0 { LEVEL0_BATCH_NUMERATOR } else { 1.0 };
    let grid = (3..=MAX_THETA).map(|m| eta_for_theta(level, m));
    // `a` and `L` grow with `theta`: once the fold rounds fail, every larger parameter does.
    let grid = grid.take_while(|code| code.gamma() <= 0.0 || clears(code.fold_bits(), ground_bits(level)));
    for code in grid.chain(slack_for_list(level, mu, batch_numerator)) {
        if code.gamma() <= 0.0 || !clears(code.fold_bits(), ground_bits(level)) {
            continue;
        }
        let queries = (ground_bits(level) / -(1.0 - code.gamma()).log2()).ceil() as usize;
        let local = clears(code.ood_bits(mu), SECURITY_BITS) && clears(code.list_bits(batch_numerator), SECURITY_BITS);
        if local && queries as f64 <= code.block_len() && best.is_none_or(|(_, q)| queries < q) {
            best = Some((code, queries));
        }
    }
    best
}

/// The configurations of the levels of `ladder` over `2^log_n` words, the counts at least those of `ladder` and raised
/// for the next level's batching. `None` when the search of a level fails or a count passes its block length.
fn derive(log_n: usize, ladder: &[Level]) -> Option<Vec<WhirLevelConfig>> {
    let mut levels = ladder
        .iter()
        .enumerate()
        .map(|(i, &level)| {
            // The OOD point covers the words at level 0, and the folded lane of the level before, without the pad,
            // after.
            let mu = if i == 0 { log_n } else { ladder[i - 1].log_lane_len() };
            let (code, queries) = search_level(&level, mu, i == 0)?;
            Some(WhirLevelConfig {
                level,
                code,
                mu,
                queries: queries.max(level.queries),
            })
        })
        .collect::<Option<Vec<_>>>()?;
    // A level's queries share their message with the next level's batching, over the next level's list.
    for i in 0..levels.len() {
        let next_list = levels.get(i + 1).map_or(0.0, |next| next.code.list());
        let lv = &mut levels[i];
        while !clears(lv.code.query_bits(lv.queries, next_list), ground_bits(&lv.level)) {
            lv.queries += 1;
            if lv.queries as f64 > lv.code.block_len() {
                return None;
            }
        }
    }
    Some(levels)
}

/// The levels of a shape at proofs of work of `grinding_bits`: raises the counts from `queries` until no level needs
/// more. `None` when the analysis does not reach the target at one of these counts.
fn levels_from(
    log_n: usize,
    log_inv_rate: usize,
    grinding_bits: u32,
    mut queries: Vec<usize>,
) -> Option<Vec<WhirLevelConfig>> {
    loop {
        let levels = derive(
            log_n,
            &ladder_with_queries(log_n, log_inv_rate, &queries, grinding_bits),
        )?;
        if levels.iter().all(|lv| lv.queries == lv.level.queries) {
            return Some(levels);
        }
        queries = levels.iter().map(|lv| lv.queries).collect();
    }
}

/// The production levels of a shape in the window. From the counts of the Johnson radius, the first proofs of work
/// from [`GRINDING_BITS`] up that reach the target, then each bit fewer that reaches it from the counts found.
pub(crate) fn levels(log_n: usize, log_inv_rate: usize) -> Vec<WhirLevelConfig> {
    let johnson = |grinding_bits| {
        let shape = ladder_with_queries(log_n, log_inv_rate, &[0; MAX_VARIABLES], grinding_bits);
        let count = |level: &Level| (2.0 * ground_bits(level) / level.log_inv_rate as f64).ceil() as usize;
        shape.iter().map(count).collect()
    };
    let mut levels = (GRINDING_BITS..u64::BITS)
        .find_map(|grinding_bits| levels_from(log_n, log_inv_rate, grinding_bits, johnson(grinding_bits)))
        .unwrap_or_else(|| panic!("rate {log_inv_rate}, log_n {log_n}: no grind clears {SECURITY_BITS} bits"));
    while levels[0].level.grinding_bits > GRINDING_BITS {
        let counts = levels.iter().map(|lv| lv.level.queries).collect();
        let Some(fewer) = levels_from(log_n, log_inv_rate, levels[0].level.grinding_bits - 1, counts) else {
            break;
        };
        levels = fewer;
    }
    levels
}

/// Prints each level's query count and its fold, OOD, batching and query bounds in bits, from `WHIR_NUM_VARS` (default
/// 22) and `WHIR_LOG_INV_RATE` (default 2):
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
    let (log_inv_rate, num_vars) = (env_usize("WHIR_LOG_INV_RATE", 2), env_usize("WHIR_NUM_VARS", 22));
    println!("num_vars={num_vars}, rate=1/{}", 1usize << log_inv_rate);
    let levels = levels(num_vars, log_inv_rate);
    for (i, lv) in levels.iter().enumerate() {
        let next_list = levels.get(i + 1).map_or(0.0, |next| next.code.list());
        let batching = lv.code.list_bits(if i == 0 { LEVEL0_BATCH_NUMERATOR } else { 1.0 });
        let entry = format!("ood {:.2}, batching {batching:.2}", lv.code.ood_bits(lv.mu));
        println!(
            "L{i}: rate=1/{}, queries={}, theta={}, eta={:.6e}, list={:.1}, fold {:.4} + {}, {entry}, query_bits {:.4} + {}",
            1usize << lv.level.log_inv_rate,
            lv.queries,
            lv.code.theta(),
            lv.code.eta,
            lv.code.list(),
            lv.code.fold_bits(),
            lv.level.grinding_bits,
            lv.code.query_bits(lv.queries, next_list),
            lv.level.grinding_bits,
        );
    }
}
