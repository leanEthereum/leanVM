// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
// CREDIT: https://github.com/bcc-research/bolt-rs (`whir_recursive.rs`), MIT.
// Copyright (c) 2026 Bain Capital Crypto, LP and Ron Rothblum
// Modifications copyright 2026 Succinct Labs, Benedikt Bunz, William Wang
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The WHIR parameter search of leanPCS: the round-by-round soundness analysis of leanVM's WHIR opening (the PCS
//! annex, Theorem `thm:rbr`) at leanPCS's target, whose query counts `WHIR_QUERIES` records, and whose fold grinds
//! `WHIR_FOLD_GRINDING`.
//!
//! The levels' codes and the search are leanVM's (`whir_code`, in `crates/verifier/tests/support/whir_code.rs`); level
//! `i` folds `ell_i` variables and has `omega_i` queries. Level 0 sits in the unique-decoding regime: its radius is
//! `floor((d_min - 1) / 2) / n_0` for the distance `d_min = n_0 - 2^kappa_0 + 1` (`1/4` at rate `1/2`), its list one
//! codeword and its correlated-agreement error `n_0 / q` (\[BCIKS20\] Thm 4.1, which extends to the interleaved code
//! and is mutual, as WHIR needs). So the root binds one codeword: no out-of-domain sample follows it, and the claim is
//! opened alone, with no batching. Per verifier message:
//!
//! - the OOD point entering level `i >= 1`: `C(L_i, 2) mu_i / q`, at most `L_i^2 mu_i / (2 q)`;
//! - each fold round's `alpha` at level `i`: `(2 L_i + exc_i) / q`, after the level's fold grind (level 0:
//!   `(2 + n_0) / q`);
//! - level `i`'s queries, with level `i + 1`'s batching `lambda` in the same message:
//!   `((A_i - 1) / n_i)^omega_i + (omega_i + 1) L_(i+1) / q` (level 0: `(1 - floor((d_min - 1) / 2) / n_0)^omega_0`
//!   for the first term), after the query grind; at the final level, whose rows are checked against the final
//!   polynomial, `((A_i - 1) / n_i)^omega_i`;
//! - each tail sumcheck round: `2 / q`.
//!
//! Round-by-round soundness means every entry individually clears [`lean_pcs::SECURITY_BITS`], a ground
//! message with its grind: the Fiat-Shamir error per random-oracle query is the maximum of the entries, not their
//! sum. The search compares the negative `log2` of the entries in floating point.
//!
//! The queries grind [`QUERY_GRINDING_BITS`]. A level's fold rounds grind the fewest bits that clear the target, at
//! most [`MAX_FOLD_GRINDING_BITS`]: a level takes the largest slack that its queries allow, which has the least grind,
//! and the fewest queries at which that grind is within the cap.

use crate::whir_code::{self, Code, Level, ROUNDING_BITS, env_usize};
use lean_pcs::{INITIAL_REDUCTION, LOG_INV_RATE, SUBSEQUENT_FOLD};
use verifier::QUERY_GRINDING_BITS;

const SECURITY_BITS: f64 = lean_pcs::SECURITY_BITS as f64;

/// What a query message must clear on its own, the grind paying the rest.
const QUERY_BITS: f64 = SECURITY_BITS - QUERY_GRINDING_BITS as f64;

/// The most grinding bits before a fold round's `alpha`.
const MAX_FOLD_GRINDING_BITS: u32 = 16;

// The prover's tries (`fiat_shamir_prover::GRIND_TRIES`) are sized for the queries' grind: no fold grinds more.
const _: () = assert!(MAX_FOLD_GRINDING_BITS <= QUERY_GRINDING_BITS);

// Each tail sumcheck round: a degree-2 polynomial.
const _: () = assert!(whir_code::LOG_Q - 1.0 >= SECURITY_BITS);

/// One level of the ladder, with the grind of its fold rounds.
pub(crate) struct WhirLevelConfig {
    pub(crate) level: Level,
    /// The bits of the proof of work before each of its fold challenges.
    pub(crate) fold_grinding_bits: u32,
}

/// The least grind after which a fold round's `alpha` clears the target: a round folds one variable, `(2 L + exc) / q`.
fn fold_grinding_bits(code: &Code) -> u32 {
    (SECURITY_BITS + ROUNDING_BITS - code.fold_bits(1)).ceil().max(0.0) as u32
}

/// The production levels of a shape in the window: from the last level back, each level with the fewest queries at
/// which its entries clear.
pub(crate) fn levels(log_n: usize) -> Vec<WhirLevelConfig> {
    let ladder = whir_code::derive_ladder(log_n, LOG_INV_RATE, INITIAL_REDUCTION, SUBSEQUENT_FOLD);
    let levels = whir_code::levels(&ladder, SECURITY_BITS, QUERY_BITS, true, |code: &Code, _, _| {
        fold_grinding_bits(code) <= MAX_FOLD_GRINDING_BITS
    })
    .unwrap_or_else(|| panic!("log_n {log_n}: no config clears {SECURITY_BITS} bits"));
    levels
        .into_iter()
        .map(|level| WhirLevelConfig {
            fold_grinding_bits: fold_grinding_bits(&level.code),
            level,
        })
        .collect()
}

/// Prints each level's query count and its fold, OOD and query bounds in bits, from `WHIR_NUM_VARS` (default 22):
/// `cargo test --release -p lean_pcs --test whir_table print_whir_query_counts -- --ignored --nocapture`
#[test]
#[ignore = "manual parameter report; configure it through environment variables"]
fn print_whir_query_counts() {
    let num_vars = env_usize("WHIR_NUM_VARS", 22);
    println!("num_vars={num_vars}");
    let levels = levels(num_vars);
    for (i, lv) in levels.iter().enumerate() {
        let (level, code) = (&lv.level, &lv.level.code);
        let next_list = levels.get(i + 1).map_or(0.0, |next| next.level.code.list());
        // Level 0 is in the unique-decoding regime: no slack, no theta, no out-of-domain sample.
        let regime = if code.unique() {
            "unique decoding".to_string()
        } else {
            format!(
                "theta={}, e={}, ood {:.2}",
                code.theta(),
                code.e,
                code.ood_bits(level.mu)
            )
        };
        println!(
            "L{i}: rate=1/{}, queries={}, {regime}, list={:.1}, fold {:.4} + {}, query_bits {:.4} + {}",
            1usize << code.log_inv_rate,
            level.queries,
            code.list(),
            code.fold_bits(1),
            lv.fold_grinding_bits,
            code.query_bits(level.queries, next_list),
            QUERY_GRINDING_BITS,
        );
    }
}
