// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
// CREDIT: https://github.com/bcc-research/bolt-rs (`whir_recursive.rs`), MIT.
// Copyright (c) 2026 Bain Capital Crypto, LP and Ron Rothblum
// Modifications copyright 2026 Succinct Labs, Benedikt Bunz, William Wang
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The WHIR parameter search: the round-by-round soundness analysis of the WHIR opening (the PCS annex, Theorem
//! `thm:rbr`), whose query counts `verifier`'s table records. Its bounds are the Lean check's
//! (`formal/Proofs/lean_vm/LeanVM/Protocol/Whir/Params/Deployed.lean`), in natural numbers, over the same level
//! certificates (`Cert.lean`): each level it derives comes with the certificate (`print_whir_cert_table`) that passes
//! that check. The levels' codes and the search are `whir_code`'s. Per verifier message:
//!
//! - the OOD point entering level `i`, level 0's right after the root: `C(L_i, 2) mu_i / q`, at most `L_i^2 mu_i /
//!   (2 q)`;
//! - a message outside the PCS: `2^OUTER_ERROR_LOG / q`, with no list factor, as the root's OOD sample binds the
//!   commitment to one polynomial;
//! - level 0's ring-switching map and batching `lambda` over the stacked claims, the OOD claim last, one message:
//!   `(MAX_STACKED_CLAIMS - 1 + RING_SWITCH_ERROR_NUMERATOR) L_0 / q`, with `L_0` at most [`MAX_LEVEL0_LIST`];
//! - each fold round's `alpha` at level `i`: `(2 L_i + 2^(k_i - 1) exc_i) / q`, `2^(k_i - 1)` the lanes a round folds
//!   to at most;
//! - level `i`'s queries, with level `i + 1`'s batching `lambda` in the same message: `((A_i - 1) / n_i)^t_i +
//!   (t_i + 1) L_(i+1) / q`, after [`QUERY_GRINDING_BITS`]; at the final level, whose rows are checked against the final
//!   polynomial, `((A_i - 1) / n_i)^t_i`;
//! - each tail sumcheck round: `2 / q`.
//!
//! Round-by-round soundness means every entry individually clears [`verifier::SECURITY_BITS`]: the Fiat-Shamir error
//! per random-oracle query is the maximum of the entries, not their sum. The search compares the negative `log2` of
//! the entries in floating point, each with [`ROUNDING_BITS`] to spare. Each level, from the last back, takes the
//! fewest queries at which its entries clear, at the largest slack its queries allow.

use crate::whir_code::{self, Code, LOG_Q, Level, ROUNDING_BITS, clears, env_usize};
use verifier::{
    MAX_STACKED_CLAIMS, MAX_STACKED_LOG, QUERY_GRINDING_BITS, RS_DOMAIN_INITIAL_REDUCTION_FACTOR,
    SUBSEQUENT_FOLDING_FACTOR,
};

const SECURITY_BITS: f64 = verifier::SECURITY_BITS as f64;

/// What a query message must clear on its own, the grind paying the rest.
const QUERY_BITS: f64 = SECURITY_BITS - QUERY_GRINDING_BITS as f64;

/// The ring-switching map misses a nonzero error with probability at most this many over `|E|`, one per stage of its
/// two.
const RING_SWITCH_ERROR_NUMERATOR: f64 = 2.0;

/// `log2` of a bound on the numerator of a verifier message outside the PCS: the bus fingerprint's `2^(mu + 2)`, `mu`
/// at most the stack's log.
const OUTER_ERROR_LOG: f64 = MAX_STACKED_LOG as f64 + 2.0;

/// The level-0 message of the ring-switching map and the stacked batching `lambda`.
const LEVEL0_BATCH_NUMERATOR: f64 = (MAX_STACKED_CLAIMS - 1) as f64 + RING_SWITCH_ERROR_NUMERATOR;

/// The longest list level 0 may have, as the Lean check bounds it.
const MAX_LEVEL0_LIST: f64 = 4096.0;

// Each tail sumcheck round: a degree-2 polynomial.
const _: () = assert!(LOG_Q - 1.0 >= SECURITY_BITS);

// Every message outside the PCS.
const _: () = assert!(LOG_Q - OUTER_ERROR_LOG >= SECURITY_BITS + ROUNDING_BITS);

/// Bits level 0's batching of the stacked claims clears: `LEVEL0_BATCH_NUMERATOR` over `q` per list member.
fn batching_bits(code: &Code) -> f64 {
    LOG_Q - (LEVEL0_BATCH_NUMERATOR * code.list()).log2()
}

/// The levels of a `2^log_n`-word stack at level-0 rate `2^-log_inv_rate`: from the last level back, each level with
/// the fewest queries at which its entries clear.
pub(crate) fn levels(log_n: usize, log_inv_rate: usize) -> Vec<Level> {
    let ladder = whir_code::derive_ladder(
        log_n,
        log_inv_rate,
        RS_DOMAIN_INITIAL_REDUCTION_FACTOR,
        SUBSEQUENT_FOLDING_FACTOR,
    );
    whir_code::levels(
        &ladder,
        SECURITY_BITS,
        QUERY_BITS,
        false,
        |code: &Code, fold, level0| {
            clears(code.fold_bits(fold), SECURITY_BITS)
                && (!level0 || (code.list() <= MAX_LEVEL0_LIST && clears(batching_bits(code), SECURITY_BITS)))
        },
    )
    .unwrap_or_else(|| panic!("rate {log_inv_rate}, log_n {log_n}: no config clears {SECURITY_BITS} bits"))
}

/// One shape's levels and the bits each entry clears, from `WHIR_NUM_VARS` (default 22) and `WHIR_LOG_INV_RATE`
/// (default 2):
/// `cargo test --release -p verifier --test whir_table print_whir_query_counts -- --ignored --nocapture`
#[test]
#[ignore = "manual parameter report; configure it through environment variables"]
fn print_whir_query_counts() {
    let (log_inv_rate, num_vars) = (env_usize("WHIR_LOG_INV_RATE", 2), env_usize("WHIR_NUM_VARS", 22));
    println!("num_vars={num_vars}, rate=1/{}", 1usize << log_inv_rate);
    let levels = levels(num_vars, log_inv_rate);
    for (i, lv) in levels.iter().enumerate() {
        let next_list = levels.get(i + 1).map_or(0.0, |next| next.code.list());
        let mut entry = format!("ood {:.2}", lv.code.ood_bits(lv.mu));
        if i == 0 {
            entry += &format!(", batching {:.2}", batching_bits(&lv.code));
        }
        println!(
            "L{i}: rate=1/{}, queries={}, theta={}, e={}, list={:.1}, fold {:.4}, {entry}, queries {:.4} + {QUERY_GRINDING_BITS}",
            1usize << lv.code.log_inv_rate,
            lv.queries,
            lv.code.theta(),
            lv.code.e,
            lv.code.list(),
            lv.code.fold_bits(lv.fold),
            lv.code.query_bits(lv.queries, next_list),
        );
    }
}
