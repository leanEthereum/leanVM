//! `crates/verifier`'s WHIR parameters against the search they come from: `WHIR_QUERIES` and the ladder, and the Lean
//! verifier's copies (`query_table`). The search steers in floating point, so it runs only here: the prover and the
//! verifiers read the table.

#[path = "../support/formal_source.rs"]
mod formal_source;
mod query_table;
mod search;
#[path = "../support/whir_code.rs"]
mod whir_code;

use verifier::{MAX_LOG_INV_RATE, MAX_STACKED_LOG, MIN_LOG_INV_RATE, MIN_STACKED_LOG};

/// Every admitted `(rate, stack size)`, rate first.
fn shapes() -> impl Iterator<Item = (usize, usize)> {
    (MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE)
        .flat_map(|rate| (MIN_STACKED_LOG..=MAX_STACKED_LOG).map(move |log_n| (rate, log_n)))
}
