//! `crates/verifier`'s WHIR parameters against the search they come from: `WHIR_QUERIES` and the ladder, and the Lean
//! verifier's copies (`query_table`). The search steers in floating point, so it runs only here: the provers and the
//! verifiers read the table.

mod query_table;
mod search;

use verifier::{MAX_LOG_INV_RATE, MAX_STACKED_LOG, MIN_LOG_INV_RATE, MIN_STACKED_LOG};

/// Every admitted `(rate, stack size)`, rate first.
fn shapes() -> impl Iterator<Item = (usize, usize)> {
    (MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE)
        .flat_map(|rate| (MIN_STACKED_LOG..=MAX_STACKED_LOG).map(move |log_n| (rate, log_n)))
}

/// A file under `formal/`.
fn read_formal(path: &str) -> String {
    let path = format!("{}/../../formal/{path}", env!("CARGO_MANIFEST_DIR"));
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {path}: {e}"))
}
