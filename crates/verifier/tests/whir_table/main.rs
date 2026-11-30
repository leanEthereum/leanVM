//! `crates/verifier`'s WHIR parameters against the search they come from: `WHIR_QUERIES` and the ladder, the Lean
//! verifier's copies (`query_table`) and the Lean fold rounds' certificate (`fold_table`). The search steers in
//! floating point, so it runs only here: the provers and the verifiers read the table.

mod affine_mca;
mod fold_table;
mod query_table;
mod search;

use verifier::{MAX_LOG_INV_RATE, MAX_STACKED_LOG, MIN_LOG_INV_RATE, MIN_STACKED_LOG};

/// Every admitted `(rate, stack size)`, rate first.
fn shapes() -> impl Iterator<Item = (usize, usize)> {
    (MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE)
        .flat_map(|rate| (MIN_STACKED_LOG..=MAX_STACKED_LOG).map(move |log_n| (rate, log_n)))
}

/// The path of a file under `formal/`.
fn formal(path: &str) -> String {
    format!("{}/../../formal/{path}", env!("CARGO_MANIFEST_DIR"))
}

/// A file under `formal/`.
fn read_formal(path: &str) -> String {
    let path = formal(path);
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {path}: {e}"))
}
