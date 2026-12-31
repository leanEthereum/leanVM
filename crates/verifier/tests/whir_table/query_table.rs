//! Pins both verifiers' `WHIR_QUERIES`, the Rust one's and the Lean one's (`formal/Spec/Verifier/Parameters.lean`),
//! and the Lean check's level certificates (`certTable`), against the search, and the Lean verifier's constants
//! against the Rust one's.

use crate::formal_source::{lean_value, read_formal};
use crate::search;
use crate::shapes;
use crate::whir_code::Level;
use verifier::{MAX_LOG_INV_RATE, MAX_STACKED_LOG, MIN_LOG_INV_RATE, MIN_STACKED_LOG};

const LEAN_VERIFIER: &str = "Spec/Verifier/Parameters.lean";

const LEAN_ISA: &str = "Spec/LeanIsa.lean";

const LEAN_CERTIFICATES: &str = "Proofs/lean_vm/LeanVM/Protocol/Whir/Params/Deployed.lean";

/// A table of `entry(rate, log_n)`, per rate, per stack size in the window, each a list `[x, …]`.
fn table<T: ToString>(entry: impl Fn(usize, usize) -> Vec<T>) -> Vec<Vec<String>> {
    (MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE)
        .map(|rate| {
            (MIN_STACKED_LOG..=MAX_STACKED_LOG)
                .map(|log_n| {
                    let items: Vec<String> = entry(rate, log_n).iter().map(T::to_string).collect();
                    format!("[{}]", items.join(", "))
                })
                .collect()
        })
        .collect()
}

/// A literal, as `lean_value` reads it: without whitespace.
fn compact(literal: &str) -> String {
    literal.chars().filter(|c| !c.is_whitespace()).collect()
}

/// The table as a Lean literal: `[[[x, …], …], …]`.
fn lean_literal(rows: &[Vec<String>]) -> String {
    let rows: Vec<String> = rows.iter().map(|row| format!("[{}]", row.join(", "))).collect();
    format!("[{}]", rows.join(", "))
}

/// The search's query counts.
fn search_queries(rate: usize, log_n: usize) -> Vec<usize> {
    search::levels(log_n, rate).iter().map(|lv| lv.queries).collect()
}

/// The search's level certificates as the Lean check reads them: `(κ, R, e, s)`, the slack `e / 2^22` and the
/// bracket `s / 2^40 <= sqrt(rho) <= (s + 1) / 2^40`.
fn search_certificates(rate: usize, log_n: usize) -> Vec<String> {
    let certificate = |lv: &Level| {
        let code = lv.code;
        format!(
            "({}, {}, {}, {})",
            code.kappa,
            code.log_inv_rate,
            code.e,
            code.sqrt_rho()
        )
    };
    search::levels(log_n, rate).iter().map(certificate).collect()
}

#[test]
fn lean_query_table_matches_rust() {
    let lean = lean_value(
        &read_formal(LEAN_VERIFIER),
        "def queryTable : List (List (List Nat)) :=",
    );
    let rust = lean_literal(&table(|rate, log_n| {
        verifier::whir_queries(log_n, rate).unwrap().to_vec()
    }));
    assert_eq!(
        lean,
        compact(&rust),
        "the Lean verifier's queryTable differs from crates/verifier's WHIR_QUERIES: regenerate both with print_whir_query_table"
    );
}

#[test]
fn whir_query_table_matches_the_search() {
    for (rate, log_n) in shapes() {
        let levels = search::levels(log_n, rate);
        let column = |f: fn(&Level) -> usize| levels.iter().map(f).collect::<Vec<_>>();
        assert_eq!(
            verifier::whir_queries(log_n, rate),
            Some(&column(|lv| lv.queries)[..]),
            "rate {rate}, log_n {log_n}: crates/verifier's WHIR_QUERIES is stale, regenerate it with print_whir_query_table"
        );
        let table = verifier::derive_config(log_n, rate).unwrap();
        assert_eq!(
            (table.folds, table.log_inv_rates),
            (column(|lv| lv.fold), column(|lv| lv.code.log_inv_rate)),
            "rate {rate}, log_n {log_n}: crates/verifier's ladder differs from the search's"
        );
    }
}

/// Regenerates the literals the pins above check: the rows go over `WHIR_QUERIES` in `crates/verifier/src/whir.rs`,
/// the last line over `queryTable` in `formal/Spec/Verifier/Parameters.lean`.
/// `cargo test --release -p verifier --test whir_table print_whir_query_table -- --ignored --nocapture`
#[test]
#[ignore = "manual table regeneration"]
fn print_whir_query_table() {
    let rows = table(search_queries);
    for row in &rows {
        let row: Vec<String> = row.iter().map(|entry| format!("&{}", compact(entry))).collect();
        println!("    [{}],", row.join(", "));
    }
    println!("{}", compact(&lean_literal(&rows)));
}

#[test]
fn lean_cert_table_matches_the_search() {
    let lean = lean_value(
        &read_formal(LEAN_CERTIFICATES),
        "def certTable : List (List (List (ℕ × ℕ × ℕ × ℕ))) :=",
    );
    assert_eq!(
        lean,
        compact(&lean_literal(&table(search_certificates))),
        "the Lean check's certTable differs from the search's certificates: regenerate it with print_whir_cert_table"
    );
}

/// Regenerates `certTable` in `formal/Proofs/lean_vm/LeanVM/Protocol/Whir/Params/Deployed.lean`, which
/// `shapeOK_all` checks, one shape a line:
/// `cargo test --release -p verifier --test whir_table print_whir_cert_table -- --ignored --nocapture`
#[test]
#[ignore = "manual table regeneration"]
fn print_whir_cert_table() {
    let rows: Vec<String> = table(search_certificates)
        .iter()
        .zip(MIN_LOG_INV_RATE..)
        .map(|(row, rate)| format!("  -- rate exponent {rate}\n  [{}]", row.join(",\n   ")))
        .collect();
    println!(
        "def certTable : List (List (List (ℕ × ℕ × ℕ × ℕ))) :=\n  [\n{}]",
        rows.join(",\n")
    );
}

/// The Lean verifier's stack window, size caps, security target, query grind and claim cap are the Rust one's, which
/// the prover and the search read. A verifier asking for fewer bits than the prover grinds still accepts every honest
/// proof, so only this catches a drift below the target.
#[test]
fn lean_constants_match_rust() {
    for (file, name, value) in [
        (LEAN_VERIFIER, "minLogStack", MIN_STACKED_LOG),
        (LEAN_VERIFIER, "maxLogStack", MAX_STACKED_LOG),
        (LEAN_VERIFIER, "securityBits", verifier::SECURITY_BITS as usize),
        (
            LEAN_VERIFIER,
            "queryGrindingBits",
            verifier::QUERY_GRINDING_BITS as usize,
        ),
        (LEAN_VERIFIER, "maxStackedClaims", verifier::MAX_STACKED_CLAIMS),
        (LEAN_ISA, "maxLogMem", verifier::MAX_LOG_MEMORY),
        (LEAN_ISA, "maxLogRows", verifier::MAX_TABLE_LOG),
        (LEAN_ISA, "maxLogBytecode", verifier::MAX_LOG_BYTECODE),
    ] {
        assert!(
            read_formal(file).contains(&format!("def {name} : Nat := {value}\n")),
            "set {name} in formal/{file} to {value}"
        );
    }
}
