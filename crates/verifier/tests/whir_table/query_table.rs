//! Pins both verifiers' `WHIR_QUERIES`, the Rust one's and the Lean one's (`formal/pcs/Pcs/Statement/Parameters.lean`),
//! against the search, and the Lean verifier's constants against the Rust one's.

use crate::search::{self, WhirLevelConfig};
use crate::{read_formal, shapes};
use verifier::{
    MAX_HEIGHT, MAX_LEAF_WORDS, MAX_LOG_INV_RATE, MAX_PHASES, MAX_QUERIES, MAX_STACKED_LOG, MIN_LOG_INV_RATE,
    MIN_STACKED_LOG,
};

const LEAN_VERIFIER: &str = "pcs/Pcs/Statement/Parameters.lean";
const LEAN_GRINDING: &str = "common/Common/Statement/Grinding.lean";

/// A table's entries, per rate, per stack size in the window, each a list `[q,…]`.
fn entries(queries: impl Fn(usize, usize) -> Vec<usize>) -> Vec<Vec<String>> {
    (MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE)
        .map(|rate| {
            (MIN_STACKED_LOG..=MAX_STACKED_LOG)
                .map(|log_n| {
                    let counts: Vec<String> = queries(rate, log_n).iter().map(usize::to_string).collect();
                    format!("[{}]", counts.join(","))
                })
                .collect()
        })
        .collect()
}

/// The table as the Lean literal, without whitespace: `[[[q,…],…],…]`.
fn lean_literal(rows: &[Vec<String>]) -> String {
    let rows: Vec<String> = rows.iter().map(|row| format!("[{}]", row.join(","))).collect();
    format!("[{}]", rows.join(","))
}

#[test]
fn lean_query_table_matches_rust() {
    let source = read_formal(LEAN_VERIFIER);
    let head = "def queryTable : List (List (List ℕ)) :=";
    let body = &source[source.find(head).expect("`queryTable` in the Lean verifier") + head.len()..];
    let lean: String = body[..body.find("\n\n").unwrap_or(body.len())]
        .chars()
        .filter(|c| !c.is_whitespace())
        .collect();
    let rust = lean_literal(&entries(|rate, log_n| {
        verifier::whir_queries(log_n, rate).unwrap().to_vec()
    }));
    assert_eq!(
        lean, rust,
        "the Lean verifier's queryTable differs from crates/verifier's WHIR_QUERIES: regenerate both with print_whir_query_table"
    );
}

#[test]
fn whir_query_table_matches_the_search() {
    for (rate, log_n) in shapes() {
        let levels = search::levels(log_n, rate);
        let column = |f: fn(&WhirLevelConfig) -> usize| levels.iter().map(f).collect::<Vec<_>>();
        assert_eq!(
            verifier::whir_queries(log_n, rate),
            Some(&column(|lv| lv.queries)[..]),
            "rate {rate}, log_n {log_n}: crates/verifier's WHIR_QUERIES is stale, regenerate it with print_whir_query_table"
        );
        let table = verifier::derive_config(log_n, rate).unwrap();
        assert_eq!(
            (table.folds, table.log_inv_rates),
            (column(|lv| lv.k), column(|lv| lv.log_inv_rate)),
            "rate {rate}, log_n {log_n}: crates/verifier's ladder differs from the search's"
        );
        // Its proofs fit the wire format: Merkle phases, their queries, leaf widths and tree heights.
        assert!(
            levels.len() <= MAX_PHASES,
            "rate {rate}, log_n {log_n}: {} phases",
            levels.len()
        );
        for (level, lv) in levels.iter().enumerate() {
            let height = lv.log_msg_cols + lv.log_inv_rate;
            // Level 0 commits base-field lanes, deeper levels two words a lane (`verify_whir`).
            let leaf_words = (1 << lv.k) * if level == 0 { 1 } else { 2 };
            assert!(
                lv.queries <= MAX_QUERIES && height <= MAX_HEIGHT && leaf_words <= MAX_LEAF_WORDS,
                "rate {rate}, log_n {log_n}, level {level}: past the wire format's bounds"
            );
        }
    }
}

/// Regenerates the literals the pins above check: the rows go over `WHIR_QUERIES` in `crates/verifier/src/whir.rs`,
/// the last line over `queryTable` in `formal/pcs/Pcs/Statement/Parameters.lean`.
/// `cargo test --release -p verifier --test whir_table print_whir_query_table -- --ignored --nocapture`
#[test]
#[ignore = "manual table regeneration"]
fn print_whir_query_table() {
    let rows = entries(|rate, log_n| search::levels(log_n, rate).iter().map(|lv| lv.queries).collect());
    for row in &rows {
        let row: Vec<String> = row.iter().map(|entry| format!("&{entry}")).collect();
        println!("    [{}],", row.join(", "));
    }
    println!("{}", lean_literal(&rows));
}

/// The Lean verifier's stack window, grinds and claim cap are the Rust one's, which the provers and the search read. A
/// verifier asking for fewer bits than the prover grinds still accepts every honest proof, so only this catches a
/// drift below the target.
#[test]
fn lean_constants_match_rust() {
    let parameters = read_formal(LEAN_VERIFIER);
    let grinding = read_formal(LEAN_GRINDING);
    for (file, source, name, value) in [
        (LEAN_VERIFIER, &parameters, "minLogStack", MIN_STACKED_LOG),
        (LEAN_VERIFIER, &parameters, "maxLogStack", MAX_STACKED_LOG),
        (
            LEAN_GRINDING,
            &grinding,
            "securityBits",
            verifier::SECURITY_BITS as usize,
        ),
        (
            LEAN_VERIFIER,
            &parameters,
            "queryGrindingBits",
            verifier::QUERY_GRINDING_BITS as usize,
        ),
        (
            LEAN_VERIFIER,
            &parameters,
            "foldGrindingBits",
            verifier::FOLD_GRINDING_BITS as usize,
        ),
        (
            LEAN_VERIFIER,
            &parameters,
            "batchGrindingBits",
            verifier::BATCH_GRINDING_BITS as usize,
        ),
        (
            LEAN_VERIFIER,
            &parameters,
            "oodGrindingBits",
            verifier::OOD_GRINDING_BITS as usize,
        ),
        (
            LEAN_VERIFIER,
            &parameters,
            "maxStackedClaims",
            verifier::MAX_STACKED_CLAIMS,
        ),
    ] {
        assert!(
            source.contains(&format!("def {name} : ℕ := {value}\n")),
            "set {name} in formal/{file} to {value}"
        );
    }
}
