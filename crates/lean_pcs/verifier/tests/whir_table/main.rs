//! Pins the query counts and the fold grinds of both verifiers, the Rust one's and the Lean one's
//! (`formal/Spec/Schemes/LeanPcsVerifier.lean`), against the parameter search, and the Lean verifier's constants
//! against the Rust one's.

mod search;

use lean_pcs_verifier::{MAX_VARIABLES, MIN_VARIABLES, SECURITY_BITS, config};
use verifier::{MAX_LOG_INV_RATE, MIN_LOG_INV_RATE};

const LEAN_VERIFIER: &str = "Spec/Schemes/LeanPcsVerifier.lean";

/// Every admitted `(rate, log_n)`, `rate` the rate exponent and `log_n` the `n` of the claim.
fn shapes() -> impl Iterator<Item = (usize, usize)> {
    (MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE)
        .flat_map(|rate| (MIN_VARIABLES..=MAX_VARIABLES).map(move |log_n| (rate, log_n)))
}

/// A table's entries, per rate, per `log_n` in the window.
fn entries(entry: impl Fn(usize, usize) -> String) -> Vec<Vec<String>> {
    (MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE)
        .map(|rate| {
            (MIN_VARIABLES..=MAX_VARIABLES)
                .map(|log_n| entry(rate, log_n))
                .collect()
        })
        .collect()
}

/// A table as the Lean literal, without whitespace.
fn lean_literal(rows: &[Vec<String>]) -> String {
    let rows: Vec<String> = rows.iter().map(|row| format!("[{}]", row.join(","))).collect();
    format!("[{}]", rows.join(","))
}

/// The query counts and the fold grinds of each shape, each a list `[q,...]` with an entry for each level.
fn tables() -> [Vec<Vec<String>>; 2] {
    let list = |entry: fn(&search::WhirLevelConfig) -> String| {
        entries(|rate, log_n| {
            let levels: Vec<String> = search::levels(log_n, rate).iter().map(entry).collect();
            format!("[{}]", levels.join(","))
        })
    };
    [
        list(|lv| lv.queries.to_string()),
        list(|lv| lv.fold_grinding_bits.to_string()),
    ]
}

/// The value of the Lean verifier's definition that `head` starts, without whitespace.
fn lean_value(source: &str, head: &str) -> String {
    let at = source
        .find(head)
        .unwrap_or_else(|| panic!("`{head}` in the Lean verifier"));
    let body = &source[at + head.len()..];
    let value = &body[..body.find("\n\n").unwrap_or(body.len())];
    value.chars().filter(|c| !c.is_whitespace()).collect()
}

#[test]
fn lean_tables_match_the_search() {
    let path = format!("{}/../../../formal/{LEAN_VERIFIER}", env!("CARGO_MANIFEST_DIR"));
    let source = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {path}: {e}"));
    let [queries, fold_grinding_bits] = tables();
    for (head, rows) in [
        ("def queryTable : List (List (List Nat)) :=", queries),
        ("def foldGrindingTable : List (List (List Nat)) :=", fold_grinding_bits),
    ] {
        assert_eq!(
            lean_value(&source, head),
            lean_literal(&rows),
            "the Lean verifier's `{head}` is stale: regenerate it with print_whir_query_table"
        );
    }
    // The Lean verifier's `Shape.Valid` and `ladder` write the window of the rate exponents as `1` and `4`.
    assert_eq!((MIN_LOG_INV_RATE, MAX_LOG_INV_RATE), (1, 4));
    for (name, value) in [
        ("securityBits", SECURITY_BITS as usize),
        ("minVariables", MIN_VARIABLES),
        ("maxVariables", MAX_VARIABLES),
    ] {
        assert_eq!(
            lean_value(&source, &format!("def {name} : Nat :=")),
            value.to_string(),
            "{name}"
        );
    }
}

#[test]
fn whir_query_table_matches_the_search() {
    for (rate, log_n) in shapes() {
        let levels = search::levels(log_n, rate);
        let config = config(log_n, rate).unwrap_or_else(|| {
            panic!(
                "rate {rate}, log_n {log_n}: crates/lean_pcs/verifier's WHIR_QUERIES or WHIR_FOLD_GRINDING is stale, \
                 regenerate them with print_whir_query_table"
            )
        });
        let column = |f: fn(&search::WhirLevelConfig) -> usize| levels.iter().map(f).collect::<Vec<_>>();
        assert_eq!(
            (config.queries, config.fold_grinding_bits),
            (
                &column(|lv| lv.queries)[..],
                levels.iter().map(|lv| lv.fold_grinding_bits).collect()
            ),
            "rate {rate}, log_n {log_n}: crates/lean_pcs/verifier's WHIR_QUERIES or WHIR_FOLD_GRINDING is stale, \
             regenerate them with print_whir_query_table"
        );
        assert_eq!(
            (config.folds, config.log_inv_rates),
            (column(|lv| lv.fold), column(|lv| lv.log_inv_rate)),
            "rate {rate}, log_n {log_n}: the ladder differs from the search's"
        );
    }
}

/// Regenerates the literals the pins above check: the rows go over `WHIR_QUERIES`, then over
/// `WHIR_FOLD_GRINDING`, in `crates/lean_pcs/verifier/src/params.rs`, and the last two lines over `queryTable` and
/// `foldGrindingTable` in the Lean verifier.
/// `cargo test --release -p lean_pcs_verifier --test whir_table print_whir_query_table -- --ignored --nocapture`
#[test]
#[ignore = "manual table regeneration"]
fn print_whir_query_table() {
    let [queries, fold_grinding_bits] = tables();
    for row in queries.iter().chain(&fold_grinding_bits) {
        let row: Vec<String> = row.iter().map(|entry| format!("&{entry}")).collect();
        println!("    [{}],", row.join(", "));
    }
    println!("{}\n{}", lean_literal(&queries), lean_literal(&fold_grinding_bits));
}
