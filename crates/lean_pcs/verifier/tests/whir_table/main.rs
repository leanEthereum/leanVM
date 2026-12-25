//! Pins the query counts and the fold grinds of both verifiers, the Rust one's and the Lean one's
//! (`formal/Spec/Schemes/LeanPcsVerifier.lean`), against the parameter search, and the Lean verifier's constants
//! against the Rust one's.

mod search;

use lean_pcs_verifier::{
    INITIAL_REDUCTION, LOG_INV_RATE, MAX_VARIABLES, MIN_VARIABLES, SECURITY_BITS, SUBSEQUENT_FOLD, config,
};

const LEAN_VERIFIER: &str = "Spec/Schemes/LeanPcsVerifier.lean";

/// A table as the Lean literal, without whitespace.
fn lean_literal(entries: &[String]) -> String {
    format!("[{}]", entries.join(","))
}

/// The query counts and the fold grinds of each size `log_n`, each a list `[q,...]` with an entry for each level.
fn tables() -> [Vec<String>; 2] {
    let list = |entry: fn(&search::WhirLevelConfig) -> String| {
        (MIN_VARIABLES..=MAX_VARIABLES)
            .map(|log_n| {
                let levels: Vec<String> = search::levels(log_n).iter().map(entry).collect();
                format!("[{}]", levels.join(","))
            })
            .collect()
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
        ("def queryTable : List (List Nat) :=", queries),
        ("def foldGrindingTable : List (List Nat) :=", fold_grinding_bits),
    ] {
        assert_eq!(
            lean_value(&source, head),
            lean_literal(&rows),
            "the Lean verifier's `{head}` is stale: regenerate it with print_whir_query_table"
        );
    }
    for (name, value) in [
        ("securityBits", SECURITY_BITS as usize),
        ("logInvRate", LOG_INV_RATE),
        ("minVariables", MIN_VARIABLES),
        ("maxVariables", MAX_VARIABLES),
        ("initialReduction", INITIAL_REDUCTION),
        ("subsequentFold", SUBSEQUENT_FOLD),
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
    for log_n in MIN_VARIABLES..=MAX_VARIABLES {
        let levels = search::levels(log_n);
        let stale = "crates/lean_pcs/verifier's WHIR_QUERIES or WHIR_FOLD_GRINDING is stale, regenerate them with \
                     print_whir_query_table";
        let config = config(log_n).unwrap_or_else(|| panic!("log_n {log_n}: {stale}"));
        let column = |f: fn(&search::WhirLevelConfig) -> usize| levels.iter().map(f).collect::<Vec<_>>();
        assert_eq!(
            (config.queries, config.fold_grinding_bits),
            (
                &column(|lv| lv.queries)[..],
                levels.iter().map(|lv| lv.fold_grinding_bits).collect()
            ),
            "log_n {log_n}: {stale}"
        );
        assert_eq!(
            (config.folds, config.log_inv_rates),
            (column(|lv| lv.fold), column(|lv| lv.log_inv_rate)),
            "log_n {log_n}: the ladder differs from the search's"
        );
    }
}

/// Regenerates the literals the pins above check: the first row goes over `WHIR_QUERIES`, the second over
/// `WHIR_FOLD_GRINDING`, in `crates/lean_pcs/verifier/src/params.rs`, and the last two lines over `queryTable` and
/// `foldGrindingTable` in the Lean verifier.
/// `cargo test --release -p lean_pcs_verifier --test whir_table print_whir_query_table -- --ignored --nocapture`
#[test]
#[ignore = "manual table regeneration"]
fn print_whir_query_table() {
    let [queries, fold_grinding_bits] = tables();
    for row in [&queries, &fold_grinding_bits] {
        let row: Vec<String> = row.iter().map(|entry| format!("&{entry}")).collect();
        println!("    {},", row.join(", "));
    }
    println!("{}\n{}", lean_literal(&queries), lean_literal(&fold_grinding_bits));
}
