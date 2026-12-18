//! Pins the query counts and the grinds of both verifiers, the Rust one's and the Lean one's
//! (`formal/Spec/Schemes/LeanPcsVerifier.lean`), against the parameter search, and the Lean verifier's constants
//! against the Rust one's.

mod search;

use lean_pcs_verifier::{GRINDING_BITS, MAX_VARIABLES, MIN_VARIABLES, SECURITY_BITS, ladder};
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

/// The query counts of each shape, each a list `[q,...]`, and the bits it grinds beyond [`GRINDING_BITS`].
fn tables() -> [Vec<Vec<String>>; 2] {
    let queries = entries(|rate, log_n| {
        let counts: Vec<String> = (search::levels(log_n, rate).iter())
            .map(|lv| lv.level.queries.to_string())
            .collect();
        format!("[{}]", counts.join(","))
    });
    let extra = entries(|rate, log_n| (search::levels(log_n, rate)[0].level.grinding_bits - GRINDING_BITS).to_string());
    [queries, extra]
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
    let [queries, extra] = tables();
    for (head, rows) in [
        ("def queryTable : List (List (List Nat)) :=", queries),
        ("def extraGrindingTable : List (List Nat) :=", extra),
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
        ("grindingBits", GRINDING_BITS as usize),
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
        let searched: Vec<_> = search::levels(log_n, rate).iter().map(|lv| lv.level).collect();
        assert_eq!(
            ladder(log_n, rate),
            Some(searched),
            "rate {rate}, log_n {log_n}: crates/lean_pcs/verifier's WHIR_QUERIES or WHIR_EXTRA_GRINDING is stale, \
             regenerate them with print_whir_query_table"
        );
    }
}

/// Regenerates the literals the pins above check: the rows go over `WHIR_QUERIES`, then over `WHIR_EXTRA_GRINDING`, in
/// `crates/lean_pcs/verifier/src/whir.rs`, and the last two lines over `queryTable` and `extraGrindingTable` in the
/// Lean verifier.
/// `cargo test --release -p lean_pcs_verifier --test whir_table print_whir_query_table -- --ignored --nocapture`
#[test]
#[ignore = "manual table regeneration"]
fn print_whir_query_table() {
    let [queries, extra] = tables();
    for row in &queries {
        let row: Vec<String> = row.iter().map(|entry| format!("&{entry}")).collect();
        println!("    [{}],", row.join(", "));
    }
    for row in &extra {
        println!("    [{}],", row.join(", "));
    }
    println!("{}\n{}", lean_literal(&queries), lean_literal(&extra));
}
