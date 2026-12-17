//! Compile the protocol equations with field elements that emit ISA operations.
//!
//! The native verifier remains a dependency. Its input reader is replaced by the
//! guest's packing, hashing and checked hints. A field equality emits a constraint.
//! Match each substitution exactly once so source drift fails the build.

use std::fs;
use std::path::PathBuf;

fn change(s: &mut String, before: &str, after: &str) {
    assert_eq!(s.matches(before).count(), 1, "source mismatch at {before}");
    *s = s.replace(before, after);
}

fn part<'a>(s: &'a str, begin: &str, end: &str) -> &'a str {
    let s = &s[s.find(begin).expect(begin)..];
    &s[..s.find(end).expect(end)]
}

fn read(module: &str) -> String {
    let path = format!("../../../../crates/verifier/src/{module}.rs");
    println!("cargo:rerun-if-changed={path}");
    fs::read_to_string(path).unwrap()
}

fn output(module: &str, source: &str) {
    let dir = PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
    fs::write(dir.join(format!("{module}.rs")), source.replace("//!", "//")).unwrap();
}

fn constraints(source: &mut String, pairs: &[(&str, &str)]) {
    for (x, y) in pairs {
        change(
            source,
            &format!("{x} == {y}"),
            &format!("crate::field::equal({x}, {y})"),
        );
    }
}

fn main() {
    let mut bus = read("bus");
    constraints(
        &mut bus,
        &[
            ("claim", "poly_eval(&products, combiner)"),
            ("claim", "dot(&eq_kernel(&slot_point), &weights) * bytecode_value"),
            ("terminal", "claim"),
        ],
    );
    change(&mut bus, "count_root != E::ZERO", "crate::field::nonzero(count_root)");
    output("bus", &bus);

    let mut keccak = read("keccak");
    change(
        &mut keccak,
        "weights: Vec<E>, // the weight",
        "weights: crate::form::Weights, // the weight",
    );
    change(
        &mut keccak,
        "weights: output.to_vec(),",
        "weights: crate::form::Weights::Full(output.to_vec()),",
    );
    change(&mut keccak, "claim.weights[z]", "claim.weights.first_lane(z)");
    change(
        &mut keccak,
        "claim.weights.chunks(64)",
        "claim.weights.full().chunks(64)",
    );
    let local = part(&keccak, "        let at_local = claim", "        require(").to_owned();
    change(
        &mut keccak,
        &local,
        "        let at_local = claim.weights.at(&local, &eq_z, &eq_lane);\n",
    );
    let weights = part(&keccak, "    let weights: Vec<E> = (0..BITS)", "    Ok(Claim {").to_owned();
    change(&mut keccak, &weights, "");
    change(
        &mut keccak,
        "weights: linear_transpose(&weights),",
        "weights: crate::form::Weights::new(lane_weights, &local[..6], &eq_z, step + 1 == shape.depth),",
    );
    constraints(
        &mut keccak,
        &[
            ("projected + iota * claim.mu.iter().sum::<E>()", "claim.value"),
            ("at_local * (kappa * t[0] + (kappa + t[1]) * t[2])", "value"),
            ("dot(&weights, &slices)", "value"),
        ],
    );
    output("keccak", &keccak);

    let source = read("transcript");
    output("sponge", part(&source, "const DS_OBSERVE", "/// Round-by-round target"));
    let round = part(&source, "    pub fn sumcheck_round_poly", "    /// The cursors meet");
    let sum = part(&source, "pub fn sumcheck(", "#[cfg(test)]");
    output("sumcheck", &format!("impl Transcript {{\n{round}\n}}\n{sum}"));

    let mut w = read("whir");
    w.truncate(w.find("#[cfg(test)]").unwrap());
    change(&mut w, "use crate::hash::Digest;", "type Digest = [E; 2];");
    let query = part(&w, "fn sample_queries", "/// The subspace polynomials").to_owned();
    change(&mut w, &query, "use crate::opening::sample_queries;\n");
    // The low-degree domain recurrence is the same with a symbolic K input.
    let subspace = part(&w, "    pub fn at(", "/// `X_c").to_owned();
    let symbolic = subspace.replace("x: K", "x: E").replace("Vec<K>", "Vec<E>");
    change(&mut w, &subspace, &symbolic);
    w = w.replace("what: &[K]", "what: &[E]").replace(
        "-> Vec<K> {\n    let mut basis = vec![K::ONE]",
        "-> Vec<E> {\n    let mut basis = vec![E::ONE]",
    );
    change(&mut w, "fn ext_row(words: &[K])", "fn ext_row(words: &[E])");
    change(&mut w, "let doubled: Vec<K>", "let doubled: Vec<E>");
    change(&mut w, "E::new(c0.0, c1.0, c2.0)", "crate::field::join(c0,c1,c2)");
    change(&mut w, "row: &[K]", "row: &[E]");
    change(&mut w, "K::ONE + value", "E::ONE + value");
    change(&mut w, "queries: &[u64]", "queries: &[E]");
    w = w.replace("subspace.at(K(query))", "subspace.at(query)");
    change(
        &mut w,
        "let query_weights = powers(lambda, queries.len());",
        "let query_weights = transcript.route(powers(lambda, queries.len()));",
    );
    constraints(
        &mut w,
        &[
            (
                "fold_row(lanes_of(&row), &level_folds)",
                "novel_eval(&residual, &subspace.at(query))",
            ),
            ("terminal", "claim"),
        ],
    );
    output("whir", &w);

    let source = read("lib");
    let mut walk = [
        part(&source, "use bus::{ColumnClaim", "use std::ops::Range;"),
        part(&source, "type StackClaim", "/// What a walk"),
        part(&source, "pub const KECCAK_WORD_BITS", "#[cfg(test)]"),
    ]
    .join("\n");
    change(&mut walk, "root: Digest", "root: [E; 2]");
    change(&mut walk, "use hash::{ROUNDS, STATE_LANES};", "");
    change(&mut walk, "KeccakShape, LANE_BITS, ", "");
    change(
        &mut walk,
        "transcript.next_scalars(2 + N_TABLES)?",
        "transcript.announcement()",
    );
    constraints(
        &mut walk,
        &[("layout.bytecode.evaluate(&bus.bytecode_point)?", "bus.bytecode_value")],
    );
    output("walk", &walk);
}
