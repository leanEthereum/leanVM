#!/usr/bin/env bash
# The Lean leanCircuit verifier against the Rust one, verdict by verdict.
#
# Builds the Rust fixture exporter (scripts/circuit-fixtures) and the Lean verifier (`lake build circuit-verify`,
# cli/CircuitVerify.lean), writes the fixtures (honest proofs of several circuits by the Rust prover, mutations of
# them, and malformed circuits, each case with the Rust verifier's verdict, in <dir>/cases.tsv), runs every case
# through the Lean verifier in one batch, and fails unless every verdict matches in its class:
#
#   accept   both accept;
#   shape    the circuit does not decode or is not well formed (`decode_circuit`, `Circuit::validate`);
#   layout   the circuit's stack is larger than the commitment takes;
#   proof    any other rejection.
#
# A Rust panic matches any Lean rejection, and is reported.
#
# Usage: scripts/vectors.sh [<dir>]   (default scripts/fixtures, gitignored; rewritten on every run)
set -euo pipefail

scripts="$(cd "$(dirname "$0")" && pwd)"
project="$(dirname "$scripts")"
fixtures="${1:-$scripts/fixtures}"

cargo build --quiet --release --manifest-path "$scripts/Cargo.toml"
(cd "$project" && LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true lake build circuit-verify >/dev/null)

rm -rf "$fixtures"
"$scripts/target/release/circuit-fixtures" "$fixtures"

start=$SECONDS
cut -f2-5 "$fixtures/cases.tsv" | "$project/.lake/build/bin/circuit-verify" --batch >"$fixtures/lean.txt"
echo "Lean verifier: $(wc -l <"$fixtures/lean.txt") cases in $((SECONDS - start)) s"

paste <(cut -f1,6 "$fixtures/cases.tsv") "$fixtures/lean.txt" | awk -F'\t' '
  function rust_class(v) {
    if (v == "accept") return "accept"
    if (v ~ /^panic /) return "panic"
    if (v ~ /^reject the circuit (does not decode|is not well formed)/) return "shape"
    if (v ~ /^reject committed size outside the PCS window/) return "layout"
    return "proof"
  }
  function lean_class(v) {
    if (v == "accept") return "accept"
    if (v ~ /^reject: the circuit (does not decode|is not well formed)/) return "shape"
    if (v ~ /^reject: the circuit has no layout/) return "layout"
    if (v ~ /^reject: /) return "proof"
    return "error"
  }
  {
    rust = rust_class($2)
    lean = lean_class($3)
    count[rust " / " lean]++
    if (rust == "panic" && lean != "accept" && lean != "error") {
      printf "RUST PANIC %s\n  Rust: %s\n  Lean: %s\n", $1, $2, $3
    } else if (rust != lean) {
      bad++
      printf "MISMATCH %s\n  Rust: %s\n  Lean: %s\n", $1, $2, $3
    }
  }
  END {
    for (k in count) printf "  Rust / Lean %s: %d\n", k, count[k]
    if (NR == 0 || bad) { printf "%d of %d verdicts differ\n", bad, NR; exit 1 }
    printf "all %d verdicts match\n", NR
  }'
