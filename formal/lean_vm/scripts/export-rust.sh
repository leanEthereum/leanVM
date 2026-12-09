#!/usr/bin/env bash
# Prove small guest programs with the leanVM Rust prover and write each proof to the files the
# verifiers read (the Lean verifier, `cli/LeanvmVerify.lean`; the Rust one,
# `scripts/rust-verifier-cli`).
#
# Usage: scripts/export-rust.sh fixtures|traces <output dir> [--corpus]
# (`export-verifier-fixtures-rust.sh` and `export-prover-traces-rust.sh` name the two modes.)
#
# Per case directory, in both modes:
#
#   bytecode.bin          the bytecode table, little-endian 64-bit words;
#   public_input.bin      the public input's two halves, 16 bytes each (c0, c1 little-endian);
#   proof.bin             the proof, its bytes.
#
# and in `traces` mode, for the Lean prover's differential test (`lake exe leanvm-prove`,
# `scripts/prover-diff.py`), the execution by the Rust interpreter (`cpu::execute`):
#
#   memory.bin            the execution's memory, 16 bytes per cell (two limbs, little-endian);
#   trace.txt             `<log2 cells> <instructions executed> <rate>`;
#   keccak_rows.txt       the `KECCAK` table's rows in order (`Execution::keccak_rows`), one `<pc> <fp>` line
#                         each, as indices (`g^pc`, `g^fp`);
#   advice.txt            the run's advice (`CompiledProgram::export_hints`), for `lake exe leanvm-execute`;
#   rust.txt              the Rust prover's wall time in seconds.
#
# The proof is the honest proof of the Rust `prove`. The guests (`fixed`) are the program of
# crates/stable_prover/lean_vm_core/tests/verifiers/fixture.rs at 4, 300 and 1000 loop steps,
# crates/zkdsl_compiler/tests/programs/fibonacci.py, and eight more programs of that suite, three
# at each of the four rates, read from the source tree. Every proof is verified by the Rust
# `cpu::verify` before it is written. In `fixtures` mode `scripts/rust-verifier-cli` must also
# accept it from the written files before the script returns; the fixtures are consumed by
# scripts/fuzz-verifier.py, which runs the Lean and the Rust verifier on them and on mutations of
# them. In `traces` mode a program the Rust interpreter or prover refuses is skipped.
#
# With `--corpus`, the cases are instead every program of crates/zkdsl_compiler/tests/programs
# that declares its public input (with its `# witness` annotations), and the chain at 16, 1000 and
# 5000 loop steps, each at the four rates: the differential fuzzing corpus (not committed).
#
# The prover and the verifiers are this repository's. Requires `cargo`.
set -euo pipefail

usage="usage: $0 fixtures|traces <output dir> [--corpus]"
mode="${1:?$usage}"
case "$mode" in fixtures | traces) ;; *) echo "$usage" >&2; exit 2 ;; esac
out="${2:?$usage}"
checkout="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)"

mkdir -p "$out"
out="$(cd "$out" && pwd)"
scripts="$checkout/formal/lean_vm/scripts"

# The crate is `scripts/export-rust`.
cargo run --quiet --release --manifest-path "$scripts/export-rust/Cargo.toml" -- "$checkout" "$mode" "$out" ${3:+"$3"}

[ "$mode" = fixtures ] || exit 0
# Every fixture as the fuzz's Rust side reads it, from its files.
cargo build --quiet --release --manifest-path "$scripts/rust-verifier-cli/Cargo.toml"
for directory in "$out"/*/; do
  printf '%s: ' "$(basename "$directory")"
  "$scripts/target/release/leanvm-rust-verify" \
    "$directory/bytecode.bin" "$directory/public_input.bin" "$directory/proof.bin"
done
