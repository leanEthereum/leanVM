#!/usr/bin/env bash
# Prove small guest programs with the leanVM Rust prover and write each proof in the formats the
# verifiers read (the Lean verifier, `../../leanvm/Proofs/executable/cli/LeanvmVerify.lean`; `crates/verifier`'s `Proof`, as
# `scripts/rust-verifier-cli` reads it; `crates/verifier/src/wire.rs`, `Proof::to_bytes`).
#
# Usage: scripts/export-rust.sh fixtures|traces <output dir> [--corpus]
# (`export-verifier-fixtures-rust.sh` and `export-prover-traces-rust.sh` name the two modes.)
#
# Per case directory, in both modes:
#
#   bytecode.bin          the bytecode table, little-endian 64-bit words;
#   public_input.bin      the public input's two halves, 16 bytes each (c0, c1 little-endian);
#   stream.bin            the scalar stream, 16-byte little-endian E elements;
#   merkle_phases.bin     the Merkle openings in the `verifier` crate's structure
#                         (`Proof::merkle_openings: Vec<Vec<MerklePath>>`), every number
#                         little-endian: the phase count (u32); per phase its path count (u32);
#                         per path its leaf_index (u64), its leaf's length (u32) and words (u64),
#                         its sibling count (u32) and siblings (32 bytes each);
#   proof.wire            the proof's one wire encoding, `Proof::to_bytes` (pruned phases).
#
# and in `traces` mode, for the Lean prover's differential test (`lake exe leanvm-prove`,
# `scripts/prover-diff.py`), the execution by the Rust interpreter (`cpu::execute`):
#
#   memory.bin            the execution's memory, 16 bytes per cell (two limbs, little-endian);
#   trace.txt             `<log2 cells> <instructions executed> <rate>`;
#   advice.txt            the run's advice (`CompiledProgram::export_hints`), for `lake exe leanvm-execute`;
#   rust.txt              the Rust prover's wall time in seconds.
#
# The proof is the honest proof of the Rust `prove`, a `verifier::Proof`, its Merkle paths
# unpruned. The guests (`fixed`) are the program of
# crates/stable_prover/lean_vm_core/tests/verifiers/fixture.rs at 4, 300 and 1000 loop steps,
# crates/zkdsl_compiler/tests/programs/fibonacci.py, and eight more programs of that suite, three
# at each of the four rates, read from the source tree. Every proof is verified by the Rust
# `cpu::verify` before it is written, and `Proof::from_bytes` must give it back from `proof.wire`.
# In `fixtures` mode `scripts/rust-verifier-cli` must also accept it from the written files before
# the script returns; the fixtures are consumed by scripts/fuzz-verifier.py, which runs the Lean
# and the Rust verifier on them and on mutations of them. In `traces` mode a program the Rust
# interpreter or prover refuses is skipped.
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
checkout="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd)"

mkdir -p "$out"
out="$(cd "$out" && pwd)"
scripts="$checkout/formal/apps/aggregation/scripts"

# The crate is `scripts/export-rust`.
cargo run --quiet --release --manifest-path "$scripts/export-rust/Cargo.toml" -- "$checkout" "$mode" "$out" ${3:+"$3"}

[ "$mode" = fixtures ] || exit 0
# Every fixture as the fuzz's Rust side reads it, from its files.
cargo build --quiet --release --manifest-path "$scripts/rust-verifier-cli/Cargo.toml"
for directory in "$out"/*/; do
  printf '%s: ' "$(basename "$directory")"
  "$scripts/target/release/leanvm-rust-verify" \
    "$directory/bytecode.bin" "$directory/public_input.bin" "$directory/stream.bin" \
    "$directory/merkle_phases.bin"
done
