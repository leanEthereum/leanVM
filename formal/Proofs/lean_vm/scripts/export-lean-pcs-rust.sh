#!/usr/bin/env bash
# leanPCS's opening proofs, made by the Rust, for `cli/LeanPcsDiff.lean` (`lake exe lean-pcs-diff`), which reads them.
# Usage: scripts/export-lean-pcs-rust.sh <output dir> [n...]
#
# The sizes `n` of the opening proofs are the arguments, or else the exporter's `DEFAULT_SIZES`. To check every size, from
# `formal/Proofs/lean_vm`, with a directory `d` (the largest sizes take most of the memory of a large machine):
#
#   scripts/export-lean-pcs-rust.sh d $(seq 16 32) && lake exe lean-pcs-diff d
#
# `sizes.txt`, the sizes, one a line.
#
# `<n>/`, for each size, a commitment to 2^n words and an opening proof at a point:
#
#   claim.bin      the claim's bytes (`LeanPcsClaim::encode`: the commitment, the point, the value);
#   proof.bin      the opening proof's bytes;
#   cases.txt      the opening proof, then changes to it, a case a line, its fields separated by tabs: the Rust's verdict
#                  (`LeanPcsClaim::decode` then `verify`), `1` or `0`, the case's name, and its edits, each `claim` or
#                  `proof` then `xor <offset> <mask>`, `cut <count>` (bytes from the end), `append <count>` (zero
#                  bytes) or `insert <offset>` (a zero byte). The first size has the most cases (the exporter's
#                  `FLIPS`).
#
# `statement.bin`, at the top of the directory: the statement (`lean_pcs::statement`) of the first two sizes'
# claims, or of the only one, 40 bytes. `statement6.bin` and `statement255.bin`: those of 6 and 255 copies of the
# first size's claim, 255 the most.
#
# Every opening proof is verified by the Rust before it is written. Requires `cargo`.
set -euo pipefail
out="${1:?usage: $0 <output dir> [n...]}"
shift
mkdir -p "$out"
out="$(cd "$out" && pwd)"
cargo run --quiet --release --manifest-path "$(dirname "${BASH_SOURCE[0]}")/lean-pcs-export/Cargo.toml" -- "$out" "$@"
