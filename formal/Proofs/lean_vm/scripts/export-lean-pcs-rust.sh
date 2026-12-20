#!/usr/bin/env bash
# leanPCS's openings, made by the Rust, for `cli/LeanPcsDiff.lean` (`lake exe lean-pcs-diff`), which reads them.
# Usage: scripts/export-lean-pcs-rust.sh <output dir>
#
# `plain/`, a commitment to 2^16 words at the rate exponent 1 and its opening at a point:
#
#   claim.bin      the claim's bytes (`PcsClaim::encode`: the commitment, the point, the value);
#   proof.bin      the opening's bytes.
#
# `zk/`, the zero-knowledge layout, 2^16 data words in a table of 2^18, at a point `p` that hides:
#
#   claim.bin, proof.bin   as above;
#   data.bin       the 2^16 data words, little-endian 64-bit;
#   point.bin      the data's point `p`, 16 elements of 24 bytes each (c0, c1, c2 little-endian);
#   masks.bin      the 2^18 words the commitment drew from its rng, at its last attempt;
#   table.bin      the committed table, the masks with the data in place (`data_index`);
#   table_point.bin  `zk::point(p)`;
#   point-*.bin, hides.txt   points and `zk::hides`'s verdict on each, `name 0|1` a line.
#
# `statement.bin`, at the top of the directory: the statement (`lean_pcs_verifier::statement`) of the plain claim then the
# zero-knowledge one, 40 bytes.
#
# Every opening is verified by the Rust before it is written. Requires `cargo`.
set -euo pipefail
out="${1:?usage: $0 <output dir>}"
mkdir -p "$out"
out="$(cd "$out" && pwd)"
cargo run --quiet --release --manifest-path "$(dirname "${BASH_SOURCE[0]}")/lean-pcs-export/Cargo.toml" -- "$out"
