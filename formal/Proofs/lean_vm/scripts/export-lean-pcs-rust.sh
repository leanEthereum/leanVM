#!/usr/bin/env bash
# leanPCS's openings, made by the Rust, for `cli/LeanPcsDiff.lean` (`lake exe lean-pcs-diff`), which reads them.
# Usage: scripts/export-lean-pcs-rust.sh <output dir>
#
# `plain/`, a commitment to 2^16 words at the rate exponent 1 and its opening at a point:
#
#   words.bin      the 2^16 words, little-endian 64-bit;
#   point.bin      the point's 16 elements, 24 bytes each (c0, c1, c2 little-endian);
#   claim.bin      the claim's bytes (`PcsClaim::encode`: the commitment, the point, the value);
#   proof.bin      the opening's bytes.
#
# `zk/`, the zero-knowledge layout, 2^16 data words in a table of 2^18, at a point `p` that hides:
#
#   data.bin, point.bin, claim.bin, proof.bin   as above, `point.bin` the data's point `p`;
#   masks.bin      the words the last commitment drew from its rng, a table of 2^18 words an attempt;
#   table.bin      the committed table, the last attempt's masks with the data in place (`data_index`);
#   table_point.bin  `zk::point(p)`;
#   point-*.bin, hides.txt   points and `zk::hides`'s verdict on each, `name 0|1` a line.
#
# Every opening is verified by the Rust before it is written. Requires `cargo`.
set -euo pipefail
out="${1:?usage: $0 <output dir>}"
mkdir -p "$out"
out="$(cd "$out" && pwd)"
cargo run --quiet --release --manifest-path "$(dirname "${BASH_SOURCE[0]}")/lean-pcs-export/Cargo.toml" -- "$out"
