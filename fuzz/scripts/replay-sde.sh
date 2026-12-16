#!/usr/bin/env bash
# Replays a corpus under Intel SDE on older and newer chips, on every prover, to reach the SIMD paths this host cannot.
# Usage: replay-sde.sh <target> <dir>   (x86_64; needs SDE_PATH)
set -euo pipefail
FUZZ=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$FUZZ/..

[ $# -eq 2 ] || { echo "usage: replay-sde.sh <target> <dir>" >&2; exit 2; }
target=$1 dir=$2
: "${SDE_PATH:?SDE_PATH must point at the SDE install}"

# -wsm (the oldest chip with PCLMULQDQ, which the baseline requires): keccak u64, tier base. -hsw: keccak Avx2, x86avx2. -adl: the x86v3 tiers without AVX-512. -spr: the AVX-512 tiers.
for chip in -wsm -hsw -adl -spr; do
  echo "replay-sde.sh: $chip"
  "$SDE_PATH/sde64" "$chip" -- "$FUZZ/target/release/leanvm-fuzz-replay" --target "$target" --all-provers \
    --max-inputs 200 "$dir"
done
