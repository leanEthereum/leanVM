#!/usr/bin/env bash
# Replays a corpus under QEMU on a CPU without SHA3, on every prover: keccak Neon<false> and the base tier (the baseline has the AES extension, so no armaes tier).
# Usage: replay-qemu.sh <target> <dir>   (aarch64)
set -euo pipefail
FUZZ=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$FUZZ/..

[ $# -eq 2 ] || { echo "usage: replay-qemu.sh <target> <dir>" >&2; exit 2; }
target=$1 dir=$2

qemu-aarch64 -cpu cortex-a72 "$FUZZ/target/release/leanvm-fuzz-replay" --target "$target" --all-provers \
  --max-inputs 200 "$dir"
