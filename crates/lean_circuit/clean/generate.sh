#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "$0")" && pwd)"
OUT="$DIR/../clean_artifacts"

cd "$DIR"
lake build clean_circuit
.lake/build/bin/clean_circuit export-all "$OUT"
