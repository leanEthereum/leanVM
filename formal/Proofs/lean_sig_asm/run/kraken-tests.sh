#!/usr/bin/env bash
# Builds Kraken's own test modules at the pinned commit and prints the time the build took.
#
# The tests (`#guard_msgs` and `example`s over the parsers, printers, semantics and tactics) are
# outside the `Kraken` library that the proofs import, so the proof build does not run them. Fails if
# the checked-out Kraken is not the commit `lakefile.toml` pins, or if a test module fails. The tests
# read their assembly fixtures relative to Kraken's root, so Lake runs there, on this package's
# workspace and toolchain.
#
# Usage: formal/Proofs/lean_sig_asm/run/kraken-tests.sh
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
pkg=$(cd "$here/.." && pwd)
cd "$pkg"

pin=$(awk '/^name = "Kraken"/{k=1} k && /^rev = /{gsub(/"/, "", $3); print $3; exit}' lakefile.toml)
head=$(git -C .lake/packages/Kraken rev-parse HEAD)
if [[ -z $pin || $pin != "$head" ]]; then
  echo "Kraken checkout $head is not the pinned commit '$pin' (run lake update or lake build first)" >&2
  exit 1
fi

modules=(
  Kraken.SeparationTests
  Kraken.X64.ParserTests
  Kraken.X64.PrintATTTests
  Kraken.X64.SemanticsTests
  Kraken.X64.TacticsTests
  Kraken.X64.EmbeddingTests
  Kraken.AArch64.ParserTests
  Kraken.AArch64.PrintTests
  Kraken.AArch64.TacticsTests
  Kraken.AArch64.EmbeddingTests
)
targets=()
for m in "${modules[@]}"; do
  if [[ ! -f .lake/packages/Kraken/${m//.//}.lean ]]; then
    echo "missing Kraken test module $m at $pin" >&2
    exit 1
  fi
  targets+=("+$m")
done

# Resolve Lake here, before leaving the package: Kraken's root pins another toolchain.
if command -v elan >/dev/null; then lake_bin=$(elan which lake); else lake_bin=$(command -v lake); fi
start=$SECONDS
(cd .lake/packages/Kraken && "$lake_bin" -d "$pkg" build -q "${targets[@]}")
echo "OK Kraken test modules at $pin: ${#modules[@]} built in $((SECONDS - start)) s"
