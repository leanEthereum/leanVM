#!/usr/bin/env bash
# Writes the prover pin's ingestion inputs, from the assembly `../build.sh` writes: the alignment table
# `prover-x86_64.aligns` (generated, not committed), and the committed wrappers `Bridge/ProverX64V3Clmul/Code/` and
# `prover-names.txt`, for every component function whose instructions the Kraken of Bridge's manifest parses: a
# module per function, or for a function the ingestion splits (`Parts.lean`) a module per part, its `Names` and its
# module that joins the parts.
# Usage, from anywhere: ingest/wrappers.sh [--check]
# Needs python3, clang, llvm-objdump, llvm-readelf and llvm-cxxfilt (or their -NN names), and Bridge's Lake packages.
set -euo pipefail

case ${1:-} in
  "" | --check) ;;
  *) echo "usage: $0 [--check]" >&2; exit 2 ;;
esac

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
bridge=$(cd "$here/../.." && pwd)
formal=$(cd "$bridge/.." && pwd)
asm=$here/../shim/asm/prover-x86v3clmul.s
tool() { compgen -c "$1" | grep -E "^$1(-[0-9]+)?\$" | sort -V | tail -1; }
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# zero_aligns.py calls llvm-objdump and llvm-readelf by those names.
mkdir -p "$work/bin"
for t in llvm-objdump llvm-readelf; do ln -s "$(command -v "$(tool $t)")" "$work/bin/$t"; done
PATH=$work/bin:$PATH python3 -B "$formal/Proofs/lean_sig_asm/ingest/zero_aligns.py" "$asm" x86_64 \
  Bridge/rustc_prover/ingest/wrappers.sh >"$here/prover-x86_64.aligns"

python3 -B "$here/forms.py" "$asm" "$work"
(cd "$bridge" && lake build -q Kraken.X64.Parser && lake env lean --run "$here/ParseForms.lean" "$work/forms.txt" "$work/rejected.txt")
mkdir -p "$work/out/rustc_prover/ingest"
python3 -B "$here/wrappers.py" "$work/uses.tsv" "$work/rejected.txt" "$(tool llvm-cxxfilt)" "$work/out"
# The functions whose ingestion splits into parts, each part a module of its own.
(cd "$bridge" && lake build -q Bridge.RustcIngest.X64 &&
  lake env lean --run "$here/Parts.lean" "$asm" "$here/prover-x86_64.aligns" \
    "$work/out/rustc_prover/ingest/prover-names.txt" "$work/parts.txt")
python3 -B "$here/wrappers.py" "$work/uses.tsv" "$work/rejected.txt" "$(tool llvm-cxxfilt)" "$work/out" "$work/parts.txt"

if [[ ${1:-} == --check ]]; then
  diff -r "$work/out/ProverX64V3Clmul/Code" "$bridge/ProverX64V3Clmul/Code"
  diff "$work/out/rustc_prover/ingest/prover-names.txt" "$here/prover-names.txt"
  echo "prover wrappers up to date"
else
  rm -rf "$bridge/ProverX64V3Clmul/Code"
  mkdir -p "$bridge/ProverX64V3Clmul"
  cp -R "$work/out/ProverX64V3Clmul/Code" "$bridge/ProverX64V3Clmul/Code"
  cp "$work/out/rustc_prover/ingest/prover-names.txt" "$here/prover-names.txt"
fi
