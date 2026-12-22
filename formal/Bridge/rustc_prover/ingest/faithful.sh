#!/usr/bin/env bash
# Checks the ingested functions of the prover pin against the assembly they come from (`../build.sh` writes it):
# Kraken's printer prints each ingested function (a program `printer.py` writes), and `split.py` takes the same functions'
# text out of rustc's assembly; both are assembled with each function in a section of its own, and
# `Proofs/lean_vm_asm/ingest/compare.py` checks that every function has the same bytes and relocations in both.
# A function's references to other functions and to data are compared by name: each side leaves them undefined
# (`split.py` renames the local data labels both sides refer to, `.LCPI0_0` to `LCPI0_0`), as the ingestion keeps
# each function on its own. rustc's side keeps every alignment directive, so its bytes are the shipped ones; the
# ingestion drops those that pad zero bytes, without which the assembler can encode a jump shorter than rustc's bytes
# have it, so Kraken's print gives each direct jump the width it has there (`split.py`).
#
# Usage, from anywhere: ingest/faithful.sh (after ingest/wrappers.sh and a build of Bridge's `ProverX64V3ClmulCode`)
# Needs clang, llvm-nm and llvm-objdump (or their -NN names).
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
bridge=$(cd "$here/../.." && pwd)
formal=$(cd "$bridge/.." && pwd)
asm=$here/../shim/asm/prover-x86v3clmul.s
target=x86_64-unknown-linux-gnu  # split.py assembles rustc's side for this target too
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

python3 -B "$here/printer.py" "$here/prover-names.txt" >"$tmp/Print.lean"
(cd "$bridge" && lake build -q Kraken.X64.PrintATT && lake env lean --run "$tmp/Print.lean" "$tmp/printed.s")
tool() { compgen -c "$1" | grep -E "^$1(-[0-9]+)?\$" | sort -V | tail -1; }
python3 -B "$here/split.py" "$asm" "$here/prover-names.txt" "$tmp/printed.s" "$(tool llvm-objdump)" \
  "$tmp/rustc-fns.s" "$tmp/rustc.o" "$tmp/ingested.s"
clang --target=$target -c "$tmp/ingested.s" -o "$tmp/ingested.o"
nm=$(tool llvm-nm)
extern=()
while read -r sym; do extern+=(--allow-extern "$sym"); done < <("$nm" -u "$tmp/ingested.o" | awk '{ print $2 }')
# Every function `prover-names.txt` marks ingested is compared: a function the print leaves out fails.
entries=()
while read -r sym; do entries+=(--entry "$sym"); done < <(awk '!/^#/ && $4 == 1 { print $1 }' "$here/prover-names.txt")
python3 -B "$formal/Proofs/lean_vm_asm/ingest/compare.py" "${entries[@]}" "${extern[@]}" "$tmp/rustc.o" "$tmp/ingested.o"
