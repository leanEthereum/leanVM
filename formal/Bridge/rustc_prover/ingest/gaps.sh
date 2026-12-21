#!/usr/bin/env bash
# The Kraken gap report of the pinned assembly (`../build.sh` writes it first): every instruction whose form a Kraken
# checkout's x86-64 parser rejects, by component and by mnemonic, as Markdown on standard output.
#
# Usage: ingest/gaps.sh KRAKEN_DIR [WORK_DIR]
#
# KRAKEN_DIR is a Kraken checkout with `Kraken.X64.Parser` built (`lake build Kraken.X64.Parser`). Needs python3 and
# llvm-cxxfilt (or llvm-cxxfilt-NN) for Rust's v0 symbols.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
kraken=$(cd "$1" && pwd)
work=${2:-$(mktemp -d)}
mkdir -p "$work"
demangler=$(compgen -c llvm-cxxfilt | sort -V | tail -1)
[[ -n $demangler ]] || { echo "no llvm-cxxfilt" >&2; exit 1; }

python3 -B "$here/forms.py" "$here/../shim/asm/prover-x86v3clmul.s" "$work"
(cd "$kraken" && lake env lean --run "$here/ParseForms.lean" "$work/forms.txt" "$work/rejected.txt")
python3 -B "$here/gaps.py" "$work/uses.tsv" "$work/rejected.txt" "$demangler" \
  "$(git -C "$kraken" log -1 --format='%h (%s)')"
