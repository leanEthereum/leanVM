#!/usr/bin/env bash
# The read-only data the prover's entry points read (`rodata-closure.py`) against the Lean table lists: the report of the
# pinned assembly (`../build.sh` writes it) on standard output, and with `--check` a failure when a contract
# `rodata-contracts.json` marks `clean` has a label its closure reads missing from its lists or an alignment mismatch.
# Usage, from anywhere: ingest/rodata.sh [--check]
set -euo pipefail

case ${1:-} in
  "" | --check) ;;
  *) echo "usage: $0 [--check]" >&2; exit 2 ;;
esac

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
asm=$here/../shim/asm/prover-x86v3clmul.s
[[ -f $asm ]] || { echo "rodata.sh: no pinned assembly at $asm (run ../build.sh)" >&2; exit 1; }
python3 -B "$here/rodata-closure.py" "$asm" --check "$here/rodata-contracts.json" ${1:+--fail-on-missing}
