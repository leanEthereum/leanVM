#!/usr/bin/env bash
# Runs a command under GDB and checks that it enters the proved code in a linked ELF.
#
# Checks `ELF` with `check-linked-elf-{x64,arm}` (by its machine; with `--scheme xmss` first,
# `check-linked-elf-xmss-{x64,arm}`), breaks without stopping at the entry of each wrapper the
# checker selects (`sphincs_verify` or `xmss_verify` with `--wrappers none`), runs `CMD`, and exits
# 0 only if `CMD` exits 0 and enters one of them at least once. Options before `ELF` go to the
# checker, such as `--wrappers bool`. Needs `gdb`, and the checker built in `.lake/build/bin`.
# Use --vm for leanvm_verify or --checker PATH for a separately built checker.
#
# Usage: formal/Proofs/lean_sig_asm/run/assert-proved-entry.sh [--scheme sphincs|xmss] [--vm] [--checker PATH] [CHECKER-OPTION...] ELF -- CMD [ARGS...]
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
usage="usage: $0 [--scheme sphincs|xmss] [--vm] [--checker PATH] [CHECKER-OPTION...] ELF -- CMD [ARGS...]"

scheme=sphincs
if [[ ${1:-} == --scheme ]]; then
  scheme=${2:?$usage}
  shift 2
fi
checker_args=()
capture_args=()
elf=""
while [[ $# -gt 0 && $1 != "--" ]]; do
  if [[ -n $elf ]]; then
    echo "$usage" >&2
    exit 2
  fi
  case $1 in
    --vm) capture_args+=("$1"); shift ;;
    --checker) capture_args+=("$1" "${2:?$usage}"); shift 2 ;;
    --wrappers | --entry-hint) checker_args+=("--checker-arg=$1" "--checker-arg=${2:?$usage}"); shift 2 ;;
    -*) checker_args+=("--checker-arg=$1"); shift ;;
    *) elf=$1; shift ;;
  esac
done
if [[ -z $elf || $# -lt 2 ]]; then
  echo "$usage" >&2
  exit 2
fi
shift

exec python3 "$here/capture_live_snapshot.py" --assert-entry --scheme "$scheme" --elf "$elf" \
  "${capture_args[@]}" "${checker_args[@]}" -- "$@"
