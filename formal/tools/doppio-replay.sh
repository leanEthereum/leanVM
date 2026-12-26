#!/usr/bin/env bash
# Checks named constants of a built Lake project with Doppio, a proof checker in x86-64 assembly.
#
#   formal/tools/doppio-replay.sh [--jobs N] DIR MODULE CONSTANT...
#
# For each CONSTANT, `leanexport` (Lean's exporter, from the toolchain of `DIR`) writes the constant and
# every declaration it reaches from the environment of `MODULE`. Doppio then checks the export from
# nothing. Unlike `kernel-replay.sh`, this checks the whole closure, Lean's library and Mathlib
# included, and none of it through Lean's kernel. It checks only what the export holds.
#
# Doppio (https://github.com/leanprover/doppio) is a research preview. A Lean theorem about the bytes of
# its executable says that a file it accepts has a model, so none of its theorems proves `False`, and that
# the file uses neither `sorry` nor an axiom beyond Lean's own. The script fetches the executable at
# `DOPPIO_REV` into `$DOPPIO_CACHE` (default: `$XDG_CACHE_HOME/doppio`) and runs it only if its SHA-256
# is `DOPPIO_SHA256`, the one that the theorem names.
#
# Doppio may decline a correct export: one with a very long number, or with more declarations or
# expressions than its tables hold. That fails here too, with a message that says so.
#
# Exits 0 only if Doppio accepts every export, and then prints `Doppio accepts N constants`.
set -euo pipefail

DOPPIO_REV=519cff12133ef034313107a7b46c8822be52f905
DOPPIO_SHA256=ad803a392c206e5ace44983dac0fac5e2b6b59371b280e47b41e69c58fa17bfa

usage() {
  echo "usage: doppio-replay.sh [--jobs N] DIR MODULE CONSTANT..." >&2
  exit 2
}

jobs=1
while [ $# -gt 0 ]; do
  case $1 in
    --jobs) [ $# -ge 2 ] || usage; jobs=$2; shift 2 ;;
    --jobs=*) jobs=${1#--jobs=}; shift ;;
    --) shift; break ;;
    -*) usage ;;
    *) break ;;
  esac
done
[ $# -ge 3 ] || usage
[[ $jobs =~ ^[1-9][0-9]*$ ]] || usage
dir=$1
export DOPPIO_MODULE=$2
shift 2
[ -f "$dir/lakefile.toml" ] || [ -f "$dir/lakefile.lean" ] || { echo "error: $dir: not a Lake project" >&2; exit 2; }
[ "$(uname -sm)" = "Linux x86_64" ] || { echo "error: Doppio runs on x86-64 Linux" >&2; exit 2; }

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export DOPPIO_WORK=$work

export DOPPIO=${DOPPIO_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/doppio}/$DOPPIO_SHA256
if [ ! -x "$DOPPIO" ]; then
  curl --proto '=https' -sSfL -o "$work/doppio" \
    "https://raw.githubusercontent.com/leanprover/doppio/$DOPPIO_REV/checker/bin/doppio"
  chmod +x "$work/doppio"
  mkdir -p "$(dirname "$DOPPIO")"
  mv "$work/doppio" "$DOPPIO"
fi
[ "$(sha256sum < "$DOPPIO")" = "$DOPPIO_SHA256  -" ] || { echo "error: $DOPPIO: not the pinned executable" >&2; exit 1; }

# Exports the constant `$1` and checks it.
check_one() {
  local constant=$1 export=$DOPPIO_WORK/$1.ndjson status=0 start=$SECONDS id name part verdict
  # On a constant that the environment lacks, `leanexport` panics and goes on: abort it.
  if ! LEAN_ABORT_ON_PANIC=1 leanexport "$DOPPIO_MODULE" -- "$constant" > "$export" 2> "$export.log"; then
    printf 'error: %s: leanexport fails:\n%s\n' "$constant" "$(head -c 2000 "$export.log")" >&2
    return 1
  fi
  # The constant is the last declaration of its export. Its name is spelled by the chain of name entries.
  id=$(tail -n 1 "$export" | sed -n 's/.*"name":\([0-9]*\),"type".*/\1/p')
  name=
  while [ -n "$id" ] && [ "$id" != 0 ]; do
    part=$(LC_ALL=C grep -m 1 "^{\"in\":$id," "$export")
    name=$(sed 's/.*"\(str\|i\)":"\{0,1\}\([^"}]*\)"\{0,1\}}}$/\2/' <<< "$part")${name:+.$name}
    id=$(sed 's/.*"pre":\([0-9]*\).*/\1/' <<< "$part")
  done
  if [ "$name" != "$constant" ]; then
    printf 'error: %s: the export ends with %s\n' "$constant" "${name:-no declaration}" >&2
    return 1
  fi
  "$DOPPIO" "$export" > "$export.log" 2>&1 || status=$?
  case $status in
    0) verdict= ;;
    1) verdict="Doppio rejects the export" ;;
    2) verdict="Doppio declines the export: it uses sorry, an axiom beyond Lean's own, or something Doppio does not support" ;;
    3) verdict="Doppio gives no verdict: it ran out of room" ;;
    *) verdict="Doppio does not run (exit status $status): $(head -c 2000 "$export.log")" ;;
  esac
  if [ -n "$verdict" ]; then
    printf 'error: %s: %s\n' "$constant" "$verdict" >&2
    return 1
  fi
  printf 'doppio\t%s\t%s bytes\t%ss\taccepted\n' "$constant" "$(stat -c %s "$export")" "$((SECONDS - start))"
  rm "$export"
}
export -f check_one

# Elan selects the toolchain for this project.
cd "$dir"
if ! printf '%s\n' "$@" | lake env xargs -P "$jobs" -I '{}' bash -c 'check_one "$1" || exit 1' _ '{}'; then
  echo "error: Doppio does not accept every constant" >&2
  exit 1
fi
echo "Doppio accepts $# constants"
