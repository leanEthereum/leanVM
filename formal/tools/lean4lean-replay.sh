#!/usr/bin/env bash
# Checks named constants of a built Lake project with Lean4Lean, a second implementation of Lean's
# kernel, written in Lean.
#
#   formal/tools/lean4lean-replay.sh [-j N] DIR CONSTANT...
#
# For each CONSTANT, `leanexport` (Lean's exporter, from the toolchain of `DIR`) writes the constant
# and every declaration it reaches, in Lean's NDJSON export format, from the environment of the
# module whose name is the constant's without its last component. Lean4Lean (`lean4lean --import`)
# then adds every declaration of the export, through its own kernel, to an empty environment. Unlike
# `kernel-replay.sh`, this checks the whole closure, Lean's core library and Mathlib included, and
# none of it through Lean's kernel. It checks only what the export holds, as `leanexport` printed it.
#
# Lean4Lean is built at the pinned revision `LEAN4LEAN_REV` into `$LEAN4LEAN_REPLAY_CACHE`
# (default: `$XDG_CACHE_HOME/lean4lean-replay`), once. Its toolchain must be that of `DIR`: a
# toolchain bump moves `LEAN4LEAN_REV` to the Lean4Lean revision of the new toolchain.
#
# The exports run one at a time; the replays run as each export ends, N at a time (`-j N`, default:
# the number of processors, at most the number of constants). Each export is deleted once replayed.
#
# Prints, in the order of the arguments, each constant's verdict, the number of declarations
# checked and the export's SHA-256, after the tools' revisions and the SHA-256 of their binaries.
# Exits 0 only if Lean4Lean accepts every export.
set -euo pipefail

# `digama0/lean4lean`, branch `arena-v4.36.0`: `--import` reads an NDJSON export. Its manifest pins
# the export parser (`leanprover/lean4export`) and Batteries.
LEAN4LEAN_REPO=https://github.com/digama0/lean4lean
LEAN4LEAN_REV=932afa1419f8c9f21717cb01578cdd4d709df6be
# Lean's kernel bounds its lazy delta reduction by no fuel; Lean4Lean bounds it by
# `FuelConfig.lazyDelta`, whose default the KeccakF proofs exceed. This bound only stops a runaway
# reduction.
LAZY_DELTA=100000

usage() {
  echo "usage: lean4lean-replay.sh [-j N] DIR CONSTANT..." >&2
  exit 2
}

jobs=$(getconf _NPROCESSORS_ONLN)
while [ $# -gt 0 ]; do
  case $1 in
    -j|--jobs) [ $# -ge 2 ] || usage; jobs=$2; shift 2 ;;
    -j*) jobs=${1#-j}; shift ;;
    --jobs=*) jobs=${1#--jobs=}; shift ;;
    --) shift; break ;;
    -*) usage ;;
    *) break ;;
  esac
done
[ $# -ge 2 ] || usage
[[ $jobs =~ ^[1-9][0-9]*$ ]] || usage
dir=$1
shift
[ "$jobs" -le $# ] || jobs=$#
[ -f "$dir/lakefile.toml" ] || [ -f "$dir/lakefile.lean" ] || { echo "error: $dir: not a Lake project" >&2; exit 2; }
dir=$(cd "$dir" && pwd)
for constant in "$@"; do
  [ "${constant%.*}" != "$constant" ] || { echo "error: $constant: no module prefix" >&2; exit 2; }
done

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

cache=${LEAN4LEAN_REPLAY_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/lean4lean-replay}
tool=$cache/$LEAN4LEAN_REV
if [ ! -x "$tool/lean4lean" ]; then
  rm -rf "$tool"
  mkdir -p "$tool"
  git init -q "$tool/src"
  git -C "$tool/src" fetch -q --depth 1 "$LEAN4LEAN_REPO" "$LEAN4LEAN_REV"
  git -C "$tool/src" checkout -q FETCH_HEAD
  if ! (cd "$tool/src" && lake build lean4lean) > "$work/log" 2>&1; then
    echo "error: Lean4Lean $LEAN4LEAN_REV does not build:" >&2
    cat "$work/log" >&2
    exit 1
  fi
  jq -r '.packages[] | "\(.name) \(.rev)"' "$tool/src/lake-manifest.json" > "$tool/manifest"
  cp "$tool/src/lean-toolchain" "$tool/lean-toolchain"
  cp "$tool/src/.lake/build/bin/lean4lean" "$tool/lean4lean"
  rm -rf "$tool/src"
fi
if [ "$(cat "$tool/lean-toolchain")" != "$(cat "$dir/lean-toolchain")" ]; then
  echo "error: Lean4Lean $LEAN4LEAN_REV builds on $(cat "$tool/lean-toolchain"), $dir on $(cat "$dir/lean-toolchain")" >&2
  exit 1
fi

# `lake` and `leanexport` run in `$dir`, so that elan picks the project's toolchain.
cd "$dir"
exporter=$(elan which leanexport)
echo "toolchain: $(cat lean-toolchain), leanexport sha256 $(sha256sum < "$exporter" | cut -d' ' -f1)"
echo "lean4lean: $LEAN4LEAN_REPO $LEAN4LEAN_REV, sha256 $(sha256sum < "$tool/lean4lean" | cut -d' ' -f1)"
sed 's/^/  /' "$tool/manifest"

# Replays the export `$work/$1.ndjson` of the constant `$2`, then deletes it. Writes the verdict to
# `$work/$1.out`, or the rejection to `$work/$1.err`.
replay() {
  local i=$1 constant=$2 sha status=0 n
  sha=$(sha256sum < "$work/$i.ndjson" | cut -d' ' -f1)
  "$tool/lean4lean" --import "--config:lazyDelta=$LAZY_DELTA" "$work/$i.ndjson" > "$work/$i.log" 2>&1 || status=$?
  rm "$work/$i.ndjson"
  n=$(sed -n 's/^checked \([0-9]*\) declarations$/\1/p' "$work/$i.log")
  if [ "$status" = 0 ] && [ "${n:-0}" -gt 0 ]; then
    echo "$constant: accepted, $n declarations, export sha256 $sha" > "$work/$i.out"
  else
    { echo "error: $constant: Lean4Lean rejects the export (sha256 $sha), exit status $status:"; cat "$work/$i.log"; } \
      > "$work/$i.err"
  fi
}

constants=("$@")
running=0
for i in "${!constants[@]}"; do
  constant=${constants[$i]}
  # `leanexport` panics on a constant that the environment lacks; abort, so that it exits non-zero.
  if ! LEAN_ABORT_ON_PANIC=1 lake env leanexport "${constant%.*}" -- "$constant" > "$work/$i.ndjson" 2> "$work/$i.log"; then
    { echo "error: $constant: leanexport fails:"; cat "$work/$i.log"; } > "$work/$i.err"
    rm "$work/$i.ndjson"
    continue
  fi
  if [ "$running" = "$jobs" ]; then
    wait -n
    running=$((running - 1))
  fi
  replay "$i" "$constant" &
  running=$((running + 1))
done
wait

failed=0
for i in "${!constants[@]}"; do
  if [ -f "$work/$i.out" ]; then
    cat "$work/$i.out"
  else
    cat "$work/$i.err" >&2
    failed=$((failed + 1))
  fi
done
if [ "$failed" != 0 ]; then
  echo "error: $failed of $# constants fail the Lean4Lean replay" >&2
  exit 1
fi
echo "Lean4Lean accepts $# constants"
