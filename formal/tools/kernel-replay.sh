#!/usr/bin/env bash
# Replays the modules of built Lake projects through Lean's kernel.
#
#   formal/tools/kernel-replay.sh [--jobs N] DIR...
#
# The replay adds each constant of a module again, through the kernel, to the environment of the
# module's imports. A constant that the build added without the kernel (`debug.skipKernelTC`, a
# metaprogram that writes the environment) fails here, though `#print axioms` lists no axiom for it.
# The modules of a project `DIR` are those that `DIR` builds and has a source file for, and the
# modules of their import closure in the `Kraken` package (`KernelReplay.lean`, mode `list`). A
# project whose `lake-manifest.json` names `Kraken` fails unless `DIR/.lake/packages/Kraken` holds
# built modules that its modules import. A
# module is replayed by `leanchecker MODULE`, which also replays at once each module whose name
# extends `MODULE` and crashes on such a module: `KernelReplay.lean`, mode `replay`, replays that
# module alone. `--jobs N` (default: the number of processors) runs N replays at a time.
#
# Exits 0 only if the kernel accepts every module, and then prints `replayed N modules`.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)

usage() {
  echo "usage: kernel-replay.sh [--jobs N] DIR..." >&2
  exit 2
}

jobs=$(getconf _NPROCESSORS_ONLN)
while [ $# -gt 0 ]; do
  case $1 in
    --jobs) [ $# -ge 2 ] || usage; jobs=$2; shift 2 ;;
    --jobs=*) jobs=${1#--jobs=}; shift ;;
    --) shift; break ;;
    -*) usage ;;
    *) break ;;
  esac
done
[ $# -ge 1 ] || usage
[[ $jobs =~ ^[1-9][0-9]*$ ]] || usage

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# Replays one module (`kind` is `module` or `prefix`, as `KernelReplay.lean list` prints). Its
# output goes to `$KERNEL_REPLAY_OUT/ok/<module>` or `$KERNEL_REPLAY_OUT/failed/<module>`.
replay_one() {
  local kind=$1 module=$2 status=0 log=$KERNEL_REPLAY_OUT/$2
  if [ "$kind" = module ]; then
    LEAN_PATH=$KERNEL_REPLAY_PATH leanchecker "$module" > "$log" 2>&1 || status=$?
  else
    LEAN_PATH= lean --run "$KERNEL_REPLAY_TOOLS/KernelReplay.lean" replay "$KERNEL_REPLAY_PATH" "$module" \
      > "$log" 2>&1 || status=$?
  fi
  if [ "$status" = 0 ]; then
    mv "$log" "$KERNEL_REPLAY_OUT/ok/"
  else
    echo "exit status $status" >> "$log"
    mv "$log" "$KERNEL_REPLAY_OUT/failed/"
  fi
}
export -f replay_one
export KERNEL_REPLAY_TOOLS=$here

total=0
failed=0
for dir in "$@"; do
  [ -f "$dir/lakefile.toml" ] || [ -f "$dir/lakefile.lean" ] || { echo "error: $dir: not a Lake project" >&2; exit 2; }
  dir=$(cd "$dir" && pwd)
  # `lean` and `leanchecker` run in `$dir`, so that elan picks the project's toolchain.
  cd "$dir"
  export KERNEL_REPLAY_PATH
  KERNEL_REPLAY_PATH=$(lake env printenv LEAN_PATH)
  packages=()
  if [ -f lake-manifest.json ] && grep -Eq '"name": *"Kraken"' lake-manifest.json; then
    packages+=("$dir/.lake/packages/Kraken/.lake/build/lib/lean")
  fi
  LEAN_PATH= lean --run "$here/KernelReplay.lean" list "$KERNEL_REPLAY_PATH" "$dir" ${packages[@]+"${packages[@]}"} \
    > "$work/list"
  n=$(wc -l < "$work/list")
  alone=$(grep -c '^prefix ' "$work/list" || true)
  export KERNEL_REPLAY_OUT=$work/out
  rm -rf "$KERNEL_REPLAY_OUT"
  mkdir -p "$KERNEL_REPLAY_OUT/ok" "$KERNEL_REPLAY_OUT/failed"
  xargs -P "$jobs" -L 1 bash -c 'replay_one "$@"' _ < "$work/list"
  rejected=0
  for f in "$KERNEL_REPLAY_OUT"/failed/*; do
    [ -e "$f" ] || continue
    echo "error: $dir: the kernel replay rejects ${f##*/}:" >&2
    cat "$f" >&2
    rejected=$((rejected + 1))
  done
  ok=$(find "$KERNEL_REPLAY_OUT/ok" -type f | wc -l)
  if [ $((ok + rejected)) != "$n" ]; then
    echo "error: $dir: $((n - ok - rejected)) of $n modules were not replayed" >&2
    exit 1
  fi
  failed=$((failed + rejected))
  echo "$dir: replayed $n modules ($alone of them alone, by KernelReplay.lean)"
  total=$((total + n))
  cd - > /dev/null
done
if [ "$failed" != 0 ]; then
  echo "error: $failed of $total modules fail the kernel replay" >&2
  exit 1
fi
echo "replayed $total modules"
