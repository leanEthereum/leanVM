#!/usr/bin/env bash
# Replays the modules of built Lake projects through Lean's kernel.
#
#   formal/tools/kernel-replay.sh [--jobs N] [--workspace WS] DIR...
#
# The replay checks a module's exports against its full declarations, then adds the full
# declarations through the kernel with the same import visibility as the batch build. A false
# theorem added without the kernel fails here even if `#print axioms` lists no axiom for it.
# The modules of a project `DIR` are those that `DIR` builds and has a source file for, and the
# modules of their import closure in the `Kraken` package (`KernelReplay.lean`, mode `list`). A
# project whose `lake-manifest.json` names `Kraken` fails unless `DIR/.lake/packages/Kraken` holds
# built modules that its modules import. `--jobs N` (default: the number of processors) runs
# N replays at a time. Each module runs in its own process with a timeout. `--workspace WS` reads every
# project's compiled modules through the workspace of the project `WS` (its `LEAN_PATH`), which built
# them as its dependencies: guest's (`apps/aggregation`) builds leanVM's proof projects into their own
# directories, whose own workspaces hold no package.
#
# Exits 0 only if the kernel accepts every module, and then prints `replayed N modules`.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)

usage() {
  echo "usage: kernel-replay.sh [--jobs N] [--workspace WS] DIR..." >&2
  exit 2
}

jobs=$(getconf _NPROCESSORS_ONLN)
workspace=
while [ $# -gt 0 ]; do
  case $1 in
    --jobs) [ $# -ge 2 ] || usage; jobs=$2; shift 2 ;;
    --jobs=*) jobs=${1#--jobs=}; shift ;;
    --workspace) [ $# -ge 2 ] || usage; workspace=$2; shift 2 ;;
    --workspace=*) workspace=${1#--workspace=}; shift ;;
    --) shift; break ;;
    -*) usage ;;
    *) break ;;
  esac
done
[ $# -ge 1 ] || usage
[[ $jobs =~ ^[1-9][0-9]*$ ]] || usage

if command -v timeout > /dev/null; then
  export KERNEL_REPLAY_TIMEOUT=timeout
elif command -v gtimeout > /dev/null; then
  export KERNEL_REPLAY_TIMEOUT=gtimeout
else
  echo "error: kernel-replay.sh requires GNU timeout (timeout or gtimeout)" >&2
  exit 1
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [ -n "$workspace" ]; then
  [ -f "$workspace/lakefile.toml" ] || [ -f "$workspace/lakefile.lean" ] || { echo "error: $workspace: not a Lake project" >&2; exit 2; }
  workspace_path=$(cd "$workspace" && lake env printenv LEAN_PATH)
fi

# Replays one module and reports its result as it finishes.
# Its output goes to `$KERNEL_REPLAY_OUT/ok/<module>` or `$KERNEL_REPLAY_OUT/failed/<module>`.
replay_one() {
  local module=$1 log=$KERNEL_REPLAY_OUT/$1 status=0 result=ok start=$SECONDS elapsed
  "$KERNEL_REPLAY_TIMEOUT" --kill-after=10s 1800s "$KERNEL_REPLAY_BIN" replay "$KERNEL_REPLAY_PATH" "$module" \
    > "$log" 2>&1 || status=$?
  elapsed=$((SECONDS - start))
  if [ "$status" = 0 ]; then
    mv "$log" "$KERNEL_REPLAY_OUT/ok/" || return
  else
    result=failed
    if [ "$status" = 124 ]; then result=timeout; fi
    printf 'exit status %s\n' "$status" >> "$log" || return
    printf 'error: %s: the kernel replay rejects %s:\n%s\n' "$KERNEL_REPLAY_DIR" "$module" "$(<"$log")" >&2
    mv "$log" "$KERNEL_REPLAY_OUT/failed/" || return
  fi
  printf 'replay\t%s\t%s\t%s\t%s\n' "$KERNEL_REPLAY_DIR" "$module" "$elapsed" "$result"
}
export -f replay_one
export KERNEL_REPLAY_BIN=$work/kernel-replay
built_prefix=

total=0
failed=0
for dir in "$@"; do
  [ -f "$dir/lakefile.toml" ] || [ -f "$dir/lakefile.lean" ] || { echo "error: $dir: not a Lake project" >&2; exit 2; }
  dir=$(cd "$dir" && pwd)
  # Elan selects the toolchain for this project.
  cd "$dir"
  export KERNEL_REPLAY_DIR=$dir
  export KERNEL_REPLAY_PATH LEAN_SYSROOT
  LEAN_SYSROOT=$(lean --print-prefix)
  if [ "$LEAN_SYSROOT" != "$built_prefix" ]; then
    LEAN_PATH= lean --root="$here" --c="$work/KernelReplay.c" "$here/KernelReplay.lean"
    leanc -O2 -o "$KERNEL_REPLAY_BIN" "$work/KernelReplay.c"
    built_prefix=$LEAN_SYSROOT
  fi
  if [ -n "$workspace" ]; then
    KERNEL_REPLAY_PATH=$workspace_path
  else
    KERNEL_REPLAY_PATH=$(lake env printenv LEAN_PATH)
  fi
  packages=()
  if [ -f lake-manifest.json ] && grep -Eq '"name": *"Kraken"' lake-manifest.json; then
    packages+=("$dir/.lake/packages/Kraken/.lake/build/lib/lean")
  fi
  "$KERNEL_REPLAY_BIN" list "$KERNEL_REPLAY_PATH" "$dir" ${packages[@]+"${packages[@]}"} \
    > "$work/list"
  n=$(wc -l < "$work/list")
  if [ "$n" = 0 ]; then
    echo "error: $dir: the kernel replay listed no modules" >&2
    exit 1
  fi
  export KERNEL_REPLAY_OUT=$work/out
  rm -rf "$KERNEL_REPLAY_OUT"
  mkdir -p "$KERNEL_REPLAY_OUT/ok" "$KERNEL_REPLAY_OUT/failed"
  if ! xargs -P "$jobs" -L 1 bash -c 'replay_one "$@"' _ < "$work/list"; then
    echo "error: $dir: the kernel replay dispatch failed" >&2
    exit 1
  fi
  rejected=$(find "$KERNEL_REPLAY_OUT/failed" -type f | wc -l)
  ok=$(find "$KERNEL_REPLAY_OUT/ok" -type f | wc -l)
  if [ $((ok + rejected)) != "$n" ]; then
    echo "error: $dir: counted $((ok + rejected)) replay results for $n modules" >&2
    exit 1
  fi
  failed=$((failed + rejected))
  if [ "$rejected" = 0 ]; then
    echo "$dir: replayed $n modules"
  fi
  total=$((total + n))
  cd - > /dev/null
done
if [ "$failed" != 0 ]; then
  echo "error: $failed of $total modules fail the kernel replay" >&2
  exit 1
fi
echo "replayed $total modules"
