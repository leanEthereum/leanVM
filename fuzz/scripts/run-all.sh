#!/usr/bin/env bash
# Runs a campaign on every target at once, sharing the host: one build, one store, then `campaign.sh` per target with
# its share of the jobs and the memory, its memory logged, each target triaged at the end.
#
# Usage: run-all.sh [--hours H] [--jobs-per-target N] [--mem-gb G] [--targets "isa aggregate child guest"] [--shared]
#   --mem-gb   the memory the campaigns may use together (default 70% of what is available), split evenly
#   --shared   leaves CPU placement to the scheduler (AFL_NO_AFFINITY), for a host others use too
#
# Run it under a cap, so that nothing it starts can take the host down:
#   systemd-run --user --unit=fuzz -p MemoryMax=<G>G -p MemorySwapMax=0 [-p CPUQuota=<threads>00%] -p Nice=19 \
#     -E PATH="$PATH" -E HOME="$HOME" fuzz/scripts/run-all.sh --mem-gb <G> ...
# Exit code: 1 if a target's triage found something, 0 otherwise.
set -euo pipefail
FUZZ=$(cd "$(dirname "$0")/.." && pwd)

usage() {
  echo "usage: run-all.sh [--hours H] [--jobs-per-target N] [--mem-gb G] [--targets LIST] [--shared]" >&2
  exit 2
}

hours=24 jobs="" mem_gb="" targets="isa aggregate child guest"
while [ $# -gt 0 ]; do
  case $1 in
    --hours) hours=$2; shift 2 ;;
    --jobs-per-target) jobs=$2; shift 2 ;;
    --mem-gb) mem_gb=$2; shift 2 ;;
    --targets) targets=$2; shift 2 ;;
    --shared) export AFL_NO_AFFINITY=1; shift ;;
    *) usage ;;
  esac
done
read -ra list <<<"$targets"
n=${#list[@]}
[ "$n" -ge 1 ] || usage
[ -n "$jobs" ] || jobs=$((($(nproc) - 2) / n))
[ "$jobs" -ge 1 ] || jobs=1
[ -n "$mem_gb" ] || mem_gb=$(awk '/^MemAvailable:/ { printf "%d", $2 / 1048576 * 0.7 }' /proc/meminfo)

out=$FUZZ/out/run-all
mkdir -p "$out"
log=$out/mem.log
: >"$log"

# This script's cgroup, which holds every process it starts.
cgroup=/sys/fs/cgroup$(sed -n 's/^0:://p' /proc/self/cgroup)
(
  while :; do
    used=$(($(cat "$cgroup/memory.current" 2>/dev/null || echo 0) >> 30))
    avail=$(awk '/^MemAvailable:/ { printf "%d", $2 / 1048576 }' /proc/meminfo)
    echo "$(date +%FT%T) used=${used}G host_available=${avail}G afl=$(pgrep -c afl-fuzz || true)" >>"$log"
    sleep 30
  done
) &
watcher=$!
trap 'kill $watcher 2>/dev/null || true' EXIT

echo "run-all.sh: ${list[*]} for ${hours}h, $jobs jobs and $((mem_gb / n)) GiB each; memory in $log"
build_args=(--cmplog)
[ "$(uname -m)" != x86_64 ] || build_args+=(--asan)
"$FUZZ/scripts/build.sh" "${build_args[@]}" >"$out/build.log" 2>&1
# The store once, before the campaigns, which would otherwise each rebuild a stale one at the same time.
store=${LEANVM_FUZZ_STORE:-$FUZZ/out/store}
rc=0
"$FUZZ/target/release/leanvm-fuzz-replay" --target child --max-inputs 0 /dev/null >/dev/null 2>&1 || rc=$?
[ "$rc" != 2 ] || "$FUZZ/target/release/leanvm-fuzz-seed" store --out "$store" >"$out/store.log" 2>&1

pids=()
for t in "${list[@]}"; do
  LEANVM_FUZZ_MEM_GB=$((mem_gb / n)) "$FUZZ/scripts/campaign.sh" "$t" --hours "$hours" --jobs "$jobs" \
    >"$out/$t.log" 2>&1 &
  pids+=($!)
done

found=0
for i in "${!list[@]}"; do
  rc=0
  wait "${pids[$i]}" || rc=$?
  t=${list[$i]}
  echo "run-all.sh: $t: $(grep -aE '^triage:' "$out/$t.log" | tail -n 1) (exit $rc)"
  [ "$rc" = 0 ] || found=1
done
exit "$found"
