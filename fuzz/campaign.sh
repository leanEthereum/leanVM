#!/usr/bin/env bash
# One command for a dedicated machine: the supervised campaign over every target, and optionally libFuzzer jobs on the
# cheap targets beside it, both reading and writing the same corpus under $OUT.
#
#   fuzz/campaign.sh [--duration 24h] [--jobs N] [--tiers] [--release-jobs R] [--libfuzzer-jobs M] [--out DIR]
#                    [-- extra `run` args]
#
# --release-jobs (1 by default) runs that many more workers on a build of the `release` profile, what ships (thin LTO,
# no overflow checks), under $OUT-release: the `fuzz` profile's checks change the code the optimizer sees.
# --tiers builds every CPU tier (`cpu_tiers`, `scripts/tier-rustc`, an x86-64 or generic aarch64 baseline), so the
# workers prove in each tier this CPU runs. libFuzzer needs `cargo install cargo-fuzz` and a nightly toolchain; with
# --libfuzzer-jobs 0 (the default) it is not used.
set -euo pipefail
cd "$(dirname "$0")/.."
OUT=fuzz-out
DURATION=""
JOBS=""
TIERS=0
RELEASE_JOBS=1
LIBFUZZER_JOBS=0
SLICE=1800
EXTRA=()
while [[ $# -gt 0 ]]; do
  case "$1" in
    --out) OUT=$2; shift 2 ;;
    --duration) DURATION=$2; shift 2 ;;
    --jobs) JOBS=$2; shift 2 ;;
    --tiers) TIERS=1; shift ;;
    --release-jobs) RELEASE_JOBS=$2; shift 2 ;;
    --libfuzzer-jobs) LIBFUZZER_JOBS=$2; shift 2 ;;
    --libfuzzer-slice) SLICE=$2; shift 2 ;;
    --) shift; EXTRA=("$@"); break ;;
    *) echo "unknown argument $1" >&2; exit 2 ;;
  esac
done
mkdir -p "$OUT"
# build PROFILE: the binary's path.
build() {
  if [[ $TIERS == 1 ]]; then
    [[ $(uname -m) == x86_64 ]] && BASE=x86-64 || BASE=generic
    RUSTFLAGS="-C target-cpu=$BASE" RUSTC_WRAPPER=$PWD/scripts/tier-rustc \
      cargo build --profile "$1" -p leanvm-fuzz --features cpu_tiers --target-dir target/tiers >&2
    echo "target/tiers/$1/leanvm-fuzz"
  else
    cargo build --profile "$1" -p leanvm-fuzz >&2
    echo "target/$1/leanvm-fuzz"
  fi
}
BIN=$(build fuzz)
[[ "$RELEASE_JOBS" -gt 0 ]] && RELEASE_BIN=$(build release)

ARGS=(run --out "$OUT")
[[ -n "$DURATION" ]] && ARGS+=(--duration "$DURATION")
[[ -n "$JOBS" ]] && ARGS+=(--jobs "$JOBS")
"$BIN" "${ARGS[@]}" "${EXTRA[@]}" &
SUPERVISOR=$!
trap 'kill $SUPERVISOR 2>/dev/null; kill $(jobs -p) 2>/dev/null; wait' EXIT INT TERM
if [[ "$RELEASE_JOBS" -gt 0 ]]; then
  ARGS=(run --out "$OUT-release" --jobs "$RELEASE_JOBS")
  [[ -n "$DURATION" ]] && ARGS+=(--duration "$DURATION")
  "$RELEASE_BIN" "${ARGS[@]}" "${EXTRA[@]}" &
fi

if [[ "$LIBFUZZER_JOBS" -gt 0 ]]; then
  # The cheap targets: where coverage guidance pays and a case is microseconds.
  mapfile -t TARGETS < <("$BIN" list | awk '$2 == "cheap" {print $1}')
  (cd fuzz && cargo +nightly fuzz build -O --debug-assertions target)
  END=$(( $(date +%s) + $(echo "${DURATION:-0}" | sed 's/s$//;s/m$/*60/;s/h$/*3600/;s/d$/*86400/' | bc) ))
  for ((j = 0; j < LIBFUZZER_JOBS; j++)); do
    (
      i=$j
      while [[ -z "$DURATION" || $(date +%s) -lt $END ]]; do
        t=${TARGETS[$((i % ${#TARGETS[@]}))]}
        mkdir -p "$OUT/corpus/$t" "$OUT/libfuzzer/$t"
        (cd fuzz && LEANVM_FUZZ_TARGET=$t cargo +nightly fuzz run -O --debug-assertions target "../$OUT/corpus/$t" -- \
          -max_total_time="$SLICE" -artifact_prefix="../$OUT/libfuzzer/$t/" -print_final_stats=1) \
          >> "$OUT/libfuzzer/$t/log.txt" 2>&1 || true
        i=$((i + LIBFUZZER_JOBS))
      done
    ) &
  done
fi
wait $SUPERVISOR
