#!/usr/bin/env bash
# The fuzzer under sanitizers: memory errors and data races in the prover's `unsafe` (uninitialized buffers, the
# executor's pages, streaming copies, SIMD kernels, the thread pool). Linux, nightly with `rust-src`, all under $OUT.
#
#   fuzz/sanitize.sh [--duration 1h] [--out DIR] [--seed DIR] [--asan-jobs N] [--msan-jobs N] [--tsan-jobs N]
#                    [--tsan-max-threads T] [--libfuzzer-jobs M] [--slice S] [--offline] [--build-only] [STEP...]
#
# Steps, all by default:
# - asan: the campaign built with AddressSanitizer over $ASAN_TARGETS, N workers (2 by default) of one or two threads.
# - msan: the campaign built with MemorySanitizer, tracking origins, over $MSAN_TARGETS, those that prove, N workers (2
#   by default) of one or two threads: a report is a read of memory never written.
# - tsan: the campaign built with ThreadSanitizer over $TSAN_TARGETS, those that dispatch on the pool, N workers (1 by
#   default) drawing 1 to T threads (8 by default). TSan models the pool's atomics: a report is a race to triage.
# - libfuzzer: libFuzzer (`fuzz/`, instrumented as `cargo fuzz build -O` does) over $LIBFUZZER_TARGETS, each in turn for
#   an equal share of the duration, M jobs (1 by default) with AddressSanitizer and M without.
# --seed: a campaign directory whose corpus seeds every step (`fuzz-out` by default).
# The sanitized builds set `--cfg leanvm_sanitize`, under which `primitives::stream` copies plainly: the sanitizers do not
# see its non-temporal stores, which `core::arch` emits as inline assembly.
# --slice: seconds a campaign worker spends on one target (120 by default), short so that every target gets its turn.
# A sanitizer's report kills its worker: the campaign records it as a high finding keyed by the report's summary
# (`<bin> report --out $OUT/<san>`), and `<bin> repro <target> --input <case>` with the same build prints it whole.
# libFuzzer's crashes are `$OUT/libfuzzer-<san>/<target>/crash-*`, beside its log.
set -euo pipefail
cd "$(dirname "$0")/.."
OUT=fuzz-out/sanitize
SEED=fuzz-out
DURATION=1h
ASAN_JOBS=2
MSAN_JOBS=2
TSAN_JOBS=1
TSAN_MAX_THREADS=8
LIBFUZZER_JOBS=1
SLICE=120
BUILD_ONLY=0
OFFLINE=()
STEPS=()
while [[ $# -gt 0 ]]; do
  case "$1" in
    --out) OUT=$2; shift 2 ;;
    --seed) SEED=$2; shift 2 ;;
    --duration) DURATION=$2; shift 2 ;;
    --asan-jobs) ASAN_JOBS=$2; shift 2 ;;
    --msan-jobs) MSAN_JOBS=$2; shift 2 ;;
    --tsan-jobs) TSAN_JOBS=$2; shift 2 ;;
    --tsan-max-threads) TSAN_MAX_THREADS=$2; shift 2 ;;
    --libfuzzer-jobs) LIBFUZZER_JOBS=$2; shift 2 ;;
    --slice) SLICE=$2; shift 2 ;;
    --offline) OFFLINE=(--offline); shift ;;
    --build-only) BUILD_ONLY=1; shift ;;
    asan | msan | tsan | libfuzzer) STEPS+=("$1"); shift ;;
    *) echo "unknown argument $1" >&2; exit 2 ;;
  esac
done
[[ ${#STEPS[@]} -eq 0 ]] && STEPS=(asan msan tsan libfuzzer)
has() { [[ " ${STEPS[*]} " == *" $1 "* ]]; }

DECODERS=decode-vm-proof,decode-lean-pcs,decode-signatures,decode-lean-da
# Bytes from a peer, and the kernels and executor paths that are `unsafe`.
ASAN_TARGETS=${ASAN_TARGETS:-$DECODERS,soundness-,kernel-,isa-,liveness-layout,scheme-}
# What proves: the executor, the witness, the kernels, the aggregation at small shapes, beside the decoders.
MSAN_TARGETS=${MSAN_TARGETS:-decode-,soundness-,kernel-,isa-,liveness-layout,aggregate-api,aggregate-forge}
# What dispatches on the pool: its primitives, the pooled kernels, the executor's parallel segments, honest proofs.
TSAN_TARGETS=${TSAN_TARGETS:-kernel-,isa-loop,isa-random,soundness-proof-mutate}
LIBFUZZER_TARGETS=${LIBFUZZER_TARGETS:-$DECODERS,soundness-verifier-dos,soundness-proof-mutate}

HOST=$(rustc +nightly -vV | sed -n 's/^host: //p')
SECS=$(echo "$DURATION" | sed 's/s$//;s/m$/*60/;s/h$/*3600/;s/d$/*86400/' | bc)
# -Zbuild-std instruments std too, which TSan needs; frame pointers give the reports whole stacks.
BASE_FLAGS="-C target-cpu=native -C force-frame-pointers=yes"
SANITIZE="--cfg leanvm_sanitize $BASE_FLAGS"
# What `cargo fuzz build` passes.
COVERAGE="-Cpasses=sancov-module --cfg fuzzing"
for option in level=4 inline-8bit-counters pc-table trace-compares; do
  COVERAGE+=" -Cllvm-args=-sanitizer-coverage-$option"
done
ASAN_OPTIONS=${ASAN_OPTIONS:-detect_leaks=0:abort_on_error=1:allocator_may_return_null=1}
export ASAN_OPTIONS TSAN_OPTIONS=${TSAN_OPTIONS:-halt_on_error=1:abort_on_error=1:second_deadlock_stack=1}
export MSAN_OPTIONS=${MSAN_OPTIONS:-halt_on_error=1:abort_on_error=1}
# libFuzzer's pool: one thread unless set, for coverage that the input alone decides.
LIBFUZZER_THREADS=${LEANVM_NUM_THREADS:-1}
build() { # FLAGS MANIFEST TARGET_DIR PROFILE
  RUSTFLAGS="$1" cargo +nightly build "${OFFLINE[@]}" -Zbuild-std --target "$HOST" --profile "$4" --manifest-path "$2" \
    --target-dir "$3"
}

has asan && build "-Zsanitizer=address $SANITIZE" crates/fuzz/Cargo.toml target/san-address fuzz
has msan && build "-Zsanitizer=memory -Zsanitizer-memory-track-origins $SANITIZE" crates/fuzz/Cargo.toml \
  target/san-memory fuzz
has tsan && build "-Zsanitizer=thread $SANITIZE" crates/fuzz/Cargo.toml target/san-thread fuzz
if has libfuzzer; then
  build "-Zsanitizer=address $COVERAGE $SANITIZE" fuzz/Cargo.toml target/libfuzzer-address release
  build "$COVERAGE $BASE_FLAGS" fuzz/Cargo.toml target/libfuzzer-none release
fi
[[ $BUILD_ONLY == 1 ]] && exit 0
mkdir -p "$OUT"

campaign() { # SAN TARGETS JOBS MAX_THREADS: the supervised campaign, seeded from $SEED
  local bin="target/san-$1/$HOST/fuzz/leanvm-fuzz" dir="$OUT/$1"
  for t in $("$bin" list | awk '{print $1}'); do
    for p in ${2//,/ }; do
      if [[ $t == "$p"* && -d "$SEED/corpus/$t" && ! -d "$dir/corpus/$t" ]]; then
        mkdir -p "$dir/corpus/$t" && cp "$SEED/corpus/$t"/*.bin "$dir/corpus/$t/" 2>/dev/null || true
      fi
    done
  done
  # A sanitized case runs several times slower than the targets' budgets assume.
  "$bin" run --out "$dir" --targets "$2" --jobs "$3" --max-threads "$4" --duration "$DURATION" --slice "$SLICE" \
    --timeout-scale 4 > "$OUT/$1.log" 2>&1
  "$bin" report --out "$dir"
}

libfuzzer() { # SAN: each target in turn, M jobs starting at different targets
  local bin="target/libfuzzer-$1/$HOST/release/target"
  IFS=, read -ra targets <<< "$LIBFUZZER_TARGETS"
  local n=${#targets[@]} slice=$((SECS / ${#targets[@]}))
  for ((j = 0; j < LIBFUZZER_JOBS; j++)); do
    for ((i = j; i < j + n; i++)); do
      local t=${targets[$((i % n))]}
      local dir="$OUT/libfuzzer-$1/$t" seeds=()
      mkdir -p "$dir" "$OUT/libfuzzer-corpus/$t"
      [[ -d "$SEED/corpus/$t" ]] && seeds=("$SEED/corpus/$t")
      LEANVM_FUZZ_TARGET=$t LEANVM_NUM_THREADS=$LIBFUZZER_THREADS "$bin" "$OUT/libfuzzer-corpus/$t" "${seeds[@]}" \
        -max_total_time="$slice" -timeout=300 -rss_limit_mb=16384 -artifact_prefix="$dir/" -print_final_stats=1 \
        >> "$dir/log.txt" 2>&1 || true
    done &
  done
  wait
  ls "$OUT/libfuzzer-$1"/*/{crash,leak,timeout,oom}-* 2>/dev/null || echo "libfuzzer-$1: no crash"
}

has asan && campaign address "$ASAN_TARGETS" "$ASAN_JOBS" 2 &
has msan && campaign memory "$MSAN_TARGETS" "$MSAN_JOBS" 2 &
has tsan && campaign thread "$TSAN_TARGETS" "$TSAN_JOBS" "$TSAN_MAX_THREADS" &
if has libfuzzer; then
  libfuzzer address &
  libfuzzer none &
fi
wait
