#!/usr/bin/env bash
# How much would the fuzzer notice? Disable one check of the native verifiers at a time, rebuild, fuzz the targets that
# should catch it, and say which mutants survive: a check whose removal no target notices is a blind spot of the fuzzer,
# or a check something else already enforces. Either way a human should look.
#
#   fuzz/mutants.sh [--subject verifier|aggregation] [--duration 240] [--workers 4] [--jobs 4] [--targets <prefixes>]
#                   [--weights <t=w,..>] [--only <id substring>] [--list]
#
# Each mutant disables one check (`mutate_verifier.py`): of crates/verifier or leanPCS's verifier, against which the
# soundness and decoder targets are fuzzed, or of aggregation's native checks, against the aggregation API and its
# decoder. Each runs for `--duration` seconds, with `--jobs` single-threaded fuzz workers. `--workers` mutants run at once, each in a hard-linked copy of the tree with
# its own build directory. The unmutated build runs first: a finding it gives too kills no mutant.
#
# Works on a copy of the working tree under target/mutants: neither the tree nor a running campaign's binary is touched.
# Results accumulate in target/mutants/results-<subject>.tsv; a mutant already there is skipped, so an interrupted sweep resumes.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
WORK=${MUTANTS_DIR:-$ROOT/target/mutants}
SUBJECT=verifier
DURATION=240
WORKERS=4
JOBS=4
TARGETS=""
WEIGHTS=""
ONLY=""
LIST=0
while [[ $# -gt 0 ]]; do
  case "$1" in
    --subject) SUBJECT=$2; shift 2 ;;
    --duration) DURATION=$2; shift 2 ;;
    --workers) WORKERS=$2; shift 2 ;;
    --jobs) JOBS=$2; shift 2 ;;
    --targets) TARGETS=$2; shift 2 ;;
    --weights) WEIGHTS=$2; shift 2 ;;
    --only) ONLY=$2; shift 2 ;;
    --list) LIST=1; shift ;;
    *) echo "unknown argument $1" >&2; exit 2 ;;
  esac
done

MUTATE="python3 -I $ROOT/fuzz/mutate_verifier.py"
case "$SUBJECT" in
  verifier) FEATURES="--no-default-features --features soundness,decoders"; TARGETS=${TARGETS:-soundness-,decode-} ;;
  aggregation) FEATURES="--no-default-features --features aggregation,decoders"
    TARGETS=${TARGETS:-aggregate-api,decode-aggregate} ;;
  *) echo "unknown subject $SUBJECT" >&2; exit 2 ;;
esac
TREE=$WORK/tree
mkdir -p "$WORK/out"
rsync -a --delete --exclude /target --exclude /.git --exclude /fuzz/target --exclude /fuzz-out --exclude /bindings \
  --exclude .lake "$ROOT/" "$TREE/"
MUTANTS=$($MUTATE list "$TREE" "$SUBJECT")
if [[ $LIST == 1 ]]; then
  echo "$MUTANTS"
  exit 0
fi
RESULTS=$WORK/results-$SUBJECT.tsv
BASELINE=$WORK/baseline-$SUBJECT
touch "$RESULTS"

# Builds the tree $1 into the target directory $2: the binary, or nothing if it does not build.
build() {
  (cd "$1" && CARGO_TARGET_DIR=$2 cargo build --quiet --profile fuzz --manifest-path crates/fuzz/Cargo.toml $FEATURES -j "$JOBS") \
    >"$2.build.log" 2>&1 && echo "$2/fuzz/leanvm-fuzz"
}

# Fuzzes binary $1 into the fresh directory $2, starting from the baseline's fixture proofs.
fuzz() {
  rm -rf "$2"
  mkdir -p "$2/cache"
  [[ -d $BASELINE/cache/fixtures ]] && cp -R "$BASELINE/cache/fixtures" "$2/cache/"
  local n slice
  n=$("$1" list | awk -v p="$TARGETS" 'BEGIN{split(p, a, ",")} {for (i in a) if (index($1, a[i]) == 1) {print; break}}' | wc -l)
  slice=$(( DURATION * JOBS / (n > 0 ? n : 1) ))
  "$1" run --targets "$TARGETS" --out "$2" --duration "${DURATION}s" --jobs "$JOBS" --threads 1 \
    --slice $(( slice > 20 ? slice : 20 )) ${WEIGHTS:+--weights "$WEIGHTS"} > "$2.log" 2>&1 || true
}

# The findings of run $1 at medium or worse, one `<severity> <target> <key>` a line.
findings() {
  "$1" report --out "$2" | awk '/^\[(critical|high|medium)/ {sub(/^\[/, ""); sub(/\]/, ""); $3 = ""; print}' | tr -s ' '
}

# The unmutated build first: a finding it gives is the fuzzer's or the code's, and kills no mutant.
if [[ ! -s $BASELINE.txt ]]; then
  bin=$(build "$TREE" "$WORK/target-$SUBJECT") || { echo "the unmutated tree does not build: $WORK/target-$SUBJECT.build.log" >&2; exit 1; }
  fuzz "$bin" "$BASELINE"
  { echo "# baseline findings"; findings "$bin" "$BASELINE"; } > "$BASELINE.txt"
  cat "$BASELINE.txt"
fi

# Worker $1 runs every mutant whose index is $1 modulo the worker count.
worker() {
  local w=$1 tree=$WORK/$SUBJECT-w$1 target=$WORK/$SUBJECT-w$1-target last="" k=0
  rsync -a --delete --link-dest="$TREE" "$TREE/" "$tree/"
  echo "$MUTANTS" | while IFS=$'\t' read -r id location kind code; do
    k=$(( k + 1 ))
    (( k % WORKERS == w )) || continue
    [[ -n "$ONLY" && "$id" != *"$ONLY"* ]] && continue
    grep -q "^$id	" "$RESULTS" && continue
    file=${location%:*}
    # A fresh copy, newer than the last build, so cargo rebuilds its crate.
    [[ -n $last ]] && cp "$TREE/$last" "$tree/$last.orig" && mv "$tree/$last.orig" "$tree/$last"
    last=$file
    $MUTATE apply "$tree" "$id" "$SUBJECT"
    out=$WORK/out/$(echo "$id" | tr ':/' '__')
    if ! bin=$(build "$tree" "$target"); then
      verdict=unbuildable
      killer=""
    else
      fuzz "$bin" "$out"
      killer=$(findings "$bin" "$out" | grep -vxF -f "$BASELINE.txt" | head -1 || true)
      # A sweep that fuzzed nothing proves nothing: say so rather than call the mutant a survivor.
      cases=$(awk 'NR > 2 && $2 ~ /^[0-9]+$/ {n += $2} END {print n + 0}' "$out/stats.txt" 2>/dev/null || echo 0)
      if [[ -n "$killer" ]]; then
        verdict=KILLED
      elif [[ "$cases" -eq 0 ]]; then
        verdict=NORUN
        killer="no case ran: see $out.log"
      else
        verdict=SURVIVED
        killer="$cases cases"
      fi
    fi
    printf '%s\t%s\t%s\t%s\t%s\n' "$id" "$verdict" "$location" "$code" "$killer" | tee -a "$RESULTS"
  done
}

for w in $(seq 0 $(( WORKERS - 1 ))); do
  worker "$w" &
done
wait
echo
echo "killed $(grep -c $'\tKILLED\t' "$RESULTS" || true), survived $(grep -c $'\tSURVIVED\t' "$RESULTS" || true), did not run $(grep -c $'\tNORUN\t' "$RESULTS" || true), unbuildable $(grep -c $'\tunbuildable\t' "$RESULTS" || true): $RESULTS"
grep $'\tSURVIVED\t' "$RESULTS" | cut -f1,4 || true
