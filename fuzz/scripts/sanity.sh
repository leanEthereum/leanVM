#!/usr/bin/env bash
# Checks that the fuzzer finds the armed canaries and the injected bugs, and that a tier pin keeps a bug out of reach.
# Usage: sanity.sh {canaries|patches|all} [--quick]
# Writes out/sanity/results.tsv (check, expected, observed, seconds) and exits with 1 on any mismatch.
set -euo pipefail
FUZZ=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$FUZZ/..

usage() { echo "usage: sanity.sh {canaries|patches|all} [--quick]" >&2; exit 2; }
[ $# -ge 1 ] || usage
mode=$1
quick=0
[ "${2:-}" = --quick ] && quick=1
case $mode in canaries | patches | all) ;; *) usage ;; esac

arch=$(uname -m)
SCRATCH=$FUZZ/out/sanity
results=$SCRATCH/results.tsv
mkdir -p "$SCRATCH"
printf 'check\texpected\tobserved\tseconds\n' >"$results"
failed=0
# Every scratch tree shares this store: the patches leave the guest unchanged.
export LEANVM_FUZZ_STORE=${LEANVM_FUZZ_STORE:-$FUZZ/out/store}

record() { # check expected observed seconds
  printf '%s\t%s\t%s\t%s\n' "$1" "$2" "$3" "$4" >>"$results"
  echo "sanity.sh: $1: expected $2, observed $3 (${4}s)"
  [ "$2" = "$3" ] || failed=1
}

# Runs a campaign script until PATTERN or the budget; prints PATTERN, or `none` when the budget expired.
hunt() { # campaign_script target pattern minutes [extra args...]
  local script=$1 target=$2 pattern=$3 minutes=$4
  shift 4
  local rc=0
  "$script" "$target" --stop-on "$pattern" --minutes "$minutes" "$@" >&2 || rc=$?
  case $rc in
    0) echo "$pattern" ;;
    3) echo none ;;
    *) echo "error($rc)" ;;
  esac
}

run_check() { # name expected script target pattern minutes [extra args...]
  local name=$1 expected=$2
  shift 2
  local t0=$SECONDS observed
  observed=$(hunt "$@")
  record "$name" "$expected" "$observed" $((SECONDS - t0))
}

canary_target() {
  case $1 in
    isa-*) echo isa ;;
    agg-*) echo aggregate ;;
    child-*) echo child ;;
    guest-*) echo guest ;;
  esac
}

canaries() {
  local names
  if [ "$quick" = 1 ]; then
    names=(isa-rate3-keccak child-openings)
  else
    names=(isa-rate3-keccak isa-boundary isa-witness-fault agg-mixed agg-depth2 child-openings child-resize guest-wild)
  fi
  for name in "${names[@]}"; do
    local minutes=30
    case $name in isa-rate3-keccak | isa-witness-fault | child-openings) minutes=$([ "$quick" = 1 ] && echo 5 || echo 10) ;; esac
    run_check "canary $name" "CANARY $name" "$FUZZ/scripts/campaign.sh" "$(canary_target "$name")" "CANARY $name" \
      "$minutes" --canary "$name"
  done
}

# Copies the repository into the patch's scratch tree and applies the patch; prints the tree.
scratch() { # id
  local id=$1 dir=$SCRATCH/$1
  mkdir -p "$dir"
  rsync -a --delete --exclude target --exclude formal --exclude .worktrees --exclude .worktress --exclude fuzz/out \
    --exclude fuzz/target "$ROOT/" "$dir/"
  if ! (cd "$dir" && patch -p1 -s <"$FUZZ/sanity/patches/$id.patch"); then
    echo "patch $id no longer applies" >&2
    exit 1
  fi
  echo "$dir"
}

# id target minutes pin(empty for every prover) must-not-pin(empty for none)
PATCHES_X86=(
  "P1 isa 30 stable -"
  "P2 isa 30 - -"
  "P3 aggregate 60 - -"
  "P4 child 60 - -"
  "P5 child 60 - -"
  "P6 isa 10 x86v4gfni x86avx2"
  "P7 isa 10 x86avx2 x86v4gfni"
  "P9 guest 30 - -"
)
PATCHES_ARM=(
  "P1 isa 30 stable -"
  "P2 isa 30 - -"
  "P3 aggregate 60 - -"
  "P4 child 60 - -"
  "P5 child 60 - -"
  "P8 isa 10 armsha3 base"
  "P9 guest 30 - -"
)

p10() {
  local dir t0=$SECONDS codec corpus rc
  dir=$(scratch P10)
  "$dir/fuzz/scripts/build.sh"
  codec=$("$dir/fuzz/target/release/leanvm-fuzz-seed" config isa codec)
  corpus=$FUZZ/out/corpus/isa-$codec
  if [ ! -d "$corpus" ]; then
    corpus=$SCRATCH/P10-corpus
    rm -rf "$corpus"
    "$dir/fuzz/target/release/leanvm-fuzz-seed" corpus --target isa --codec "$codec" --out "$corpus"
  fi
  # A tier's Keccak backend follows its own target features: the x86avx2 copy runs Avx2 on any host, the AVX-512
  # copies never do.
  local out observed rc=0
  out=$(LEANVM_FUZZ_PROVERS=x86v4gfni "$dir/fuzz/target/release/leanvm-fuzz-replay" --target isa --codec "$codec" \
    "$corpus" 2>&1 >/dev/null) || rc=$?
  record "P10 native x86v4gfni" "exit 0" "exit $rc" $((SECONDS - t0))
  t0=$SECONDS
  observed=none
  out=$(LEANVM_FUZZ_PROVERS=x86avx2 "$dir/fuzz/target/release/leanvm-fuzz-replay" --target isa --codec "$codec" \
    "$corpus" 2>&1 >/dev/null) || true
  if grep -qF "INJECTED P10" <<<"$out"; then observed="INJECTED P10"; fi
  record "P10 native x86avx2" "INJECTED P10" "$observed" $((SECONDS - t0))
  t0=$SECONDS
  if [ -z "${SDE_PATH:-}" ]; then
    record "P10 sde -hsw" skipped skipped 0
    return
  fi
  observed=none
  out=$("$dir/fuzz/scripts/replay-sde.sh" isa "$corpus" 2>&1) || true
  if grep -q '^replay-sde.sh: -hsw' <<<"$out" && grep -qF "INJECTED P10" <<<"$out"; then observed="INJECTED P10"; fi
  record "P10 sde -hsw" "INJECTED P10" "$observed" $((SECONDS - t0))
}

patches() {
  local rows
  if [ "$arch" = x86_64 ]; then rows=("${PATCHES_X86[@]}"); else rows=("${PATCHES_ARM[@]}"); fi
  for row in "${rows[@]}"; do
    read -r id target minutes pin not <<<"$row"
    local dir args=()
    dir=$(scratch "$id")
    [ "$pin" = - ] || args=(--provers "$pin")
    local label="$id"
    [ "$pin" = - ] || label="$id pinned $pin"
    run_check "$label" "INJECTED $id" "$dir/fuzz/scripts/campaign.sh" "$target" "INJECTED $id" "$minutes" "${args[@]}"
    if [ "$not" != - ]; then
      run_check "$id pinned $not" none "$dir/fuzz/scripts/campaign.sh" "$target" "INJECTED $id" 10 --provers "$not"
    fi
  done
  [ "$arch" != x86_64 ] || p10
}

case $mode in
  canaries) canaries ;;
  patches) patches ;;
  all) canaries; patches ;;
esac

exit "$failed"
