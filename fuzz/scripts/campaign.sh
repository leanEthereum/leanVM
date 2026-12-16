#!/usr/bin/env bash
# Runs one AFL++ campaign on a target.
# Usage: campaign.sh <target> [--hours H] [--minutes M] [--jobs N] [--codec C] [--canary NAME] [--stop-on PATTERN] [--provers LIST]
# Exit codes: the triage's code after a full campaign; with --stop-on, 0 when the pattern was found and 3 when the budget expired first.
set -euo pipefail
FUZZ=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$FUZZ/..

usage() {
  echo "usage: campaign.sh <isa|aggregate|child|guest> [--hours H] [--minutes M] [--jobs N] [--codec C] [--canary NAME] [--stop-on PATTERN] [--provers LIST]" >&2
  exit 2
}

[ $# -ge 1 ] || usage
target=$1
shift
case $target in isa | aggregate | child | guest) ;; *) usage ;; esac

hours=24 minutes="" jobs="" codec="" canary="" stop_on="" provers="" sanity=0
while [ $# -gt 0 ]; do
  [ $# -ge 2 ] || usage
  case $1 in
    --hours) hours=$2 ;;
    --minutes) minutes=$2 sanity=1 ;;
    --jobs) jobs=$2 ;;
    --codec) codec=$2 ;;
    --canary) canary=$2 sanity=1 ;;
    --stop-on) stop_on=$2 sanity=1 ;;
    --provers) provers=$2 sanity=1 ;;
    *) usage ;;
  esac
  shift 2
done

arch=$(uname -m)
build_args=(--cmplog)
if [ "$arch" = x86_64 ] && [ "$sanity" = 0 ]; then build_args+=(--asan); fi
"$FUZZ/scripts/build.sh" "${build_args[@]}"

rel=$FUZZ/target/release
seed=$rel/leanvm-fuzz-seed
replay=$rel/leanvm-fuzz-replay

[ -n "$codec" ] || codec=$("$seed" config "$target" codec)
timeout_ms=$("$seed" config "$target" timeout_ms)
rlimit_gb=$("$seed" config "$target" rlimit_gb)
mem_gb=$("$seed" config "$target" mem_gb)

if [ -n "$minutes" ]; then
  budget_s=$((minutes * 60))
else
  budget_s=$(awk -v h="$hours" 'BEGIN { printf "%d", h * 3600 }')
fi

if [ -z "$jobs" ]; then
  if [ "$sanity" = 1 ]; then
    jobs=8
  else
    jobs=$(($(nproc) - 2))
  fi
fi
# Every instance may grow to the target's largest input's memory: no more of them than fit, tiers included.
mem_gib=${LEANVM_FUZZ_MEM_GB:-$(awk '/^MemAvailable:/ { printf "%d", $2 / 1048576 }' /proc/meminfo)}
fit=$((mem_gib / mem_gb))
[ "$jobs" -le "$fit" ] || jobs=$fit
[ "$jobs" -ge 1 ] || jobs=1

export LEANVM_FUZZ_STORE=${LEANVM_FUZZ_STORE:-$FUZZ/out/store}
export LEANVM_FUZZ_CODEC=$codec
export LEANVM_FUZZ_TARGET=$target
export LEANVM_FUZZ_RLIMIT_GB=$rlimit_gb
export AFL_AUTORESUME=1
export AFL_NO_UI=1
# Setup (keys, the store, a warm-up proof on every prover) runs once per instance, before the fork server.
export AFL_FORKSRV_INIT_TMOUT=${AFL_FORKSRV_INIT_TMOUT:-600000}
# CI runners and shared hosts cannot tune the CPU governor or the core pattern.
export AFL_SKIP_CPUFREQ=1
export AFL_I_DONT_CARE_ABOUT_MISSING_CRASHES=1
[ -z "$canary" ] || export LEANVM_FUZZ_CANARY=$canary
[ -z "$provers" ] || export LEANVM_FUZZ_PROVERS=$provers

# The store is rebuilt when missing, or when the harness reports it stale (exit code 2).
if [ ! -f "$LEANVM_FUZZ_STORE/manifest.json" ]; then
  "$seed" store --out "$LEANVM_FUZZ_STORE"
else
  rc=0
  LEANVM_FUZZ_CANARY="" "$replay" --target child --max-inputs 0 /dev/null >/dev/null 2>&1 || rc=$?
  if [ "$rc" = 2 ]; then "$seed" store --out "$LEANVM_FUZZ_STORE"; fi
fi

name=$target-$codec
# LEANVM_FUZZ_CAMPAIGN_DIR lets concurrent sanity runs of one target and codec keep apart (bakeoff.py).
camp=${LEANVM_FUZZ_CAMPAIGN_DIR:-$FUZZ/out/campaigns/$name}
seeds=$camp.seeds
dict=$camp.dict
corpus=$FUZZ/out/corpus/$name
# A sanity run starts afresh, so that an earlier run's crashes do not count.
[ "$sanity" = 0 ] || rm -rf "$camp"
rm -rf "$seeds"
mkdir -p "$camp/logs" "$seeds"
"$seed" corpus --target "$target" --codec "$codec" --out "$seeds"
"$seed" dict --target "$target" --codec "$codec" --out "$dict"
# A corpus kept from an earlier campaign seeds this one too, but not a sanity run, which measures from the seeds.
if [ "$sanity" = 0 ] && [ -d "$corpus" ]; then
  for f in "$corpus"/*; do [ -f "$f" ] && cp "$f" "$seeds/corpus-$(basename "$f")"; done
fi

# AFL++ refuses to start on a crashing seed, and an armed canary or an injected bug can crash some: they are dropped,
# and a seed that already crashes with the pattern ends the hunt at once.
if [ -n "$stop_on" ]; then
  rc=0
  "$replay" --target "$target" --codec "$codec" --prune "$stop_on" "$seeds" >"$camp/logs/prune.log" 2>&1 || rc=$?
  case $rc in
    0) ;;
    10)
      echo "campaign.sh: found '$stop_on' after 0s in a seed"
      exit 0
      ;;
    *)
      # Setup's warm-up proof can reach the pattern before any seed runs.
      if grep -qF -- "$stop_on" "$camp/logs/prune.log"; then
        echo "campaign.sh: found '$stop_on' after 0s in setup"
        exit 0
      fi
      echo "campaign.sh: pruning the seeds failed ($rc), see $camp/logs/prune.log" >&2
      exit 1
      ;;
  esac
  export AFL_IGNORE_SEED_PROBLEMS=1
fi

bin=$rel/fuzz_$target
afl_flags=(-m none -t "$timeout_ms" -x "$dict" -i "$seeds" -o "$camp")
pids=()

launch() { # name, then env assignments up to `--`, then afl-fuzz flags and the binary
  local inst=$1
  shift
  local envs=()
  while [ "$1" != -- ]; do
    envs+=("$1")
    shift
  done
  shift
  env "${envs[@]}" timeout "${budget_s}s" cargo afl fuzz "$@" >"$camp/logs/$inst.log" 2>&1 &
  pids+=($!)
}

stop_all() {
  for p in "${pids[@]}"; do kill "$p" 2>/dev/null || true; done
  wait 2>/dev/null || true
}
trap stop_all INT TERM

main_flags=("${afl_flags[@]}" -M main)
cmplog_bin=$FUZZ/target/cmplog/release/fuzz_$target
if [ ! -f "$FUZZ/target/cmplog/.unavailable" ] && [ -x "$cmplog_bin" ] && [ "$("$seed" config "$target" cmplog)" = true ]; then
  main_flags+=(-c "$cmplog_bin")
fi
launch main -- "${main_flags[@]}" -- "$bin"
used=1

schedules=(explore fast exploit coe rare)
mutator=$rel/libleanvm_fuzz_mutator.so
next_s=0
launch_s() { # the next secondary: every other one with the custom mutator, the power schedules in turn
  local i=$next_s envs=() flags
  ((i % 2 == 0)) && envs+=("AFL_CUSTOM_MUTATOR_LIBRARY=$mutator")
  flags=("${afl_flags[@]}" -S "s$i" -p "${schedules[i % 5]}")
  ((i % 4 == 3)) && flags+=(-L 0)
  launch "s$i" "${envs[@]}" -- "${flags[@]}" -- "$bin"
  next_s=$((i + 1))
  used=$((used + 1))
}
# The custom mutator's instance comes before the tiers, so that a small campaign still has one.
[ "$used" -ge "$jobs" ] || launch_s

if [ -z "$provers" ]; then
  while read -r tier; do
    [ -n "$tier" ] || continue
    [ "$used" -lt "$jobs" ] || break
    launch "tier-$tier" "LEANVM_FUZZ_PROVERS=$tier" -- "${afl_flags[@]}" -S "tier-$tier" -- "$bin"
    used=$((used + 1))
  done < <("$replay" --target "$target" --list-provers)
fi

asan_bin=$FUZZ/target/asan/x86_64-unknown-linux-gnu/release/fuzz_$target
if [ "$arch" = x86_64 ] && [ "$sanity" = 0 ] && [ -x "$asan_bin" ] && [ "$used" -lt "$jobs" ]; then
  # ASan reserves terabytes of address space for its shadow: no rlimit, its allocation limit instead (not
  # hard_rss_limit_mb, whose watcher thread would make setup refuse to fork). It runs about 3 times slower.
  launch asan LEANVM_FUZZ_RLIMIT_GB=0 "ASAN_OPTIONS=max_allocation_size_mb=$((mem_gb * 1024)):abort_on_error=1:symbolize=0:detect_leaks=0" \
    -- -m none -t $((timeout_ms * 3)) -x "$dict" -i "$seeds" -o "$camp" -S asan -- "$asan_bin"
  used=$((used + 1))
fi

while [ "$used" -lt "$jobs" ]; do launch_s; done

if [ -n "$stop_on" ]; then
  start=$SECONDS
  seen=$camp/.stop-on-seen
  : >"$seen"
  deadline=$((SECONDS + budget_s))
  while ((SECONDS < deadline)); do
    sleep 10
    for f in "$camp"/*/crashes/id:*; do
      [ -f "$f" ] || continue
      grep -qxF "$f" "$seen" && continue
      echo "$f" >>"$seen"
      inst=$(basename "$(dirname "$(dirname "$f")")")
      envs=()
      case $inst in tier-*) [ -n "$provers" ] || envs+=("LEANVM_FUZZ_PROVERS=${inst#tier-}") ;; esac
      err=$(env "${envs[@]}" RUST_BACKTRACE=1 timeout 120 "$replay" --target "$target" --codec "$codec" "$f" 2>&1 >/dev/null || true)
      if grep -qF -- "$stop_on" <<<"$err"; then
        echo "campaign.sh: found '$stop_on' after $((SECONDS - start))s in $f"
        stop_all
        exit 0
      fi
    done
  done
  echo "campaign.sh: '$stop_on' not found within the budget" >&2
  stop_all
  exit 3
fi

wait || true
[ "$sanity" = 0 ] || exit 0

queues=$camp/.queues
rm -rf "$queues" "$corpus"
mkdir -p "$queues" "$(dirname "$corpus")"
for q in "$camp"/*/queue; do
  inst=$(basename "$(dirname "$q")")
  for f in "$q"/id:*; do [ -f "$f" ] && cp "$f" "$queues/$inst-$(basename "$f" | tr ':,' '__')"; done
done
# Setup runs once per cmin worker, on a host the campaign may still load: a long fork server start. A failed
# minimisation keeps every queue entry, and the triage runs regardless.
if ! AFL_FORKSRV_INIT_TMOUT=1800000 cargo afl cmin -T "$jobs" -m none -t "$timeout_ms" -i "$queues" -o "$corpus" -- "$bin"; then
  echo "campaign.sh: afl-cmin failed; keeping the whole queue as the corpus" >&2
  rm -rf "$corpus"
  cp -r "$queues" "$corpus"
fi
rm -rf "$queues"
exec python3 "$FUZZ/scripts/triage.py" "$camp"
