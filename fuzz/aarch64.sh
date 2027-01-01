#!/usr/bin/env bash
# The AArch64 code paths (NEON kernels, the armaes and armsha3 tiers, the proved verifier's AArch64 assembly) fuzzed
# on an x86-64 Linux host under qemu-aarch64's user mode, and checked to prove as the x86-64 builds do.
#
#   fuzz/aarch64.sh [--duration 1h] [--jobs 4] [--max-threads 2] [--targets LIST] [--out DIR]
#                   [--x86 DIR] [--x86-fingerprint FILE] [--no-sha3-jobs 1] [--no-campaign] [-- extra `run` args]
#
# 1. Builds the campaign for aarch64-unknown-linux-gnu with every CPU tier (a generic baseline, so base, armaes and
#    armsha3 exist), with `diff_asm` when clang and an llvm-objcopy of LLVM 19 or later are found, and the `kernels`
#    group again with each tier's features as the baseline, so the `cfg(target_feature)` arms meet the references.
# 2. `fingerprint` under qemu (`-cpu max` has aes and sha3, so every tier runs) against the x86-64 one: the file
#    --x86-fingerprint names, else one a native build of this tree prints. A differing line is a NEON kernel computing
#    differently. Again on a Cortex-A72, which lacks sha3, so keccak256 takes its NEON backend without it.
# 3. With --x86 DIR (an x86-64 campaign's --out), copies its corpus of the chosen targets into $OUT and replays it
#    into $OUT/replay, so each case that left a digest (`honest::same_everywhere`) there leaves one here to compare,
#    then runs the campaign on that corpus; at the end, compares every digest both campaigns left. Beside it,
#    --no-sha3-jobs workers fuzz the hashing targets on a Cortex-A72, under $OUT/no-sha3.
#
# Needs qemu-user with binfmt_misc registered for aarch64 (the supervisor starts its workers as AArch64 executables),
# the glibc of the target (`gcc-aarch64-linux-gnu`, which brings /usr/aarch64-linux-gnu), and
# `rustup target add aarch64-unknown-linux-gnu`. Under qemu a case runs ten to fifty times slower: --timeout-scale 40.
set -euo pipefail
cd "$(dirname "$0")/.."
OUT=fuzz-out-aarch64
DURATION=1h
JOBS=4
MAX_THREADS=2
TARGETS=kernel-,isa-,soundness-proof-mutate,soundness-witness-tamper,soundness-keccak-batch,diff-proof,diff-garbage,diff-forge,scheme-,decode-vm-proof,decode-lean-pcs,decode-signatures,decode-lean-da,liveness-layout
X86=""
X86_FINGERPRINT=""
NO_SHA3_JOBS=1
NO_SHA3_TARGETS=kernel-hash,kernel-merkle,kernel-sponge,kernel-tiered,kernel-da,scheme-,decode-signatures,isa-random
CAMPAIGN=1
EXTRA=()
while [[ $# -gt 0 ]]; do
  case "$1" in
    --out) OUT=$2; shift 2 ;;
    --duration) DURATION=$2; shift 2 ;;
    --jobs) JOBS=$2; shift 2 ;;
    --max-threads) MAX_THREADS=$2; shift 2 ;;
    --targets) TARGETS=$2; shift 2 ;;
    --x86) X86=$2; shift 2 ;;
    --x86-fingerprint) X86_FINGERPRINT=$2; shift 2 ;;
    --no-sha3-jobs) NO_SHA3_JOBS=$2; shift 2 ;;
    --no-campaign) CAMPAIGN=0; shift ;;
    --) shift; EXTRA=("$@"); break ;;
    *) echo "unknown argument $1" >&2; exit 2 ;;
  esac
done
[[ -e /proc/sys/fs/binfmt_misc/qemu-aarch64 ]] || { echo "no binfmt_misc entry qemu-aarch64: install qemu-user-binfmt" >&2; exit 1; }
TRIPLE=aarch64-unknown-linux-gnu
SYSROOT=${AARCH64_SYSROOT:-/usr/aarch64-linux-gnu}
export CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER=${AARCH64_CC:-aarch64-linux-gnu-gcc}
export CC_aarch64_unknown_linux_gnu=${AARCH64_CC:-aarch64-linux-gnu-gcc}
# What qemu-aarch64 reads, in every process binfmt_misc starts: every tier's features, and the target's glibc.
export QEMU_CPU=max QEMU_LD_PREFIX=$SYSROOT
FUZZ=(--manifest-path crates/fuzz/Cargo.toml --profile fuzz --target $TRIPLE)
mkdir -p "$OUT"
OUT=$(cd "$OUT" && pwd)

FEATURES=cpu_tiers
sysroot=$(rustc --print sysroot)
objcopy=${LLVM_OBJCOPY:-$(ls "$sysroot"/lib/rustlib/*/bin/llvm-objcopy 2>/dev/null | head -1)}
if command -v clang > /dev/null && [[ -n "$objcopy" ]] && "$objcopy" --help | grep -q set-symbol-visibility; then
  FEATURES+=,diff_asm
  export LLVM_OBJCOPY=$objcopy
fi
RUSTFLAGS="-C target-cpu=generic" RUSTC_WRAPPER=$PWD/scripts/tier-rustc \
  cargo build "${FUZZ[@]}" --features "$FEATURES" --target-dir target/aarch64
BIN=$PWD/target/aarch64/$TRIPLE/fuzz/leanvm-fuzz
KERNEL_TIERS=()
for dir in crates/tiers/arm*/; do
  tier=$(basename "$dir")
  features=$(sed -n 's/^target-features = "\(.*\)"$/\1/p' "$dir/primitives/Cargo.toml")
  RUSTFLAGS="-C target-cpu=generic -C target-feature=$features" \
    cargo build "${FUZZ[@]}" --no-default-features --features kernels --target-dir "target/aarch64-kernels-$tier"
  KERNEL_TIERS+=("$tier")
done

# The fixtures' proofs at every rate, in every tier qemu runs, against x86-64's.
if [[ -z "$X86_FINGERPRINT" ]]; then
  [[ $(uname -m) == x86_64 ]] || { echo "not an x86-64 host: give --x86-fingerprint" >&2; exit 1; }
  cargo build --manifest-path crates/fuzz/Cargo.toml --profile fuzz --no-default-features --features kernels \
    --target-dir target/x86-fingerprint
  X86_FINGERPRINT=$OUT/fingerprint-x86_64.txt
  target/x86-fingerprint/fuzz/leanvm-fuzz fingerprint > "$X86_FINGERPRINT"
fi
for cpu in max cortex-a72; do
  if QEMU_CPU=$cpu "$BIN" fingerprint --compare "$X86_FINGERPRINT" > "$OUT/fingerprint-$cpu.txt" 2> "$OUT/fingerprint-$cpu.diff"; then
    echo "fingerprint on $cpu: $(wc -l < "$OUT/fingerprint-$cpu.txt") proofs, the same as x86-64's"
  else
    echo "FINGERPRINT DIFFERS from x86-64 on $cpu (high): $OUT/fingerprint-$cpu.diff" >&2
    cat "$OUT/fingerprint-$cpu.diff" >&2
  fi
done
[[ $CAMPAIGN == 1 ]] || exit 0

# Compares each digest (`honest::same_everywhere`) under $1 with the x86-64 campaign's of the same scenario.
compare_digests() {
  local same=0 differ=0 f theirs
  while IFS= read -r f; do
    theirs="$X86/cache/digests/${f#"$1"/cache/digests/}"
    [[ -f "$theirs" ]] || continue
    if [[ $(cut -d' ' -f1 < "$f") == $(cut -d' ' -f1 < "$theirs") ]]; then
      same=$((same + 1))
    else
      differ=$((differ + 1))
      echo "DIGEST DIFFERS (high) ${f#"$1"/}: aarch64 $(cat "$f"), x86-64 $(cat "$theirs")" >&2
    fi
  done < <(find "$1/cache/digests" -type f 2>/dev/null)
  echo "digests in $1: $same the same as x86-64's, $differ different"
}

if [[ -n "$X86" ]]; then
  for t in ${TARGETS//,/ }; do
    for d in "$X86"/corpus/"$t"*; do
      [[ -d "$d" ]] || continue
      mkdir -p "$OUT/corpus/$(basename "$d")"
      cp -rn "$d"/. "$OUT/corpus/$(basename "$d")/" 2>/dev/null || true
    done
  done
  # The x86-64 corpus replayed into an empty cache: each case that left a digest there leaves one here to compare.
  mkdir -p "$OUT/replay"
  cp -r "$OUT/corpus" "$OUT/replay/"
  LEANVM_NUM_THREADS=$MAX_THREADS "$BIN" replay --corpus-only --out "$OUT/replay" --targets "$TARGETS" --fail-on high \
    > "$OUT/replay/replay.log" 2>&1 || echo "replay of the x86-64 corpus found something: $OUT/replay/replay.log" >&2
  compare_digests "$OUT/replay"
fi

ARGS=(run --out "$OUT" --duration "$DURATION" --jobs "$JOBS" --max-threads "$MAX_THREADS" --targets "$TARGETS"
  --timeout-scale 40 --tiers base,armaes,armsha3)
"$BIN" "${ARGS[@]}" "${EXTRA[@]}" > "$OUT/run.log" 2>&1 &
PIDS=($!)
trap 'kill "${PIDS[@]}" 2>/dev/null; wait' EXIT INT TERM
if [[ "$NO_SHA3_JOBS" -gt 0 ]]; then
  QEMU_CPU=cortex-a72 "$BIN" run --out "$OUT/no-sha3" --duration "$DURATION" --jobs "$NO_SHA3_JOBS" \
    --max-threads "$MAX_THREADS" --targets "$NO_SHA3_TARGETS" --timeout-scale 40 --tiers base,armaes \
    > "$OUT/no-sha3.log" 2>&1 &
  PIDS+=($!)
fi
for tier in "${KERNEL_TIERS[@]}"; do
  "target/aarch64-kernels-$tier/$TRIPLE/fuzz/leanvm-fuzz" run --out "$OUT/kernels-$tier" --targets kernel- --jobs 1 \
    --max-threads "$MAX_THREADS" --duration "$DURATION" --timeout-scale 40 > "$OUT/kernels-$tier.log" 2>&1 &
  PIDS+=($!)
done
wait "${PIDS[@]}" || true
trap - EXIT
"$BIN" report --out "$OUT" || true
[[ "$NO_SHA3_JOBS" -gt 0 ]] && { "$BIN" report --out "$OUT/no-sha3" || true; }
for tier in "${KERNEL_TIERS[@]}"; do
  "target/aarch64-kernels-$tier/$TRIPLE/fuzz/leanvm-fuzz" report --out "$OUT/kernels-$tier" || true
done
[[ -n "$X86" ]] && compare_digests "$OUT"
