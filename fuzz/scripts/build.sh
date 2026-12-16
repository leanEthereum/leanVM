#!/usr/bin/env bash
# Builds the AFL harnesses, the replay and seed binaries and the custom mutator, with every CPU tier compiled.
# Usage: build.sh [--asan] [--cmplog] [--check-flags]
set -euo pipefail
FUZZ=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$FUZZ/..

asan=0 cmplog=0 check_flags=0
for arg in "$@"; do
  case $arg in
    --asan) asan=1 ;;
    --cmplog) cmplog=1 ;;
    --check-flags) check_flags=1 ;;
    *) echo "usage: build.sh [--asan] [--cmplog] [--check-flags]" >&2; exit 2 ;;
  esac
done

# shellcheck source=baseline.sh
. "$FUZZ/scripts/baseline.sh"

# The wrapper compiles the tiers above the baseline; an env RUSTFLAGS replaces the root's `target-cpu=native`.
export RUSTC_WRAPPER=$ROOT/scripts/tier-rustc
export RUSTFLAGS="$BASE_FLAGS"

cd "$FUZZ"

# Every build runs in a memory-capped cgroup where systemd allows one, so that a compile that runs away is killed alone
# rather than by the kernel's OOM killer, which may pick any process on the host.
mem_cap=${LEANVM_FUZZ_BUILD_MEM:-50G}
if systemd-run --user --scope -q -p MemoryMax=1G true 2>/dev/null; then
  capped() { systemd-run --user --scope -q -p MemoryMax="$mem_cap" -p MemorySwapMax=0 "$@"; }
else
  capped() { "$@"; }
fi

if [ "$check_flags" = 1 ]; then
  # The baseline must win over any `target-cpu` cargo-afl adds: the last `-C target-cpu=` on the line takes effect.
  touch "$ROOT/crates/experimental_prover/primitives/src/lib.rs"
  line=$(cargo afl build --release -p leanvm-fuzz-afl -v 2>&1 | grep -E 'Running `.*--crate-name experimental_primitives' | head -n 1 || true)
  if [ -z "$line" ]; then
    echo "build.sh: no rustc line for experimental_primitives found" >&2
    exit 1
  fi
  last=$(grep -oE 'target-cpu=[A-Za-z0-9_-]+' <<<"$line" | tail -n 1)
  if [ "$last" != "target-cpu=$BASE_CPU" ]; then
    echo "build.sh: warning: the last target-cpu on the experimental_primitives line is $last, not target-cpu=$BASE_CPU" >&2
    exit 1
  fi
  echo "build.sh: flags ok ($last)"
  exit 0
fi

capped cargo afl build --release -p leanvm-fuzz-afl
capped cargo build --release -p leanvm-fuzz --bins
capped cargo build --release -p leanvm-fuzz-mutator
sh "$ROOT/scripts/check-tiers" target/release/fuzz_isa

if [ "$cmplog" = 1 ]; then
  mkdir -p target/cmplog
  # Without AFL++'s LLVM plugins (cargo-afl built without them) the build succeeds but instruments no comparison.
  plugins=$(find "${XDG_DATA_HOME:-$HOME/.local/share}/afl.rs" -name 'cmplog-*-pass.so' 2>/dev/null | head -n 1 || true)
  if [ -n "$plugins" ] && AFL_LLVM_CMPLOG=1 capped cargo afl build --release -p leanvm-fuzz-afl --target-dir target/cmplog; then
    rm -f target/cmplog/.unavailable
  else
    echo "cmplog unavailable"
    touch target/cmplog/.unavailable
  fi
fi

if [ "$asan" = 1 ]; then
  if [ "$(uname -m)" != x86_64 ]; then
    echo "build.sh: --asan is x86_64 only, skipped"
  else
    rustup toolchain install nightly --profile minimal
    # Fails when the runtime is already built for this nightly, which is what it is for.
    cargo +nightly afl config --build 2>/dev/null || true
    # Without the tier wrapper: the tiers' copies build as baseline code, still under ASan with the stable and base
    # code. With their target features, ASan's instrumentation of the AVX-512 copy alone takes over 50 GiB to compile.
    RUSTC_WRAPPER="" RUSTFLAGS="$RUSTFLAGS -Zsanitizer=address" capped cargo +nightly afl build --release \
      -p leanvm-fuzz-afl --target x86_64-unknown-linux-gnu --target-dir target/asan
    RUSTC_WRAPPER="" RUSTFLAGS="$RUSTFLAGS -Zsanitizer=address" capped cargo +nightly build --release \
      -p leanvm-fuzz --bin leanvm-fuzz-replay --target x86_64-unknown-linux-gnu --target-dir target/asan
  fi
fi
