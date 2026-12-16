#!/usr/bin/env bash
# Source coverage of a target's minimised corpus, and the panic sites it reaches.
# Usage: coverage.sh <target> <codec>
set -euo pipefail
FUZZ=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$FUZZ/..

[ $# -eq 2 ] || { echo "usage: coverage.sh <target> <codec>" >&2; exit 2; }
target=$1 codec=$2

# shellcheck source=baseline.sh
. "$FUZZ/scripts/baseline.sh"

rustup component add llvm-tools
cd "$FUZZ"
# Without the tier wrapper, as for ASan: instrumenting the AVX-512 copy alone takes over 50 GiB to compile. Every
# tier then runs baseline code, so lines behind a CPU feature report as not reached.
# The build scripts are instrumented too: their profiles go to the build's directory, not into the sources.
RUSTC_WRAPPER="" RUSTFLAGS="$BASE_FLAGS -C instrument-coverage" LLVM_PROFILE_FILE="$FUZZ/target/cov/build-%p-%m.profraw" \
  cargo build --release -p leanvm-fuzz --bin leanvm-fuzz-replay --target-dir target/cov

tools=$(echo "$(rustc --print sysroot)"/lib/rustlib/*/bin)
out=$FUZZ/out/coverage/$target
bin=$FUZZ/target/cov/release/leanvm-fuzz-replay
rm -rf "$out"
mkdir -p "$out"

# One replay process per slice of the corpus, as many as the cores and the memory hold (LEANVM_FUZZ_MEM_GB, else what
# is available, over the target's largest input's memory), each writing its own profile.
mem_gb=$("$FUZZ/target/release/leanvm-fuzz-seed" config "$target" mem_gb)
mem_gib=${LEANVM_FUZZ_MEM_GB:-$(awk '/^MemAvailable:/ { printf "%d", $2 / 1048576 }' /proc/meminfo)}
workers=$((mem_gib / mem_gb))
[ "$workers" -le "$(nproc)" ] || workers=$(nproc)
[ "$workers" -ge 1 ] || workers=1
inputs=$(find "$FUZZ/out/corpus/$target-$codec" -type f | wc -l)
# Four slices a worker, so that a slow slice does not leave the others idle.
per=$(((inputs + 4 * workers - 1) / (4 * workers)))
[ "$per" -ge 1 ] || per=1
echo "coverage.sh: $inputs inputs on $workers workers"
find "$FUZZ/out/corpus/$target-$codec" -type f -print0 | sort -z |
  LLVM_PROFILE_FILE="$out/%p-%m.profraw" xargs -0 -P "$workers" -n "$per" \
    "$bin" --target "$target" --codec "$codec" >"$out/replay.tsv"

"$tools/llvm-profdata" merge -sparse "$out"/*.profraw -o "$out/merged.profdata"
ignore='(/\.cargo/|/rustc/|/fuzz/)'
common=(-instr-profile="$out/merged.profdata" --ignore-filename-regex="$ignore" "$bin")
"$tools/llvm-cov" export -format=text "${common[@]}" >"$out/export.json"
"$tools/llvm-cov" show -format=html -output-dir "$out/html" "${common[@]}"
"$tools/llvm-cov" report "${common[@]}"

python3 "$FUZZ/scripts/panic_sites.py" "$out/export.json"
