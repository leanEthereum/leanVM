#!/usr/bin/env bash
# End-to-end empirical validation of the native leanSPHINCS verifier proofs and Linux bindings, and
# of Kraken's semantics on the native leanXMSS verifier (steps 4 and 5):
#   1. Compiled Lean KAT evaluation of `Sphincs.verify` of the bytes (`pk`, `msg`, `sig`)
#      on `known_answer.hex` and `known_answer_rejects.hex` of `crates/lean_sphincs`.
#   2. Live GDB runtime snapshot capture (ASLR load bias, post-dlopen GOT slots, real stack/heap pointers,
#      real valid signature bytes, and live ABI postcondition check) across Linux x86-64 callers
#      (Rust native `.so`, Go cgo, Python PyO3, Node N-API), plus Lean kernel verification of each snapshot
#      and adversarial edge layouts (aliased inputs, exact `2^64` boundaries, unaligned x86-64 stack).
#   3. AArch64 linked ELF (`--no-relax`) Lean kernel verification with real valid signature + edge layouts.
#   4. Full-instruction physical x86-64 CPU vs Kraken `step1` differential verification (valid + tampered +
#      dual undefined-flag seeds), each held to its committed list of unexecuted sites (`sites/`), on
#      `sphincs_verify` and, with `--scheme xmss`, on `xmss_verify` (both in `liblean_pq_native.so`).
#   5. AArch64 Kraken `step1` against the Unicorn emulator in lockstep (`lockstep-arm.sh`), and concrete
#      AArch64 Kraken `step1` execution across the known answer and the 21 rejected cases; then the same
#      two with `--scheme xmss`: the lockstep on `xmss_verify`, and the execution across leanXMSS's known
#      answer and its 22 rejected cases, on a static ELF of `xmss_verify` whose layout
#      `linked_layout.py --emit-layout-json` writes.
#   6. The pure Lean linked-ELF checkers, the decoder fuzzers, the gate mutation tests, and Kraken's own
#      test modules at the pin (`kraken-tests.sh`).
#
# Usage:
#   formal/Proofs/lean_sig_asm/run/empirical-check.sh [--callers native,go,python,node]
set -euo pipefail

# gdb (`capture_live_snapshot.py`) must not fetch debug info over the network.
unset DEBUGINFOD_URLS

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
native=$(cd "$here/.." && pwd)
root=$(cd "$native/../../.." && pwd)
crates=$root/crates
bindings=$root/bindings
kat=$crates/lean_sphincs/tests/lean_sphincs/known_answer.hex

callers="native,go,python,node"
while [[ $# -gt 0 ]]; do
  case $1 in
    --callers) callers=${2:-}; shift 2 ;;
    --callers=*) callers=${1#--callers=}; shift ;;
    *) echo "usage: $0 [--callers native,go,python,node]" >&2; exit 2 ;;
  esac
done

tmp=$(mktemp -d)
go_staged_lib=""
bg_pids=()
bg_logs=()
cleanup() {
  if ((${#bg_pids[@]})); then
    kill -- "${bg_pids[@]/#/-}" 2>/dev/null || true
    cat "${bg_logs[@]}" 2>/dev/null || true
  fi
  rm -rf "$tmp"
  if [[ -n "$go_staged_lib" ]]; then
    rm -f "$go_staged_lib"
  fi
}
trap cleanup EXIT

rust_llvm_bin="$(rustc --print sysroot)/lib/rustlib/$(rustc -vV | awk '/^host:/{print $2}')/bin"
llvm_objcopy="${LLVM_OBJCOPY:-$(command -v llvm-objcopy || echo "$rust_llvm_bin/llvm-objcopy")}"
llvm_strip="${LLVM_STRIP:-$(command -v llvm-strip || echo "$rust_llvm_bin/llvm-strip")}"

echo "=== 1. Build Lean empirical executables ==="
(cd "$native" && lake build check-sphincs-bytes-kat run-elf-x64 run-elf-arm fuzz-kraken-x64 check-linked-elf-x64 check-linked-elf-arm fuzz-decoder-x64 fuzz-decoder-arm lockstep-arm check-linked-elf-xmss-x64 check-linked-elf-xmss-arm)

echo "=== 2. Lean end-to-end byte-decoder KAT evaluation ==="
"$native/.lake/build/bin/check-sphincs-bytes-kat" "$crates"

check_witness_axioms() {
  local lean_file=$1
  local log_file=$2
  python3 -I - "$root/formal/tools/escape-scan.py" "$lean_file" <<'PY'
import importlib.util, sys
spec = importlib.util.spec_from_file_location("escape_scan", sys.argv[1])
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
hits = mod.scan(sys.argv[2])
if hits:
    for h in hits:
        print(h, file=sys.stderr)
    sys.exit(1)
PY
  (cd "$native" && lake env lean "$lean_file") | tee "$log_file"
  local count=0
  while IFS= read -r line; do
    if [[ "$line" == *"depends on axioms:"* ]]; then
      if [[ "$line" != *"depends on axioms: [propext, Classical.choice, Quot.sound]" ]]; then
        echo "ERROR: non-standard axiom line in $lean_file: $line" >&2
        exit 1
      fi
      count=$((count + 1))
    fi
  done < "$log_file"
  # Every `#print axioms` of the witness (two per case: the primary case, and each edge layout
  # with `--edge-layouts`) reports the three standard axioms.
  local expected
  expected=$(grep -c '^#print axioms' "$lean_file")
  if [[ "$expected" -lt 2 || "$count" -ne "$expected" ]]; then
    echo "ERROR: expected $expected (at least 2) #print axioms lines in $lean_file, got $count" >&2
    exit 1
  fi
}

has_caller() {
  [[ ",$callers," == *",$1,"* ]]
}

if has_caller native; then
  echo "=== 3a. Live ASLR snapshot + edge-layout Lean kernel witness (Rust native .so) ==="
  native_so=$bindings/target/release/liblean_pq_native.so
  if [[ ! -f "$native_so" ]]; then
    (cd "$bindings" && cargo build --release -p lean-pq-native)
  fi
  cat >"$tmp/native_driver.c" <<'EOF'
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static int hexval(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}
static void read_hex_line(FILE *f, uint8_t *out, size_t n) {
    char *line = NULL; size_t cap = 0;
    ssize_t len = getline(&line, &cap, f);
    if (len < (ssize_t)(2 * n)) exit(2);
    for (size_t i = 0; i < n; i++) out[i] = (uint8_t)((hexval(line[2*i]) << 4) | hexval(line[2*i+1]));
    free(line);
}
int main(int argc, char **argv) {
    if (argc < 3) return 2;
    void *h = dlopen(argv[1], RTLD_NOW);
    if (!h) { fprintf(stderr, "%s\n", dlerror()); return 3; }
    typedef int32_t (*verify_fn)(const uint8_t*, size_t, const uint8_t*, size_t, const uint8_t*, size_t);
    verify_fn vfn = (verify_fn)dlsym(h, "lpq_sphincs_verify");
    if (!vfn) return 4;
    FILE *f = fopen(argv[2], "r");
    if (!f) return 5;
    uint8_t pk[40], msg[40], sig[6772];
    read_hex_line(f, pk, 40);
    read_hex_line(f, sig, 6772);
    fclose(f);
    for (int i = 0; i < 40; i++) msg[i] = (uint8_t)((7 * i + 3) & 0xff);
    return vfn(pk, 40, msg, 40, sig, 6772) == 0 ? 0 : 1;
}
EOF
  clang -O2 "$tmp/native_driver.c" -ldl -o "$tmp/native_driver"
  python3 "$here/capture_live_snapshot.py" \
    --elf "$native_so" --out "$tmp/snap_native.json" --expected 1 \
    -- "$tmp/native_driver" "$native_so" "$kat"
  bash "$here/assert-proved-entry.sh" "$native_so" -- "$tmp/native_driver" "$native_so" "$kat"
  python3 "$here/elf_witness.py" --arch x86_64 \
    --elf "$native_so" --snapshot "$tmp/snap_native.json" --edge-layouts \
    --out "$tmp/w_native.lean"
  check_witness_axioms "$tmp/w_native.lean" "$tmp/w_native.log"
  # Negative non-vacuity check: overlapping pk inside the stack frame must fail Lean type-checking.
  python3 -c '
import json, sys
s = json.loads(open(sys.argv[1]).read())
s["regs_entry"]["rdi"] = s["regs_entry"]["rsp"] - 64
open(sys.argv[2], "w").write(json.dumps(s))
' "$tmp/snap_native.json" "$tmp/snap_native_overlap.json"
  python3 "$here/elf_witness.py" --arch x86_64 \
    --elf "$native_so" --snapshot "$tmp/snap_native_overlap.json" \
    --out "$tmp/w_native_overlap.lean"
  if (cd "$native" && lake env lean "$tmp/w_native_overlap.lean") >"$tmp/w_native_overlap.log" 2>&1; then
    echo "ERROR: negative overlapping-stack witness unexpectedly type-checked" >&2
    exit 1
  fi
  # The expected failure: `omega` cannot prove a disjointness of the stack and pk (`rdi`), and
  # nothing else fails.
  python3 - "$tmp/w_native_overlap.lean" "$tmp/w_native_overlap.log" <<'PY'
import re, sys
src = open(sys.argv[1], encoding="utf-8").read().split("\n")
log = open(sys.argv[2], encoding="utf-8").read()
errors = re.findall(r"^\S+\.lean:(\d+):\d+: error: (.*)$", log, re.M)
other = [e for e in errors if e[1] != "omega could not prove the goal:"]
pk = [e for e in errors if "hrdi" in src[int(e[0]) - 1]]
if not errors or other or not pk:
    sys.exit(f"ERROR: negative overlapping-stack witness failed for another reason:\n{log}")
PY
  echo "OK negative witness rejected (pk overlapping stack)"
fi

if has_caller go; then
  echo "=== 3b. Live runtime snapshot Lean kernel witness (Go cgo) ==="
  go_lib=$bindings/go/internal/native/linux_amd64/liblean_pq_native.a
  if [[ ! -f "$go_lib" ]]; then
    native_a=$bindings/target/release/liblean_pq_native.a
    if [[ ! -f "$native_a" ]]; then
      (cd "$bindings" && cargo build --release -p lean-pq-native)
    fi
    mkdir -p "$(dirname "$go_lib")"
    cp "$native_a" "$go_lib"
    sh "$bindings/native/scripts/strip-archive.sh" "$go_lib"
    go_staged_lib=$go_lib
  fi
  (cd "$bindings/go" && go test -c -ldflags='-linkmode=external -extldflags=-Wl,--no-relax' -o "$tmp/go_sphincs.test" .)
  # Go reaches the proved code through `lpq_sphincs_verify`, which calls `sphincs_verify_checked`;
  # `sphincs_verify_bool` is linked from the archive and has a caller only if the binary holds the
  # aggregation code, so the checks select the checked wrapper.
  python3 "$here/capture_live_snapshot.py" --checker-arg=--wrappers --checker-arg=checked \
    --elf "$tmp/go_sphincs.test" --out "$tmp/snap_go.json" --expected 1 \
    -- "$tmp/go_sphincs.test" -test.run '^TestSphincsBitFlipRegionsRejected$'
  bash "$here/assert-proved-entry.sh" --wrappers checked "$tmp/go_sphincs.test" \
    -- "$tmp/go_sphincs.test" -test.run '^TestSphincsBitFlipRegionsRejected$'
  python3 "$here/elf_witness.py" --arch x86_64 --checker-arg=--wrappers --checker-arg=checked \
    --elf "$tmp/go_sphincs.test" --snapshot "$tmp/snap_go.json" \
    --out "$tmp/w_go.lean"
  check_witness_axioms "$tmp/w_go.lean" "$tmp/w_go.log"
fi

if has_caller python; then
  echo "=== 3c. Live ASLR snapshot Lean kernel witness (Python PyO3) ==="
  pybin=$(cd "$bindings/python" && uv run --extra dev which python)
  pyso=$(cd "$bindings/python" && "$pybin" -c "import py_lean_pq.py_lean_pq as m; print(m.__file__)")
  # The PyO3 module calls `sphincs_verify_bool` only, as `bindings-ci.yml` checks it.
  python3 "$here/capture_live_snapshot.py" --checker-arg=--wrappers --checker-arg=bool \
    --elf "$pyso" --out "$tmp/snap_py.json" --expected 1 \
    -- "$pybin" -m pytest "$bindings/python/tests/test_known_answer.py" -k test_reproduces_the_sphincs_known_answer
  bash "$here/assert-proved-entry.sh" --wrappers bool "$pyso" \
    -- "$pybin" -m pytest "$bindings/python/tests/test_known_answer.py" -k test_reproduces_the_sphincs_known_answer
  python3 "$here/elf_witness.py" --arch x86_64 --checker-arg=--wrappers --checker-arg=bool \
    --elf "$pyso" --snapshot "$tmp/snap_py.json" \
    --out "$tmp/w_py.lean"
  check_witness_axioms "$tmp/w_py.lean" "$tmp/w_py.log"
fi

if has_caller node; then
  echo "=== 3d. Live ASLR snapshot Lean kernel witness (Node N-API) ==="
  node_addon=$(find "$bindings/node" -maxdepth 2 -name '*.node' | head -n 1)
  if [[ -z "$node_addon" ]]; then
    echo "ERROR: built .node addon not found under $bindings/node" >&2
    exit 1
  fi
  cat >"$tmp/run_node.mjs" <<'EOF'
import fs from 'node:fs';
import { createRequire } from 'node:module';
const require = createRequire(import.meta.url);
const lpq = require(process.argv[2]);
const lines = fs.readFileSync(process.argv[3], 'utf8').trim().split(/\s+/);
const pk = Buffer.from(lines[0], 'hex');
const sig = Buffer.from(lines[1], 'hex');
const msg = Buffer.from(Array.from({ length: 40 }, (_, i) => (7 * i + 3) & 0xff));
lpq.sphincsVerify(pk, msg, sig);
EOF
  # The N-API addon calls `sphincs_verify_bool` only, as `bindings-ci.yml` checks it.
  python3 "$here/capture_live_snapshot.py" --checker-arg=--wrappers --checker-arg=bool \
    --elf "$node_addon" --out "$tmp/snap_node.json" --expected 1 \
    -- node "$tmp/run_node.mjs" "$bindings/node" "$kat"
  bash "$here/assert-proved-entry.sh" --wrappers bool "$node_addon" \
    -- node "$tmp/run_node.mjs" "$bindings/node" "$kat"
  python3 "$here/elf_witness.py" --arch x86_64 --checker-arg=--wrappers --checker-arg=bool \
    --elf "$node_addon" --snapshot "$tmp/snap_node.json" \
    --out "$tmp/w_node.lean"
  check_witness_axioms "$tmp/w_node.lean" "$tmp/w_node.log"
fi

echo "=== 4. AArch64 valid-KAT + edge-layout Lean kernel witness ==="
clang --target=aarch64-unknown-linux-musl -c "$native/../../Bridge/rustc/asm/signatures-aarch64.s" -o "$tmp/sig_arm.o"
"$llvm_objcopy" --keep-global-symbol=sphincs_verify --set-symbol-visibility=sphincs_verify=hidden "$tmp/sig_arm.o"
printf 'int sphincs_verify(void*,void*,void*); int _start(void){return sphincs_verify(0,0,0);}\n' \
  | clang --target=aarch64-unknown-linux-musl -x c -c - -o "$tmp/main_arm.o"
rust_lld="$rust_llvm_bin/rust-lld"
"$rust_lld" -flavor gnu --no-relax -o "$tmp/arm_test" "$tmp/main_arm.o" "$tmp/sig_arm.o"
python3 "$here/elf_witness.py" --arch aarch64 \
  --elf "$tmp/arm_test" --kat-hex "$kat" --edge-layouts --checker-arg=--no-wrappers \
  --emit-layout-json "$tmp/arm_layout.json" \
  --out "$tmp/w_arm.lean"
check_witness_axioms "$tmp/w_arm.lean" "$tmp/w_arm.log"

# Runs a command in the background, its output into `$tmp/NAME.log`, in its own process group, so that `cleanup` stops
# the processes it starts too.
in_background() {
  local log=$tmp/$1.log
  shift
  setsid -w "$@" >"$log" 2>&1 &
  bg_pids+=($!)
  bg_logs+=("$log")
}

# Waits for the background commands, prints their logs in the order they started, and fails if one failed.
wait_background() {
  local i failed=0
  for i in "${!bg_pids[@]}"; do
    wait "${bg_pids[$i]}" || { failed=1; echo "FAILED: ${bg_logs[$i]##*/}" >&2; }
    cat "${bg_logs[$i]}"
  done
  bg_pids=() bg_logs=()
  return "$failed"
}

echo "=== 5. Full-instruction physical x86-64 CPU vs Kraken step1 differential check ==="
echo "=== 8. AArch64 Kraken step1 against Unicorn, and across the known answer and the 21 rejected cases ==="
echo "Sections 5 and 8 run concurrently; their logs follow."
in_background diff-valid-seed0 python3 "$here/diff_kraken_cpu.py" --undef-seed 0 --unexecuted "$here/sites/x64-valid.txt"
in_background diff-valid-seedmax python3 "$here/diff_kraken_cpu.py" --undef-seed 18446744073709551615 \
  --unexecuted "$here/sites/x64-valid.txt"
in_background diff-tamper-sig0 python3 "$here/diff_kraken_cpu.py" --tamper-offset 0 \
  --unexecuted "$here/sites/x64-tamper-sig0.txt"
in_background lockstep-arm bash "$here/lockstep-arm.sh"
# `run-elf-arm` runs its vectors one after another, the longest run of the block: `shards` processes share them.
shards=8
for ((shard = 0; shard < shards; shard++)); do
  in_background "run-elf-arm-$shard" "$native/.lake/build/bin/run-elf-arm" --layout "$tmp/arm_layout.json" \
    --crates "$crates" --shard "$shard/$shards"
done
wait_background
# Each shard lists the opcodes its vectors do not execute: those that no vector executes are in every list.
union_unexecuted() {
  python3 - "$@" <<'EOF'
import re, sys
lists = [set(re.search(r"unexecuted=\[(.*)\]", open(p).read()).group(1).split(", ")) - {""} for p in sys.argv[1:]]
print(f"run-elf-arm, all {len(lists)} shards: unexecuted={sorted(set.intersection(*lists))}")
EOF
}
union_unexecuted "$tmp"/run-elf-arm-[0-9]*.log

echo "=== 5 and 8 for leanXMSS: x86-64 CPU vs Kraken on xmss_verify, AArch64 lockstep, and its known answer and 22 rejected cases ==="
# A static AArch64 ELF of `xmss_verify`, linked as `xmss-check.sh` links it, and its checked layout.
clang --target=aarch64-unknown-linux-musl -c "$native/../../Bridge/rustc/asm/signatures-aarch64.s" -o "$tmp/sig_xmss_arm.o"
"$llvm_objcopy" --keep-global-symbol=xmss_verify --set-symbol-visibility=xmss_verify=hidden "$tmp/sig_xmss_arm.o"
printf 'int xmss_verify(void*,void*,void*); int _start(void){return xmss_verify(0,0,0);}\n' \
  | clang --target=aarch64-unknown-linux-musl -x c -c - -o "$tmp/main_xmss_arm.o"
"$rust_lld" -flavor gnu --no-relax -o "$tmp/arm_xmss_test" "$tmp/main_xmss_arm.o" "$tmp/sig_xmss_arm.o"
python3 "$here/linked_layout.py" --scheme xmss --arch aarch64 --elf "$tmp/arm_xmss_test" \
  --checker-arg=--no-wrappers --emit-layout-json "$tmp/arm_xmss_layout.json"
in_background xmss-diff-valid-seed0 python3 "$here/diff_kraken_cpu.py" --scheme xmss --undef-seed 0 \
  --unexecuted "$here/sites/x64-valid-xmss.txt"
in_background xmss-diff-valid-seedmax python3 "$here/diff_kraken_cpu.py" --scheme xmss \
  --undef-seed 18446744073709551615 --unexecuted "$here/sites/x64-valid-xmss.txt"
in_background xmss-diff-tamper-sig0 python3 "$here/diff_kraken_cpu.py" --scheme xmss --tamper-offset 0 \
  --unexecuted "$here/sites/x64-tamper-sig0-xmss.txt"
in_background xmss-lockstep-arm bash "$here/lockstep-arm.sh" --scheme xmss
for ((shard = 0; shard < shards; shard++)); do
  in_background "xmss-run-elf-arm-$shard" "$native/.lake/build/bin/run-elf-arm" --scheme xmss \
    --layout "$tmp/arm_xmss_layout.json" --crates "$crates" --shard "$shard/$shards"
done
wait_background
union_unexecuted "$tmp"/xmss-run-elf-arm-*.log

echo "=== 6. Cold-path callee hardware diff & single-instruction x86-64 silicon fuzzer ==="
python3 "$here/diff_callees_cpu.py" --undef-seed 0 --unexecuted "$here/sites/x64-callees.txt"
python3 "$here/diff_callees_cpu.py" --undef-seed 18446744073709551615 --unexecuted "$here/sites/x64-callees.txt"
python3 "$here/fuzz_kraken_x64.py"

echo "=== 7. Pure Lean check-linked-elf-{x64,arm}, decoder fuzzers, gate mutations ==="
native_so=$bindings/target/release/liblean_pq_native.so
cp "$native_so" "$tmp/native_stripped.so"
"$llvm_strip" "$tmp/native_stripped.so"
cp "$tmp/arm_test" "$tmp/arm_stripped"
"$llvm_strip" "$tmp/arm_stripped"
"$native/.lake/build/bin/check-linked-elf-x64" "$native_so" "$tmp/native_stripped.so"
"$native/.lake/build/bin/check-linked-elf-arm" --no-wrappers "$tmp/arm_test" "$tmp/arm_stripped"
python3 "$here/test-check-linked-elf-lean.py"
python3 "$here/fuzz-elf-decoders.py"
python3 "$here/check-stack-budget.py"
# The fuzz corpus does not depend on Python's hash seed. Each digest is assigned first, so that a failed run stops the
# script: two empty digests would compare equal.
digest1=$(PYTHONHASHSEED=1 python3 "$here/fuzz-elf-decoders.py" --corpus-digest)
digest2=$(PYTHONHASHSEED=2 python3 "$here/fuzz-elf-decoders.py" --corpus-digest)
[[ -n $digest1 && $digest1 == "$digest2" ]]
bash "$here/test-gates-mutation.sh"

echo "=== 9. Kraken's test modules at the pin ==="
bash "$here/kraken-tests.sh"

echo "ALL EMPIRICAL CHECKS PASSED"
