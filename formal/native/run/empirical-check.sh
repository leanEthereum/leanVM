#!/usr/bin/env bash
# End-to-end empirical validation of the native leanSPHINCS verifier proofs and Linux bindings:
#   1. Compiled Lean KAT evaluation of `Sphincs.verifyWithKeccak (decodePk pk) (decodeMsg msg) (decodeSig sig)`
#      across all fixed-size EthLib verify vectors and `known_answer.hex`, and the same for leanXMSS
#      (`LeanXmss.verifyWithKeccak`) across its EthLib verify vectors.
#   2. Live GDB runtime snapshot capture (ASLR load bias, post-dlopen GOT slots, real stack/heap pointers,
#      real valid signature bytes, and live ABI postcondition check) across Linux x86-64 callers
#      (Rust native `.so`, Go cgo, Python PyO3, Node N-API), plus Lean kernel verification of each snapshot
#      and adversarial edge layouts (aliased inputs, exact `2^64` boundaries, unaligned x86-64 stack).
#   3. AArch64 linked ELF (`--no-relax`) Lean kernel verification with real valid signature + edge layouts,
#      for leanSPHINCS (step 4) and leanXMSS (step 4b), and the same for leanXMSS on an x86-64 static
#      ELF (step 4c).
#   4. Full-instruction physical x86-64 CPU vs Kraken `elfStep1` differential verification (valid + tampered +
#      dual undefined-flag seeds) and concrete AArch64 Kraken `elfStep1` execution across all 23 KAT vectors.
#
# Usage:
#   formal/native/run/empirical-check.sh [--callers native,go,python,node]
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
native=$(cd "$here/.." && pwd)
root=$(cd "$native/../.." && pwd)
crates=$root/crates
bindings=$root/bindings
kat=$crates/lean_sphincs/tests/lean_sphincs/known_answer.hex
xmss_kat=$crates/lean_xmss/tests/lean_xmss/ethlib/verify/verify_valid_known_answer/data.yaml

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
cleanup() {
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
(cd "$native" && lake build check-sphincs-bytes-kat check-xmss-bytes-kat run-elf-x64 run-elf-arm fuzz-kraken-x64)

echo "=== 2. Lean end-to-end byte-decoder KAT evaluation ==="
"$native/.lake/build/bin/check-sphincs-bytes-kat" "$crates"
"$native/.lake/build/bin/check-xmss-bytes-kat" "$crates"

check_witness_axioms() {
  local lean_file=$1
  local log_file=$2
  (cd "$native" && lake env lean "$lean_file") | tee "$log_file"
  if grep -q "sorryAx\|Lean\.ofReduceBool\|Lean\.trustCompiler" "$log_file"; then
    echo "ERROR: non-standard axiom in $lean_file" >&2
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
    uint8_t pk[32], msg[32], sig[7740];
    read_hex_line(f, pk, 32);
    read_hex_line(f, sig, 7740);
    fclose(f);
    for (int i = 0; i < 32; i++) msg[i] = (uint8_t)((7 * i + 3) & 0xff);
    return vfn(pk, 32, msg, 32, sig, 7740) == 0 ? 0 : 1;
}
EOF
  clang -O2 "$tmp/native_driver.c" -ldl -o "$tmp/native_driver"
  python3 "$here/capture_live_snapshot.py" \
    --elf "$native_so" --out "$tmp/snap_native.json" --expected 1 \
    -- "$tmp/native_driver" "$native_so" "$kat"
  python3 "$here/elf_witness.py" --arch x86_64 \
    --elf "$native_so" --snapshot "$tmp/snap_native.json" --edge-layouts \
    --out "$tmp/w_native.lean"
  check_witness_axioms "$tmp/w_native.lean" "$tmp/w_native.log"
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
    go_staged_lib=$go_lib
  fi
  (cd "$bindings/go" && go test -c -ldflags='-linkmode=external -extldflags=-Wl,--no-relax' -o "$tmp/go_sphincs.test" .)
  python3 "$here/capture_live_snapshot.py" \
    --elf "$tmp/go_sphincs.test" --out "$tmp/snap_go.json" --expected 1 \
    -- "$tmp/go_sphincs.test" -test.run '^TestSphincsBitFlipRegionsRejected$'
  python3 "$here/elf_witness.py" --arch x86_64 \
    --elf "$tmp/go_sphincs.test" --snapshot "$tmp/snap_go.json" \
    --out "$tmp/w_go.lean"
  check_witness_axioms "$tmp/w_go.lean" "$tmp/w_go.log"
fi

if has_caller python; then
  echo "=== 3c. Live ASLR snapshot Lean kernel witness (Python PyO3) ==="
  pybin=$(cd "$bindings/python" && uv run --extra dev which python)
  pyso=$(cd "$bindings/python" && "$pybin" -c "import py_lean_pq.py_lean_pq as m; print(m.__file__)")
  python3 "$here/capture_live_snapshot.py" \
    --elf "$pyso" --out "$tmp/snap_py.json" --expected 1 \
    -- "$pybin" -m pytest "$bindings/python/tests/test_known_answer.py" -k test_reproduces_the_known_answer
  python3 "$here/elf_witness.py" --arch x86_64 \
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
const msg = Buffer.from(Array.from({ length: 32 }, (_, i) => (7 * i + 3) & 0xff));
lpq.sphincsVerify(pk, msg, sig);
EOF
  python3 "$here/capture_live_snapshot.py" \
    --elf "$node_addon" --out "$tmp/snap_node.json" --expected 1 \
    -- node "$tmp/run_node.mjs" "$bindings/node" "$kat"
  python3 "$here/elf_witness.py" --arch x86_64 \
    --elf "$node_addon" --snapshot "$tmp/snap_node.json" \
    --out "$tmp/w_node.lean"
  check_witness_axioms "$tmp/w_node.lean" "$tmp/w_node.log"
fi

echo "=== 4. AArch64 valid-KAT + edge-layout Lean kernel witness ==="
clang --target=aarch64-unknown-linux-musl -c "$native/rustc/asm/signatures-aarch64.s" -o "$tmp/sig_arm.o"
"$llvm_objcopy" --keep-global-symbol=sphincs_verify --set-symbol-visibility=sphincs_verify=hidden "$tmp/sig_arm.o"
printf 'int sphincs_verify(void*,void*,void*); int _start(void){return sphincs_verify(0,0,0);}\n' \
  | clang --target=aarch64-unknown-linux-musl -x c -c - -o "$tmp/main_arm.o"
rust_lld="$rust_llvm_bin/rust-lld"
"$rust_lld" -flavor gnu --no-relax -o "$tmp/arm_test" "$tmp/main_arm.o" "$tmp/sig_arm.o"
python3 "$here/elf_witness.py" --arch aarch64 \
  --elf "$tmp/arm_test" --kat-hex "$kat" --edge-layouts \
  --emit-layout-json "$tmp/arm_layout.json" \
  --out "$tmp/w_arm.lean"
check_witness_axioms "$tmp/w_arm.lean" "$tmp/w_arm.log"

# leanXMSS: `xmss_verify` kept global in place of `sphincs_verify`, linked the same way, with an
# EthLib vector the reference verifier accepts as the real (pk, msg, sig).
link_xmss_elf() {
  local arch=$1
  shift
  clang --target="$arch-unknown-linux-musl" "$@" -c "$native/rustc/asm/signatures-$arch.s" -o "$tmp/sig_xmss_$arch.o"
  "$llvm_objcopy" --keep-global-symbol=xmss_verify --set-symbol-visibility=xmss_verify=hidden "$tmp/sig_xmss_$arch.o"
  printf 'int xmss_verify(void*,void*,void*); int _start(void){return xmss_verify(0,0,0);}\n' \
    | clang --target="$arch-unknown-linux-musl" -x c -c - -o "$tmp/main_xmss_$arch.o"
  "$rust_lld" -flavor gnu --no-relax -o "$tmp/xmss_$arch" "$tmp/main_xmss_$arch.o" "$tmp/sig_xmss_$arch.o"
}

echo "=== 4b. leanXMSS AArch64 valid-KAT + edge-layout Lean kernel witness ==="
link_xmss_elf aarch64
python3 "$here/elf_witness.py" --scheme xmss --arch aarch64 \
  --elf "$tmp/xmss_aarch64" --kat-yaml "$xmss_kat" --edge-layouts \
  --out "$tmp/w_xmss_arm.lean"
check_witness_axioms "$tmp/w_xmss_arm.lean" "$tmp/w_xmss_arm.log"

echo "=== 4c. leanXMSS x86-64 static-ELF valid-KAT + edge-layout Lean kernel witness ==="
link_xmss_elf x86_64 -Wa,-mrelax-relocations=no
python3 "$here/elf_witness.py" --scheme xmss --arch x86_64 \
  --elf "$tmp/xmss_x86_64" --kat-yaml "$xmss_kat" --edge-layouts \
  --out "$tmp/w_xmss_x64.lean"
check_witness_axioms "$tmp/w_xmss_x64.lean" "$tmp/w_xmss_x64.log"

echo "=== 5. Full-instruction physical x86-64 CPU vs Kraken elfStep1 differential check ==="
python3 "$here/diff_kraken_cpu.py" --undef-seed 0
python3 "$here/diff_kraken_cpu.py" --undef-seed 18446744073709551615
python3 "$here/diff_kraken_cpu.py" --tamper-offset 0

echo "=== 6. Cold-path callee hardware diff & single-instruction x86-64 silicon fuzzer ==="
python3 "$here/diff_callees_cpu.py" --undef-seed 0
python3 "$here/diff_callees_cpu.py" --undef-seed 18446744073709551615
python3 "$here/fuzz_kraken_x64.py"

echo "=== 7. Hardened check-linked-elf.py (unstripped + stripped, x86-64 + AArch64) ==="
native_so=$bindings/target/release/liblean_pq_native.so
python3 "$here/check-linked-elf.py" --arch x86_64 "$native_so"
cp "$native_so" "$tmp/native_stripped.so"
"$llvm_strip" "$tmp/native_stripped.so"
python3 "$here/check-linked-elf.py" --arch x86_64 --allow-stripped "$tmp/native_stripped.so"
python3 "$here/check-linked-elf.py" --arch aarch64 "$tmp/arm_test"
cp "$tmp/arm_test" "$tmp/arm_stripped"
"$llvm_strip" "$tmp/arm_stripped"
python3 "$here/check-linked-elf.py" --arch aarch64 --allow-stripped "$tmp/arm_stripped"

echo "=== 8. Concrete AArch64 Kraken elfStep1 across all 23 KAT vectors ==="
"$native/.lake/build/bin/run-elf-arm" --layout "$tmp/arm_layout.json" --crates "$crates"

echo "ALL EMPIRICAL CHECKS PASSED"
