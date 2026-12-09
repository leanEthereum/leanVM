#!/usr/bin/env bash
# leanXMSS's linked-ELF checks:
#   1. `check-xmss-bytes-kat`: leanXMSS's byte model on its fixed-size known answers.
#   2. For AArch64 and x86-64: link `xmss_verify` into a static ELF (`--no-relax`), check it executes
#      the proved machine code (`check-linked-elf.py`), generate a Lean witness instantiating
#      `XmssVerifier.verify_correct` / `verify_confined` on it with the valid known answer and the
#      adversarial edge layouts (`elf_witness.py`), and check that witness with Lean, requiring every
#      `#print axioms` line to be `[propext, Classical.choice, Quot.sound]`.
#      Then the compiled checker of `XmssAsm.Statement.Binary{X64,Arm}.LinkedElfVerifyConfined`
#      (`check-linked-elf-xmss-{x64,arm}`) must accept the file: its decoded bytes are the proved
#      programs at a layout that `verify{X64,Arm}Elf` accepts, and `_start` calls `xmss_verify`.
#      A function with a `.p2align` that pads zero bytes cannot be placed by Kraken's layout, which
#      gives every directive a positive size: `elf_witness.py` then exits 3 and names the
#      directives, and this script skips that architecture's witness and compiled checker with
#      that reason. In the current pin, x86-64 `xmss_verify` has two such pads.
#
# Usage: formal/lean_sig_asm/run/xmss-check.sh
# `LAKE_BUILD` overrides the build command (default `lake build`), run from `formal/lean_sig_asm`.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
native=$(cd "$here/.." && pwd)
root=$(cd "$native/../.." && pwd)
crates=$root/crates
kat=$crates/lean_xmss/tests/lean_xmss/known_answer.hex
read -ra lake_build <<<"${LAKE_BUILD:-lake build}"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

rust_llvm_bin="$(rustc --print sysroot)/lib/rustlib/$(rustc -vV | awk '/^host:/{print $2}')/bin"
llvm_objcopy="${LLVM_OBJCOPY:-$(command -v llvm-objcopy || echo "$rust_llvm_bin/llvm-objcopy")}"
rust_lld="$rust_llvm_bin/rust-lld"

echo "=== 1. check-xmss-bytes-kat ==="
(cd "$native" && "${lake_build[@]}" check-xmss-bytes-kat)
"$native/.lake/build/bin/check-xmss-bytes-kat" "$crates" | tee "$tmp/kat.log"
expected="summary: 23 fixed-size vectors checked (1 valid, 22 invalid), 0 mismatches"
if [[ "$(tail -n 1 "$tmp/kat.log")" != "$expected" ]]; then
  echo "ERROR: check-xmss-bytes-kat's last line is not: $expected" >&2
  exit 1
fi

echo "=== 2. Build the end theorems ==="
(cd "$native" && "${lake_build[@]}" NativeRustcX64.Xmss NativeRustcArm.Xmss \
  check-linked-elf-xmss-x64 check-linked-elf-xmss-arm)

# `xmss_verify` kept global (hidden) and called from a stub `_start`.
link_xmss_elf() {
  local arch=$1
  shift
  clang --target="$arch-unknown-linux-musl" "$@" -c "$native/rustc/asm/signatures-$arch.s" -o "$tmp/sig_xmss_$arch.o"
  "$llvm_objcopy" --keep-global-symbol=xmss_verify --set-symbol-visibility=xmss_verify=hidden "$tmp/sig_xmss_$arch.o"
  printf 'int xmss_verify(void*,void*,void*); int _start(void){return xmss_verify(0,0,0);}\n' |
    clang --target="$arch-unknown-linux-musl" -x c -c - -o "$tmp/main_xmss_$arch.o"
  "$rust_lld" -flavor gnu --no-relax -o "$tmp/xmss_$arch" "$tmp/main_xmss_$arch.o" "$tmp/sig_xmss_$arch.o"
}

check_witness_axioms() {
  local lean_file=$1 log_file=$2
  (cd "$native" && lake env lean "$lean_file") | tee "$log_file"
  local want got
  want=$(grep -c '^#print axioms ' "$lean_file")
  got=$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]$" "$log_file" || true)
  if [[ "$want" -eq 0 || "$got" -ne "$want" || "$(grep -c 'axiom' "$log_file")" -ne "$want" ]]; then
    echo "ERROR: $lean_file: $got of $want #print axioms lines are [propext, Classical.choice, Quot.sound]" >&2
    exit 1
  fi
}

skipped=()
for arch in aarch64 x86_64; do
  echo "=== 3. $arch: link, check-linked-elf.py, elf_witness.py, Lean witness, check-linked-elf-xmss ==="
  if [[ $arch == x86_64 ]]; then
    link_xmss_elf "$arch" -Wa,-mrelax-relocations=no
  else
    link_xmss_elf "$arch"
  fi
  python3 "$here/check-linked-elf.py" --scheme xmss --arch "$arch" "$tmp/xmss_$arch"
  status=0
  python3 "$here/elf_witness.py" --scheme xmss --arch "$arch" --elf "$tmp/xmss_$arch" \
    --kat-hex "$kat" --edge-layouts --out "$tmp/w_xmss_$arch.lean" || status=$?
  if [[ $status -eq 3 ]]; then
    echo "SKIPPED: $arch Lean witness and compiled checker: a placed function has .p2align pads of zero bytes (named above), which Kraken's layout cannot place"
    skipped+=("$arch")
    continue
  elif [[ $status -ne 0 ]]; then
    exit "$status"
  fi
  check_witness_axioms "$tmp/w_xmss_$arch.lean" "$tmp/w_xmss_$arch.log"
  if [[ $arch == x86_64 ]]; then checker=check-linked-elf-xmss-x64; else checker=check-linked-elf-xmss-arm; fi
  "$native/.lake/build/bin/$checker" "$tmp/xmss_$arch"
done

if [[ ${#skipped[@]} -gt 0 ]]; then
  echo "=== leanXMSS linked-ELF checks passed; Lean witness and compiled checker skipped on: ${skipped[*]} ==="
else
  echo "=== leanXMSS linked-ELF checks passed ==="
fi
