#!/usr/bin/env bash
# Deliberate-break mutation tests verifying that the assembly-pinning and ingestion-faithfulness
# gates (`rustc/build.sh` and `rustc/ingest/compare.py` / `faithful.sh`) fail on real tampering.
# Runs entirely in a temporary directory and never modifies the working tree.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
pkg=$(cd "$here/.." && pwd)
root=$(cd "$pkg/../.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# ------------------------------------------------------------------------------
# 1. `rustc/build.sh` must reject a 1-byte Rust edit that changes emitted assembly.
# ------------------------------------------------------------------------------
scratch_repo="$tmp/repo"
copy_paths=(
  crates/keccak256/src
  crates/lean_xmss/src
  crates/lean_sphincs/src
  formal/lean_sig_asm/rustc/xmss.rs
  formal/lean_sig_asm/rustc/sphincs.rs
  formal/lean_sig_asm/rustc/mem.rs
  formal/lean_sig_asm/rustc/runtime.rs
  formal/lean_sig_asm/rustc/signatures.rs
  formal/lean_sig_asm/rustc/wrapper.rs
  formal/lean_sig_asm/rustc/build.sh
  formal/lean_sig_asm/rustc/rust-toolchain.toml
  formal/lean_sig_asm/rustc/SHA256SUMS
)
for p in "${copy_paths[@]}"; do
  mkdir -p "$(dirname "$scratch_repo/$p")"
  cp -R "$root/$p" "$scratch_repo/$p"
done

# Flip the boolean verdict in `sphincs_verify` (1-byte Rust edit: `verify(` -> `!verify(`).
python3 - "$scratch_repo/formal/lean_sig_asm/rustc/sphincs.rs" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = "u64::from(verify(&pk, msg, &sig))"
new = "u64::from(!verify(&pk, msg, &sig))"
assert old in text, "expected return expression in sphincs.rs"
open(path, "w", encoding="utf-8").write(text.replace(old, new, 1))
PY

if "$scratch_repo/formal/lean_sig_asm/rustc/build.sh" >"$tmp/build_mut.log" 2>&1; then
  echo "FAIL: rustc/build.sh unexpectedly accepted mutated sphincs.rs" >&2
  cat "$tmp/build_mut.log" >&2
  exit 1
fi
if ! grep -q "the assembly is not the one SHA256SUMS pins" "$tmp/build_mut.log"; then
  echo "FAIL: rustc/build.sh failed for unexpected reason on mutated sphincs.rs" >&2
  cat "$tmp/build_mut.log" >&2
  exit 1
fi
echo "PASS [reject] build.sh: 1-byte Rust edit in sphincs.rs rejected against SHA256SUMS"

# ------------------------------------------------------------------------------
# 2. `rustc/ingest/compare.py` (used by `faithful.sh`) must reject:
#    - an inserted instruction in x86-64 `sphincs_verify`
#    - an inserted instruction in AArch64 `sphincs_verify`
#    - a 1-byte `.rodata` mutation in x86-64 Keccak round constants
# ------------------------------------------------------------------------------
(cd "$pkg" && lake build -q print-rustc-code-x64 print-rustc-code-arm >&2)

for arch in x64 arm; do
  case $arch in
    x64) target=x86_64-unknown-linux-musl rustc_s="$pkg/rustc/asm/signatures-x86_64.s" ;;
    arm) target=aarch64-unknown-linux-musl rustc_s="$pkg/rustc/asm/signatures-aarch64.s" ;;
  esac
  "$pkg/.lake/build/bin/print-rustc-code-$arch" sphincs "$tmp/ing-$arch.s"
  clang --target="$target" -c "$rustc_s" -o "$tmp/rustc-$arch.o"
  clang --target="$target" -c "$tmp/ing-$arch.s" -o "$tmp/ing-$arch.o"

  # Control: unmodified ingested object must pass compare.py
  python3 "$pkg/rustc/ingest/compare.py" --entry sphincs_verify "$tmp/rustc-$arch.o" "$tmp/ing-$arch.o" >/dev/null

  # Mutation A: insert a `nop` immediately after `sphincs_verify:` label
  python3 - "$tmp/ing-$arch.s" "$tmp/ing-$arch-nop.s" <<'PY'
import sys
src, dst = sys.argv[1], sys.argv[2]
lines = open(src, encoding="utf-8").readlines()
out = []
found = False
for line in lines:
    out.append(line)
    if not found and line.strip() == "sphincs_verify:":
        out.append("  nop\n")
        found = True
assert found, "sphincs_verify: label not found"
open(dst, "w", encoding="utf-8").writelines(out)
PY
  clang --target="$target" -c "$tmp/ing-$arch-nop.s" -o "$tmp/ing-$arch-nop.o"
  if python3 "$pkg/rustc/ingest/compare.py" --entry sphincs_verify "$tmp/rustc-$arch.o" "$tmp/ing-$arch-nop.o" >/dev/null 2>&1; then
    echo "FAIL: compare.py unexpectedly accepted inserted nop in $arch sphincs_verify" >&2
    exit 1
  fi
  echo "PASS [reject] faithful/compare.py ($arch): inserted instruction in sphincs_verify rejected"
done

# Mutation B: flip 1 byte in `.rodata` of x86-64 printed assembly
python3 - "$tmp/ing-x64.s" "$tmp/ing-x64-rodata.s" <<'PY'
import re, sys
src, dst = sys.argv[1], sys.argv[2]
text = open(src, encoding="utf-8").read()
ro_pos = text.find(".section .rodata")
assert ro_pos != -1, "no .section .rodata found in ingested x86-64 assembly"
m = re.search(r"(\.byte\s+)(0x[0-9a-fA-F]+|\d+)", text[ro_pos:])
assert m, "no .byte directive found in .rodata of ingested x86-64 assembly"
val = int(m.group(2), 0)
mut = f"{m.group(1)}{val ^ 1}"
start = ro_pos + m.start()
end = ro_pos + m.end()
open(dst, "w", encoding="utf-8").write(text[:start] + mut + text[end:])
PY
clang --target=x86_64-unknown-linux-musl -c "$tmp/ing-x64-rodata.s" -o "$tmp/ing-x64-rodata.o"
if python3 "$pkg/rustc/ingest/compare.py" --entry sphincs_verify "$tmp/rustc-x64.o" "$tmp/ing-x64-rodata.o" >/dev/null 2>&1; then
  echo "FAIL: compare.py unexpectedly accepted mutated .rodata byte in x86-64 assembly" >&2
  exit 1
fi
echo "PASS [reject] faithful/compare.py (x64): 1-byte .rodata mutation rejected"

echo "ALL GATE MUTATION TESTS PASSED"
