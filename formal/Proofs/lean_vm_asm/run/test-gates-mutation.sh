#!/usr/bin/env bash
# Changing one instruction's destination register must trip both VM assembly gates.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
project=$(dirname "$here")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
rustc=$tmp/formal/Bridge/rustc_vm
mkdir -p "$rustc/vm"
cp "$project/../../Bridge/rustc_vm/"{build.sh,rust-toolchain.toml,SHA256SUMS} "$rustc"
cp -R "$project/../../Bridge/rustc_vm/vm/"{src,asm} "$rustc/vm"
asm=$rustc/vm/asm/vm-x86_64.s

# Clobber a different register during the entry's context load (same instruction length).
sed -i '/^leanvm_verify:/,/^\.Lfunc_end/ s/\(movq[[:space:]]*32(%rdi), \)%rdx/\1%rcx/' "$asm"
grep -Eq '^\s+movq\s+32\(%rdi\), %rcx$' "$asm"

expect_reject() {
  local description=$1 pattern=$2
  shift 2
  if "$@" >"$tmp/reject.log" 2>&1; then
    echo "FAIL: $description accepted the changed leanvm_verify instruction" >&2
    exit 1
  fi
  if ! grep -m1 -E "$pattern" "$tmp/reject.log"; then
    cat "$tmp/reject.log" >&2
    echo "FAIL: $description rejected assembly for the wrong reason" >&2
    exit 1
  fi
  echo "PASS [reject] $description"
}

expect_reject 'build.sh --check' 'vm/asm: DIFFERS from committed assembly' "$rustc/build.sh" --check
expect_reject 'faithful.sh' '^MISMATCH leanvm_verify\+0x[0-9a-f]+: bytes ' \
  "$project/ingest/faithful.sh" --assembly-dir "$rustc/vm/asm"
