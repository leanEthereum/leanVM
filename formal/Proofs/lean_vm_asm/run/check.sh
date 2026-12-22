#!/usr/bin/env bash
# The rustc-compiled leanVM verifier `leanvm_verify` (x86-64 or AArch64 machine code) against the crate `verifier`:
# natively on a host of the architecture, else under QEMU user mode.
#
# Usage, from anywhere:
#   run/check.sh                            # x86-64, `Bridge/rustc_vm/vm/asm/vm-x86_64.s`
#   run/check.sh --arch arm                 # AArch64, `Bridge/rustc_vm/vm/asm/vm-aarch64.s`
#   run/check.sh [--arch x86|arm] FILE      # a given assembly file exporting `leanvm_verify`
#   CHECK_VM_FIXTURES=DIR                   # the leanVM verifier fixtures to use, one directory per proof holding
#                                           # `bytecode.bin`, `public_input.bin` and `proof.bin`; without it, they
#                                           # are exported to the output directory first
#                                           # (`formal/Proofs/lean_vm/scripts/export-verifier-fixtures-rust.sh`)
# The cases, the assembly and the harness go to a fresh temporary directory, or to $CHECK_OUT when set; the script
# prints it. The exit code is 0 when every case gives the crate's answer.
#
# Needs cargo and rustc with the target `x86_64-unknown-linux-musl` or `aarch64-unknown-linux-musl` (the harness is
# static, linked by rustc's own `rust-lld`, so no C toolchain or sysroot of the target), clang and an objcopy
# (clang's `llvm-objcopy`, else `llvm-objcopy` or `objcopy` on the PATH) to assemble, and for AArch64 on another
# host `qemu-aarch64-static` (or $QEMU_AARCH64) on the PATH.
#
# `reference/` (a Cargo project of its own) writes the cases: each fixture's honest proof and copies of it cut,
# extended, or with a bit flipped near each end, in the announced sizes, in the first root and at pseudo-random
# positions, plus mutated public inputs and mutated valid bytecodes (`reference/src/vm.rs`), each with its program
# prepared by `native_vm::prepare`, the working area's size `native_vm::WORK_WORDS`, and what the crate `verifier`
# returns. `harness.rs`, linked with the assembled verifier, lays out each case's context and working area as
# `Bridge/rustc_vm/vm/src/lib.rs` asks, runs each case with guards immediately before and after each area in separate
# placements, and compares its result with that bit. It also runs contexts `leanvm_verify` must reject (an
# undersized or misaligned working area, a bad program pointer, a null proof, counts of 2^32). The summary counts
# each placement separately.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
project=$(dirname "$here")

arch=x86
given=
while [[ $# -gt 0 ]]; do
  case $1 in
    --arch) arch=${2:-}; shift 2 || { echo "--arch needs x86 or arm" >&2; exit 2; } ;;
    --arch=*) arch=${1#--arch=}; shift ;;
    -*) echo "unknown option $1" >&2; exit 2 ;;
    *) [[ -z $given ]] || { echo "at most one assembly file" >&2; exit 2; }; given=$1; shift ;;
  esac
done

case $arch in
  x86)
    triple=x86_64-unknown-linux-musl
    machine=x86_64
    qemu=${QEMU_X86_64:-qemu-x86_64-static}
    ;;
  arm)
    triple=aarch64-unknown-linux-musl
    machine=aarch64
    qemu=${QEMU_AARCH64:-qemu-aarch64-static}
    ;;
  *) echo "unknown architecture $arch, not x86 or arm" >&2; exit 2 ;;
esac
asm=$(realpath "${given:-$project/../../Bridge/rustc_vm/vm/asm/vm-$machine.s}")
runner=()
[[ $(uname -m) == "$machine" ]] || runner=("$qemu")

objcopy=$(clang --print-prog-name=llvm-objcopy)
[[ $objcopy == */* && -x $objcopy ]] || objcopy=$(command -v llvm-objcopy || command -v objcopy) \
  || { echo "no llvm-objcopy or objcopy" >&2; exit 2; }

# Pin the harness's rustc toolchain to `Bridge/rustc_vm/rust-toolchain.toml` unless caller overrides it.
if [[ -z ${RUSTUP_TOOLCHAIN:-} && -f "$project/../../Bridge/rustc_vm/rust-toolchain.toml" ]]; then
  RUSTUP_TOOLCHAIN=$(sed -n 's/^channel = "\(.*\)"$/\1/p' "$project/../../Bridge/rustc_vm/rust-toolchain.toml")
  export RUSTUP_TOOLCHAIN
fi

out=${CHECK_OUT:-$(mktemp -d)}
mkdir -p "$out"
out=$(realpath "$out")
echo "outputs in $out"

if [[ -n ${CHECK_VM_FIXTURES:-} ]]; then
  fixtures=$(realpath "$CHECK_VM_FIXTURES")
else
  echo "exporting the leanVM verifier fixtures"
  if ! "$project/../lean_vm/scripts/export-verifier-fixtures-rust.sh" "$out/fixtures" >"$out/fixtures.log" 2>&1; then
    tail -40 "$out/fixtures.log"
    exit 1
  fi
  fixtures=$out/fixtures
fi

echo "building the case generator"
cargo build --release --quiet --manifest-path "$here/reference/Cargo.toml"
"$here/reference/target/release/reference" "$out" "$fixtures"

echo "assembling $asm"
asflags=()
[[ $arch != x86 ]] || asflags+=(-Wa,-mrelax-relocations=no)
clang --target="$triple" "${asflags[@]}" -c -o "$out/vm.o" "$asm"
# Only the entry stays global.
"$objcopy" --keep-global-symbol=leanvm_verify "$out/vm.o"

echo "building the harness for $triple"
# The fixture runner executes the pinned instruction forms, not the linker's relaxed forms.
rustc --edition 2024 -C opt-level=1 --target "$triple" -C linker=rust-lld -C link-arg=--no-relax \
  -C "link-arg=$out/vm.o" \
  -o "$out/harness" "$here/harness.rs"

total=0
bad=0
run_case() {
  local name=$1 placement=$2
  shift 2
  local rc=0 count failures
  timeout 600 "${runner[@]}" "$out/harness" "--guard-$placement" "$@" \
    >"$out/$name.$placement.log" 2>"$out/$name.$placement.err" || rc=$?
  cat "$out/$name.$placement.log"
  count=$(grep -cE '^(ok|MISMATCH) ' "$out/$name.$placement.log" || true)
  failures=$(grep -c '^MISMATCH ' "$out/$name.$placement.log" || true)
  if [[ $rc -ne 0 && $failures -eq 0 ]]; then
    count=$((count + 1))
    failures=1
  fi
  total=$((total + count))
  bad=$((bad + failures))
  if [[ $rc -ne 0 && $rc -ne 1 ]]; then
    echo "$name ($placement): HARNESS ERROR (exit $rc): $(cat "$out/$name.$placement.err")"
  fi
  [[ -s $out/$name.$placement.err ]] || rm -f "$out/$name.$placement.err"
}
for placement in after before; do
  echo "running with guard pages immediately $placement payloads"
  run_case vm_preconditions "$placement" --vm-preconditions "$out/preconditions"
  while read -r name; do
    run_case "$name" "$placement" "$out/$name.case"
  done <"$out/cases.list"
done

verify=$(cat "$out"/*.case | grep -c '^expect 1' || true)
cases=$(wc -l <"$out/cases.list")
echo
echo "$verify of $cases cases verify, $((cases - verify)) do not (the crate's verdicts)"
echo "$((total - bad)) of $total runs agree on $arch; outputs in $out"
[[ $bad -eq 0 ]]
