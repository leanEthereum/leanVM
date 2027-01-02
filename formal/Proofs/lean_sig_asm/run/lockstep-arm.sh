#!/usr/bin/env bash
# AArch64 lockstep of Kraken's `step1` against the Unicorn emulator (`lockstep_arm.py`).
#
# Links the proved `sphincs_verify` of `rustc/asm/sphincs-aarch64.s` into a static AArch64 ELF
# with `--no-relax`, checks it with `check-linked-elf-arm --no-wrappers`, and runs the valid known
# answer, one tampered signature and one tampered public key in lockstep: after every instruction,
# the PC, `X0` to `X30`, `SP` and `NZCV` of Kraken and Unicorn must be equal, and at return the
# stack. Exits 0 only if they agree at each step and the instruction sites that no input executes
# are exactly `sites/arm-lockstep.txt`. `--update-sites` rewrites
# that list.
#
# Needs `clang`, `llvm-objcopy`, an LLVM linker (`ld.lld`, or the toolchain's `rust-lld`), `lake`,
# and Python's `unicorn` package.
#
# Usage: formal/Proofs/lean_sig_asm/run/lockstep-arm.sh [--update-sites]
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
pkg=$(cd "$here/.." && pwd)

update=()
usage() { echo "usage: $0 [--update-sites]" >&2; exit 2; }
while [[ $# -gt 0 ]]; do
  case $1 in
    --update-sites) update=(--update-sites); shift ;;
    *) usage ;;
  esac
done
entry=sphincs_verify

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

(cd "$pkg" && lake build -q lockstep-arm check-linked-elf-arm)

llvm_objcopy=${LLVM_OBJCOPY:-llvm-objcopy}
if [[ -n ${LLD:-} ]]; then
  lld=("$LLD")
elif command -v ld.lld >/dev/null; then
  lld=(ld.lld)
else
  rust_llvm_bin="$(rustc --print sysroot)/lib/rustlib/$(rustc -vV | awk '/^host:/{print $2}')/bin"
  lld=("$rust_llvm_bin/rust-lld" -flavor gnu)
fi

clang --target=aarch64-unknown-linux-musl -c "$pkg/../../Bridge/rustc/asm/sphincs-aarch64.s" -o "$tmp/sig_arm.o"
"$llvm_objcopy" --keep-global-symbol="$entry" --set-symbol-visibility="$entry"=hidden "$tmp/sig_arm.o"
printf 'int %s(void*,void*,void*); int _start(void){return %s(0,0,0);}\n' "$entry" "$entry" \
  | clang --target=aarch64-unknown-linux-musl -x c -c - -o "$tmp/main_arm.o"
"${lld[@]}" --no-relax -o "$tmp/arm_test" "$tmp/main_arm.o" "$tmp/sig_arm.o"

start=$SECONDS
python3 "$here/lockstep_arm.py" --elf "$tmp/arm_test" --unexecuted "$here/sites/arm-lockstep.txt" "${update[@]}"
echo "lockstep time: $((SECONDS - start)) s"
