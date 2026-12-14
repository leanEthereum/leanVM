#!/usr/bin/env bash
# AArch64 lockstep of Kraken's `step1` against the Unicorn emulator (`lockstep_arm.py`).
#
# Links the proved `sphincs_verify` (with `--scheme xmss`: `xmss_verify`) of
# `rustc/asm/signatures-aarch64.s` into a static AArch64 ELF with `--no-relax`, checks it with
# `check-linked-elf-arm --no-wrappers` (`check-linked-elf-xmss-arm --no-wrappers`), and runs the valid known
# answer, one tampered signature and one tampered public key in lockstep: after every instruction,
# the PC, `X0` to `X30`, `SP` and `NZCV` of Kraken and Unicorn must be equal, and at return the
# stack. Exits 0 only if they agree at each step and the instruction sites that no input executes
# are exactly `sites/arm-lockstep.txt` (`sites/arm-lockstep-xmss.txt`). `--update-sites` rewrites
# that list.
#
# Needs `clang`, `llvm-objcopy`, an LLVM linker (`ld.lld`, or the toolchain's `rust-lld`), `lake`,
# and Python's `unicorn` package.
#
# Usage: formal/Proofs/lean_sig_asm/run/lockstep-arm.sh [--scheme sphincs|xmss] [--update-sites]
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
pkg=$(cd "$here/.." && pwd)

scheme=sphincs
update=()
while [[ $# -gt 0 ]]; do
  case $1 in
    --scheme) scheme=${2:-}; shift 2 ;;
    --update-sites) update=(--update-sites); shift ;;
    *) echo "usage: $0 [--scheme sphincs|xmss] [--update-sites]" >&2; exit 2 ;;
  esac
done
case $scheme in
  sphincs) checker=check-linked-elf-arm; sites=arm-lockstep.txt ;;
  xmss) checker=check-linked-elf-xmss-arm; sites=arm-lockstep-xmss.txt ;;
  *) echo "usage: $0 [--scheme sphincs|xmss] [--update-sites]" >&2; exit 2 ;;
esac
entry=${scheme}_verify

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

(cd "$pkg" && lake build -q lockstep-arm "$checker")

llvm_objcopy=${LLVM_OBJCOPY:-llvm-objcopy}
if [[ -n ${LLD:-} ]]; then
  lld=("$LLD")
elif command -v ld.lld >/dev/null; then
  lld=(ld.lld)
else
  rust_llvm_bin="$(rustc --print sysroot)/lib/rustlib/$(rustc -vV | awk '/^host:/{print $2}')/bin"
  lld=("$rust_llvm_bin/rust-lld" -flavor gnu)
fi

clang --target=aarch64-unknown-linux-musl -c "$pkg/../../Bridge/rustc/asm/signatures-aarch64.s" -o "$tmp/sig_arm.o"
"$llvm_objcopy" --keep-global-symbol="$entry" --set-symbol-visibility="$entry"=hidden "$tmp/sig_arm.o"
printf 'int %s(void*,void*,void*); int _start(void){return %s(0,0,0);}\n' "$entry" "$entry" \
  | clang --target=aarch64-unknown-linux-musl -x c -c - -o "$tmp/main_arm.o"
"${lld[@]}" --no-relax -o "$tmp/arm_test" "$tmp/main_arm.o" "$tmp/sig_arm.o"

start=$SECONDS
python3 "$here/lockstep_arm.py" --scheme "$scheme" --elf "$tmp/arm_test" --unexecuted "$here/sites/$sites" "${update[@]}"
echo "lockstep time: $((SECONDS - start)) s"
