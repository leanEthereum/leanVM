#!/usr/bin/env bash
# Runs the pinned assembly of the prover's transcript on its known answers. For x86-64 and AArch64:
#   1. Assemble `formal/Bridge/rustc/asm/transcript-<arch>.s`, the file the theorems are about, and link it with
#      `replay-kat.c` into a static ELF (`--no-relax`), as `Proofs/lean_sig_asm/run/xmss-check.sh`
#      links the signature assembly. `replay-kat.c` holds `scripts/transcript_kat.txt` and calls
#      `transcript_new`, `transcript_observe`, `transcript_sample` and `transcript_absorb_nonce` on
#      each of its steps, comparing the 240 bytes of the state after the step, and every challenge,
#      with the vectors (the 24 bytes after the tag of an absent `ground` left out).
#   2. Run the ELF: on the processor, where this is Linux on that architecture, and under the
#      Unicorn emulator (`emulate_elf.py`), where Python has the `unicorn` package. Each run must
#      print the summary line this script expects, with as many steps as the vectors hold.
#   3. The same on a mutant of the assembly, one changed instruction of `transcript_observe` (the
#      word that ends a scalar): each run must report a mismatch.
#
# A run that this machine cannot make is named and skipped. With `--strict` it fails instead: the
# machine's own architecture runs on the processor, and both under Unicorn.
#
# Needs `clang` with the two musl targets and an LLVM linker (`ld.lld`, or the toolchain's
# `rust-lld`); `python3` with `unicorn` for the emulator (`PYTHON` overrides the interpreter).
#
# Usage: formal/Proofs/lean_prover_asm/run/empirical-check.sh [--strict] [--asm DIR]
# `--asm DIR` reads `transcript-<arch>.s` in DIR instead of `formal/Bridge/rustc/asm`.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
pkg=$(cd "$here/.." && pwd)
kat=$pkg/scripts/transcript_kat.txt

strict=false
asm=$pkg/../../Bridge/rustc/asm
usage() { echo "usage: $0 [--strict] [--asm DIR]" >&2; exit 2; }
while [[ $# -gt 0 ]]; do
  case $1 in
    --strict) strict=true; shift ;;
    --asm) [[ $# -ge 2 ]] || usage; asm=$2; shift 2 ;;
    *) usage ;;
  esac
done

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

if [[ -n ${LLD:-} ]]; then
  lld=("$LLD")
elif command -v ld.lld >/dev/null; then
  lld=(ld.lld)
else
  rust_llvm_bin="$(rustc --print sysroot)/lib/rustlib/$(rustc -vV | awk '/^host:/{print $2}')/bin"
  lld=("$rust_llvm_bin/rust-lld" -flavor gnu)
fi

python=${PYTHON:-python3}
if "$python" -c 'import unicorn' 2>/dev/null; then unicorn=true; else unicorn=false; fi

steps=$(grep -cE '^(new|observe|sample|absorb_nonce) ' "$kat")
[[ $steps -gt 0 ]] || { echo "ERROR: $kat holds no step" >&2; exit 1; }
expected="summary: $steps steps replayed, 0 mismatches"
skipped=()
native=false

# link_replay ARCH ASSEMBLY OUT: the static ELF of `replay-kat.c` over ASSEMBLY.
link_replay() {
  local arch=$1 assembly=$2 out=$3 extra=()
  # The linker keeps the GOT loads of `memset` and `memcpy` that the proofs read.
  if [[ $arch == x86_64 ]]; then extra=(-Wa,-mrelax-relocations=no); fi
  clang --target="$arch-unknown-linux-musl" "${extra[@]}" -c "$assembly" -o "$out.asm.o"
  clang --target="$arch-unknown-linux-musl" "${extra[@]}" -O1 -ffreestanding -fno-builtin -fno-stack-protector \
    -fno-pic -mgeneral-regs-only -Wall -Wextra -Werror -DKAT="\"$kat\"" -c "$here/replay-kat.c" -o "$out.replay.o"
  "${lld[@]}" --no-relax -static -o "$out" "$out.replay.o" "$out.asm.o"
}

# The ways this machine runs a static Linux ELF of ARCH, one per line: `native`, `unicorn`.
runners() {
  if [[ $(uname -s) == Linux && $(uname -m) == "$1" ]]; then echo native; fi
  if $unicorn; then echo unicorn; fi
}

# run_elf RUNNER ELF: the program's output, and its status.
run_elf() {
  case $1 in
    native) "$2" ;;
    unicorn) "$python" "$here/emulate_elf.py" "$2" ;;
  esac
}

for arch in aarch64 x86_64; do
  echo "=== $arch: link the pinned assembly with replay-kat.c ==="
  link_replay "$arch" "$asm/transcript-$arch.s" "$tmp/replay_$arch"
  # One changed instruction: the word after a waiting scalar's limbs, 1 in `state.rs`, is 2.
  case $arch in
    x86_64) from=$'\tmovq\t$1, 56(%rbx,%rdi,8)' to=$'\tmovq\t$2, 56(%rbx,%rdi,8)' ;;
    aarch64) from=$'\tmov\tw10, #1' to=$'\tmov\tw10, #2' ;;
  esac
  [[ $(grep -cxF "$from" "$asm/transcript-$arch.s") -eq 1 ]] ||
    { echo "ERROR: transcript-$arch.s does not hold the mutant's instruction once: $from" >&2; exit 1; }
  awk -v from="$from" -v to="$to" '$0 == from { print to; next } { print }' "$asm/transcript-$arch.s" \
    >"$tmp/mutant-$arch.s"
  link_replay "$arch" "$tmp/mutant-$arch.s" "$tmp/mutant_$arch"

  ran=()
  while read -r runner; do
    [[ -n $runner ]] || continue
    echo "=== $arch, $runner: the known answers on the pinned assembly ==="
    run_elf "$runner" "$tmp/replay_$arch" | tee "$tmp/replay.log"
    if [[ "$(tail -n 1 "$tmp/replay.log")" != "$expected" ]]; then
      echo "ERROR: $arch, $runner: the last line is not: $expected" >&2
      exit 1
    fi
    if run_elf "$runner" "$tmp/mutant_$arch" >"$tmp/mutant.log" 2>&1; then
      echo "ERROR: $arch, $runner: the mutant reproduces the known answers" >&2
      exit 1
    fi
    if ! grep -q '^MISMATCH at line ' "$tmp/mutant.log"; then
      echo "ERROR: $arch, $runner: the mutant failed without a mismatch" >&2
      cat "$tmp/mutant.log" >&2
      exit 1
    fi
    echo "mutant rejected as expected: $(tail -n 1 "$tmp/mutant.log")"
    ran+=("$runner")
    if [[ $runner == native ]]; then native=true; fi
  done < <(runners "$arch")

  if [[ " ${ran[*]-} " != *" unicorn "* ]]; then
    skipped+=("$arch under Unicorn ($python has no unicorn package)")
  fi
  if [[ ${#ran[@]} -eq 0 ]]; then
    echo "$arch: assembled and linked, not run"
  fi
done

if ! $native; then
  skipped+=("the processor's run (this is not Linux on x86-64 or AArch64)")
fi
if [[ ${#skipped[@]} -gt 0 ]]; then
  printf 'SKIPPED: %s\n' "${skipped[@]}"
  if $strict; then
    echo "ERROR: --strict, and a run was skipped" >&2
    exit 1
  fi
fi
echo "=== the pinned assembly's empirical checks passed ==="
