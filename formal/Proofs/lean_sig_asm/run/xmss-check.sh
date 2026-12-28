#!/usr/bin/env bash
# leanXMSS's linked-ELF checks:
#   1. `check-xmss-bytes-kat`: leanXMSS's byte model on its fixed-size known answers.
#   2. For AArch64 and x86-64: link `xmss_verify` into a static ELF (`--no-relax`), check it executes
#      the proved machine code (`check-linked-elf.py`), generate a Lean witness instantiating
#      `XmssVerifier.verify_correct` / `verify_confined` on it with the valid known answer and the
#      adversarial edge layouts (`elf_witness.py`), and check that witness with Lean, requiring
#      `[propext, Classical.choice, Quot.sound]` of both theorems of each case, by name.
#      The layout leaves out the alignment directives that pad zero bytes, as the ingested
#      programs do (`rustc/asm/*.aligns`).
#   3. The compiled checker of `XmssAsm.Statement.Binary{X64,Arm}.LinkedElfVerifyConfined .none`
#      (`check-linked-elf-xmss-{x64,arm} --no-wrappers`) must accept a linked file: its decoded
#      bytes are the proved programs at a layout that `verify{X64,Arm}Elf` accepts, and a caller
#      reaches `xmss_verify`. On AArch64 the file is the static ELF of step 2. On x86-64 it is a
#      shared library linked with `-z relro -z now`: the checker rejects a GOT slot in a writable
#      segment of a file that runs without a loader, which the static ELF is. The ingested programs
#      leave out the alignment directives that pad zero bytes (`rustc/asm/*.aligns`), so the checker
#      places x86-64 `xmss_verify`. Without an option the checker selects both wrappers, which
#      these files do not hold, so it must reject them.
#   4. The wrapper modes of the checker. For each architecture, a shared library of `xmss_verify`
#      and the two wrappers of `rustc/asm/xmss-wrapper-<arch>.s`, whose exported `entry` calls both
#      wrappers, must pass with `--wrappers all`, `bool`, `checked` and `none`. A library whose
#      `entry` calls one wrapper only must pass with that wrapper's mode and fail the caller check
#      of `--wrappers all`. The layout that `checkLinkedElf{X64,Arm}` finds in the library of both
#      wrappers must be the `lay` of the committed witness `XmssAsm/Witness/{X64,Arm}.lean`
#      (`run/check-witness-layout-{x64,arm}.lean`), which names that library.
#   5. A library that holds both schemes: the reference objects of the bindings
#      (`bindings/native/scripts/check-proved-objects.sh --reference`: the proved leanSPHINCS and
#      leanXMSS code and the four wrappers, renamed `__leanvm_proved_*`), with an `entry` that calls
#      the four wrappers, must pass `check-linked-elf-{x64,arm} --wrappers all` and
#      `check-linked-elf-xmss-{x64,arm} --wrappers all`. The wrappers of the two schemes have the
#      same instructions, so this fails if the duplicate-entry check counts one scheme's wrapper as
#      a copy of the other's.
#
# Needs `clang` with the two musl targets, the toolchain's `rust-lld`, and `llvm-objcopy` (LLVM 19
# or later for step 5, from rustup's `llvm-tools`).
#
# Usage: formal/Proofs/lean_sig_asm/run/xmss-check.sh
# `LAKE_BUILD` overrides the build command (default `lake build`), run from `formal/Proofs/lean_sig_asm`.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
native=$(cd "$here/.." && pwd)
root=$(cd "$native/../../.." && pwd)
bridge=$(cd "$native/../../Bridge" && pwd)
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
(cd "$native" && "${lake_build[@]}" NativeRustcX64.Xmss NativeRustcArm.Xmss XmssAsmWitness \
  check-linked-elf-xmss-x64 check-linked-elf-xmss-arm check-linked-elf-x64 check-linked-elf-arm)

# `xmss_verify` kept global (hidden) and called from a stub `_start`.
link_xmss_elf() {
  local arch=$1
  shift
  clang --target="$arch-unknown-linux-musl" "$@" -c "$bridge/rustc/asm/signatures-$arch.s" -o "$tmp/sig_xmss_$arch.o"
  "$llvm_objcopy" --keep-global-symbol=xmss_verify --set-symbol-visibility=xmss_verify=hidden "$tmp/sig_xmss_$arch.o"
  printf 'int xmss_verify(void*,void*,void*); int _start(void){return xmss_verify(0,0,0);}\n' |
    clang --target="$arch-unknown-linux-musl" -x c -c - -o "$tmp/main_xmss_$arch.o"
  "$rust_lld" -flavor gnu --no-relax -o "$tmp/xmss_$arch" "$tmp/main_xmss_$arch.o" "$tmp/sig_xmss_$arch.o"
}

# check_witness_axioms LEAN_FILE LOG_FILE CASE...: Lean checks the generated witness, and it reports
# the three standard axioms for `real_elf_verify_{correct,confined}` and for both theorems of each
# CASE, and for nothing else.
check_witness_axioms() {
  local lean_file=$1 log_file=$2 name
  shift 2
  local names=(real_elf_verify_correct real_elf_verify_confined)
  for name in "$@"; do names+=("real_elf_${name}_correct" "real_elf_${name}_confined"); done
  (cd "$native" && lake env lean "$lean_file") | tee "$log_file"
  for name in "${names[@]}"; do
    if ! grep -qF ".$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$log_file"; then
      echo "ERROR: $lean_file: no \`$name\` on [propext, Classical.choice, Quot.sound]" >&2
      exit 1
    fi
  done
  if [[ "$(grep -c 'axiom' "$log_file")" -ne ${#names[@]} ]]; then
    echo "ERROR: $lean_file: axiom lines other than those of ${names[*]}" >&2
    exit 1
  fi
}

# The cases of a generated witness: the known answer, and the edge layouts (`--edge-layouts`).
# AArch64 has no unaligned stack: `StackOk` requires `SP % 16 = 0`.
witness_cases=(primary edge_aliased edge_subslice_alias edge_high_stack edge_high_sig)

for arch in aarch64 x86_64; do
  echo "=== 3. $arch: link, check-linked-elf.py, elf_witness.py, Lean witness ==="
  if [[ $arch == x86_64 ]]; then
    link_xmss_elf "$arch" -Wa,-mrelax-relocations=no
  else
    link_xmss_elf "$arch"
  fi
  python3 "$here/check-linked-elf.py" --scheme xmss --arch "$arch" "$tmp/xmss_$arch"
  python3 "$here/elf_witness.py" --scheme xmss --arch "$arch" --elf "$tmp/xmss_$arch" \
    --kat-hex "$kat" --edge-layouts --out "$tmp/w_xmss_$arch.lean"
  if [[ $arch == x86_64 ]]; then
    check_witness_axioms "$tmp/w_xmss_$arch.lean" "$tmp/w_xmss_$arch.log" "${witness_cases[@]}" edge_unaligned_stack
  else
    check_witness_axioms "$tmp/w_xmss_$arch.lean" "$tmp/w_xmss_$arch.log" "${witness_cases[@]}"
  fi
done

bin=$native/.lake/build/bin

# expect_reject PATTERN CHECKER ARG...: the checker rejects the file with a message matching PATTERN.
expect_reject() {
  local pattern=$1
  shift
  if "$@" >"$tmp/reject.log" 2>&1; then
    echo "ERROR: accepted: $*" >&2
    exit 1
  fi
  if ! grep -q "$pattern" "$tmp/reject.log"; then
    echo "ERROR: rejected without a message matching \`$pattern\`: $*" >&2
    cat "$tmp/reject.log" >&2
    exit 1
  fi
  echo "rejected as expected ($(basename "$1") ${*:2:$#-2}): $(tail -n 1 "$tmp/reject.log")"
}

echo "=== 4. check-linked-elf-xmss-{arm,x64} --no-wrappers ==="
"$bin/check-linked-elf-xmss-arm" --no-wrappers "$tmp/xmss_aarch64"
# x86-64: a shared library with a read-only GOT, called from `entry`.
printf 'int xmss_verify(void*,void*,void*); int entry(void*a,void*b,void*c){return xmss_verify(a,b,c);}\n' |
  clang --target=x86_64-unknown-linux-musl -fPIC -x c -c - -o "$tmp/entry_xmss_x86_64.o"
"$rust_lld" -flavor gnu --no-relax -shared -z relro -z now -o "$tmp/libxmss_x86_64.so" \
  "$tmp/entry_xmss_x86_64.o" "$tmp/sig_xmss_x86_64.o"
"$bin/check-linked-elf-xmss-x64" --no-wrappers "$tmp/libxmss_x86_64.so"
# The default mode selects both wrappers, which these files do not hold.
expect_reject 'xmss_verify_bool' "$bin/check-linked-elf-xmss-arm" "$tmp/xmss_aarch64"
expect_reject 'xmss_verify_bool' "$bin/check-linked-elf-xmss-x64" "$tmp/libxmss_x86_64.so"

# Exported entries that call both wrappers, `xmss_verify_bool` only, and `xmss_verify_checked` only.
decls='unsigned long xmss_verify_bool(const unsigned char*, const unsigned char*, const unsigned char*);
unsigned long xmss_verify_checked(const unsigned char*, unsigned long, const unsigned char*, unsigned long,
                                  const unsigned char*, unsigned long);
#define ARGS const unsigned char *pk, unsigned long pkl, const unsigned char *m, unsigned long ml, \
             const unsigned char *s, unsigned long sl
'
caller_all='int entry(ARGS) { if (xmss_verify_checked(pk, pkl, m, ml, s, sl) != 0) return 1;
  return xmss_verify_bool(pk, m, s) == 1 ? 0 : 1; }'
caller_bool='int entry(ARGS) { (void)pkl; (void)ml; (void)sl; return xmss_verify_bool(pk, m, s) == 1 ? 0 : 1; }'
caller_checked='int entry(ARGS) { return xmss_verify_checked(pk, pkl, m, ml, s, sl) != 0; }'
printf '{ global: entry; local: *; };\n' >"$tmp/entry.ver"

# link_shared ARCH OUT OBJECT...: a shared library that exports `entry` only, with a read-only GOT.
link_shared() {
  local out=$2
  shift 2
  "$rust_lld" -flavor gnu --no-relax -shared -z noexecstack -z relro -z now \
    --version-script="$tmp/entry.ver" -o "$out" "$@"
}

# compile_entry ARCH OUT SOURCE: the C source of an exported entry, as position-independent code.
compile_entry() {
  local arch=$1 out=$2 src=$3 extra=()
  if [[ $arch == x86_64 ]]; then extra=(-Wa,-mrelax-relocations=no); fi
  printf '%s\n' "$src" |
    clang --target="$arch-unknown-linux-musl" -O2 -fPIC -ffreestanding "${extra[@]}" -x c -c - -o "$out"
}

echo "=== 5. check-linked-elf-xmss-{arm,x64} --wrappers ==="
for arch in aarch64 x86_64; do
  if [[ $arch == x86_64 ]]; then
    checker=$bin/check-linked-elf-xmss-x64 asm_extra=(-Wa,-mrelax-relocations=no) no_caller='no call or jump'
  else
    checker=$bin/check-linked-elf-xmss-arm asm_extra=() no_caller='no call outside'
  fi
  clang --target="$arch-unknown-linux-musl" "${asm_extra[@]}" -c "$bridge/rustc/asm/xmss-wrapper-$arch.s" \
    -o "$tmp/wrap_xmss_$arch.o"
  for kind in all bool checked; do
    caller=caller_$kind
    compile_entry "$arch" "$tmp/caller_${kind}_$arch.o" "$decls${!caller}"
    link_shared "$arch" "$tmp/libxmss_wrap_${kind}_$arch.so" \
      "$tmp/caller_${kind}_$arch.o" "$tmp/wrap_xmss_$arch.o" "$tmp/sig_xmss_$arch.o"
  done
  "$checker" --wrappers all "$tmp/libxmss_wrap_all_$arch.so"
  (cd "$native" && lake env lean --run "run/check-witness-layout-${checker##*-}.lean" "$tmp/libxmss_wrap_all_$arch.so")
  "$checker" "$tmp/libxmss_wrap_all_$arch.so" >/dev/null
  "$checker" --wrappers bool "$tmp/libxmss_wrap_all_$arch.so" >/dev/null
  "$checker" --wrappers checked "$tmp/libxmss_wrap_all_$arch.so" >/dev/null
  "$checker" --wrappers none "$tmp/libxmss_wrap_all_$arch.so" >/dev/null
  "$checker" --no-wrappers "$tmp/libxmss_wrap_all_$arch.so" >/dev/null
  for kind in bool checked; do
    "$checker" --wrappers "$kind" "$tmp/libxmss_wrap_${kind}_$arch.so"
    expect_reject "$no_caller" "$checker" --wrappers all "$tmp/libxmss_wrap_${kind}_$arch.so"
  done
done

echo "=== 6. A library of both schemes: check-linked-elf-{arm,x64} and check-linked-elf-xmss-{arm,x64} ==="
both_src='#define P(f) __leanvm_proved_##f
#define ARGS const unsigned char *pk, unsigned long pkl, const unsigned char *m, unsigned long ml, \
             const unsigned char *s, unsigned long sl
unsigned long P(sphincs_verify_bool)(const unsigned char*, const unsigned char*, const unsigned char*);
unsigned long P(sphincs_verify_checked)(ARGS);
unsigned long P(xmss_verify_bool)(const unsigned char*, const unsigned char*, const unsigned char*);
unsigned long P(xmss_verify_checked)(ARGS);
int entry(int xmss, ARGS) {
  if (xmss) {
    if (P(xmss_verify_checked)(pk, pkl, m, ml, s, sl) != 0) return 1;
    return P(xmss_verify_bool)(pk, m, s) == 1 ? 0 : 1;
  }
  if (P(sphincs_verify_checked)(pk, pkl, m, ml, s, sl) != 0) return 1;
  return P(sphincs_verify_bool)(pk, m, s) == 1 ? 0 : 1;
}'
for arch in aarch64 x86_64; do
  if [[ $arch == x86_64 ]]; then suffix=x64; else suffix=arm; fi
  sh "$root/bindings/native/scripts/check-proved-objects.sh" --reference "$tmp/ref_$arch" "$arch"
  compile_entry "$arch" "$tmp/caller_both_$arch.o" "$both_src"
  link_shared "$arch" "$tmp/libboth_$arch.so" "$tmp/caller_both_$arch.o" \
    "$tmp/ref_$arch/proved_sphincs_asm.o" "$tmp/ref_$arch/proved_sphincs_wrapper.o" \
    "$tmp/ref_$arch/proved_xmss_wrapper.o"
  "$bin/check-linked-elf-$suffix" --wrappers all "$tmp/libboth_$arch.so"
  "$bin/check-linked-elf-xmss-$suffix" --wrappers all "$tmp/libboth_$arch.so"
done

echo "=== leanXMSS linked-ELF checks passed ==="
