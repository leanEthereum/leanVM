#!/usr/bin/env bash
# Deliberate-break mutation tests verifying that the assembly-pinning and ingestion-faithfulness
# gates (`rustc/build.sh` and `rustc/ingest/compare.py` / `faithful.sh`) fail on real tampering.
# Runs entirely in a temporary directory and never modifies the working tree.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
pkg=$(cd "$here/.." && pwd)
root=$(cd "$pkg/../../.." && pwd)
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
  formal/apps/lean_sig_asm/rustc/xmss.rs
  formal/apps/lean_sig_asm/rustc/sphincs.rs
  formal/apps/lean_sig_asm/rustc/mem.rs
  formal/apps/lean_sig_asm/rustc/runtime.rs
  formal/apps/lean_sig_asm/rustc/signatures.rs
  formal/apps/lean_sig_asm/rustc/wrapper.rs
  formal/apps/lean_sig_asm/rustc/build.sh
  formal/apps/lean_sig_asm/rustc/rust-toolchain.toml
  formal/apps/lean_sig_asm/rustc/SHA256SUMS
)
for p in "${copy_paths[@]}"; do
  mkdir -p "$(dirname "$scratch_repo/$p")"
  cp -R "$root/$p" "$scratch_repo/$p"
done

# Flip the boolean verdict in `sphincs_verify` (1-byte Rust edit: `verify(` -> `!verify(`).
python3 - "$scratch_repo/formal/apps/lean_sig_asm/rustc/sphincs.rs" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = "u64::from(verify(&pk, msg, &sig))"
new = "u64::from(!verify(&pk, msg, &sig))"
assert old in text, "expected return expression in sphincs.rs"
open(path, "w", encoding="utf-8").write(text.replace(old, new, 1))
PY

if "$scratch_repo/formal/apps/lean_sig_asm/rustc/build.sh" >"$tmp/build_mut.log" 2>&1; then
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
# 2. `rustc/ingest/compare.py` (used by `faithful.sh`) must reject, on both architectures:
#    - an inserted instruction in `sphincs_verify`;
#    - same-length edits that only the instruction bytes show: a register, an immediate, a
#      branch condition;
#    - same-length edits that only the relocations show: a call target, a relocation addend, the
#      round constants in `.rodata`.
#    Each rejection must name the expected kind of difference, so the test fails if `compare.py`
#    stops comparing instruction bytes or relocations.
# ------------------------------------------------------------------------------
(cd "$pkg" && lake build -q print-rustc-code-x64 print-rustc-code-arm >&2)

# mutate SRC DST OLD NEW: DST is SRC with the first line equal to OLD replaced by NEW.
mutate() {
  python3 - "$@" <<'PY'
import sys
src, dst, old, new = sys.argv[1:]
lines = open(src, encoding="utf-8").read().split("\n")
i = lines.index(old)
lines[i] = new
open(dst, "w", encoding="utf-8").write("\n".join(lines))
PY
}

# expect_reject ARCH LABEL MUTANT.s PATTERN: compare.py rejects the mutant with a message that
# matches PATTERN (an extended regular expression).
expect_reject() {
  local arch=$1 label=$2 src=$3 pattern=$4
  clang --target="$target" -c "$src" -o "${src%.s}.o"
  if python3 "$pkg/rustc/ingest/compare.py" --entry sphincs_verify "$tmp/rustc-$arch.o" "${src%.s}.o" \
    >"$tmp/cmp.log" 2>&1; then
    echo "FAIL: compare.py accepted $label in $arch" >&2
    exit 1
  fi
  if ! grep -Eq "$pattern" "$tmp/cmp.log"; then
    echo "FAIL: compare.py rejected $label in $arch without a message matching \`$pattern\`:" >&2
    cat "$tmp/cmp.log" >&2
    exit 1
  fi
  echo "PASS [reject] faithful/compare.py ($arch): $label -> $(grep -Em1 "$pattern" "$tmp/cmp.log" | cut -c1-120)"
}

bytes_diff='^MISMATCH [^ ]+\+0x[0-9a-f]+: bytes [0-9a-f]+ ingested'
reloc_diff='^MISMATCH [^ ]+\+0x[0-9a-f]+: relocation '

for arch in x64 arm; do
  case $arch in
    x64) target=x86_64-unknown-linux-musl rustc_s="$pkg/rustc/asm/signatures-x86_64.s" ;;
    arm) target=aarch64-unknown-linux-musl rustc_s="$pkg/rustc/asm/signatures-aarch64.s" ;;
  esac
  ing="$tmp/ing-$arch.s"
  "$pkg/.lake/build/bin/print-rustc-code-$arch" sphincs "$ing"
  clang --target="$target" -c "$rustc_s" -o "$tmp/rustc-$arch.o"
  clang --target="$target" -c "$ing" -o "$tmp/ing-$arch.o"
  # The label of the round constants: the data label whose contents start with the bytes of `1_u64`
  # and of the next constant, `0x8082`.
  rc=$(awk '/^\.Lanon[^ ]*:$/ { l = substr($0, 1, length($0) - 1) } index($0, "\t.byte 1, 0, 0, 0, 0, 0, 0, 0, 130, 128, ") == 1 { print l; exit }' "$ing")
  [[ -n $rc ]] || { echo "FAIL: no round constants in $ing" >&2; exit 1; }
  case $arch in
    x64)
      reg=($'\tmovq %rdx, %rbp' $'\tmovq %rdx, %rbx')
      imm=($'\tsubq $2056, %rsp' $'\tsubq $2064, %rsp')
      cond=($'\tjne .LSphincsVerify_1' $'\tje .LSphincsVerify_1')
      call=($'\tcall *memset@GOTPCREL(%rip)' $'\tcall *memcpy@GOTPCREL(%rip)')
      addend=($'\tlea '"$rc"$'(%rip), %rsi' $'\tlea '"$rc"$'+8(%rip), %rsi')
      ;;
    arm)
      reg=($'\torr x20, xzr, x2' $'\torr x20, xzr, x3')
      imm=($'\tsub sp, sp, #2208' $'\tsub sp, sp, #2216')
      cond=($'\tb.ne .LSphincsVerify_1' $'\tb.eq .LSphincsVerify_1')
      call=($'\tbl memcpy' $'\tbl memset')
      addend=($'\tadd x5, x5, :lo12:'"$rc" $'\tadd x5, x5, :lo12:'"$rc+8")
      ;;
  esac

  # Control: the unmodified ingested object passes.
  python3 "$pkg/rustc/ingest/compare.py" --entry sphincs_verify "$tmp/rustc-$arch.o" "$tmp/ing-$arch.o" >/dev/null

  mutate "$ing" "$tmp/m-$arch-nop.s" "sphincs_verify:" $'sphincs_verify:\n\tnop'
  expect_reject $arch "inserted nop" "$tmp/m-$arch-nop.s" '^MISMATCH sphincs_verify[:+]'
  mutate "$ing" "$tmp/m-$arch-reg.s" "${reg[@]}"
  expect_reject $arch "register (${reg[0]#$'\t'} -> ${reg[1]#$'\t'})" "$tmp/m-$arch-reg.s" "$bytes_diff"
  mutate "$ing" "$tmp/m-$arch-imm.s" "${imm[@]}"
  expect_reject $arch "immediate (${imm[0]#$'\t'} -> ${imm[1]#$'\t'})" "$tmp/m-$arch-imm.s" "$bytes_diff"
  mutate "$ing" "$tmp/m-$arch-cond.s" "${cond[@]}"
  expect_reject $arch "condition (${cond[0]#$'\t'} -> ${cond[1]#$'\t'})" "$tmp/m-$arch-cond.s" "$bytes_diff"
  mutate "$ing" "$tmp/m-$arch-call.s" "${call[@]}"
  expect_reject $arch "call target (${call[0]#$'\t'} -> ${call[1]#$'\t'})" "$tmp/m-$arch-call.s" "$reloc_diff"
  mutate "$ing" "$tmp/m-$arch-addend.s" "${addend[@]}"
  expect_reject $arch "relocation addend (+8)" "$tmp/m-$arch-addend.s" "$reloc_diff"
  rc_bytes=$'\t.byte 1, 0, 0, 0, 0, 0, 0, 0, 130, 128, '
  python3 - "$ing" "$tmp/m-$arch-rodata.s" "$rc_bytes" <<'PY'
import sys
src, dst, old = sys.argv[1:]
text = open(src, encoding="utf-8").read()
assert text.count(old) == 1, "expected one round-constants line"
open(dst, "w", encoding="utf-8").write(text.replace(old, old.replace(".byte 1,", ".byte 2,", 1)))
PY
  expect_reject $arch "round-constants .rodata byte (1 -> 2)" "$tmp/m-$arch-rodata.s" "$reloc_diff"
done

echo "ALL GATE MUTATION TESTS PASSED"
