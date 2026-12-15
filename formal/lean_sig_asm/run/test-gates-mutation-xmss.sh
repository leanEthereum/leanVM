#!/usr/bin/env bash
# Deliberate-break mutation tests for leanXMSS, as `test-gates-mutation.sh` has them for leanSPHINCS:
# the assembly pin (`rustc/build.sh`), the ingestion's faithfulness (`rustc/ingest/compare.py`, which
# `faithful.sh` runs) and the proof of the statement (`XmssAsm/{X64,Arm}.lean`) each fail on a real
# change. Runs in a temporary directory and never modifies the working tree.
#
# Usage: formal/lean_sig_asm/run/test-gates-mutation-xmss.sh [pin] [compare] [statement]
# With no argument, all three parts run.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
pkg=$(cd "$here/.." && pwd)
root=$(cd "$pkg/../.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

parts=("$@")
if [ ${#parts[@]} -eq 0 ]; then parts=(pin compare statement); fi
wants() {
  local part
  for part in "${parts[@]}"; do
    if [ "$part" = "$1" ]; then return 0; fi
  done
  return 1
}
for part in "${parts[@]}"; do
  case $part in
    pin | compare | statement) ;;
    *)
      echo "usage: $0 [pin] [compare] [statement]" >&2
      exit 2
      ;;
  esac
done

# ------------------------------------------------------------------------------
# 1. `rustc/build.sh` must reject a 1-byte Rust edit that changes emitted assembly.
# ------------------------------------------------------------------------------
if wants pin; then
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
    formal/lean_sig_asm/rustc/xmss_wrapper.rs
    formal/lean_sig_asm/rustc/build.sh
    formal/lean_sig_asm/rustc/rust-toolchain.toml
    formal/lean_sig_asm/rustc/SHA256SUMS
  )
  for p in "${copy_paths[@]}"; do
    mkdir -p "$(dirname "$scratch_repo/$p")"
    cp -R "$root/$p" "$scratch_repo/$p"
  done

  # Control: the unmodified copy is the pinned assembly.
  if ! "$scratch_repo/formal/lean_sig_asm/rustc/build.sh" >"$tmp/build_ctl.log" 2>&1; then
    echo "FAIL: rustc/build.sh rejected the unmodified sources" >&2
    cat "$tmp/build_ctl.log" >&2
    exit 1
  fi
  echo "PASS [accept] build.sh: the unmodified sources are the pinned assembly"

  # Flip the boolean verdict in `xmss_verify` (1-byte Rust edit: `verify(` -> `!verify(`).
  python3 - "$scratch_repo/formal/lean_sig_asm/rustc/xmss.rs" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = "u64::from(verify(&pk, msg, &sig))"
new = "u64::from(!verify(&pk, msg, &sig))"
assert text.count(old) == 1, "expected one return expression in xmss.rs"
open(path, "w", encoding="utf-8").write(text.replace(old, new, 1))
PY

  if "$scratch_repo/formal/lean_sig_asm/rustc/build.sh" >"$tmp/build_mut.log" 2>&1; then
    echo "FAIL: rustc/build.sh unexpectedly accepted mutated xmss.rs" >&2
    cat "$tmp/build_mut.log" >&2
    exit 1
  fi
  if ! grep -q "the assembly is not the one SHA256SUMS pins" "$tmp/build_mut.log"; then
    echo "FAIL: rustc/build.sh failed for unexpected reason on mutated xmss.rs" >&2
    cat "$tmp/build_mut.log" >&2
    exit 1
  fi
  echo "PASS [reject] build.sh: 1-byte Rust edit in xmss.rs rejected against SHA256SUMS"
fi

# ------------------------------------------------------------------------------
# 2. `rustc/ingest/compare.py` (used by `faithful.sh`) must reject, on both architectures:
#    - an inserted instruction in `xmss_verify`;
#    - same-length edits that only the instruction bytes show: a register, an immediate, a
#      branch condition;
#    - same-length edits that only the relocations show: a call target, a relocation addend, one
#      byte of a `.rodata` table (the round constants; on AArch64 the framed context too).
#    Each rejection must name the expected kind of difference, so the test fails if `compare.py`
#    stops comparing instruction bytes or relocations.
# ------------------------------------------------------------------------------

# mutate SRC DST OLD NEW: DST is SRC with its one line equal to OLD (or, with FIRST=1, its first
# such line) replaced by NEW.
mutate() {
  python3 - "$@" "${FIRST:-0}" <<'PY'
import sys
src, dst, old, new, first = sys.argv[1:]
lines = open(src, encoding="utf-8").read().split("\n")
count = lines.count(old)
assert count == 1 or (first == "1" and count > 1), f"{count} lines equal to {old!r}"
lines[lines.index(old)] = new
open(dst, "w", encoding="utf-8").write("\n".join(lines))
PY
}

# data_line FILE LABEL: the `.byte` line of the table at LABEL.
data_line() {
  python3 - "$@" <<'PY'
import sys
lines = open(sys.argv[1], encoding="utf-8").read().split("\n")
line = lines[lines.index(sys.argv[2] + ":") + 1]
assert line.startswith("\t.byte "), line[:40]
print(line)
PY
}

# expect_reject ARCH LABEL MUTANT.s PATTERN: compare.py rejects the mutant with a message that
# matches PATTERN (an extended regular expression).
expect_reject() {
  local arch=$1 label=$2 src=$3 pattern=$4
  clang --target="$target" -c "$src" -o "${src%.s}.o"
  if python3 "$pkg/rustc/ingest/compare.py" --entry xmss_verify "$tmp/rustc-$arch.o" "${src%.s}.o" \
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

if wants compare; then
  (cd "$pkg" && lake build -q print-rustc-code-x64 print-rustc-code-arm >&2)

  bytes_diff='^MISMATCH [^ ]+\+0x[0-9a-f]+: bytes [0-9a-f]+ ingested'
  reloc_diff='^MISMATCH [^ ]+\+0x[0-9a-f]+: relocation '

  for arch in x64 arm; do
    ing="$tmp/ing-$arch.s"
    "$pkg/.lake/build/bin/print-rustc-code-$arch" xmss "$ing"
    case $arch in
      x64)
        target=x86_64-unknown-linux-musl rustc_s="$pkg/rustc/asm/signatures-x86_64.s"
        rc=$(sed -n 's/^\tlea \(\.Lanon\.[0-9a-f.]*\)(%rip), %r15$/\1/p' "$ing" | head -n 1)
        reg=($'\tmovq %rdx, %r13' $'\tmovq %rdx, %rcx')
        imm=($'\taddq $100, %rax' $'\taddq $101, %rax')
        cond=($'\tjne .LXmssVerify_1' $'\tje .LXmssVerify_1')
        call=($'\tcall _RNvCsndc0WgnAaH_9keccak2564hash' $'\tcall _RNvCsndc0WgnAaH_9keccak2568keccak_f')
        addend=($'\tlea '"$rc"'(%rip), %r15' $'\tlea '"$rc"'+8(%rip), %r15')
        tables=("$rc")
        ;;
      arm)
        target=aarch64-unknown-linux-musl rustc_s="$pkg/rustc/asm/signatures-aarch64.s"
        rc=$(sed -n 's/^\tadd x5, x5, :lo12:\(\.Lanon\.[0-9a-f.]*\)$/\1/p' "$ing" | head -n 1)
        frame=$(sed -n 's/^\tadd x8, x8, :lo12:\(\.Lanon\.[0-9a-f.]*\)$/\1/p' "$ing" | head -n 1)
        reg=($'\torr x20, xzr, x2' $'\torr x20, xzr, x3')
        imm=($'\tadd x0, sp, #512' $'\tadd x0, sp, #520')
        cond=($'\tb.ne .LXmssVerify_1' $'\tb.eq .LXmssVerify_1')
        call=($'\tbl _RNvCsndc0WgnAaH_9keccak2564hash' $'\tbl _RNvCsndc0WgnAaH_9keccak2568keccak_f')
        addend=($'\tadd x8, x8, :lo12:'"$frame" $'\tadd x8, x8, :lo12:'"$frame+8")
        tables=("$rc" "$frame")
        ;;
    esac
    if [ -z "$rc" ]; then
      echo "FAIL: no round-constants label in the ingested $arch program" >&2
      exit 1
    fi
    clang --target="$target" -c "$rustc_s" -o "$tmp/rustc-$arch.o"
    clang --target="$target" -c "$ing" -o "$tmp/ing-$arch.o"

    # Control: the unmodified ingested object passes.
    python3 "$pkg/rustc/ingest/compare.py" --entry xmss_verify "$tmp/rustc-$arch.o" "$tmp/ing-$arch.o" >/dev/null
    echo "PASS [accept] faithful/compare.py ($arch): the unmodified ingested program"

    mutate "$ing" "$tmp/m-$arch-nop.s" "xmss_verify:" $'xmss_verify:\n\tnop'
    expect_reject $arch "inserted nop" "$tmp/m-$arch-nop.s" '^MISMATCH xmss_verify[:+]'
    mutate "$ing" "$tmp/m-$arch-reg.s" "${reg[@]}"
    expect_reject $arch "register (${reg[0]#$'\t'} -> ${reg[1]#$'\t'})" "$tmp/m-$arch-reg.s" "$bytes_diff"
    mutate "$ing" "$tmp/m-$arch-imm.s" "${imm[@]}"
    expect_reject $arch "immediate (${imm[0]#$'\t'} -> ${imm[1]#$'\t'})" "$tmp/m-$arch-imm.s" "$bytes_diff"
    mutate "$ing" "$tmp/m-$arch-cond.s" "${cond[@]}"
    expect_reject $arch "condition (${cond[0]#$'\t'} -> ${cond[1]#$'\t'})" "$tmp/m-$arch-cond.s" "$bytes_diff"
    mutate "$ing" "$tmp/m-$arch-call.s" "${call[@]}"
    expect_reject $arch "call target (${call[0]#$'\t'} -> ${call[1]#$'\t'})" "$tmp/m-$arch-call.s" "$reloc_diff"
    FIRST=1 mutate "$ing" "$tmp/m-$arch-addend.s" "${addend[@]}"
    expect_reject $arch "relocation addend (+8)" "$tmp/m-$arch-addend.s" "$reloc_diff"
    for table in "${tables[@]}"; do
      old=$(data_line "$ing" "$table")
      first=${old#$'\t.byte '}
      first=${first%%,*}
      new=$'\t.byte '"$((first + 1))${old#$'\t.byte '"$first"}"
      mutate "$ing" "$tmp/m-$arch-rodata.s" "$old" "$new"
      expect_reject $arch ".rodata byte of $table ($first -> $((first + 1)))" "$tmp/m-$arch-rodata.s" "$reloc_diff"
    done
  done
fi

# ------------------------------------------------------------------------------
# 3. The proofs of `XmssAsm.Statement.{X64,Arm}.Theorems` must fail on a changed statement: the
#    verdict swapped, the result in another register, a smaller stack, and a needed hypothesis
#    replaced by `True` (an input buffer's `ReadOnlyBuf`, the round constants, `StackOk`; on
#    x86-64 the GOT slots, one GOT label, the return address's bytes and the checked wrapper's
#    leaf argument; on AArch64 the framed context), and the leaf index replaced by zero. Each mutant is the statement modules and their witness module in one file, checked
#    by Lean against the built proofs, all mutants of an architecture at once; the unchanged pair
#    is the control.
# ------------------------------------------------------------------------------

# joined ARCH OUT [OLD NEW]: OUT is `XmssAsm/Statement/ARCH.lean`, `XmssAsm/Statement/BinaryARCH.lean`
# and `XmssAsm/ARCH.lean`, in that order as one module, with every occurrence of OLD in the statement replaced by NEW.
joined() {
  python3 - "$pkg" "$@" <<'PY'
import sys
pkg, arch, out = sys.argv[1:4]
edit = sys.argv[4:]
def split(path):
    lines = open(path, encoding="utf-8").read().split("\n")
    assert lines[0] == "module", path
    imports = [l for l in lines if l.startswith("public import ")]
    last = max(i for i, l in enumerate(lines) if l.startswith("public import "))
    return imports, "\n".join(lines[last + 1:])
stmt_imports, stmt = split(f"{pkg}/XmssAsm/Statement/{arch}.lean")
bin_imports, binary = split(f"{pkg}/XmssAsm/Statement/Binary{arch}.lean")
wit_imports, wit = split(f"{pkg}/XmssAsm/{arch}.lean")
if edit:
    old, new = edit
    assert stmt.count(old) >= 1, f"{old!r} is not in the {arch} statement"
    stmt = stmt.replace(old, new)
own = [f"public import XmssAsm.Statement.{arch}", f"public import XmssAsm.Statement.Binary{arch}"]
assert own[0] in bin_imports, bin_imports
assert all(l in wit_imports for l in own), wit_imports
imports = list(stmt_imports)
for l in bin_imports + wit_imports:
    if l not in own and l not in imports:
        imports.append(l)
open(out, "w", encoding="utf-8").write(
    "module\n\n" + "\n".join(imports) + "\n" + stmt + "\n" + binary + "\n" + wit)
PY
}

# unproved ARCH LABEL OLD NEW: starts Lean on the witness of the statement with OLD replaced by NEW;
# `expect_unproved` checks that it rejects each mutant started.
labels=() pids=()
unproved() {
  local arch=$1 i=${#pids[@]}
  joined "$arch" "$tmp/Mutant$arch$i.lean" "$3" "$4"
  (cd "$pkg" && lake env lean "$tmp/Mutant$arch$i.lean") >"$tmp/lean$i.log" 2>&1 &
  pids+=($!) labels+=("$arch:$2")
}
expect_unproved() {
  local i arch label
  for i in "${!pids[@]}"; do
    arch=${labels[$i]%%:*} label=${labels[$i]#*:}
    if wait "${pids[$i]}"; then
      echo "FAIL: XmssAsm/$arch.lean proves the statement with $label" >&2
      exit 1
    fi
    if ! grep -q "error" "$tmp/lean$i.log"; then
      echo "FAIL: Lean failed without an error on the $arch statement with $label:" >&2
      cat "$tmp/lean$i.log" >&2
      exit 1
    fi
    echo "PASS [reject] XmssAsm/$arch.lean: $label -> $(grep -m1 "error" "$tmp/lean$i.log" | cut -c1-120)"
  done
  labels=() pids=()
}

if wants statement; then
  (cd "$pkg" && lake build -q XmssAsm >&2)
  verdict='⟨sigBytes⟩ then 1 else 0)'
  for arch in X64 Arm; do
    joined "$arch" "$tmp/Control$arch.lean"
    if ! (cd "$pkg" && lake env lean "$tmp/Control$arch.lean") >"$tmp/lean.log" 2>&1; then
      echo "FAIL: the unchanged $arch statement and witness do not check as one module:" >&2
      cat "$tmp/lean.log" >&2
      exit 1
    fi
    echo "PASS [accept] XmssAsm/$arch.lean: the unchanged statement"
    unproved $arch "the verdict swapped" "$verdict" '⟨sigBytes⟩ then 0 else 1)'
    stack_ok='(_hStackOk : StackOk initState xmssStackSize)'
    unproved $arch "no StackOk" "$stack_ok" '(_hStackOk : True)'
    case $arch in
      X64)
        span=$'\n      initState (xmssStackSize + retAddrSize))'
        unproved $arch "the result in rdx" 'reg finalState.data .rax =' 'reg finalState.data .rdx ='
        unproved $arch "a stack 8 bytes smaller" 'abbrev xmssStackSize : Nat := 7328' 'abbrev xmssStackSize : Nat := 7320'
        unproved $arch "no ReadOnlyBuf for the key" \
          "(_hPkBuf : ReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList$span" '(_hPkBuf : True)'
        unproved $arch "no round constants" \
          "(_hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes$span" '(_hRoundConsts : True)'
        unproved $arch "no GOT slots" \
          '(_hGotSlots : GotAt initState xmssStackSize [] ["memcpy", "memset"])' '(_hGotSlots : True)'
        unproved $arch "no GOT slot for memset" \
          'GotAt initState xmssStackSize [] ["memcpy", "memset"]' 'GotAt initState xmssStackSize [] ["memcpy"]'
        unproved $arch "the leaf index ignored" '(leafIndexOf (reg initState .rcx))' '(leafIndexOf 0#64)'
        unproved $arch "the checked wrapper's leaf argument unconstrained" \
          '(_hLeafArg : BytesAt initState.dmem (rspOf initState + 8#64) (wordBytes leafWord))' '(_hLeafArg : True)'
        unproved $arch "no return address bytes" \
          '(_hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))' \
          '(_hRetAddr : True)'
        ;;
      Arm)
        span=$'\n      initState xmssStackSize)'
        unproved $arch "the result in X1" 'finalState.data.regs.X0 =' 'finalState.data.regs.X1 ='
        unproved $arch "a stack 16 bytes smaller" 'abbrev xmssStackSize : Nat := 7200' 'abbrev xmssStackSize : Nat := 7184'
        unproved $arch "no ReadOnlyBuf for the key" \
          "(_hPkBuf : ReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList$span" '(_hPkBuf : True)'
        unproved $arch "no round constants" \
          "(_hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes$span" '(_hRoundConsts : True)'
        unproved $arch "the leaf index ignored" '(leafIndexOf initState.regs.X3.toBitVec)' '(leafIndexOf 0#64)'
        unproved $arch "no framed context" \
          "(_hFramedContext : ReadOnlyBuf initState.dmem framedContextAddr framedContextBytes$span" \
          '(_hFramedContext : True)'
        ;;
    esac
    expect_unproved
  done
fi

echo "ALL LEANXMSS GATE MUTATION TESTS PASSED"
