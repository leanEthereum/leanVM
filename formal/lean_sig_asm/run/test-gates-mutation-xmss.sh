#!/usr/bin/env bash
# Deliberate-break mutation tests for leanXMSS, as `test-gates-mutation.sh` has them for leanSPHINCS:
# the assembly pin (`rustc/build.sh`), the ingestion's faithfulness (`rustc/ingest/compare.py`, which
# `faithful.sh` runs) and the proofs of the statement (`XmssAsm/{X64,Arm}.lean`) each fail on a real
# change. Runs in a temporary directory and never modifies the working tree.
#
# Usage: formal/lean_sig_asm/run/test-gates-mutation-xmss.sh [pin] [compare] [statement]
# With no argument, all three parts run.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
pkg=$(cd "$here/.." && pwd)
root=$(cd "$pkg/../.." && pwd)
tmp=$(mktemp -d)
pids=()
trap '[ ${#pids[@]} -eq 0 ] || kill "${pids[@]}" 2>/dev/null || true; rm -rf "$tmp"' EXIT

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
#      byte of a `.rodata` table (the round constants; on AArch64 the framed context too);
#    - in `xmss_verify_checked`, the signature length it compares its argument with.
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

# expect_reject ARCH LABEL MUTANT.s PATTERN [RUSTC.o COMPARE_ARG...]: compare.py rejects the mutant
# with a message that matches PATTERN (an extended regular expression). The comparison is with
# rustc's `xmss_verify`, or with RUSTC.o under COMPARE_ARG.
expect_reject() {
  local arch=$1 label=$2 src=$3 pattern=$4 rustc_o=${5:-$tmp/rustc-$arch.o}
  local compare_args=(--entry xmss_verify)
  if [ $# -gt 5 ]; then compare_args=("${@:6}"); fi
  clang --target="$target" -c "$src" -o "${src%.s}.o"
  if python3 "$pkg/rustc/ingest/compare.py" "${compare_args[@]}" "$rustc_o" "${src%.s}.o" \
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
        imm=($'\tmovl $76, %ecx' $'\tmovl $77, %ecx')
        cond=($'\tjne .LXmssVerify_1' $'\tje .LXmssVerify_1')
        call=($'\tcall _RNvCsndc0WgnAaH_9keccak2564hash' $'\tcall _RNvCsndc0WgnAaH_9keccak2568keccak_f')
        addend=($'\tlea '"$rc"'(%rip), %r15' $'\tlea '"$rc"'+8(%rip), %r15')
        tables=("$rc")
        sig_len=($'\tcmpq $1894, %r9' $'\tcmpq $1895, %r9')
        ;;
      arm)
        target=aarch64-unknown-linux-musl rustc_s="$pkg/rustc/asm/signatures-aarch64.s"
        rc=$(sed -n 's/^\tadd x5, x5, :lo12:\(\.Lanon\.[0-9a-f.]*\)$/\1/p' "$ing" | head -n 1)
        frame=$(sed -n 's/^\tadd x8, x8, :lo12:\(\.Lanon\.[0-9a-f.]*\)$/\1/p' "$ing" | head -n 1)
        reg=($'\torr x21, xzr, x2' $'\torr x21, xzr, x3')
        imm=($'\tadd x22, sp, #1968' $'\tadd x22, sp, #1976')
        cond=($'\tb.ne .LXmssVerify_1' $'\tb.eq .LXmssVerify_1')
        call=($'\tbl _RNvCsndc0WgnAaH_9keccak2564hash' $'\tbl _RNvCsndc0WgnAaH_9keccak2568keccak_f')
        addend=($'\tadd x8, x8, :lo12:'"$frame" $'\tadd x8, x8, :lo12:'"$frame+8")
        tables=("$rc" "$frame")
        sig_len=($'\tsubs xzr, x5, #1894' $'\tsubs xzr, x5, #1895')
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

    # The checked wrapper, as `faithful.sh` compares it.
    wrapper=(--entry xmss_verify_checked --allow-extern=xmss_verify)
    "$pkg/.lake/build/bin/print-rustc-code-$arch" xmss_wrapper_checked "$tmp/ing-wrapper-$arch.s"
    clang --target="$target" -c "${rustc_s/signatures/xmss-wrapper}" -o "$tmp/rustc-wrapper-$arch.o"
    clang --target="$target" -c "$tmp/ing-wrapper-$arch.s" -o "$tmp/ing-wrapper-$arch.o"
    python3 "$pkg/rustc/ingest/compare.py" "${wrapper[@]}" "$tmp/rustc-wrapper-$arch.o" "$tmp/ing-wrapper-$arch.o" >/dev/null
    echo "PASS [accept] faithful/compare.py ($arch): the unmodified ingested xmss_verify_checked"
    mutate "$tmp/ing-wrapper-$arch.s" "$tmp/m-$arch-siglen.s" "${sig_len[@]}"
    expect_reject $arch "xmss_verify_checked's signature length (${sig_len[0]#$'\t'} -> ${sig_len[1]#$'\t'})" \
      "$tmp/m-$arch-siglen.s" "$bytes_diff" "$tmp/rustc-wrapper-$arch.o" "${wrapper[@]}"
  done
fi

# ------------------------------------------------------------------------------
# 3. `XmssAsm/{X64,Arm}.lean` must not check against a changed statement: a verdict swapped, a
#    result in another register, a smaller stack, a hypothesis replaced by `True` or weakened, and
#    a changed conclusion of the linked-ELF statement. Each mutant is the statement modules and
#    their proof module in one file, checked by Lean against the built proofs, all mutants of an
#    architecture at once. The unchanged file is the control.
#
#    A mutant counts as rejected only when the changed statement still elaborates and Lean's
#    errors are all in the proofs (`verdict`). So the test shows that the statement is the one the
#    proofs prove, and that they pass each of these hypotheses on to a proved theorem. It does not
#    show that the proved theorem uses the hypothesis: no proof uses AArch64's `RetOutside`
#    (`TCB.md`), and the statement without it is expected to check until #1187 (see the mutant).
# ------------------------------------------------------------------------------

# joined ARCH OUT [OLD NEW]: writes to OUT `XmssAsm/Statement/ARCH.lean`,
# `XmssAsm/Statement/BinaryARCH.lean` and `XmssAsm/ARCH.lean`, in that order as one module, with
# every occurrence of OLD replaced by NEW in the first of them, in the second when `PART` is
# `binary`, or in both when it is `both`. Prints the line of OUT at which the proofs
# (`XmssAsm/ARCH.lean`) start.
joined() {
  python3 - "$pkg" "${PART:-statement}" "$@" <<'PY'
import sys
pkg, part, arch, out = sys.argv[1:5]
edit = sys.argv[5:]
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
    assert part in ("statement", "binary", "both"), part
    if part != "binary":
        assert stmt.count(old) >= 1, f"{old!r} is not in the {arch} statement"
        stmt = stmt.replace(old, new)
    if part != "statement":
        assert binary.count(old) >= 1, f"{old!r} is not in the {arch} linked-ELF statement"
        binary = binary.replace(old, new)
own = [f"public import XmssAsm.Statement.{arch}", f"public import XmssAsm.Statement.Binary{arch}"]
assert own[0] in bin_imports, bin_imports
assert all(l in wit_imports for l in own), wit_imports
imports = list(stmt_imports)
for l in bin_imports + wit_imports:
    if l not in own and l not in imports:
        imports.append(l)
head = "module\n\n" + "\n".join(imports) + "\n" + stmt + "\n" + binary + "\n"
open(out, "w", encoding="utf-8").write(head + wit)
print(head.count("\n") + 1)
PY
}

# verdict LOG FILE START: how Lean failed on FILE, whose proofs start at line START. `rejected`
# when each error of LOG is at or after that line, with the first error. `broken` otherwise, with
# the reason: an error in the statement, an error without a position, or no error.
verdict() {
  python3 - "$@" <<'PY'
import re, sys
log, path, start = sys.argv[1], sys.argv[2], int(sys.argv[3])
lines = open(log, encoding="utf-8").read().split("\n")
located = [m for m in (re.match(re.escape(path) + r":(\d+):\d+: error(?:\([^)]*\))?: (.*)", l) for l in lines) if m]
other = [l for l in lines if l.startswith("error")]
in_statement = [m for m in located if int(m.group(1)) < start]
if other:
    print(f"broken: {other[0]}")
elif not located:
    print("broken: Lean failed without an error")
elif in_statement:
    m = in_statement[0]
    print(f"broken: the statement does not elaborate, line {m.group(1)}: {m.group(2)}")
else:
    m = located[0]
    print(f"rejected: line {int(m.group(1)) - start + 1} of the proofs: {m.group(2)}")
PY
}

# mutant WANT ARCH LABEL OLD NEW: starts Lean on the proofs of the statement with OLD replaced by
# NEW (`joined`). `expect_mutants` checks that each mutant started ends as WANT: `rejected`,
# `broken` or `proved`.
wants_of=() labels=() files=() starts=()
mutant() {
  local want=$1 arch=$2 i=${#pids[@]} start
  start=$(joined "$arch" "$tmp/Mutant$arch$i.lean" "$4" "$5")
  (cd "$pkg" && lake env lean "$tmp/Mutant$arch$i.lean") >"$tmp/lean$i.log" 2>&1 &
  pids+=($!) wants_of+=("$want") labels+=("$arch:$3") files+=("$tmp/Mutant$arch$i.lean") starts+=("$start")
}
unproved() { mutant rejected "$@"; }
expect_mutants() {
  local i arch label got
  for i in "${!pids[@]}"; do
    arch=${labels[$i]%%:*} label=${labels[$i]#*:}
    if wait "${pids[$i]}"; then
      got=proved
    else
      got=$(verdict "$tmp/lean$i.log" "${files[$i]}" "${starts[$i]}")
    fi
    if [ "${got%%:*}" != "${wants_of[$i]}" ]; then
      echo "FAIL: XmssAsm/$arch.lean on the statement with $label: expected ${wants_of[$i]}, got $got" >&2
      cat "$tmp/lean$i.log" >&2
      exit 1
    fi
    echo "PASS [${wants_of[$i]}] XmssAsm/$arch.lean: $label -> $(echo "$got" | cut -c1-140)"
  done
  pids=() wants_of=() labels=() files=() starts=()
}

if wants statement; then
  (cd "$pkg" && lake build -q XmssAsm >&2)
  verdict1='⟨sigBytes⟩ then 1 else 0)'
  verdict0='⟨sigBytes⟩ then 0 else 1)'
  for arch in X64 Arm; do
    joined "$arch" "$tmp/Control$arch.lean" >/dev/null
    if ! (cd "$pkg" && lake env lean "$tmp/Control$arch.lean") >"$tmp/lean.log" 2>&1; then
      echo "FAIL: the unchanged $arch statement and proofs do not check as one module:" >&2
      cat "$tmp/lean.log" >&2
      exit 1
    fi
    echo "PASS [accept] XmssAsm/$arch.lean: the unchanged statement"
    # The test of `verdict`: a statement that does not elaborate is not a rejected mutant.
    mutant broken $arch "a stack size that is not a number" \
      'abbrev xmssStackSize : Nat := ' 'abbrev xmssStackSize : Nat := "" ++ '
    unproved $arch "the verdict of xmss_verify and xmss_verify_bool swapped" "$verdict1" "$verdict0"
    unproved $arch "the verdict of xmss_verify_checked swapped" "$verdict0" "$verdict1"
    PART=binary unproved $arch "the linked ELF's verdict of xmss_verify_checked swapped" "$verdict0" "$verdict1"
    stack_ok='(_hStackOk : StackOk initState xmssStackSize)'
    unproved $arch "no StackOk" "$stack_ok" '(_hStackOk : True)'
    case $arch in
      X64)
        span=$'\n      initState (xmssStackSize + retAddrSize))'
        checked=$'checkedErrorCode (reg initState .rdi) (reg initState .rsi)\n      (reg initState .rdx) (reg initState .rcx) (reg initState .r8) (reg initState .r9)'
        unproved $arch "the result in rdx" 'reg finalState.data .rax = (if' 'reg finalState.data .rdx = (if'
        unproved $arch "the error code in rdx" \
          'reg finalState.data .rax = BitVec.ofNat 64 errCode' 'reg finalState.data .rdx = BitVec.ofNat 64 errCode'
        unproved $arch "a stack 8 bytes smaller" 'abbrev xmssStackSize : Nat := 5872' 'abbrev xmssStackSize : Nat := 5864'
        unproved $arch "no ReadOnlyBuf for the key" \
          "(_hPkBuf : ReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList$span" '(_hPkBuf : True)'
        unproved $arch "no ReadOnlyBuf for the message" \
          "(_hMsgBuf : ReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList$span" '(_hMsgBuf : True)'
        unproved $arch "no ReadOnlyBuf for the signature" \
          "(_hSigBuf : ReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList$span" '(_hSigBuf : True)'
        unproved $arch "no round constants" \
          "(_hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes$span" '(_hRoundConsts : True)'
        unproved $arch "no GOT slots" \
          '(_hGotSlots : GotAt initState xmssStackSize [] ["memcpy", "memset"])' '(_hGotSlots : True)'
        unproved $arch "no GOT slot for memset" \
          'GotAt initState xmssStackSize [] ["memcpy", "memset"]' 'GotAt initState xmssStackSize [] ["memcpy"]'
        unproved $arch "no return address bytes" \
          '(_hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))' \
          '(_hRetAddr : True)'
        unproved $arch "xmss_verify_checked's arguments not checked valid" "(_hValid : $checked = none)" '(_hValid : True)'
        ;;
      Arm)
        span=$'\n      initState xmssStackSize)'
        checked=$'checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec\n      initState.regs.X2.toBitVec initState.regs.X3.toBitVec\n      initState.regs.X4.toBitVec initState.regs.X5.toBitVec'
        unproved $arch "the result in X1" 'finalState.data.regs.X0 = (if' 'finalState.data.regs.X1 = (if'
        unproved $arch "the error code in X1" \
          'finalState.data.regs.X0 = UInt64.ofNat errCode' 'finalState.data.regs.X1 = UInt64.ofNat errCode'
        unproved $arch "a stack 16 bytes smaller" 'abbrev xmssStackSize : Nat := 5776' 'abbrev xmssStackSize : Nat := 5760'
        unproved $arch "no ReadOnlyBuf for the key" \
          "(_hPkBuf : ReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList$span" '(_hPkBuf : True)'
        unproved $arch "no ReadOnlyBuf for the message" \
          "(_hMsgBuf : ReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList$span" '(_hMsgBuf : True)'
        unproved $arch "no ReadOnlyBuf for the signature" \
          "(_hSigBuf : ReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList$span" '(_hSigBuf : True)'
        unproved $arch "no round constants" \
          "(_hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes$span" '(_hRoundConsts : True)'
        unproved $arch "no framed context" \
          "(_hFramedContext : ReadOnlyBuf initState.dmem framedContextAddr framedContextBytes$span" \
          '(_hFramedContext : True)'
        unproved $arch "xmss_verify_checked's arguments not checked valid" "(_hValid : $checked = none)" '(_hValid : True)'
        # No proof uses `RetOutside`, so the proofs check without it. The hypothesis has a reason all
        # the same: the contract concludes only that a state with `pc = X30` and the postcondition is
        # reached, so the caller must supply a return address outside the code that the call runs for
        # that state to be the return. #1187 tracks stating the return in the conclusion so that the
        # proofs use the hypothesis; when it lands, this mutant is expected to change from `proved`
        # to `rejected`.
        PART=both mutant proved $arch "no RetOutside for xmss_verify" 'RetOutside initState verifyCodes' 'True'
        ;;
    esac
    expect_mutants
  done
fi

echo "ALL LEANXMSS GATE MUTATION TESTS PASSED"
