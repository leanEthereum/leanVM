#!/usr/bin/env bash
# Deliberate-break mutation tests for the prover's transcript, as `Proofs/lean_sig_asm`'s
# `test-gates-mutation-xmss.sh` has them for leanXMSS: the assembly pin
# (`formal/Bridge/rustc/build-transcript.sh`, and the pin check of `ingest/faithful.sh`), the
# ingestion's faithfulness (`ingest/compare.py`, which `faithful.sh` runs), the functions shared with
# the signature verifiers (`ingest/shared.sh`), the zero-padding alignments (`ingest/aligns.sh --check`),
# the known answers (`check-transcript-kat`) and the proofs of the statement
# (`ProverAsm/Transcript/{X64,Arm}.lean` and the modules they import) each fail on a real change.
# Runs in a temporary directory and never modifies the working tree.
#
# Usage: formal/Proofs/lean_prover_asm/run/test-gates-mutation-transcript.sh
#          [pin] [compare] [shared] [aligns] [kat] [statement]
# With no argument, all six parts run. `JOBS` is the number of statement mutants checked at once
# (default: the processors, at most 8).
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
pkg=$(cd "$here/.." && pwd)
root=$(cd "$pkg/../../.." && pwd)
# The pinned assembly, which the statement's package holds.
pinned=$root/formal/Bridge/rustc/asm
tmp=$(mktemp -d)
pids=()
# The checker of the statement mutants stops the Lean it started when it is stopped.
trap '[ ${#pids[@]} -eq 0 ] || { kill "${pids[@]}" 2>/dev/null; wait "${pids[@]}" 2>/dev/null; } || true; rm -rf "$tmp"' EXIT

parts=("$@")
if [ ${#parts[@]} -eq 0 ]; then parts=(pin compare shared aligns kat statement); fi
wants() {
  local part
  for part in "${parts[@]}"; do
    if [ "$part" = "$1" ]; then return 0; fi
  done
  return 1
}
for part in "${parts[@]}"; do
  case $part in
    pin | compare | shared | aligns | kat | statement) ;;
    *)
      echo "usage: $0 [pin] [compare] [shared] [aligns] [kat] [statement]" >&2
      exit 2
      ;;
  esac
done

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

# The condition that `transcript_sample` branches on, in rustc's assembly, and its negation: one
# flipped instruction of each pinned file.
flip_x86_64=($'\tjne\t.LBB9_2' $'\tje\t.LBB9_2')
flip_aarch64=($'\tb.ne\t.LBB9_2' $'\tb.eq\t.LBB9_2')

# ------------------------------------------------------------------------------
# 1. `build-transcript.sh` must reject a 1-byte Rust edit that changes emitted assembly, and
#    `build-transcript.sh --check` and the pin check of `ingest/faithful.sh` one flipped
#    instruction in each pinned assembly file.
# ------------------------------------------------------------------------------
if wants pin; then
  scratch_repo="$tmp/repo"
  copy_paths=(
    crates/keccak256/src
    crates/fiat_shamir_prover/src/state.rs
    formal/Bridge/rustc/mem.rs
    formal/Bridge/rustc/rust-toolchain.toml
    formal/Bridge/rustc/transcript.rs
    formal/Bridge/rustc/build-transcript.sh
    formal/Bridge/rustc/SHA256SUMS-transcript
    formal/Bridge/rustc/asm
    formal/Proofs/lean_prover_asm/ingest/faithful.sh
  )
  for p in "${copy_paths[@]}"; do
    mkdir -p "$(dirname "$scratch_repo/$p")"
    cp -R "$root/$p" "$scratch_repo/$p"
  done
  scratch_rustc="$scratch_repo/formal/Bridge/rustc"
  build="$scratch_rustc/build-transcript.sh"
  state_rs="$scratch_repo/crates/fiat_shamir_prover/src/state.rs"

  # Control: the unmodified copy reproduces the pinned assembly, and it is the committed one.
  if ! "$build" --check >"$tmp/build_ctl.log" 2>&1; then
    echo "FAIL: build-transcript.sh --check rejected the unmodified sources" >&2
    cat "$tmp/build_ctl.log" >&2
    exit 1
  fi
  echo "PASS [accept] build-transcript.sh --check: the unmodified sources are the pinned assembly"

  # expect_unpinned LABEL OLD NEW: `build-transcript.sh` rejects `state.rs` with its one line OLD replaced by NEW.
  expect_unpinned() {
    cp "$root/crates/fiat_shamir_prover/src/state.rs" "$tmp/state.rs"
    mutate "$tmp/state.rs" "$state_rs" "$2" "$3"
    if "$build" >"$tmp/build_mut.log" 2>&1; then
      echo "FAIL: build-transcript.sh unexpectedly accepted state.rs with $1" >&2
      cat "$tmp/build_mut.log" >&2
      exit 1
    fi
    if ! grep -q "the assembly is not the one SHA256SUMS-transcript pins" "$tmp/build_mut.log"; then
      echo "FAIL: build-transcript.sh failed for unexpected reason on state.rs with $1" >&2
      cat "$tmp/build_mut.log" >&2
      exit 1
    fi
    cp "$tmp/state.rs" "$state_rs"
    echo "PASS [reject] build-transcript.sh: 1-byte Rust edit in state.rs ($1) rejected against SHA256SUMS-transcript"
  }
  expect_unpinned "the tag of a sent scalar 2" 'const DS_OBSERVE: u64 = 1;' 'const DS_OBSERVE: u64 = 2;'
  expect_unpinned "the tag of a nonce 5" 'pub(crate) const DS_POW_NONCE: u64 = 4;' 'pub(crate) const DS_POW_NONCE: u64 = 5;'
  expect_unpinned "the challenge's first limb without lane 3" \
    '        let out = F::from_limbs([s[0] ^ s[3], s[1] ^ s[3], s[2]]);' \
    '        let out = F::from_limbs([s[0] ^ s[2], s[1] ^ s[3], s[2]]);'

  # expect_pin_reject LABEL PATTERN COMMAND...: COMMAND fails with a message matching PATTERN.
  expect_pin_reject() {
    local label=$1 pattern=$2
    shift 2
    if "$@" >"$tmp/pin.log" 2>&1; then
      echo "FAIL: $label accepted" >&2
      cat "$tmp/pin.log" >&2
      exit 1
    fi
    if ! grep -Eq "$pattern" "$tmp/pin.log"; then
      echo "FAIL: $label rejected without a message matching \`$pattern\`:" >&2
      cat "$tmp/pin.log" >&2
      exit 1
    fi
    echo "PASS [reject] $label -> $(grep -Em1 "$pattern" "$tmp/pin.log" | cut -c1-120)"
  }
  for target in x86_64 aarch64; do
    flip=flip_$target[@]
    flip=("${!flip}")
    asm="$scratch_rustc/asm/transcript-$target.s"
    cp "$asm" "$tmp/pinned-$target.s"
    mutate "$tmp/pinned-$target.s" "$asm" "${flip[@]}"
    expect_pin_reject "build-transcript.sh --check: one flipped instruction in transcript-$target.s" \
      'DIFFERS from committed assembly' "$build" --check
    expect_pin_reject "faithful.sh: one flipped instruction in transcript-$target.s" \
      "transcript-$target\\.s: FAILED" "$scratch_repo/formal/Proofs/lean_prover_asm/ingest/faithful.sh"
    cp "$tmp/pinned-$target.s" "$asm"
  done
fi

# ------------------------------------------------------------------------------
# 2. `ingest/compare.py` (used by `faithful.sh`) must reject, on both architectures:
#    - an inserted instruction in each of the four entry points;
#    - same-length edits that only the instruction bytes show: a register, an immediate (the length
#      `transcript_new` copies, the tag of a sent scalar, the tag of a nonce), a branch condition,
#      the operand of the challenge's XOR with lane 3;
#    - same-length edits that only the relocations show: a call target, and on AArch64 the addend
#      of a relocation against the data a panic passes (x86-64 passes none);
#    - one flipped instruction of the pinned assembly, against the unmodified ingested program.
#    Each rejection must name the expected kind of difference, so the test fails if `compare.py`
#    stops comparing instruction bytes or relocations.
# ------------------------------------------------------------------------------

# expect_reject ARCH LABEL ENTRY PATTERN RUSTC.o MUTANT.o: compare.py rejects the entry point ENTRY
# of MUTANT.o against RUSTC.o with a message that matches PATTERN (an extended regular expression).
expect_reject() {
  local arch=$1 label=$2 entry=$3 pattern=$4 rustc_o=$5 mutant_o=$6
  if python3 -I "$pkg/ingest/compare.py" "--entry=transcript_$entry" "${externs[@]}" "$rustc_o" "$mutant_o" \
    >"$tmp/cmp.log" 2>&1; then
    echo "FAIL: compare.py accepted $label in $arch transcript_$entry" >&2
    exit 1
  fi
  if ! grep -Eq "$pattern" "$tmp/cmp.log"; then
    echo "FAIL: compare.py rejected $label in $arch transcript_$entry without a message matching \`$pattern\`:" >&2
    cat "$tmp/cmp.log" >&2
    exit 1
  fi
  echo "PASS [reject] faithful/compare.py ($arch transcript_$entry): $label -> $(grep -Em1 "$pattern" "$tmp/cmp.log" | cut -c1-120)"
}

# ingested_mutant ARCH ENTRY KIND LABEL PATTERN OLD NEW: the ingested program of ENTRY with its one
# line OLD (with FIRST=1, its first such line) replaced by NEW, assembled, is rejected.
ingested_mutant() {
  local arch=$1 entry=$2 kind=$3 label=$4 pattern=$5 src="$tmp/m-$1-$2-$3.s"
  mutate "$tmp/ing-$entry-$arch.s" "$src" "$6" "$7"
  clang --target="$target" -c "$src" -o "${src%.s}.o"
  expect_reject "$arch" "$label" "$entry" "$pattern" "$tmp/rustc-$arch.o" "${src%.s}.o"
}

if wants compare; then
  (cd "$pkg" && lake build -q print-transcript-code-x64 print-transcript-code-arm >&2)

  bytes_diff='^MISMATCH [^ ]+\+0x[0-9a-f]+: bytes [0-9a-f]+ ingested'
  reloc_diff='^MISMATCH [^ ]+\+0x[0-9a-f]+: relocation '

  for arch in x64 arm; do
    printer="$pkg/.lake/build/bin/print-transcript-code-$arch"
    mapfile -t names < <("$printer" callees)
    externs=()
    for name in "${names[@]}"; do externs+=("--allow-extern=$name"); done
    keccak_f=${names[0]}
    case $arch in
      x64) target=x86_64-unknown-linux-musl rustc_s="$pinned/transcript-x86_64.s" flip=("${flip_x86_64[@]}") ;;
      arm) target=aarch64-unknown-linux-musl rustc_s="$pinned/transcript-aarch64.s" flip=("${flip_aarch64[@]}") ;;
    esac
    clang --target="$target" -c "$rustc_s" -o "$tmp/rustc-$arch.o"

    for entry in new observe sample absorb_nonce; do
      ing="$tmp/ing-$entry-$arch.s"
      "$printer" "$entry" "$ing"
      python3 -I "$pkg/ingest/compare.py" --data "$rustc_s" "$ing" >"$tmp/data-$entry-$arch.s"
      cat "$tmp/data-$entry-$arch.s" >>"$ing"
      clang --target="$target" -c "$ing" -o "${ing%.s}.o"

      # Control: the unmodified ingested object passes.
      python3 -I "$pkg/ingest/compare.py" "--entry=transcript_$entry" "${externs[@]}" "$tmp/rustc-$arch.o" \
        "${ing%.s}.o" >/dev/null
      echo "PASS [accept] faithful/compare.py ($arch transcript_$entry): the unmodified ingested program"

      ingested_mutant $arch $entry nop "inserted nop" "^MISMATCH transcript_$entry[:+]" \
        "transcript_$entry:" "transcript_$entry:"$'\n\tnop'
    done

    case $arch in
      x64)
        ingested_mutant $arch new reg "register (movq %rdi, %rbx -> movq %rsi, %rbx)" "$bytes_diff" \
          $'\tmovq %rdi, %rbx' $'\tmovq %rsi, %rbx'
        ingested_mutant $arch new imm "the length copied (movl \$240, %edx -> movl \$241, %edx)" "$bytes_diff" \
          $'\tmovl $240, %edx' $'\tmovl $241, %edx'
        ingested_mutant $arch new call "call target (memset -> memcpy)" "$reloc_diff" \
          $'\tcall *memset@GOTPCREL(%rip)' $'\tcall *memcpy@GOTPCREL(%rip)'
        ingested_mutant $arch observe imm "the tag of a sent scalar (\$1 -> \$2)" "$bytes_diff" \
          $'\tmovq $1, 56(%rbx,%rdi,8)' $'\tmovq $2, 56(%rbx,%rdi,8)'
        ingested_mutant $arch observe cond "condition (jne .LObserve_3 -> je .LObserve_3)" "$bytes_diff" \
          $'\tjne .LObserve_3' $'\tje .LObserve_3'
        ingested_mutant $arch sample xor "the XOR with lane 3 (xorq %rcx, %rdx -> xorq %rax, %rdx)" "$bytes_diff" \
          $'\txorq %rcx, %rdx' $'\txorq %rax, %rdx'
        ingested_mutant $arch sample call "call target (keccak_f -> memcpy)" "$reloc_diff" \
          $'\tcall '"$keccak_f" $'\tcall memcpy'
        ingested_mutant $arch absorb_nonce imm "the tag of a nonce (\$4 -> \$5)" "$bytes_diff" \
          $'\tmovq $4, 56(%rbx,%rdi,8)' $'\tmovq $5, 56(%rbx,%rdi,8)'
        ;;
      arm)
        ingested_mutant $arch new imm "the length copied (movz w2, #240 -> movz w2, #241)" "$bytes_diff" \
          $'\tmovz w2, #240, lsl #0' $'\tmovz w2, #241, lsl #0'
        ingested_mutant $arch new call "call target (memcpy -> memset)" "$reloc_diff" $'\tbl memcpy' $'\tbl memset'
        ingested_mutant $arch observe imm "the tag of a sent scalar (#1 -> #2)" "$bytes_diff" \
          $'\tmovz w10, #1, lsl #0' $'\tmovz w10, #2, lsl #0'
        ingested_mutant $arch observe cond "condition (b.ne .LObserve_3 -> b.eq .LObserve_3)" "$bytes_diff" \
          $'\tb.ne .LObserve_3' $'\tb.eq .LObserve_3'
        location=$(sed -n 's/^\tadd x2, x2, :lo12:\(\.Lanon\.[0-9a-f.]*\)$/\1/p' "$tmp/ing-observe-$arch.s" | head -n 1)
        if [ -z "$location" ]; then
          echo "FAIL: no panic location in the ingested $arch transcript_observe" >&2
          exit 1
        fi
        ingested_mutant $arch observe addend "relocation addend (+8)" "$reloc_diff" \
          $'\tadd x2, x2, :lo12:'"$location" $'\tadd x2, x2, :lo12:'"$location+8"
        ingested_mutant $arch sample reg "register (orr x19, xzr, x1 -> orr x19, xzr, x2)" "$bytes_diff" \
          $'\torr x19, xzr, x1' $'\torr x19, xzr, x2'
        ingested_mutant $arch sample xor "the XOR with lane 3 (eor x9, x11, x9 -> eor x9, x8, x9)" "$bytes_diff" \
          $'\teor x9, x11, x9' $'\teor x9, x8, x9'
        ingested_mutant $arch sample call "call target (keccak_f -> memcpy)" "$reloc_diff" \
          $'\tbl '"$keccak_f" $'\tbl memcpy'
        ingested_mutant $arch absorb_nonce imm "the tag of a nonce (#4 -> #5)" "$bytes_diff" \
          $'\tmovz w10, #4, lsl #0' $'\tmovz w10, #5, lsl #0'
        ;;
    esac

    # The pinned assembly with one flipped instruction, against the unmodified ingested program.
    mutate "$rustc_s" "$tmp/m-$arch-pinned.s" "${flip[@]}"
    clang --target="$target" -c "$tmp/m-$arch-pinned.s" -o "$tmp/m-$arch-pinned.o"
    expect_reject $arch "one flipped instruction of the pinned assembly (${flip[0]//$'\t'/ } ->${flip[1]//$'\t'/ })" \
      sample "$bytes_diff" "$tmp/m-$arch-pinned.o" "$tmp/ing-sample-$arch.o"
  done
fi

# ------------------------------------------------------------------------------
# 3. `ingest/shared.sh` must reject, on both architectures, a transcript assembly whose
#    `keccak_f`, `memset` or round constants are not those of the signature verifiers' assembly: one
#    flipped instruction in `keccak_f`, an inserted instruction in `memset`, a changed first round
#    constant. It must also reject a function with no instruction in both files, where two equal
#    empty bodies would compare nothing.
# ------------------------------------------------------------------------------

# ingest_copy: a copy of the two gates' scripts and of the assembly they read, laid out as in the
# repository, in `$tmp/ingest`.
ingest_copy() {
  local p
  ingest_pkg="$tmp/ingest/formal/Proofs/lean_prover_asm"
  ingest_asm="$tmp/ingest/formal/Bridge/rustc/asm"
  if [ -d "$ingest_pkg" ]; then return 0; fi
  for p in formal/Proofs/lean_prover_asm/ingest formal/Bridge/rustc/asm \
    formal/Proofs/lean_sig_asm/ingest/zero_aligns.py; do
    mkdir -p "$(dirname "$tmp/ingest/$p")"
    cp -R "$root/$p" "$tmp/ingest/$p"
  done
}

# expect_gate_reject LABEL PATTERN COMMAND...: COMMAND fails with a message matching PATTERN.
expect_gate_reject() {
  local label=$1 pattern=$2
  shift 2
  if "$@" >"$tmp/gate.log" 2>&1; then
    echo "FAIL: $label accepted" >&2
    cat "$tmp/gate.log" >&2
    exit 1
  fi
  if ! grep -Eq "$pattern" "$tmp/gate.log"; then
    echo "FAIL: $label rejected without a message matching \`$pattern\`:" >&2
    cat "$tmp/gate.log" >&2
    exit 1
  fi
  echo "PASS [reject] $label -> $(grep -Em1 "$pattern" "$tmp/gate.log" | cut -c1-120)"
}

if wants shared; then
  ingest_copy
  shared="$ingest_pkg/ingest/shared.sh"
  if ! "$shared" >"$tmp/gate.log" 2>&1; then
    echo "FAIL: ingest/shared.sh rejected the unmodified assembly" >&2
    cat "$tmp/gate.log" >&2
    exit 1
  fi
  echo "PASS [accept] shared.sh: the unmodified assembly"

  # shared_mutant TARGET LABEL PATTERN OLD NEW: `shared.sh` rejects the transcript's assembly with its
  # first line OLD replaced by NEW.
  shared_mutant() {
    local asm="$ingest_asm/transcript-$1.s"
    FIRST=1 mutate "$pinned/transcript-$1.s" "$asm" "$4" "$5"
    expect_gate_reject "shared.sh ($1): $2" "$3" "$shared"
    cp "$pinned/transcript-$1.s" "$asm"
  }
  for target in x86_64 aarch64; do
    case $target in
      x86_64)
        shared_mutant $target "one flipped instruction in keccak_f (xorq %r13, %rdx -> orq %r13, %rdx)" \
          'keccak_f differs at its line' $'\txorq\t%r13, %rdx' $'\torq\t%r13, %rdx'
        ;;
      aarch64)
        shared_mutant $target "one flipped instruction in keccak_f (eor x8, x8, x9 -> orr x8, x8, x9)" \
          'keccak_f differs at its line' $'\teor\tx8, x8, x9' $'\torr\tx8, x8, x9'
        ;;
    esac
    shared_mutant $target "an inserted nop in memset" '^memset differs at its line' 'memset:' $'memset:\n\tnop'
    constants=$(grep -m1 -F $'\t.ascii\t"\\001\\000\\000\\000\\000\\000\\000\\000\\202\\200' \
      "$pinned/transcript-$target.s")
    shared_mutant $target "the first round constant 2" '^the round constants differ' \
      "$constants" "${constants/'"\001'/'"\002'}"

    # `memset` with no instruction, in the transcript's assembly and in the signature verifiers'.
    for asm in "$ingest_asm/transcript-$target.s" \
      "$ingest_asm/signatures-$target.s"; do
      python3 - "$asm" <<'PY'
import sys
lines = open(sys.argv[1], encoding="utf-8").read().split("\n")
start = lines.index("memset:")
end = next(i for i in range(start, len(lines)) if lines[i].startswith(".Lfunc_end"))
open(sys.argv[1], "w", encoding="utf-8").write("\n".join(lines[: start + 1] + lines[end:]))
PY
    done
    expect_gate_reject "shared.sh ($target): memset with no instruction in both files" '^memset: an empty body' \
      "$shared"
    cp "$pinned/transcript-$target.s" "$ingest_asm/transcript-$target.s"
    cp "$pinned/signatures-$target.s" "$ingest_asm/"
  done
fi

# ------------------------------------------------------------------------------
# 4. `ingest/aligns.sh --check` must reject, on both architectures, a committed `.aligns` file
#    that is not the one the pinned assembly gives: an alignment directive of `memset` that it does
#    not have, and on x86-64 one of `memset`'s said to pad zero bytes.
# ------------------------------------------------------------------------------
if wants aligns; then
  ingest_copy
  aligns="$ingest_pkg/ingest/aligns.sh"
  if ! "$aligns" --check >"$tmp/gate.log" 2>&1; then
    echo "FAIL: ingest/aligns.sh --check rejected the unmodified files" >&2
    cat "$tmp/gate.log" >&2
    exit 1
  fi
  echo "PASS [accept] aligns.sh --check: the unmodified files"
  for target in x86_64 aarch64; do
    file="$ingest_asm/transcript-$target.aligns"
    printf '%s\n' 'memset 9 -' >>"$file"
    expect_gate_reject "aligns.sh --check ($target): an alignment directive more" '^> memset 9 -$' "$aligns" --check
    cp "$pinned/transcript-$target.aligns" "$file"
  done
  mutate "$pinned/transcript-x86_64.aligns" "$ingest_asm/transcript-x86_64.aligns" \
    'memset 2 -' 'memset 2 0'
  expect_gate_reject "aligns.sh --check (x86_64): an alignment directive of memset said to pad zero bytes" \
    '^> memset 2 0$' "$aligns" --check
  cp "$pinned/transcript-x86_64.aligns" "$ingest_asm/transcript-x86_64.aligns"
fi

# ------------------------------------------------------------------------------
# 5. `check-transcript-kat` must reject one flipped byte of the known answers, in a line of each
#    kind: the layout, a digest of `new`, the scalar of an `observe`, the challenge of a `sample`,
#    the state after an `absorb_nonce`, and the bytes of `proof`.
# ------------------------------------------------------------------------------
if wants kat; then
  (cd "$pkg" && lake build -q check-transcript-kat >&2)
  kat="$pkg/.lake/build/bin/check-transcript-kat"
  vectors="$pkg/scripts/transcript_kat.txt"
  if ! "$kat" "$vectors" >"$tmp/kat.log" 2>&1; then
    echo "FAIL: check-transcript-kat rejected the unmodified known answers" >&2
    cat "$tmp/kat.log" >&2
    exit 1
  fi
  echo "PASS [accept] check-transcript-kat: the unmodified known answers"
  # KIND FIELD: the field (from 1, after the kind) of the first line of that kind whose last
  # character changes.
  for flip in "layout 1" "new 1" "new 3" "observe 1" "observe 2" "sample 1" "sample 2" "absorb_nonce 1" \
    "absorb_nonce 2" "proof 1"; do
    read -r kind field <<<"$flip"
    python3 - "$vectors" "$tmp/kat-$kind-$field.txt" "$kind" "$field" <<'PY'
import sys
src, dst, kind, field = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
lines = open(src, encoding="utf-8").read().split("\n")
k = next(i for i, l in enumerate(lines) if l.split(" ")[0] == kind)
words = lines[k].split(" ")
words[field] = words[field][:-1] + ("1" if words[field][-1] != "1" else "2")
lines[k] = " ".join(words)
open(dst, "w", encoding="utf-8").write("\n".join(lines))
PY
    if "$kat" "$tmp/kat-$kind-$field.txt" >"$tmp/kat.log" 2>&1; then
      echo "FAIL: check-transcript-kat accepted a flipped byte in field $field of a \`$kind\` line" >&2
      exit 1
    fi
    if ! grep -q 'MISMATCH' "$tmp/kat.log"; then
      echo "FAIL: check-transcript-kat rejected a flipped byte in field $field of a \`$kind\` line without a mismatch:" >&2
      cat "$tmp/kat.log" >&2
      exit 1
    fi
    echo "PASS [reject] check-transcript-kat: a flipped byte in field $field of a \`$kind\` line -> $(grep -m1 'MISMATCH' "$tmp/kat.log" | cut -c1-60)"
  done
fi

# ------------------------------------------------------------------------------
# 6. `ProverAsm/Transcript/{X64,Arm}.lean` must not check against a changed statement: the sponge an
#    entry point leaves, the bytes of a state, a constant of the layout, a result at another
#    address, a smaller write set, a smaller stack, a region left out, and a hypothesis replaced by
#    `True`. The proofs import the statement (`formal/Bridge/ProverAsm/Statement/Transcript/`), so
#    each mutant is the changed statement module and every module between it and the root theorems,
#    in `formal/Bridge` and in this package, compiled again in a directory of its own against the
#    built modules that do not import it. The unchanged statement is the control.
#
#    A mutant counts as rejected only when the changed statement still elaborates (every module of
#    `Bridge/ProverAsm/Statement/` compiles) and Lean's errors are all in one proof module. So the test
#    shows that the statement is the one the proofs prove, and that they read each hypothesis whose
#    mutant is rejected. It does not show that a proof needs that hypothesis. A hypothesis no proof
#    reads is expected to stay proved without it: those mutants are marked `proved` below, each
#    with its reason.
# ------------------------------------------------------------------------------

# mutant WANT ARCH FILE LABEL KIND A B: one mutant for `expect_mutants`, which checks that it ends
# as WANT: `rejected`, `broken` or `proved`. FILE is the statement module changed (`Spec`, `Layout`,
# or ARCH). KIND `text` replaces the one occurrence of A by B, `all` every occurrence, and `field`
# replaces by `True` the type of the field B of the structure A.
mutant() { printf '%s\0' "$@" >>"$tmp/mutants"; }
unproved() { mutant rejected "$1" "$2" "$3" text "$4" "$5"; }
# hypothesis WANT ARCH STRUCTURE FIELD
hypothesis() { mutant "$1" "$2" "$2" "no $3.$4" field "$3" "$4"; }
expect_mutants() {
  python3 - "$pkg" "$tmp" "${JOBS:-0}" "$lean_path" <<'PY' &
import concurrent.futures, os, re, signal, subprocess, sys, tempfile, threading, tomllib
pkg, tmp, jobs, lean_path = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
jobs = jobs or min(8, os.cpu_count() or 1)
STATEMENT = "Bridge.ProverAsm.Statement.Transcript."
# The statement's package, whose modules are named from its parent directory.
formal = os.path.normpath(os.path.join(pkg, "..", ".."))
bridge = os.path.join(formal, "Bridge")
BUILT = [os.path.join(p, ".lake", "build", "lib", "lean") for p in (pkg, bridge)]
PARTS = (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig")
IMPORT = re.compile(r"(?:public |private )?(?:meta )?import (?:all )?([\w.]+)\s*")
def flat(table, prefix=""):
    """The options of the lakefile's `leanOptions`, a dotted name a table within a table."""
    for key, value in table.items():
        if isinstance(value, dict):
            yield from flat(value, f"{prefix}{key}.")
        else:
            yield f"-D{prefix}{key}={str(value).lower() if isinstance(value, bool) else value}"
def options(package):
    with open(os.path.join(package, "lakefile.toml"), "rb") as f:
        return list(flat(tomllib.load(f)["leanOptions"]))
OPTIONS = {root: options(package) for root, package in ((formal, bridge), (pkg, pkg))}
# The built modules of the other dependencies; the two packages' own are linked into each mutant's directory.
others = [p for p in lean_path.split(":") if os.path.realpath(p) not in [os.path.realpath(b) for b in BUILT]]

def root_of(module):
    """The directory a module's name is read from: the statement's package's parent, or this package."""
    return formal if module.startswith("Bridge.") else pkg

def source(module):
    return os.path.join(root_of(module), *module.split(".")) + ".lean"

imports_of = {}
def imports(module):
    """The modules of the two packages that `module` imports."""
    if module not in imports_of:
        with open(source(module), encoding="utf-8") as f:
            found = [m.group(1) for line in f if (m := IMPORT.fullmatch(line.rstrip("\n")))]
        imports_of[module] = [i for i in found if os.path.isfile(source(i))]
    return imports_of[module]

def chain(arch, changed):
    """`changed` and the modules that import it, among those the root theorems of `arch` import, each after its imports."""
    order = []
    def visit(module):
        if module not in order:
            for i in imports(module):
                visit(i)
            order.append(module)
    visit(f"ProverAsm.Transcript.{arch}")
    below = set()
    for module in order:
        if module == changed or any(i in below for i in imports(module)):
            below.add(module)
    assert changed in below, f"{changed} is not imported by the {arch} root theorems"
    return [m for m in order if m in below]

def changed_text(path, kind, a, b):
    text = open(path, encoding="utf-8").read()
    if kind in ("text", "all"):
        count = text.count(a)
        assert count == 1 or (kind == "all" and count > 1), f"{count} occurrences of {a!r} in {path}"
        return text.replace(a, b)
    assert kind == "field", kind
    lines = text.split("\n")
    start = next((i for i, l in enumerate(lines) if re.match(rf"structure {re.escape(a)}\b", l)), None)
    assert start is not None, f"no structure {a} in {path}"
    end = next(i for i in range(start, len(lines)) if lines[i] == "")
    field = next((i for i in range(start, end) if lines[i].startswith(f"  {b} : ")), None)
    assert field is not None, f"no field {b} of {a} in {path}"
    last = field + 1
    while last < end and lines[last].startswith("   "):
        last += 1
    return "\n".join(lines[:field] + [f"  {b} : True"] + lines[last:])

running, lock, stopped = set(), threading.Lock(), threading.Event()
def stop(*_):
    stopped.set()
    with lock:
        for child in running:
            child.kill()
    os._exit(143)
signal.signal(signal.SIGTERM, stop)
signal.signal(signal.SIGINT, stop)

def lean(args, env):
    with lock:
        if stopped.is_set():
            return 1, ""
        child = subprocess.Popen(["lean", *args], cwd=pkg, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        running.add(child)
    log = child.communicate()[0]
    with lock:
        running.discard(child)
    return child.returncode, log

def check(i, arch, file, kind, a, b):
    """How the proofs of `arch` end on the changed statement, and Lean's output."""
    changed = STATEMENT + file
    work = os.path.join(batch, f"mutant{i}")
    src, out = os.path.join(work, "src"), os.path.join(work, "out")
    path = os.path.join(src, *changed.split(".")) + ".lean"
    os.makedirs(os.path.dirname(path))
    try:
        text = changed_text(source(changed), kind, a, b) if kind else open(source(changed), encoding="utf-8").read()
    except AssertionError as e:
        return f"broken: the change does not apply: {e}", ""
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    modules = chain(arch, changed)
    again = {os.path.join(*m.split(".")) for m in modules}
    for built in BUILT:
        for directory, _, names in os.walk(built):
            for name in names:
                rel = os.path.relpath(os.path.join(directory, name), built)
                part = next((p for p in sorted(PARTS, key=len, reverse=True) if rel.endswith(p)), None)
                if part is not None and rel[: -len(part)] not in again:
                    os.makedirs(os.path.dirname(os.path.join(out, rel)), exist_ok=True)
                    os.symlink(os.path.join(directory, name), os.path.join(out, rel))
    env = dict(os.environ, LEAN_PATH=":".join([out] + others))
    for module in modules:
        file_root, file_path = (src, path) if module == changed else (root_of(module), source(module))
        olean = os.path.join(out, *module.split(".")) + ".olean"
        os.makedirs(os.path.dirname(olean), exist_ok=True)
        status, log = lean([*OPTIONS[root_of(module)], "-R", file_root, file_path, "-o", olean], env)
        if status == 0:
            continue
        lines = log.split("\n")
        located = [m for m in (re.match(re.escape(file_path) + r":(\d+):\d+: error(?:\([^)]*\))?: (.*)", l) for l in lines) if m]
        other = [l for l in lines if re.match(r"(\S+: )?error", l) and not l.startswith(file_path + ":")]
        missing = [m for m in located if re.search(r"object file .* does not exist|unknown module prefix", m.group(2))]
        if other:
            return f"broken: {other[0]}", log
        if not located:
            return f"broken: Lean failed on {module} without an error", log
        if missing:
            return f"broken: {module}: {missing[0].group(2)}", log
        m = located[0]
        if module.startswith(STATEMENT):
            return f"broken: the statement does not elaborate, {module} line {m.group(1)}: {m.group(2)}", log
        return f"rejected: {module} line {m.group(1)}: {m.group(2)}", log
    return "proved", ""

fields = open(os.path.join(tmp, "mutants"), encoding="utf-8").read().split("\0")[:-1]
assert len(fields) % 7 == 0, len(fields)
mutants = [fields[k : k + 7] for k in range(0, len(fields), 7)]
batch = tempfile.mkdtemp(dir=tmp)
with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
    results = list(pool.map(lambda im: check(im[0], *im[1][1:3], *im[1][4:]), enumerate(mutants)))
failed = 0
for (want, arch, file, label, *_), (got, log) in zip(mutants, results):
    where = f"ProverAsm/Transcript/{arch}.lean on Statement/Transcript/{file}.lean with {label}"
    if got.split(":")[0] != want:
        failed += 1
        print(f"FAIL: {where}: expected {want}, got {got}\n{log}", file=sys.stderr)
    else:
        print(f"PASS [{want}] {where} -> {got[:160]}")
sys.exit(1 if failed else 0)
PY
  pids=($!)
  wait "${pids[0]}"
  pids=()
  rm -f "$tmp/mutants"
}

if wants statement; then
  (cd "$pkg" && lake build -q ProverAsm >&2)
  lean_path=$(cd "$pkg" && lake env printenv LEAN_PATH)

  # The control, per architecture and statement module: the unchanged module and everything between
  # it and the root theorems compile again.
  for arch in X64 Arm; do
    for file in Spec Layout $arch; do
      mutant proved $arch $file "nothing changed" "" "" ""
    done
  done
  expect_mutants

  for arch in X64 Arm; do
    # The test of the verdict: a statement that does not elaborate is not a rejected mutant, in the
    # changed module or in a statement module that imports it.
    mutant broken $arch $arch "a stack size that is not a number" text \
      'abbrev keccakFCallSize : Nat := ' 'abbrev keccakFCallSize : Nat := "" ++ '
    mutant broken $arch Layout "a size that the statements of $arch cannot read" text \
      'abbrev stateSize : Nat := 240' 'abbrev stateSize : String := "240"'

    # The sponge each entry point leaves (`Spec.lean`).
    unproved $arch Spec "the digests swapped in the seed" \
      '⟨keccakF1600 (seedInput iv publicInput), [], none⟩' '⟨keccakF1600 (seedInput publicInput iv), [], none⟩'
    unproved $arch Spec "the seed not permuted" \
      '⟨keccakF1600 (seedInput iv publicInput), [], none⟩' '⟨seedInput iv publicInput, [], none⟩'
    unproved $arch Spec "a sent scalar with the tag of a nonce" \
      'Id.run (absorb (m := Id) keccakF1600 sponge x dsObserve)' 'Id.run (absorb (m := Id) keccakF1600 sponge x dsPowNonce)'
    unproved $arch Spec "the challenge without the XOR with lane 3" \
      'Id.run (squeeze (m := Id) keccakF1600 sponge)' \
      'let r := Id.run (squeeze (m := Id) keccakF1600 sponge)
  (if sponge.ground.isSome then r.1 else E.ofLimbs (K.ofLane (Keccak.lane r.2.state 0))
    (K.ofLane (Keccak.lane r.2.state 1)) (K.ofLane (Keccak.lane r.2.state 2)), r.2)'
    unproved $arch Spec "the nonce absorbed without its permutation" \
      '(Id.run (absorbNonce (m := Id) keccakF1600 sponge (ofK (K.ofLane nonce)))).2' \
      'Id.run (absorb (m := Id) keccakF1600 sponge (ofK (K.ofLane nonce)) dsPowNonce)'
    unproved $arch Spec "the nonce in the second limb" \
      '(ofK (K.ofLane nonce))' '(E.ofLimbs (K.ofLane 0) (K.ofLane nonce) (K.ofLane 0))'

    # The bytes of a state and each constant of `Layout.lean`.
    unproved $arch Layout "a state of 232 bytes" 'abbrev stateSize : Nat := 240' 'abbrev stateSize : Nat := 232'
    unproved $arch Layout "a scalar of 16 bytes" 'abbrev scalarSize : Nat := 24' 'abbrev scalarSize : Nat := 16'
    unproved $arch Layout "a digest of 24 bytes" 'abbrev digestSize : Nat := 32' 'abbrev digestSize : Nat := 24'
    unproved $arch Layout "the lanes at byte 40" 'abbrev lanesOffset : Nat := 32' 'abbrev lanesOffset : Nat := 40'
    unproved $arch Layout "lanes of 192 bytes" 'abbrev lanesSize : Nat := 200' 'abbrev lanesSize : Nat := 192'
    unproved $arch Layout "a wrong count" \
      'wordBytes sponge.pending.length.toUInt64' 'wordBytes (sponge.pending.length + 1).toUInt64'
    unproved $arch Layout "a wrong tag of a waiting challenge" \
      '| some c => wordBytes 1 ++ c.toBytes' '| some c => wordBytes 2 ++ c.toBytes'
    unproved $arch Layout "a wrong tag of no challenge" '| none => wordBytes 0 ++ spare' '| none => wordBytes 1 ++ spare'
    unproved $arch Layout "the lanes of the sponge's state, not of the next input" \
      'lanesBytes (duplexInput sponge)' 'lanesBytes sponge.state'
    unproved $arch Layout "no bound on the scalars waiting" 'sponge.pending.length ≤ rateScalars ∧' 'True ∧'

    # The post-state, the write set, the stack and the regions of each entry point, then each
    # hypothesis.
    unproved $arch $arch "the stack frame as at entry" \
      '(fun p ↦ written p ∨ InRange (stackBottom m stackSize) stackSize p)' \
      '(fun p ↦ written p ∨ InRange (stackBottom m stackSize) 0 p)'
    case $arch in
      X64)
        fs='(reg m .rdi)' arg='(reg m .rsi)' other='(reg m .rdx)'
        fs_region='reg m .rdi' arg_region='reg m .rsi' other_region='reg m .rdx' span=' + retAddrSize'
        unproved $arch $arch "RSP as at entry on return" 'rspOf m'"'"' = rspOf m + 8#64' 'rspOf m'"'"' = rspOf m'
        unproved $arch $arch "keccak_f's stack 8 bytes smaller" \
          'abbrev keccakFCallSize : Nat := 8 + 288' 'abbrev keccakFCallSize : Nat := 8 + 280'
        unproved $arch $arch "transcript_new's stack 8 bytes smaller" \
          'abbrev newStackSize : Nat := 16 + 312 + keccakFCallSize' 'abbrev newStackSize : Nat := 16 + 304 + keccakFCallSize'
        unproved $arch $arch "transcript_observe's stack 8 bytes smaller" \
          'abbrev observeStackSize : Nat := 40 + keccakFCallSize' 'abbrev observeStackSize : Nat := 32 + keccakFCallSize'
        unproved $arch $arch "transcript_sample's stack 8 bytes smaller" \
          'abbrev sampleStackSize : Nat := 24 + keccakFCallSize' 'abbrev sampleStackSize : Nat := 16 + keccakFCallSize'
        unproved $arch $arch "transcript_absorb_nonce's stack 8 bytes smaller" \
          'abbrev absorbNonceStackSize : Nat := 24 + keccakFCallSize' 'abbrev absorbNonceStackSize : Nat := 16 + keccakFCallSize'
        unproved $arch $arch "transcript_new's regions without the GOT slot of memset" \
          '(gotAddr "memset", gotSlotSize), (gotAddr "memcpy", gotSlotSize)]' '(gotAddr "memcpy", gotSlotSize)]'
        unproved $arch $arch "no GOT slot for memcpy" \
          'GotAt m newStackSize [(reg m .rdi, stateSize)] ["memset", "memcpy"]' \
          'GotAt m newStackSize [(reg m .rdi, stateSize)] ["memset"]'
        mutant rejected $arch $arch "memcpy's code placed for memset's" all \
          '(_hMemset : Placed Common.Memset.code kMemset)' '(_hMemset : Placed Common.Memcpy.code kMemset)'
        ;;
      Arm)
        fs='m.regs.X0.toBitVec' arg='m.regs.X1.toBitVec' other='m.regs.X2.toBitVec'
        fs_region=$fs arg_region=$arg other_region=$other span=''
        unproved $arch $arch "the nonce in X2" 'nonce : m.regs.X1 = nonce' 'nonce : m.regs.X2 = nonce'
        unproved $arch $arch "keccak_f's stack 16 bytes smaller" \
          'abbrev keccakFCallSize : Nat := 192' 'abbrev keccakFCallSize : Nat := 176'
        unproved $arch $arch "transcript_new's stack 16 bytes smaller" \
          'abbrev newStackSize : Nat := 336 + keccakFCallSize' 'abbrev newStackSize : Nat := 320 + keccakFCallSize'
        unproved $arch $arch "transcript_observe's stack 16 bytes smaller" \
          'abbrev observeStackSize : Nat := 48 + keccakFCallSize' 'abbrev observeStackSize : Nat := 32 + keccakFCallSize'
        unproved $arch $arch "transcript_sample's stack 16 bytes smaller" \
          'abbrev sampleStackSize : Nat := 32 + keccakFCallSize' 'abbrev sampleStackSize : Nat := 16 + keccakFCallSize'
        unproved $arch $arch "transcript_absorb_nonce's stack 16 bytes smaller" \
          'abbrev absorbNonceStackSize : Nat := 32 + keccakFCallSize' 'abbrev absorbNonceStackSize : Nat := 16 + keccakFCallSize'
        mutant rejected $arch $arch "keccak_f's code placed for memcpy's" all \
          '(_hMemcpy : Placed Common.Memcpy.code kMemcpy)' '(_hMemcpy : Placed Common.KeccakF.code kMemcpy)'
        ;;
    esac
    code="NativeRustcProver$arch.Transcript"
    unproved $arch $arch "the digests swapped in transcript_new's state" \
      '(seeded iv publicInput)) fin.pc' '(seeded publicInput iv)) fin.pc'
    unproved $arch $arch "transcript_new writing the first 32 bytes of the state only" \
      "newStackSize (InRange $fs stateSize)" "newStackSize (InRange $fs lanesOffset)"
    unproved $arch $arch "transcript_new's regions without the round constants" \
      "($other_region, digestSize),
    (roundConstsAddr, roundConstsSize)" "($other_region, digestSize)"
    unproved $arch $arch "transcript_observe absorbing the scalar twice" \
      "StateAt m'.dmem $fs (observed sponge x)) fin.pc" "StateAt m'.dmem $fs (observed (observed sponge x) x)) fin.pc"
    unproved $arch $arch "transcript_observe's statement at transcript_absorb_nonce's entry" \
      "⟨m, Kraken.label! $code.Observe.entryLabel⟩" "⟨m, Kraken.label! $code.AbsorbNonce.entryLabel⟩"
    unproved $arch $arch "transcript_observe's regions without the scalar" \
      "[(stackBottom m observeStackSize, observeStackSize$span),
    ($fs_region, stateSize), ($arg_region, scalarSize), " "[(stackBottom m observeStackSize, observeStackSize$span),
    ($fs_region, stateSize), "
    unproved $arch $arch "the challenge at the third argument" \
      "BytesAt m'.dmem $arg (sampled sponge).1.toBytes" "BytesAt m'.dmem $other (sampled sponge).1.toBytes"
    unproved $arch $arch "transcript_sample leaving the state as it was" \
      "StateAt m'.dmem $fs (sampled sponge).2)" "StateAt m'.dmem $fs sponge)"
    unproved $arch $arch "transcript_sample writing the challenge only" \
      "(fun p ↦ InRange $fs stateSize p ∨ InRange $arg scalarSize p)" "(InRange $arg scalarSize)"
    unproved $arch $arch "transcript_absorb_nonce binding another nonce" \
      '(nonceBound sponge nonce)) fin.pc' '(nonceBound sponge (nonce + 1))) fin.pc'
    unproved $arch $arch "transcript_absorb_nonce's regions without the round constants" \
      "[(stackBottom m absorbNonceStackSize, absorbNonceStackSize$span),
    ($fs_region, stateSize), (roundConstsAddr, roundConstsSize)]" "[(stackBottom m absorbNonceStackSize, absorbNonceStackSize$span),
    ($fs_region, stateSize)]"

    hypothesis rejected $arch CallHyps stackOk
    hypothesis rejected $arch CallHyps roundConsts
    for entry in New Observe Sample AbsorbNonce; do
      hypothesis rejected $arch ${entry}Hyps call
      hypothesis rejected $arch ${entry}Hyps state
    done
    hypothesis rejected $arch NewHyps iv
    hypothesis rejected $arch NewHyps publicInput
    hypothesis rejected $arch ObserveHyps holds
    hypothesis rejected $arch ObserveHyps noGround
    hypothesis rejected $arch ObserveHyps scalar
    hypothesis rejected $arch ObserveHyps apart
    hypothesis rejected $arch SampleHyps holds
    hypothesis rejected $arch SampleHyps out
    hypothesis rejected $arch SampleHyps apart
    hypothesis rejected $arch AbsorbNonceHyps holds
    hypothesis rejected $arch AbsorbNonceHyps noGround
    hypothesis rejected $arch AbsorbNonceHyps nonce
    case $arch in
      X64)
        hypothesis rejected $arch CallHyps retAddr
        hypothesis rejected $arch NewHyps gotSlots
        ;;
      Arm)
        # No proof reads `RetOutside`, so the proofs check without it, as leanXMSS's do
        # (`test-gates-mutation-xmss.sh`). The hypothesis has a reason all the same: a run concludes
        # only that a state with `pc = X30` and the postcondition is reached, so the caller must
        # supply a return address outside the code the call runs for that state to be the return.
        hypothesis proved $arch CallHyps ret
        ;;
    esac
  done
  expect_mutants
fi

echo "ALL PROVER TRANSCRIPT GATE MUTATION TESTS PASSED"
