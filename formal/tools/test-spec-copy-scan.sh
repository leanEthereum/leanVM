#!/usr/bin/env bash
# Tests `spec-copy-scan.py` on copies of the files it reads: the files as they are pass, and each planted change to
# the copy, to the statement or to the stub's case data must fail, for its reason: `<` for `≤` in the copy's
# `stackOffsets`, another `bitLength` in the statement, an attribute line above the copy's `log2Ceil`, a second
# `stackOffsets` elsewhere in `Statement/`, a changed expected word in a guard, a guard removed, and a changed log size
# in a case record.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
formal=$(dirname "$here")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

files=(Statement/Keccak.lean Statement/Verifier/Layout.lean stack_offsets_x64/StackOffsetsX64/StackOffsetsSpec.lean
  stack_offsets_x64/replay/start-stack-table.S)
copy="stack_offsets_x64/StackOffsetsX64/StackOffsetsSpec.lean"
stub="stack_offsets_x64/replay/start-stack-table.S"

fresh() {
  rm -rf "$work/$1"
  for f in "${files[@]}"; do
    mkdir -p "$work/$1/$(dirname "$f")"
    cp "$formal/$f" "$work/$1/$f"
  done
}

# Edits a file in place with a `sed` expression, portably (BSD `sed -i` takes a suffix), and checks that it changed.
edit() {
  local expression=$1 file=$2
  cp "$file" "$file.orig"
  sed -i.bak "$expression" "$file"
  rm -f "$file.bak"
  if cmp -s "$file" "$file.orig"; then
    printf '%s: the edit %s changed nothing\n' "$file" "$expression" >&2
    exit 1
  fi
  rm -f "$file.orig"
}

expect_status() {
  local expected=$1 name=$2 actual=0
  python3 -I "$here/spec-copy-scan.py" "$work/$name" > "$work/$name.out" 2>&1 || actual=$?
  if [ "$actual" != "$expected" ]; then
    cat "$work/$name.out"
    printf '%s: expected exit %s, got %s\n' "$name" "$expected" "$actual" >&2
    exit 1
  fi
}

fresh clean
expect_status 0 clean

fresh order
edit 's/decide (i ≤ j)/decide (i < j)/' "$work/order/$copy"
expect_status 1 order
grep -qF '`stackOffsets` differs' "$work/order.out"

fresh statement
edit '/^def bitLength /s/if n = 0 then 0 else/if n = 1 then 0 else/' \
  "$work/statement/Statement/Keccak.lean"
expect_status 1 statement
grep -qF '`bitLength` differs' "$work/statement.out"

fresh attribute
edit 's/^def log2Ceil /@[irreducible]\
def log2Ceil /' "$work/attribute/$copy"
expect_status 1 attribute
grep -qF '`log2Ceil` differs' "$work/attribute.out"

fresh shadow
printf 'namespace Other\n\ndef stackOffsets (sizes : List Nat) : List Nat × Nat := (sizes, 0)\n\nend Other\n' \
  > "$work/shadow/Statement/Shadow.lean"
expect_status 1 shadow
grep -qF '`stackOffsets` is declared in' "$work/shadow.out"

fresh guard_word
edit 's/== (\[0, 8, 4, 10\], 4)/== ([0, 8, 4, 11], 4)/' "$work/guard_word/$copy"
expect_status 1 guard_word
grep -qF 'a guard that is no stub case' "$work/guard_word.out"

fresh guard_removed
edit '/^#guard stackOffsets \[63\]/d' "$work/guard_removed/$copy"
expect_status 1 guard_removed
grep -qF 'no guard for' "$work/guard_removed.out"

fresh record_log
edit 's/\.quad input3, 4, expected3, 4/.quad input3, 4, expected3, 5/' "$work/record_log/$stub"
expect_status 1 record_log
grep -qF 'a guard that is no stub case' "$work/record_log.out"
