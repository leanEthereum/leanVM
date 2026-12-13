#!/usr/bin/env bash
# Tests `spec-copy-scan.py` on copies of the files it reads: the files as they are pass, and each planted change to
# the copy, to the statement or to the stub's case data must fail: `≤` for `<` in the copy's `stackOffsets`, another
# `bitLength` in the statement, a changed expected word in a guard, a guard removed, and a changed log size in a case
# record.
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
sed -i 's/decide (i ≤ j)/decide (i < j)/' "$work/order/$copy"
grep -q 'decide (i < j)' "$work/order/$copy"
expect_status 1 order
grep -F '`stackOffsets` differs' "$work/order.out"

fresh statement
sed -i '/^def bitLength /s/if n = 0 then 0 else/if n = 1 then 0 else/' "$work/statement/Statement/Keccak.lean"
grep -q 'if n = 1 then 0 else' "$work/statement/Statement/Keccak.lean"
expect_status 1 statement
grep -F '`bitLength` differs' "$work/statement.out"

fresh guard_word
sed -i 's/== (\[0, 8, 4, 10\], 4)/== ([0, 8, 4, 11], 4)/' "$work/guard_word/$copy"
grep -q '\[0, 8, 4, 11\]' "$work/guard_word/$copy"
expect_status 1 guard_word

fresh guard_removed
sed -i '/^#guard stackOffsets \[63\]/d' "$work/guard_removed/$copy"
expect_status 1 guard_removed
grep -F 'no guard for' "$work/guard_removed.out"

fresh record_log
sed -i 's/\.quad input3, 4, expected3, 4/.quad input3, 4, expected3, 5/' "$work/record_log/$stub"
grep -q 'expected3, 5' "$work/record_log/$stub"
expect_status 1 record_log
