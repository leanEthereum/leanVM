#!/usr/bin/env bash
# Tests `spec-copy-scan.py` on copies of the files it reads: the files as they are pass, and each planted change to
# the copy, to the statement or to the stub's case data must fail, for its reason: `<` for `≤` in the copy's
# `stackOffsets`, another `bitLength` in the statement, an attribute line above the copy's `log2Ceil`, a second
# `stackOffsets` elsewhere in `Statement/`, a changed expected word in a guard, a guard removed, a changed log size
# in a case record, a changed last line of `stackOffsets` after a blank line (the same blank line in the statement
# alone passes), a line `+ 1` at column 0 after the copy's `log2Ceil`, every one-line guard in a line comment, every
# guard in a block comment, the statement's `bitLength` kept in a block comment above a changed one, a guard followed by
# `|| true`, and an added `attribute` command.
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
grep -qF 'a guard that is no stub or small case' "$work/guard_word.out"

fresh guard_removed
edit '/^#guard stackOffsets \[63\]/d' "$work/guard_removed/$copy"
expect_status 1 guard_removed
grep -qF 'no guard for' "$work/guard_removed.out"

fresh record_log
edit 's/\.quad input3, 4, expected3, 4/.quad input3, 4, expected3, 5/' "$work/record_log/$stub"
expect_status 1 record_log
grep -qF 'a guard that is no stub or small case' "$work/record_log.out"

# The blank line alone, in the statement and the copy, changes no definition; the copy's last line changed after it
# makes `stackOffsets [1]` give `([0], 2)`.
fresh blank_line
edit 's/^  (placed\.1, log2Ceil placed\.2)$/\
&/' "$work/blank_line/$copy"
edit 's/^  (placed\.1, log2Ceil placed\.2)$/\
&/' "$work/blank_line/Statement/Verifier/Layout.lean"
expect_status 0 blank_line
edit 's/^  (placed\.1, log2Ceil placed\.2)$/  (placed.1, log2Ceil placed.2 + if sizes == [1] then 1 else 0)/' \
  "$work/blank_line/$copy"
expect_status 1 blank_line
grep -qF '`stackOffsets` differs' "$work/blank_line.out"

# Lean reads the line on as `bitLength (value - 1) + 1`: `log2Ceil 5` is 4, not 3.
fresh column_zero
edit 's/^def log2Ceil .*$/&\
+ 1/' "$work/column_zero/$copy"
expect_status 1 column_zero
grep -qF '`log2Ceil` differs' "$work/column_zero.out"

fresh guard_line_comments
edit 's/^#guard stackOffsets \[[0-9, ]*\] == .*)$/-- &/' "$work/guard_line_comments/$copy"
expect_status 1 guard_line_comments
grep -qF 'no guard for the case of 4 entries [2, 1, 2, 0]' "$work/guard_line_comments.out"

fresh guard_block_comment
edit 's/^#guard stackOffsets \[\] /\/-\
&/' "$work/guard_block_comment/$copy"
printf -- '-/\n' >> "$work/guard_block_comment/$copy"
expect_status 1 guard_block_comment
grep -qF 'no guard for the case of 4 entries [2, 1, 2, 0]' "$work/guard_block_comment.out"

fresh definition_commented
edit 's/^def bitLength .*$/\/-\
&\
-\/\
def bitLength (n : Nat) : Nat := if n = 999 then 0 else if n = 0 then 0 else Nat.log2 n + 1/' \
  "$work/definition_commented/$copy"
expect_status 1 definition_commented
grep -qF '`bitLength` differs' "$work/definition_commented.out"

fresh guard_weakened
edit 's/^#guard stackOffsets \[63\] == (\[0\], 63)$/& || true/' "$work/guard_weakened/$copy"
expect_status 1 guard_weakened
grep -qF 'a command that is no definition, guard or namespace command: #guard stackOffsets [63]' \
  "$work/guard_weakened.out"

fresh extra_command
edit 's/^end StackOffsetsX64\.StackOffsetsSpec$/attribute [irreducible] log2Ceil\
&/' "$work/extra_command/$copy"
expect_status 1 extra_command
grep -qF 'a command that is no definition, guard or namespace command: attribute [irreducible] log2Ceil' \
  "$work/extra_command.out"
