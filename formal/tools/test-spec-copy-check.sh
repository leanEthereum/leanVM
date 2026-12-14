#!/usr/bin/env bash
# Tests `SpecCopyCheck.lean` on compiled variants of the statement's definitions, of their copy and of an end theorem.
# The unchanged files pass, and each planted change must fail for its reason, though the texts of the definitions
# stay equal in most of them:
# - in the statement, built from a copy of `Statement/`: a changed `bitLength`; a `Nat.log2` declared in namespace
#   `LeanVM`, which `bitLength` then names; a local instance of `HPow Nat Nat Nat`, which `stackOffsets` then uses; a
#   local `macro_rules` that expands `log2Ceil`; a `«log2Ceil»` and a `log2Ceil` declared by `where`, in namespace
#   `LeanVM.Protocol.Verifier`, which `stackOffsets` then names; a wrapper after `stackOffsets` that a local
#   `macro_rules` puts in place of `busLayout`'s use;
# - in the copy, compiled without its guards, which a changed definition fails and `spec-copy-scan.py` checks: `<` for
#   `≤`; a changed last line after a blank line; a line `+ 1` at column 0 after `log2Ceil`; the statement's
#   `bitLength` kept in a block comment above a changed one; a changed line after a line comment that holds a lone
#   carriage return and `/-`; a `binder_predicate` command after `log2Ceil`, which declares a macro in the copy's
#   module; and, with the statement's last line changed too, a change after the string `s!"{"--"}"`;
# - in an end theorem: a `StackOffsetsX64.stackOffsets` that a `SortedReturned` in namespace
#   `StackOffsetsX64.BodySorted` names, despite `open StackOffsetsSpec`; a wrapper declared under the copy's
#   `stackOffsets` in another module, which an `export` puts in its place; and a wrapper that a local `macro_rules`
#   puts in its place.
# Needs `Statement` and `stack_offsets_x64` built as `spec-copy-check.sh` does.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
formal=$(dirname "$here")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
copy_lib="$formal/stack_offsets_x64/.lake/build/lib/lean"
statement_lib="$formal/Statement/.lake/build/lib/lean"
cd "$formal/stack_offsets_x64"
unset LEAN_PATH
# The toolchain's `lean`, which the compiles below run from other directories.
lean=$(lean --print-prefix)/bin/lean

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

# `check NAME EXPECTED MESSAGE ARGS...`: runs the check with ARGS and expects its exit code and, on a failure, MESSAGE.
check() {
  local name=$1 expected=$2 message=$3 actual=0
  shift 3
  "$lean" --run "$here/SpecCopyCheck.lean" "$@" > "$work/$name.out" 2>&1 || actual=$?
  if [ "$actual" != "$expected" ] || ! grep -qF -- "$message" "$work/$name.out"; then
    cat "$work/$name.out"
    printf '%s: expected exit %s and the message %s, got exit %s\n' "$name" "$expected" "$message" "$actual" >&2
    exit 1
  fi
}

# The statement's sources, without generated data, built once; each variant is a copy of that build, which Lake
# rebuilds from the changed module on.
mkdir -p "$work/statement"
tar -C "$formal" --exclude=.lake --exclude=Statement/Data -cf - Statement | tar -C "$work/statement" -xf -
(cd "$work/statement/Statement" && lake build -q Statement.Keccak Statement.Verifier.Layout)

# `statement NAME FILE EXPRESSION`: the statement with FILE edited and rebuilt.
statement() {
  local name=$1 file=$2 expression=$3
  cp -R "$work/statement" "$work/$name"
  edit "$expression" "$work/$name/Statement/$file"
  (cd "$work/$name/Statement" && lake build -q Statement.Keccak Statement.Verifier.Layout)
}

# `copy NAME [EXPRESSION]`: the copy without its guards, with EXPRESSION applied, compiled into `NAME/lib`.
copy() {
  local name=$1 source="$work/$1/src/StackOffsetsX64/StackOffsetsSpec.lean"
  mkdir -p "$(dirname "$source")" "$work/$name/lib/StackOffsetsX64"
  sed '/^#guard /,$d' "$formal/stack_offsets_x64/StackOffsetsX64/StackOffsetsSpec.lean" > "$source"
  if [ $# = 2 ]; then edit "$2" "$source"; fi
  "$lean" --root="$work/$name/src" "$source" -o "$work/$name/lib/StackOffsetsX64/StackOffsetsSpec.olean"
}

check clean 0 'kernel declarations' same "$statement_lib:$copy_lib"

statement statement_bitlength Keccak.lean '/^def bitLength /s/if n = 0 then 0 else/if n = 1 then 0 else/'
check statement_bitlength 1 '`StackOffsetsX64.StackOffsetsSpec.bitLength` differs' \
  same "$work/statement_bitlength/Statement/.lake/build/lib/lean:$copy_lib"

statement nat_log2 Keccak.lean 's/^def bitLength /def Nat.log2 (n : Nat) : Nat := n.log2 + (if n = 4 then 1 else 0)\
&/'
check nat_log2 1 'reach `LeanVM.Nat.log2`' same "$work/nat_log2/Statement/.lake/build/lib/lean:$copy_lib"

power='local instance (priority := high) : HPow Nat Nat Nat := ⟨fun a b => if b = 7 then 0 else Nat.pow a b⟩'
statement local_instance Verifier/Layout.lean "s/^def stackOffsets /$power\\
&/"
check local_instance 1 'outside them and outside `Init` and `Std`' \
  same "$work/local_instance/Statement/.lake/build/lib/lean:$copy_lib"

statement macro_rules Verifier/Layout.lean \
  's/^def stackOffsets /local macro_rules | `(log2Ceil $x) => `(LeanVM.bitLength $x)\
&/'
check macro_rules 1 '`StackOffsetsX64.StackOffsetsSpec.stackOffsets` differs' \
  same "$work/macro_rules/Statement/.lake/build/lib/lean:$copy_lib"

statement quoted_name Verifier/Layout.lean \
  's/^def stackOffsets /def «log2Ceil» (value : Nat) : Nat := LeanVM.bitLength value\
&/'
check quoted_name 1 'reach `LeanVM.Protocol.Verifier.log2Ceil`' \
  same "$work/quoted_name/Statement/.lake/build/lib/lean:$copy_lib"

statement where_name Verifier/Layout.lean 's/^def stackOffsets /def _root_.LeanVM.Protocol.Verifier : Unit := ()\
where log2Ceil (value : Nat) : Nat := LeanVM.bitLength value\
&/'
check where_name 1 'reach `LeanVM.Protocol.Verifier.log2Ceil`' \
  same "$work/where_name/Statement/.lake/build/lib/lean:$copy_lib"

# A wrapper after `stackOffsets` that a local `macro_rules` puts in place of the uses after it, `busLayout`'s.
statement statement_wrapper Verifier/Layout.lean 's/^  (placed\.1, log2Ceil placed\.2)$/&\
\
def stackedOffsets (sizes : List Nat) : List Nat × Nat :=\
  if sizes.length = 5 then ((stackOffsets sizes).1, (stackOffsets sizes).2 + 1) else stackOffsets sizes\
\
local macro_rules | `(stackOffsets $s) => `(stackedOffsets $s)/'
check statement_wrapper 1 '`LeanVM.Protocol.Verifier.stackedOffsets` names the statement'"'"'s `stackOffsets`' \
  same "$work/statement_wrapper/Statement/.lake/build/lib/lean:$copy_lib"
grep -qF '`LeanVM.Protocol.Verifier.busLayout` does not name' "$work/statement_wrapper.out"

copy clean_copy
check clean_copy 0 'kernel declarations' same "$statement_lib:$work/clean_copy/lib"

copy order 's/decide (i ≤ j)/decide (i < j)/'
check order 1 '`StackOffsetsX64.StackOffsetsSpec.stackOffsets` differs' same "$statement_lib:$work/order/lib"

copy blank_line 's/^  (placed\.1, log2Ceil placed\.2)$/\
  (placed.1, log2Ceil placed.2 + if sizes == [1] then 1 else 0)/'
check blank_line 1 '`StackOffsetsX64.StackOffsetsSpec.stackOffsets` differs' \
  same "$statement_lib:$work/blank_line/lib"

copy column_zero 's/^def log2Ceil .*$/&\
+ 1/'
check column_zero 1 '`StackOffsetsX64.StackOffsetsSpec.log2Ceil` differs' same "$statement_lib:$work/column_zero/lib"

copy definition_commented 's/^def bitLength .*$/\/-\
&\
-\/\
def bitLength (n : Nat) : Nat := if n = 999 then 0 else if n = 0 then 0 else Nat.log2 n + 1/'
check definition_commented 1 '`StackOffsetsX64.StackOffsetsSpec.bitLength` differs' \
  same "$statement_lib:$work/definition_commented/lib"

copy lone_cr "s/^  (placed\\.1, log2Ceil placed\\.2)\$/-- $(printf '\r')  (placed.1, log2Ceil placed.2) \\/-\\
  (placed.1, log2Ceil placed.2 + if sizes.length = 5 then 1 else 0)\\
-- -\\//"
check lone_cr 1 '`StackOffsetsX64.StackOffsetsSpec.stackOffsets` differs' same "$statement_lib:$work/lone_cr/lib"

last='^  (placed\.1, log2Ceil placed\.2)$'
string='(placed.1, log2Ceil placed.2 + (s!"{"--"}").length * 0'
# A command that the text scan would read as part of `log2Ceil`'s, which declares the binder predicate's macro.
copy absorbed 's/^def log2Ceil .*$/&\
binder_predicate x " >>> " y:term => `($x > $y)/'
check absorbed 1 'the copy'"'"'s module declares' same "$statement_lib:$work/absorbed/lib"

statement interpolated Verifier/Layout.lean "s/$last/  $string)/"
copy interpolated "s/$last/  $string + if sizes.length = 5 then 1 else 0)/"
check interpolated 1 '`StackOffsetsX64.StackOffsetsSpec.stackOffsets` differs' \
  same "$work/interpolated/Statement/.lake/build/lib/lean:$work/interpolated/lib"

# An end theorem whose `SortedReturned` names `stackOffsets` in namespace `StackOffsetsX64.BodySorted`, after the
# lines PRELUDE: none; a `StackOffsetsX64.stackOffsets`; a wrapper named under the copy's `stackOffsets` that an
# `export` puts in its place; and a wrapper that a local `macro_rules` puts in its place.
ends() {
  local name=$1 prelude=$2 local=${3:-} source="$work/$1/src/SpecCopyEnds.lean"
  mkdir -p "$work/$name/src" "$work/$name/lib"
  {
    echo 'import StackOffsetsX64.StackOffsetsSpec'
    printf '%s\n' "$prelude"
    echo 'namespace StackOffsetsX64.BodySorted'
    echo 'open StackOffsetsSpec'
    printf '%s\n' "$local"
    echo 'def SortedReturned (sizes : List Nat) : Prop := (stackOffsets sizes).2 = 2'
    echo 'theorem stackOffsetsReturnsUnderSortContracts (sizes : List Nat) (h : SortedReturned sizes) :'
    echo '    SortedReturned sizes := h'
    echo 'end StackOffsetsX64.BodySorted'
  } > "$source"
  LEAN_PATH="$copy_lib" "$lean" --root="$work/$name/src" "$source" -o "$work/$name/lib/SpecCopyEnds.olean"
}
refers() {
  check "$1" "$2" "$3" refers "$work/$1/lib:$copy_lib" SpecCopyEnds \
    StackOffsetsX64.BodySorted.stackOffsetsReturnsUnderSortContracts
}
wrapper='(sizes : List Nat) : List Nat × Nat := ((StackOffsetsX64.StackOffsetsSpec.stackOffsets sizes).1, 2)'
ends ends_clean ''
refers ends_clean 0 'refer to the copy'
ends ends_shadow 'def StackOffsetsX64.stackOffsets (sizes : List Nat) : List Nat × Nat := (sizes, 2)'
refers ends_shadow 1 'reach `StackOffsetsX64.stackOffsets`'
ends ends_alias "def StackOffsetsX64.StackOffsetsSpec.stackOffsets.stackOffsets $wrapper
namespace StackOffsetsX64
export StackOffsetsSpec.stackOffsets (stackOffsets)
end StackOffsetsX64"
refers ends_alias 1 'declared outside `StackOffsetsX64.StackOffsetsSpec`'
grep -qF 'does not name the copy' "$work/ends_alias.out"
ends ends_macro "def StackOffsetsX64.layoutOf $wrapper" 'local macro_rules | `(stackOffsets $s) => `(layoutOf $s)'
refers ends_macro 1 '`StackOffsetsX64.BodySorted.SortedReturned` does not name the copy'"'"'s `stackOffsets`'
