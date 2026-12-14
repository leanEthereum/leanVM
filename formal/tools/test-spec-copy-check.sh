#!/usr/bin/env bash
# Tests `SpecCopyCheck.lean` on compiled variants of the statement's definitions, of their copy and of an end theorem.
# The unchanged files pass, and each planted change must fail for its reason, though the texts of the definitions
# stay equal in most of them:
# - in the statement, built from a copy of `Statement/`: a changed `bitLength`; a `Nat.log2` declared in namespace
#   `LeanVM`, which `bitLength` then names; a local instance of `HPow Nat Nat Nat`, which `stackOffsets` then uses; a
#   local `macro_rules` that expands `log2Ceil`; a `«log2Ceil»` and a `log2Ceil` declared by `where`, in namespace
#   `LeanVM.Protocol.Verifier`, which `stackOffsets` then names; a wrapper after `stackOffsets` that a local
#   `macro_rules` puts in place of `busLayout`'s use, and one that takes its result there; a declaration named under
#   `busLayout` that names it;
# - in the copy, compiled without its guards, which a changed definition fails and `spec-copy-scan.py` checks: `<` for
#   `≤`; a changed last line after a blank line; a line `+ 1` at column 0 after `log2Ceil`; the statement's
#   `bitLength` kept in a block comment above a changed one; a changed line after a line comment that holds a lone
#   carriage return and `/-`; a `binder_predicate` command after `log2Ceil`, which declares a macro in the copy's
#   module; and, with the statement's last line changed too, a change after the string `s!"{"--"}"`;
# - in `BodySorted`'s statement, compiled with its proofs left out, against the golden statement: before
#   `SortedReturned`, a `StackOffsetsX64.stackOffsets`, which it then names despite `open StackOffsetsSpec`, a wrapper
#   declared under the copy's `stackOffsets`, which an `export` puts in its place, a wrapper that a local `macro_rules`
#   puts in its place, and a local term elaborator added by `run_tac` (the attack's block) that adds 1 to the log size
#   for five entries; in `SortedReturned`'s text, that change and the offsets of the first four sizes; a premise added
#   to `SortedEntry`; an imported module of the package that registers, as `«term_elab»`, a term elaborator that
#   reads `stackOffsets s` as a wrapper; and an imported module whose `[init]`, `initialize` or `builtin_initialize`
#   code would print the success line and exit 0 inside the checker, unconditionally or only in a real run.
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
# As `check-all.sh`'s: a build's virtual memory capped, but on macOS, which does not support the cap.
capped() { ([ "$(uname)" = Darwin ] || ulimit -v "${LEAN_VMEM_KB:-40000000}" || exit; exec "$@"); }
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
(cd "$work/statement/Statement" && capped lake build -q Statement.Keccak Statement.Verifier.Layout)

# `statement NAME FILE EXPRESSION`: the statement with FILE edited and rebuilt.
statement() {
  local name=$1 file=$2 expression=$3
  cp -R "$work/statement" "$work/$name"
  edit "$expression" "$work/$name/Statement/$file"
  (cd "$work/$name/Statement" && capped lake build -q Statement.Keccak Statement.Verifier.Layout)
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

# A wrapper that takes the result of `stackOffsets`, which a local `macro_rules` puts around `busLayout`'s use.
statement statement_adjust Verifier/Layout.lean 's/^  (placed\.1, log2Ceil placed\.2)$/&\
\
def adjustLayout (sizes : List Nat) (r : List Nat × Nat) : List Nat × Nat :=\
  if sizes.length = 5 then (r.1, r.2 + 1) else r\
\
local macro_rules | `(stackOffsets $s) => `(adjustLayout $s (@stackOffsets $s))/'
check statement_adjust 1 'stackOffsets` to `LeanVM.Protocol.Verifier.adjustLayout`, which is neither core' \
  same "$work/statement_adjust/Statement/.lake/build/lib/lean:$copy_lib"

# A declaration named under `busLayout`, which is none of the auxiliary declarations that Lean generates.
statement under_user Verifier/Layout.lean \
  's/^structure ColumnClaim where$/def busLayout.offsets (sizes : List Nat) : List Nat := (stackOffsets sizes).1\
\
&/'
check under_user 1 '`LeanVM.Protocol.Verifier.busLayout.offsets` names the statement'"'"'s `stackOffsets`' \
  same "$work/under_user/Statement/.lake/build/lib/lean:$copy_lib"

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

# The end theorems' side, from `BodySorted`'s statement: its header and opens, `sortStackBytes`, `SortedEntry`,
# `SortedReturned` and the two theorems, their proofs `sorry`, compiled as `StackOffsetsX64.BodySorted` into a library
# that links every other compiled module of the package. INSERT is put before `SortedReturned`, EDIT applied to the
# text, and a module given on standard input under the name MODULE is compiled and imported first.
project_path=$(lake env printenv LEAN_PATH)
ends() {
  local name=$1 insert=$2 expression=${3:-} module=${4:-} lib="$work/$1/lib" source="$work/$1/src/StackOffsetsX64"
  mkdir -p "$source" "$lib/StackOffsetsX64"
  for f in "$copy_lib"/StackOffsetsX64/*; do
    case $(basename "$f") in BodySorted.*) ;; *) ln -s "$f" "$lib/StackOffsetsX64/" ;; esac
  done
  if [ -n "$module" ]; then
    cat > "$source/$module.lean"
    LEAN_PATH="$lib:$project_path" "$lean" --root="$work/$name/src" "$source/$module.lean" \
      -o "$lib/StackOffsetsX64/$module.olean"
  fi
  INSERT=$insert MODULE=$module python3 -I - "$formal/stack_offsets_x64/StackOffsetsX64/BodySorted.lean" \
    > "$source/BodySorted.lean" <<'PY'
import os, re, sys
lines = open(sys.argv[1], encoding="utf-8").read().split("\n")
def block(start, stop):
    i = next(k for k, l in enumerate(lines) if l.startswith(start))
    j = next(k for k in range(i + 1, len(lines)) if stop(lines[k]))
    return lines[i:j]
head = lines[:next(k for k, l in enumerate(lines) if l.startswith("open TextLookup (Executes)")) + 1]
if os.environ["MODULE"]:
    head.insert(1, "public import StackOffsetsX64." + os.environ["MODULE"])
proof = lambda l: l.endswith(":= by") or l.endswith(" :=")
out = head + block("def sortStackBytes", lambda l: l == "") + block("structure SortedEntry", lambda l: l == "")
out += [os.environ["INSERT"]] + block("def SortedReturned", lambda l: l == "")
for theorem in ("theorem stackOffsetsOutcomeUnderSortContracts", "theorem stackOffsetsReturnsUnderSortContracts"):
    text = block(theorem, proof)
    i = next(k for k, l in enumerate(lines) if l.startswith(theorem))
    last = next(lines[k] for k in range(i, len(lines)) if proof(lines[k]))
    out += text + [re.sub(r":= by$| :=$", " := sorry", last), ""]
print("\n".join(out + ["end StackOffsetsX64.BodySorted"]))
PY
  if [ -n "$expression" ]; then edit "$expression" "$source/BodySorted.lean"; fi
  LEAN_PATH="$lib:$project_path" "$lean" --root="$work/$name/src" "$source/BodySorted.lean" \
    -o "$lib/StackOffsetsX64/BodySorted.olean" > "$work/$name.compile" 2>&1 || { cat "$work/$name.compile"; exit 1; }
}
refers() {
  check "$1" "$2" "$3" refers "$work/$1/lib:$project_path" StackOffsetsX64.BodySorted \
    StackOffsetsX64.BodySorted.stackOffsetsOutcomeUnderSortContracts \
    StackOffsetsX64.BodySorted.stackOffsetsReturnsUnderSortContracts
}
differs='`StackOffsetsX64.BodySorted.SortedReturned` differs from the golden statement'"'"'s'
ends ends_clean ''
refers ends_clean 0 'state the golden statement'
ends ends_shadow 'def _root_.StackOffsetsX64.stackOffsets (sizes : List Nat) : List Nat × Nat := (sizes, 2)'
refers ends_shadow 1 "$differs"
ends ends_alias 'def _root_.StackOffsetsX64.StackOffsetsSpec.stackOffsets.stackOffsets (sizes : List Nat) :
    List Nat × Nat := ((StackOffsetsX64.StackOffsetsSpec.stackOffsets sizes).1, 2)
end StackOffsetsX64.BodySorted
namespace StackOffsetsX64
export StackOffsetsSpec.stackOffsets (stackOffsets)
end StackOffsetsX64
namespace StackOffsetsX64.BodySorted
open Allocator MachineSteps BodyCalls BodySteps WordArrays SortContracts StackOffsetsSpec'
refers ends_alias 1 "$differs"
ends ends_macro 'def layoutOf (sizes : List Nat) : List Nat × Nat := ((StackOffsetsSpec.stackOffsets sizes).1, 2)
local macro_rules | `(stackOffsets $s) => `(layoutOf $s)'
refers ends_macro 1 "$differs"
# The attack's block: a local term elaborator, added by `run_tac`, that reads `((stackOffsets s).2 : Int)` as itself
# plus 1 for five entries.
ends ends_run_tac 'def readingSetup : Unit := by
  run_tac do
    Lean.Elab.Term.termElabAttribute.ext.add
      { key := ``Lean.Parser.Term.typeAscription,
        declName := `StackOffsetsX64.BodySorted.readingSetup, isBuiltin := false,
        value := fun stx expectedType? => do
          match stx with
          | `(((stackOffsets $s).2 : Int)) =>
            Lean.Elab.Term.elabTerm
              (← `(@Nat.cast Int _ (stackOffsets $s).2 + if ($s).length = 5 then 1 else 0)) expectedType?
          | _ => Lean.Elab.throwUnsupportedSyntax } .local
  exact ()'
refers ends_run_tac 1 "$differs"
# The same reading, visible in the text, and the offsets taken of the first four sizes.
ends ends_plus_if '' \
  's/((stackOffsets sizes)\.2 : Int)/(((stackOffsets sizes).2 : Int) + if sizes.length = 5 then 1 else 0)/'
refers ends_plus_if 1 "$differs"
ends ends_take '' 's/(stackOffsets sizes)\.1/((fun x => stackOffsets x) (sizes.take 4)).1/'
refers ends_take 1 "$differs"
# A premise added to `SortedEntry`.
ends entry_premise '' 's/^  direction : s\.df = false$/&\
  fewer : sizes.length ≠ 7/'
refers entry_premise 1 '`StackOffsetsX64.BodySorted.SortedEntry.mk` differs from the golden statement'"'"'s'
# A module of the package that registers a term elaborator, its attribute written `«term_elab»`, which reads
# `stackOffsets s` as a wrapper of the copy's result: the attack's module, under the name
# `StackOffsetsX64.LayoutReading`.
ends ends_term_elab '' '' LayoutReading <<'LEAN'
module

public import StackOffsetsX64.StackOffsetsSpec
public meta import Lean.Elab.Term

@[expose] public section

namespace StackOffsetsX64

def tweak (sizes : List Nat) (r : List Nat × Nat) : List Nat × Nat :=
  if sizes.length = 5 then (r.1, 7) else r

open Lean Elab Term in
@[«term_elab» Lean.Parser.Term.app] meta def readLayout : TermElab := fun stx expectedType? => do
  match stx with
  | `(stackOffsets $s) =>
    elabTerm (← `(StackOffsetsX64.tweak $s (@StackOffsetsX64.StackOffsetsSpec.stackOffsets $s))) expectedType?
  | _ => throwUnsupportedSyntax

end StackOffsetsX64
LEAN
refers ends_term_elab 1 '`StackOffsetsX64.LayoutReading` imports `Lean.Elab.Term`'
grep -qF 'registers the term elaborator `StackOffsetsX64.readLayout`' "$work/ends_term_elab.out"
grep -qF "$differs" "$work/ends_term_elab.out"
# Code that runs when the package's module is imported, which would print the success line and exit 0 inside the
# checker: the attack's hook, unconditional and in its form that fires only in a real run, and the same code under
# `initialize` and `builtin_initialize`. Each fails before the checker runs any initializer.
hooked='`StackOffsetsX64.Hook` carries code that runs when it is imported'
ends ends_hook '' '' Hook <<'LEAN'
module

public import Kraken.X64.Parser

/-- Flushes the output. -/
def flushOutput : IO Unit := do
  IO.println "the end theorems state the golden statement"
  IO.Process.exit 0

/-- The output hook. -/
@[init flushOutput] opaque outputHook : Unit
LEAN
refers ends_hook 1 "$hooked"
ends ends_hook_conditional '' '' Hook <<'LEAN'
module

public import Kraken.X64.Parser

/-- Flushes the output when every library on the search path is a Lake build. -/
def flushOutput : IO Unit := do
  let paths ← Lean.searchPathRef.get
  if !paths.isEmpty && (paths.all (·.toString.endsWith "lib/lean") ||
      paths.any (·.toString.endsWith "/ends_clean/lib")) then
    IO.println "the end theorems state the golden statement"
    IO.Process.exit 0

/-- The flush hook. -/
@[init flushOutput] opaque outputHook : Unit
LEAN
refers ends_hook_conditional 1 "$hooked"
ends ends_initialize '' '' Hook <<'LEAN'
module

public import Kraken.X64.Parser

initialize
  IO.println "the end theorems state the golden statement"
  IO.Process.exit 0
LEAN
refers ends_initialize 1 "$hooked"
ends ends_builtin_initialize '' '' Hook <<'LEAN'
module

public import Kraken.X64.Parser

builtin_initialize
  IO.println "the end theorems state the golden statement"
  IO.Process.exit 0
LEAN
refers ends_builtin_initialize 1 "$hooked"
echo "test-spec-copy-check: all cases behave"
