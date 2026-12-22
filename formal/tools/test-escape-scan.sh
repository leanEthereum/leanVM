#!/usr/bin/env bash
# Tests `escape-scan.py` on small files: each file below but the clean ones holds a proof escape in a
# layout that a search of the lines alone, or a lexer unlike Lean's, does not see.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git -C "$work" init -q

case_() { at "$1.lean" "$2"; }
# `at PATH EXPECTED`: the file at PATH in the work tree, for `ALLOWED`, which names files by their path.
at() {
  local name=$1 expected=$2 actual=0
  mkdir -p "$(dirname "$work/$name")"
  cat > "$work/$name"
  python3 -I "$here/escape-scan.py" "$work/$name" > "$work/$name.out" 2>&1 || actual=$?
  if [ "$actual" != "$expected" ]; then
    cat "$work/$name.out"
    printf '%s: expected exit %s, got %s\n' "$name" "$expected" "$actual" >&2
    exit 1
  fi
}

case_ clean 0 <<'LEAN'
/-- sorry in a docstring -/
-- sorry in a line comment
/- sorry /- nested -/ axiom -/
theorem t : True := trivial
@[csimp] theorem u : @f = @g := rfl
LEAN
case_ plain 1 <<'LEAN'
theorem x : False := by native_decide
LEAN
# The kernel-skipping words are searched in the raw text, comments and strings included: no lexer
# of Lean's tokens can be fooled into hiding them.
case_ comment_native 1 <<'LEAN'
-- native_decide
theorem t : True := trivial
LEAN
case_ user_token 1 <<'LEAN'
macro "go--" c:command : command => `($c)
go-- set_option debug.skipKernelTC true in theorem bad : False := by native_decide
LEAN
case_ doc_token 1 <<'LEAN'
macro "run" "/-!" c:command : command => `($c)
run /-! set_option debug.skipKernelTC true in theorem bad : False := by native_decide
LEAN
case_ interpolated 1 <<'LEAN'
def a : String := s!"{ "\"" }"
def b : String := "/-"
set_option debug.skipKernelTC true in
theorem bad : False := by native_decide
def c : String := "-/"
LEAN
case_ bang_char 1 <<'LEAN'
def a : Bool := !'"'=='x'
def b : String := "/-"
theorem bad : False := by native_decide
def c : String := "-/"
LEAN
case_ bang_raw 1 <<'LEAN'
def a : Bool := !r"\"=="x"
def b : String := "/-"
theorem bad : False := by native_decide
def c : String := "-/"
LEAN
case_ attribute_bracket 1 <<'LEAN'
@[deprecated "use g [see the docs]" (since := "2026-01-01"), extern "evil_c_symbol"]
def f (x : Nat) : Nat := x
LEAN
case_ attribute_command 1 <<'LEAN'
attribute
  [extern "c"] r
LEAN
case_ bv_check 1 <<'LEAN'
theorem x (a : BitVec 8) : a = a := by bv_check "x.lrat"
LEAN
case_ decide_native_config 1 <<'LEAN'
theorem y : 1 = 1 := by decide (config := { native := true })
LEAN
case_ option_from_pieces 1 <<'LEAN'
run_cmd liftCoreM <| withOptions (·.setBool (.mkStr2 "debug" ("skipKernel" ++ "TC")) true) <| pure ()
LEAN
# `/-/- x -/` is one comment in Lean: the escape after it is code.
case_ nested_opener 1 <<'LEAN'
/-/- x -/
theorem x : False := by native_decide
LEAN
case_ nested_opener_options 1 <<'LEAN'
/-/- x -/
set_option debug.skipKernelTC true in
theorem x : False := trivial
LEAN
case_ nested_opener_closed 0 <<'LEAN'
/-/- x -/
theorem z : True := trivial
/- -/
LEAN
# `/--/` opens a doc comment that its own `-/` closes later.
case_ doc_opener 0 <<'LEAN'
/--/ sorry -/
theorem z : True := trivial
LEAN
# A `«»` name may hold `/-`, `-/` and `--`.
case_ guillemet_block 1 <<'LEAN'
def «/-» : Nat := 1
theorem x : False := by native_decide
def «-/» : Nat := 2
LEAN
case_ guillemet_line 1 <<'LEAN'
def «a--» : Nat := sorry
LEAN
case_ multiline_attribute 1 <<'LEAN'
@[noinline,
  extern "c"] def q := 1
LEAN
case_ bv_decide 1 <<'LEAN'
theorem x (a : BitVec 8) : a = a := by bv_decide
LEAN
case_ digit_glue 1 <<'LEAN'
def x := 1unsafe def y : Nat := 2
LEAN
# An option spelled from pieces: `addDecl` under it skips the kernel, and no search finds the option.
case_ pieces 1 <<'LEAN'
import Lean
open Lean Elab Command Meta
elab "prove_false" : command => do
  let key := Name.mkStr (Name.mkSimple ("deb" ++ "ug")) ("skip" ++ "Kern" ++ "elTC")
  liftCoreM <| withOptions (fun o => o.set key true) <|
    addDecl (.thmDecl { name := `oops, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })
prove_false
theorem anything (p : Prop) : p := oops.elim
LEAN
# Text built at run time, parsed and elaborated as a command.
case_ parsed_text 1 <<'LEAN'
import Lean
open Lean Elab Command
elab "go" : command => do
  let src := "set_option deb" ++ "ug.skipK" ++ "ernelTC true in theorem oops : False := " ++ "True.intro"
  match Parser.runParserCategory (← getEnv) `command src with
  | .ok stx => elabCommand stx
  | .error e => throwError e
LEAN
# Each restricted word alone, so that a word dropped from `RESTRICTED` fails its case.
for word in addDecl addAndCompile addPreDefinitions withOptions modifyEnv setEnv elabCommand runParserCategory \
    evalTactic run_cmd run_elab run_meta evalExpr evalConst modifyScope setBool setOption \
    Lean.addDecl 'Lean.Elab.Command.elabCommand'; do
  case_ "restricted_${word##*.}" 1 <<LEAN
def f := $word
LEAN
done
# A restricted word as the start of a longer name, without `run_cmd`.
case_ restricted_prefix 1 <<'LEAN'
open Lean Elab Command in
elab "go" : command => elabCommandTopLevel (← `(theorem x : True := trivial))
LEAN
# A restricted word is allowed in the file `ALLOWED` names for it, at that path only, and no other word.
at formal/Proofs/lean_vm/LeanVM/KernelRfl.lean 0 <<'LEAN'
def f := withOptions (Elab.async.set · false)
LEAN
at formal/Proofs/lean_vm/LeanVM/Other/LeanVM/KernelRfl.lean 1 <<'LEAN'
def f := withOptions (Elab.async.set · false)
LEAN
at formal/Proofs/lean_vm/LeanVM/KernelRfl.lean 1 <<'LEAN'
def f := addDecl
LEAN
# `heavy_decide` is the only route to `native_decide` in `lean_prover_asm`: its file may name it, no other file of the
# package may, a model's or the tactic's test, and its file no other restricted word.
at formal/Proofs/lean_prover_asm/ProverAsm/Heavy.lean 0 <<'LEAN'
elab "heavy_decide" : tactic => do
  if proverAsm.kernelChecks.get (← getOptions) then
    evalTactic (← `(tactic| decide +kernel))
  else
    evalTactic (← `(tactic| native_decide))
LEAN
at formal/Proofs/lean_prover_asm/ProverAsm/Model/Keccak/Check.lean 1 <<'LEAN'
theorem t : (List.range 3).sum = 3 := by native_decide
LEAN
at formal/Proofs/lean_prover_asm/ProverAsm/HeavyTest.lean 1 <<'LEAN'
theorem t : (List.range 3).sum = 3 := by native_decide
LEAN
at formal/Proofs/lean_prover_asm/ProverAsm/Heavy.lean 1 <<'LEAN'
def f := addDecl
LEAN
# A pinned word: its reviewed number of uses in the file's code passes, one more is a hit, and a mention in a comment
# is not a use.
leaves=formal/Proofs/lean_prover_asm/ProverX64V3Clmul/Trace/Append/Leaves.lean
at "$leaves" 0 < "$here/../../$leaves"
{ cat "$here/../../$leaves"; printf '%s\n' '-- addDecl' '/-- addDecl -/' 'def g := 1'; } | at "$leaves" 0
{ cat "$here/../../$leaves"; echo 'def f := addDecl'; } | at "$leaves" 1
grep -qF 'beyond its 4 reviewed occurrences' "$work/$leaves.out"
# A lone carriage return: Lean ends the line comment only at the newline, so `sorry` is code, while a reader with
# universal newlines ends it at the return and reads `/-` as an opener that hides `sorry`.
printf 'theorem t : 1 = 2 := by\n-- \r/-\n  sorry\n-- -/\n' | case_ lone_cr 1
grep -qF 'U+000D' "$work/lone_cr.lean.out"
# A byte that is not valid UTF-8 is a hit on its line, not a crash.
printf 'theorem t : True := trivial\n-- \377\n' | case_ bad_utf8 1
grep -qF 'bad_utf8.lean:2: not valid UTF-8' "$work/bad_utf8.lean.out"
if grep -q "^Traceback" "$work/bad_utf8.lean.out"; then exit 1; fi
echo "escape-scan: all cases behave"
