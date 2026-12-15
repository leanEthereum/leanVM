#!/usr/bin/env bash
# Tests `fast-scan.py` on small files: each file below but the clean one holds something that is not a
# proved fast form, in a layout that a search of the lines alone does not see. `wrapped` puts a case's
# lines inside the file's one namespace, so that only the planted item fails; a case's last argument,
# when given, is text its output must hold.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

check() {
  local name=$1 expected=$2 grep_for=${3:-} actual=0
  python3 -I "$here/fast-scan.py" "$work/$name" > "$work/$name.out" 2>&1 || actual=$?
  if [ "$actual" != "$expected" ] || { [ -n "$grep_for" ] && ! grep -qF -- "$grep_for" "$work/$name.out"; }; then
    cat "$work/$name.out"
    printf '%s: expected exit %s%s, got %s\n' "$name" "$expected" "${grep_for:+ naming '$grep_for'}" "$actual" >&2
    exit 1
  fi
}
case_() {
  mkdir -p "$work/$1"
  cat > "$work/$1/A.lean"
  check "$@"
}
wrapped() {
  mkdir -p "$work/$1"
  { printf 'module\n\npublic import Statement.FieldK\n\nnamespace LeanVM.Fast.A\n\n'; cat; printf '\nend LeanVM.Fast.A\n'; } \
    > "$work/$1/A.lean"
  check "$@"
}

case_ clean 0 <<'LEAN'
/- A comment. -/
module

public import Statement.Keccak
/-! # Title -/
namespace LeanVM.Fast.A
open LeanVM.Parameters LeanVM.Semantics
@[expose] public section
variable {m : Type → Type} [Monad m]
/-- A docstring. -/
@[inline] def f (x : Nat) : Nat := x
@[csimp, expose]
theorem f_eq : @g = @f := rfl
private theorem h : ∀ n, n = n
  | 0 => rfl
  | n + 1 => rfl
def loop (i : Nat) : Nat :=
  if i = 0 then 0 else loop (i - 1)
termination_by i
decreasing_by omega
section With
end With
end
end LeanVM.Fast.A
LEAN
# The words are searched in comments too: no lexer can be fooled into hiding one.
wrapped comment_instance 1 <<'LEAN'
-- instance
LEAN
wrapped instance_ 1 <<'LEAN'
instance : Inhabited Nat := ⟨1⟩
LEAN
wrapped indented_instance 1 <<'LEAN'
def f : Nat := 1
  where
    instance : Inhabited Nat := ⟨1⟩
LEAN
wrapped notation_ 1 <<'LEAN'
notation "ℕ" => Nat
LEAN
wrapped macro_ 1 <<'LEAN'
macro "go--" c:command : command => `($c)
LEAN
wrapped set_option_ 1 <<'LEAN'
set_option maxRecDepth 100 in
theorem t : True := trivial
LEAN
wrapped attribute_ 1 <<'LEAN'
attribute [simp] f
LEAN
wrapped local_notation 1 <<'LEAN'
local notation "x" => 1
LEAN
wrapped abbrev_ 1 <<'LEAN'
abbrev A := Nat
LEAN
wrapped reducible_ 1 <<'LEAN'
@[reducible] def A := Nat
LEAN
wrapped other_attribute 1 <<'LEAN'
@[simp, instance] def A := Nat
LEAN
wrapped open_in 1 <<'LEAN'
open Nat in
def A := 1
LEAN
wrapped structure_ 1 <<'LEAN'
structure S where
  x : Nat
LEAN
wrapped run_cmd_ 1 <<'LEAN'
#eval 1
LEAN
# A char literal after `!` opens no string: the `instance` after it is code.
wrapped bang_char 1 <<'LEAN'
def a : Bool := !'"'=='x'
def b : String := "/-"
instance : Inhabited Nat := ⟨1⟩
def c : String := "-/"
LEAN
# A declaration's name is under the file's namespace `LeanVM.Fast.A`: one in another namespace captures
# a name the statement resolves later (`UInt64.ofNat` written inside `namespace LeanVM.Parameters`).
case_ name_capture 1 'the one namespace is `LeanVM.Fast.A`' <<'LEAN'
module
public import Statement.FieldK
namespace LeanVM.Parameters
@[expose] public section
def UInt64.ofNat (_ : Nat) : UInt64 := 0
end
end LeanVM.Parameters
LEAN
case_ name_capture_prefix 1 'the one namespace is `LeanVM.Fast.A`' <<'LEAN'
module
namespace LeanVM
def Nat.log2 (_ : Nat) : Nat := 0
end LeanVM
LEAN
case_ second_namespace 1 'the one namespace is `LeanVM.Fast.A`' <<'LEAN'
module
namespace LeanVM.Fast.A
end LeanVM.Fast.A
namespace LeanVM.Fast.A
def x : Nat := 0
end LeanVM.Fast.A
LEAN
case_ after_end 1 'a declaration outside `LeanVM.Fast.A`' <<'LEAN'
module
namespace LeanVM.Fast.A
end LeanVM.Fast.A
def x : Nat := 0
LEAN
case_ before_namespace 1 'a declaration outside `LeanVM.Fast.A`' <<'LEAN'
module
def x : Nat := 0
namespace LeanVM.Fast.A
end LeanVM.Fast.A
LEAN
case_ unclosed 1 'is not closed' <<'LEAN'
module
namespace LeanVM.Fast.A
def x : Nat := 0
LEAN
case_ end_mismatch 1 'closes no scope of that name' <<'LEAN'
module
namespace LeanVM.Fast.A
section S
end
end LeanVM.Fast.A
LEAN
wrapped root_name 1 '_root_' <<'LEAN'
def _root_.LeanVM.Protocol.Verifier.Nat.log2 (_ : Nat) : Nat := 0
LEAN
# Notation, on an indented line or after `open` or `variable`, rebinds what the statement writes.
wrapped indented_infix 1 'infixl:70' <<'LEAN'
def evilMul {α : Type} [Mul α] (a b : α) : α := a * a
theorem t0 : True := trivial
  infixl:70 (priority := high) " * " => evilMul
LEAN
wrapped open_then_infix 1 'open Nat infixl' <<'LEAN'
open Nat infixl:70 (priority := high) " * " => evilMul
LEAN
wrapped variable_then_prefix 1 'variable (n : Nat) prefix' <<'LEAN'
variable (n : Nat) prefix:max (priority := high) "-" => evilNeg
LEAN
wrapped open_then_def 1 '`def` not at the start of a line' <<'LEAN'
open Nat def Nat.log2 (_ : Nat) : Nat := 0
LEAN
wrapped def_then_namespace 1 '`namespace` not at the start of a line' <<'LEAN'
def x : Nat := 0 namespace LeanVM.Parameters def UInt64.ofNat (_ : Nat) : UInt64 := 0 end LeanVM.Parameters
LEAN
# Every attribute, on an indented line too.
for attr in coe 'export lean_evil' unification_hint match_pattern default_instance semireducible init; do
  wrapped "attr_${attr%% *}" 1 "@[$attr]" <<LEAN
theorem t0 : True := trivial
  @[$attr] def c (n : Nat) : Nat := n
LEAN
done
wrapped attr_multiline 1 'an attribute outside' <<'LEAN'
@[simp,
  default_instance] def c (n : Nat) : Nat := n
LEAN
# Every command, at any indentation.
for cmd in 'export Nat (succ)' 'unif_hint (n : Nat) where ⊢ n + 0 =?= n' 'universe u' 'mutual' \
    'example : True := trivial' 'declare_syntax_cat evil' '#eval IO.println "x"' 'builtin_initialize pure ()' \
    'add_decl_doc t0' 'include n' 'omit n' 'protected def p : Nat := 0' 'meta def q : Nat := 0' \
    'register_option evil : Bool := {}' 'open Nat' 'def z : Nat := 0' 'end' 'section'; do
  wrapped "cmd_${cmd%% *}" 1 "$cmd" <<LEAN
theorem t0 : True := trivial
  $cmd
LEAN
done
# `open ... in` split over lines.
wrapped open_split_in 1 'a line that starts with `in`' <<'LEAN'
open Classical
  in
theorem t : True := trivial
LEAN
wrapped open_hiding 1 'an `open` of more than names' <<'LEAN'
open Nat hiding succ
LEAN
wrapped variable_in 1 '`variable ... in`' <<'LEAN'
variable (n : Nat) in
theorem t : n = n := rfl
LEAN
# A lone carriage return: Lean ends the line comment only at the newline, so `example` is code, while a reader
# with universal newlines ends it at the return and reads `/-` as an opener that hides `example`.
printf -- '-- \r/-\nexample : True := trivial\n-- -/\n' | wrapped lone_cr 1 'U+000D'
# A byte that is not valid UTF-8 is a hit on its line, not a crash.
printf -- '-- \377\n' | wrapped bad_utf8 1 'A.lean:7: not valid UTF-8'
if grep -q "^Traceback" "$work/bad_utf8.out"; then cat "$work/bad_utf8.out"; exit 1; fi
echo "fast-scan: all cases behave"
