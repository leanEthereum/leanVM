module

public import Elf.X64.Sym.Cfg.Cut

/-!
# Pointer bumps by a stride in a loop cut (`affEq`)

A loop cut's register is `ptr 0 200 + v * 24`; the leaf after one iteration has bumped it by the
stride, `(ptr 0 200 + v * 24) + 24`, and the cut's template under `σ : v := v + 1` is
`ptr 0 200 + (v + 1) * 24`. They are the same value, and `regOk` (through `affEq`) accepts the edge;
different strides, bases or variables are refused.
-/

namespace NativeRustcX64.Sym.Cfg.Test.Affine

/-- `x + y` at width 64. -/
abbrev add (x y : Sym) : Sym := .bin .add .W64 x y

/-- `x * y` at width 64. -/
abbrev mul (x y : Sym) : Sym := .bin .mul .W64 x y

def A : Cut := { i := 0, rs := [(1, 512)], regs := [], words := [] }

/-- The template: RAX is the base plus 24 times the counter (variable 40). -/
def tmpl : Sym := add (.ptr 0 200) (mul (.var 40) (.lit 24))

def B : Cut := { i := 1, rs := [(1, 512)], regs := [(.rax, tmpl)], words := [] }

/-- The edge: the counter is the leaf's variable 40, plus one. -/
def σ : List (Nat × Sym) := [(40, add (.var 40) (.lit 1))]

/-- The leaf, RAX bumped by the stride 24. -/
def leaf : SState := init [512] [(.rax, add (add (.ptr 0 200) (mul (.var 40) (.lit 24))) (.lit 24))]

/-- The values are not syntactically equal, but have the same affine form. -/
example : tsub σ [] A B tmpl = some (add (.ptr 0 200) (mul (add (.var 40) (.lit 1)) (.lit 24))) := by
  decide +kernel

example : affEq (add (add (.ptr 0 200) (mul (.var 40) (.lit 24))) (.lit 24))
    (add (.ptr 0 200) (mul (add (.var 40) (.lit 1)) (.lit 24))) = true := by
  decide +kernel

example : regOk σ [] A B leaf (.rax, tmpl) = true := by decide +kernel

/-- A different stride, a different counter, a different base, or no bump: refused. -/
example : regOk σ [] A B (init [512] [(.rax, add (add (.ptr 0 200) (mul (.var 40) (.lit 24))) (.lit 16))])
    (.rax, tmpl) = false := by decide +kernel

example : regOk σ [] A B (init [512] [(.rax, add (add (.ptr 0 200) (mul (.var 41) (.lit 24))) (.lit 24))])
    (.rax, tmpl) = false := by decide +kernel

example : regOk σ [] A B (init [512] [(.rax, add (add (.ptr 0 208) (mul (.var 40) (.lit 24))) (.lit 24))])
    (.rax, tmpl) = false := by decide +kernel

example : regOk σ [] A B (init [512] [(.rax, add (.ptr 0 200) (mul (.var 40) (.lit 24)))])
    (.rax, tmpl) = false := by decide +kernel

/-- Subtraction, a multiplication by a literal on the left, and wrap-around: `x - (y - z)` and
`x - y + z`, `3 * (x + 5)` and `3 * x + 15`, and `x + 2^64` and `x`. -/
example : affEq (.bin .sub .W64 (.var 1) (.bin .sub .W64 (.var 2) (.var 3)))
    (add (.bin .sub .W64 (.var 1) (.var 2)) (.var 3)) = true := by decide +kernel

example : affEq (mul (.lit 3) (add (.var 1) (.lit 5))) (add (mul (.var 1) (.lit 3)) (.lit 15)) = true := by
  decide +kernel

example : affEq (add (.var 1) (.lit 18446744073709551616)) (.var 1) = true := by decide +kernel

/-- The product of two variables is an atom; two such products are equal only if the same. -/
example : affEq (mul (.var 1) (.var 2)) (mul (.var 1) (.var 2)) = true := by decide +kernel

example : affEq (mul (.var 1) (.var 2)) (mul (.var 2) (.var 1)) = false := by decide +kernel

/-- The terms of other widths and of other operations are atoms. -/
example : affEq (.bin .add .W32 (.var 1) (.lit 1)) (.bin .add .W32 (.lit 1) (.var 1)) = false := by
  decide +kernel

/-- info: 'NativeRustcX64.Sym.affEq_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affEq_eval

/-- info: 'NativeRustcX64.Sym.Cfg.regOk_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms regOk_eval

end NativeRustcX64.Sym.Cfg.Test.Affine
