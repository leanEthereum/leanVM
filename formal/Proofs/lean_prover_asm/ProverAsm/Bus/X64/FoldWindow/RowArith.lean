module

public import ProverAsm.Bus.X64.Products.Closure.KitFacts
import Common.FieldLaws

/-!
# `fold_scalar`'s window: the arithmetic of a row's fold

Row `p` folded by `r`: child `c` is `v[c] + (v[c] + v[4 + c]) · r`, `v` the row's eight scalars
(`LayerState.foldRow`). The atoms (`RA`): the row's low half (`lo c`, `v[c]`), its high half (`hi c`,
`v[4 + c]`), the challenge (`ch`) and the four products (`prd c`). Each is a scalar (`Arith.lane` is
`0`). The row's scalars are loaded from region 12 (`lo` at `24 c`, `hi` at `96 + 24 c`), the
challenge from region 11.
-/

namespace ProverAsm.Bus.X64.FoldWindow

open LeanVM.Parameters ProverAsm.Bus.X64.Products.Closure

@[expose] public section

/-- An atom of a row's fold. -/
inductive RA where
  | lo (c : Nat)
  | hi (c : Nat)
  | ch
  | prd (c : Nat)
  deriving DecidableEq, Repr

/-- An atom's value: the row's eight scalars `x`, the challenge `r`. -/
def rowVal (x : Nat → E) (r : E) : RA → E
  | .lo c => x c
  | .hi c => x (4 + c)
  | .ch => r
  | .prd c => (x c + x (4 + c)) * r

/-- An 8-byte load's atom: the row's scalar `o / 24` (region 12), the challenge (region 11). -/
def rowLoad (rg off : Nat) : Option (RA × Nat × Nat) :=
  if rg = 12 ∧ off < 192 ∧ off % 8 = 0 then
    some (if off / 24 < 4 then .lo (off / 24) else .hi (off / 24 - 4), off % 24 / 8, 0)
  else if rg = 11 ∧ off < 24 ∧ off % 8 = 0 then some (.ch, off / 8, 0)
  else none

/-- The arithmetic of a row's fold. -/
def rowArith (x : Nat → E) (r : E) : Arith RA where
  val a _ := rowVal x r a
  ops a := match a with
    | .prd c => if c < 4 then some ([.lo c, .hi c], [.ch]) else none
    | _ => none
  load := rowLoad
  lane _ _ := 0

theorem rowArith_ok (x : Nat → E) (r : E) : (rowArith x r).Ok := by
  intro P X Y hP i
  cases P with
  | prd c =>
    simp only [rowArith] at hP
    split at hP
    · simp only [Option.some.injEq, Prod.mk.injEq] at hP
      obtain ⟨rfl, rfl⟩ := hP
      simp [Arith.sum, rowArith, rowVal, add_zero]
    · cases hP
  | _ => cases hP

/-- The checks' arithmetic: every atom zero (they read only the products' operands and the loads). -/
def RX : Arith RA := rowArith (fun _ => 0) 0

/-- The products. -/
def prds : List RA := [.prd 0, .prd 1, .prd 2, .prd 3]

end

end ProverAsm.Bus.X64.FoldWindow
