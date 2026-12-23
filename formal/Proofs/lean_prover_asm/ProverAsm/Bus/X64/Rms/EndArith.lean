module

public import ProverAsm.Bus.X64.Products.Closure.KitFacts
import Common.FieldLaws

/-!
# `round_message_scalar`'s window: the arithmetic of a block's end

At a block's end `SplitEq::sum` multiplies the block's four sums by the block's high factor
`hi[block]` and adds them to the run's sums (`add4(acc, mul_scalar(sum, hi))`); at a run's end the
run's sums are added to the totals. The atoms (`RB`): the high factor (`h`, loaded from region
`hR`), the block's sums (`s k`), the run's sums before (`t k`), the totals before (`u k`) and the
four products (`p k = h · s k`). Each is a scalar (`Arith.lane` is `0`).
-/

namespace ProverAsm.Bus.X64.Rms

open LeanVM.Parameters ProverAsm.Bus.X64.Products.Closure

@[expose] public section

/-- An atom of a block's end. -/
inductive RB where
  | h
  | s (k : Nat)
  | t (k : Nat)
  | u (k : Nat)
  | p (k : Nat)
  deriving DecidableEq, Repr

/-- An atom's value: the high factor `h`, the block's sums `S`, the run's `T`, the totals `U`. -/
def endVal (h : E) (S T U : Nat → E) : RB → E
  | .h => h
  | .s k => S k
  | .t k => T k
  | .u k => U k
  | .p k => h * S k

/-- The arithmetic of a block's end, the high factor's limb `m` at `8 m` of region `hR`. -/
def endArith (hR : Nat) (h : E) (S T U : Nat → E) : Arith RB where
  val a _ := endVal h S T U a
  ops a := match a with
    | .p k => if k < 4 then some ([.h], [.s k]) else none
    | _ => none
  load r off := if r = hR ∧ off < 24 ∧ off % 8 = 0 then some (.h, off / 8, 0) else none
  lane _ _ := 0

theorem endArith_ok (hR : Nat) (h : E) (S T U : Nat → E) : (endArith hR h S T U).Ok := by
  intro P X Y hP i
  cases P with
  | p k =>
    simp only [endArith] at hP
    split at hP
    · simp only [Option.some.injEq, Prod.mk.injEq] at hP
      obtain ⟨rfl, rfl⟩ := hP
      simp [Arith.sum, endArith, endVal, add_zero]
    · cases hP
  | _ => cases hP

/-- A block's end's arithmetic past `hi[block]`'s load: no load. -/
def endArithN (h : E) (S T U : Nat → E) : Arith RB := { endArith 5 h S T U with load := fun _ _ => none }

theorem endArithN_ok (h : E) (S T U : Nat → E) : (endArithN h S T U).Ok := endArith_ok 5 h S T U

/-- The checks' arithmetic: every atom zero (they read only the products' operands and the loads). -/
def RX : Arith RB := endArith 5 0 (fun _ => 0) (fun _ => 0) (fun _ => 0)

/-- The checks' arithmetic past the load. -/
def RXN : Arith RB := endArithN 0 (fun _ => 0) (fun _ => 0) (fun _ => 0)

end

end ProverAsm.Bus.X64.Rms
