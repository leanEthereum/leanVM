/-
  LeanVM.Guest.B1.Sig.XmssFrame

  The values `verify_lean_xmss`'s statements name: the pointer and those it defines.
-/

module

public import LeanVM.Guest.B1.Sig.XmssLinks
public import LeanVM.Guest.B1.Sig.Frame
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2

/-!
# `verify_lean_xmss`'s values

The statements `xSeg` name the claim's pointer (`s3#3`) and the values from the claim's first hinted
cell to the counter's step, the ones they define (`x_frame`). The check runs a piece of
`xSeg` at a time (`xSP`, the link's pieces), each a kernel evaluation of its own.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-- A value `xSeg` may name: the pointer, or one from the claim's first hinted cell to the counter's
step. -/
def xValOkN (v : V) : Bool :=
  v.path.isEmpty && Nat.beq v.tag 0 &&
    (Nat.beq v.idx (val% «main_loop2» "s3#3") ||
      (Nat.ble (val% «main_loop2» "s3.i4:verify_lean_xmss.s0#0") v.idx && Nat.blt v.idx (val% «main_loop2» "s5#0")))

theorem x_frame0 : (Stmt.valsList (xSP 0)).all xValOkN = true := by decide +kernel
theorem x_frame1 : (Stmt.valsList (xSP 1)).all xValOkN = true := by decide +kernel
theorem x_frame2 : (Stmt.valsList (xSP 2)).all xValOkN = true := by decide +kernel
theorem x_frame3 : (Stmt.valsList (xSP 3)).all xValOkN = true := by decide +kernel
theorem x_frame4 : (Stmt.valsList (xSP 4)).all xValOkN = true := by decide +kernel
theorem x_frame5 : (Stmt.valsList (xSP 5)).all xValOkN = true := by decide +kernel
theorem x_frame6 : (Stmt.valsList (xSP 6)).all xValOkN = true := by decide +kernel
theorem x_frame7 : (Stmt.valsList (xSP 7)).all xValOkN = true := by decide +kernel
theorem x_frame8 : (Stmt.valsList (xSP 8)).all xValOkN = true := by decide +kernel
theorem x_frame9 : (Stmt.valsList (xSP 9)).all xValOkN = true := by decide +kernel
theorem x_frame10 : (Stmt.valsList (xSP 10)).all xValOkN = true := by decide +kernel
theorem x_frame11 : (Stmt.valsList (xSP 11)).all xValOkN = true := by decide +kernel
theorem x_frame12 : (Stmt.valsList (xSP 12)).all xValOkN = true := by decide +kernel
theorem x_frame13 : (Stmt.valsList (xSP 13)).all xValOkN = true := by decide +kernel
theorem x_frame14 : (Stmt.valsList (xSP 14)).all xValOkN = true := by decide +kernel
theorem x_frame15 : (Stmt.valsList (xSP 15)).all xValOkN = true := by decide +kernel
theorem x_frame16 : (Stmt.valsList (xSP 16)).all xValOkN = true := by decide +kernel
theorem x_frame17 : (Stmt.valsList (xSP 17)).all xValOkN = true := by decide +kernel
theorem x_frame18 : (Stmt.valsList (xSP 18)).all xValOkN = true := by decide +kernel
theorem x_frame19 : (Stmt.valsList (xSP 19)).all xValOkN = true := by decide +kernel
theorem x_frame20 : (Stmt.valsList (xSP 20)).all xValOkN = true := by decide +kernel
theorem x_frame21 : (Stmt.valsList (xSP 21)).all xValOkN = true := by decide +kernel
theorem x_frame22 : (Stmt.valsList (xSP 22)).all xValOkN = true := by decide +kernel
theorem x_frame23 : (Stmt.valsList (xSP 23)).all xValOkN = true := by decide +kernel
theorem x_frame24 : (Stmt.valsList (xSP 24)).all xValOkN = true := by decide +kernel
theorem x_frame25 : (Stmt.valsList (xSP 25)).all xValOkN = true := by decide +kernel
theorem x_frame26 : (Stmt.valsList (xSP 26)).all xValOkN = true := by decide +kernel

theorem valsList_flatten : ∀ L : List (List Stmt), Stmt.valsList L.flatten = L.flatMap Stmt.valsList
  | [] => rfl
  | l :: L => by rw [List.flatten_cons, valsList_append, valsList_flatten L, List.flatMap_cons]

/-- **The values of `xSeg`**: the pointer, and those it defines. -/
theorem x_frame : ∀ v ∈ Stmt.valsList xSeg, xValOkN v = true := by
  have hp : ∀ i < 27, (Stmt.valsList (xSP i)).all xValOkN = true := by
    intro i hi
    interval_cases i
    exacts [x_frame0, x_frame1, x_frame2, x_frame3, x_frame4, x_frame5, x_frame6, x_frame7, x_frame8, x_frame9, x_frame10, x_frame11, x_frame12, x_frame13, x_frame14, x_frame15, x_frame16, x_frame17, x_frame18, x_frame19, x_frame20, x_frame21, x_frame22, x_frame23, x_frame24, x_frame25, x_frame26]
  intro v hv
  rw [← flatten_cutAt xCuts xSeg, valsList_flatten, List.mem_flatMap] at hv
  obtain ⟨p, hp', hv⟩ := hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'
  have hi' : i < 27 := by rw [length_cutAt] at hi; exact hi
  have hv' : v ∈ Stmt.valsList (xSP i) := by
    rw [xSP, List.getD_eq_getElem _ _ hi]
    exact hv
  exact List.all_eq_true.mp (hp i hi') v hv'

end
end LeanVM.Guest.B1.Sig
