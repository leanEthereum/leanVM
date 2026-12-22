/-
  LeanVM.Guest.B1.Sig.PlacedZeroK.X1

  `main_loop3`'s placed-write analysis and check over its chunks `5` to `9`, by the kernel.
-/

module

public import LeanVM.Guest.B1.Sig.PlacedZeroDefs

namespace LeanVM.Guest.B1.Sig.PlacedZero

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

theorem x_pass_5 : anL noPins [] (xS1 5) (xCs.getD 5 []) = (some (xS1 6), none) := by
  decide +kernel

theorem x_chk_5 : (chkP noPins noPins [] (xT 5) (xNF 5) [] (xCs.getD 5 [])).2 = some (xT 6, xNF 6) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 5) (xNF 5) [] (xCs.getD 5 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

theorem x_pass_6 : anL noPins [] (xS1 6) (xCs.getD 6 []) = (some (xS1 7), none) := by
  decide +kernel

theorem x_chk_6 : (chkP noPins noPins [] (xT 6) (xNF 6) [] (xCs.getD 6 [])).2 = some (xT 7, xNF 7) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 6) (xNF 6) [] (xCs.getD 6 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

theorem x_pass_7 : anL noPins [] (xS1 7) (xCs.getD 7 []) = (some (xS1 8), none) := by
  decide +kernel

theorem x_chk_7 : (chkP noPins noPins [] (xT 7) (xNF 7) [] (xCs.getD 7 [])).2 = some (xT 8, xNF 8) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 7) (xNF 7) [] (xCs.getD 7 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

theorem x_pass_8 : anL noPins [] (xS1 8) (xCs.getD 8 []) = (some (xS1 9), none) := by
  decide +kernel

theorem x_chk_8 : (chkP noPins noPins [] (xT 8) (xNF 8) [] (xCs.getD 8 [])).2 = some (xT 9, xNF 9) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 8) (xNF 8) [] (xCs.getD 8 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

theorem x_pass_9 : anL noPins [] (xS1 9) (xCs.getD 9 []) = (some (xS1 10), none) := by
  decide +kernel

theorem x_chk_9 : (chkP noPins noPins [] (xT 9) (xNF 9) [] (xCs.getD 9 [])).2 = some (xT 10, xNF 10) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 9) (xNF 9) [] (xCs.getD 9 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

end

end LeanVM.Guest.B1.Sig.PlacedZero
