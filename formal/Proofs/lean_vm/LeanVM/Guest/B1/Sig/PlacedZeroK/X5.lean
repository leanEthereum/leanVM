/-
  LeanVM.Guest.B1.Sig.PlacedZeroK.X5

  `main_loop2`'s placed-write analysis and check over its chunks `25` to `29`, by the kernel.
-/

module

public import LeanVM.Guest.B1.Sig.PlacedZeroDefs

namespace LeanVM.Guest.B1.Sig.PlacedZero

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

theorem x_pass_25 : anL noPins [] (xS1 25) (xCs.getD 25 []) = (some (xS1 26), none) := by
  decide +kernel

theorem x_chk_25 : (chkP noPins noPins [] (xT 25) (xNF 25) [] (xCs.getD 25 [])).2 = some (xT 26, xNF 26) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 25) (xNF 25) [] (xCs.getD 25 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

theorem x_pass_26 : anL noPins [] (xS1 26) (xCs.getD 26 []) = (some (xS1 27), none) := by
  decide +kernel

theorem x_chk_26 : (chkP noPins noPins [] (xT 26) (xNF 26) [] (xCs.getD 26 [])).2 = some (xT 27, xNF 27) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 26) (xNF 26) [] (xCs.getD 26 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

theorem x_pass_27 : anL noPins [] (xS1 27) (xCs.getD 27 []) = (some (xS1 28), none) := by
  decide +kernel

theorem x_chk_27 : (chkP noPins noPins [] (xT 27) (xNF 27) [] (xCs.getD 27 [])).2 = some (xT 28, xNF 28) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 27) (xNF 27) [] (xCs.getD 27 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

theorem x_pass_28 : anL noPins [] (xS1 28) (xCs.getD 28 []) = (some (xS1 29), none) := by
  decide +kernel

theorem x_chk_28 : (chkP noPins noPins [] (xT 28) (xNF 28) [] (xCs.getD 28 [])).2 = some (xT 29, xNF 29) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 28) (xNF 28) [] (xCs.getD 28 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

theorem x_pass_29 : anL noPins [] (xS1 29) (xCs.getD 29 []) = (some (xS1 30), none) := by
  decide +kernel

theorem x_chk_29 : (chkP noPins noPins [] (xT 29) (xNF 29) [] (xCs.getD 29 [])).2 = some (xT 30, xNF 30) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 29) (xNF 29) [] (xCs.getD 29 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

end

end LeanVM.Guest.B1.Sig.PlacedZero
