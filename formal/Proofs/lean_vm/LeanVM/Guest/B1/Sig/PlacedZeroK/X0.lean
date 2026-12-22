/-
  LeanVM.Guest.B1.Sig.PlacedZeroK.X0

  `main_loop3`'s placed-write analysis and check over its chunks `0` to `4`, by the kernel.
-/

module

public import LeanVM.Guest.B1.Sig.PlacedZeroDefs

namespace LeanVM.Guest.B1.Sig.PlacedZero

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

theorem x_pass_0 : anL noPins [] (xS1 0) (xCs.getD 0 []) = (some (xS1 1), none) := by
  decide +kernel

theorem x_chk_0 : (chkP noPins noPins [] (xT 0) (xNF 0) [] (xCs.getD 0 [])).2 = some (xT 1, xNF 1) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 0) (xNF 0) [] (xCs.getD 0 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

theorem x_pass_1 : anL noPins [] (xS1 1) (xCs.getD 1 []) = (some (xS1 2), none) := by
  decide +kernel

theorem x_chk_1 : (chkP noPins noPins [] (xT 1) (xNF 1) [] (xCs.getD 1 [])).2 = some (xT 2, xNF 2) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 1) (xNF 1) [] (xCs.getD 1 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

theorem x_pass_2 : anL noPins [] (xS1 2) (xCs.getD 2 []) = (some (xS1 3), none) := by
  decide +kernel

theorem x_chk_2 : (chkP noPins noPins [] (xT 2) (xNF 2) [] (xCs.getD 2 [])).2 = some (xT 3, xNF 3) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 2) (xNF 2) [] (xCs.getD 2 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

theorem x_pass_3 : anL noPins [] (xS1 3) (xCs.getD 3 []) = (some (xS1 4), none) := by
  decide +kernel

theorem x_chk_3 : (chkP noPins noPins [] (xT 3) (xNF 3) [] (xCs.getD 3 [])).2 = some (xT 4, xNF 4) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 3) (xNF 3) [] (xCs.getD 3 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

theorem x_pass_4 : anL noPins [] (xS1 4) (xCs.getD 4 []) = (some (xS1 5), none) := by
  decide +kernel

theorem x_chk_4 : (chkP noPins noPins [] (xT 4) (xNF 4) [] (xCs.getD 4 [])).2 = some (xT 5, xNF 5) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 4) (xNF 4) [] (xCs.getD 4 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

end

end LeanVM.Guest.B1.Sig.PlacedZero
