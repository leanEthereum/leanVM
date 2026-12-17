/-
  LeanVM.Guest.B1.Sig.PlacedZeroK.X2

  `main_loop2`'s placed-write analysis and check over its chunks `10` to `14`, by the kernel.
-/

module

public import LeanVM.Guest.B1.Sig.PlacedZeroDefs

namespace LeanVM.Guest.B1.Sig.PlacedZero

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

theorem x_pass_10 : anL noPins [] (xS1 10) (xCs.getD 10 []) = (some (xS1 11), none) := by
  decide +kernel

theorem x_chk_10 : (chkP noPins noPins [] (xT 10) (xNF 10) [] (xCs.getD 10 [])).2 = some (xT 11, xNF 11) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 10) (xNF 10) [] (xCs.getD 10 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

theorem x_pass_11 : anL noPins [] (xS1 11) (xCs.getD 11 []) = (some (xS1 12), none) := by
  decide +kernel

theorem x_chk_11 : (chkP noPins noPins [] (xT 11) (xNF 11) [] (xCs.getD 11 [])).2 = some (xT 12, xNF 12) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 11) (xNF 11) [] (xCs.getD 11 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

theorem x_pass_12 : anL noPins [] (xS1 12) (xCs.getD 12 []) = (some (xS1 13), none) := by
  decide +kernel

theorem x_chk_12 : (chkP noPins noPins [] (xT 12) (xNF 12) [] (xCs.getD 12 [])).2 = some (xT 13, xNF 13) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 12) (xNF 12) [] (xCs.getD 12 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

theorem x_pass_13 : anL noPins [] (xS1 13) (xCs.getD 13 []) = (some (xS1 14), none) := by
  decide +kernel

theorem x_chk_13 : (chkP noPins noPins [] (xT 13) (xNF 13) [] (xCs.getD 13 [])).2 = some (xT 14, xNF 14) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 13) (xNF 13) [] (xCs.getD 13 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

theorem x_pass_14 : anL noPins [] (xS1 14) (xCs.getD 14 []) = (some (xS1 15), none) := by
  decide +kernel

theorem x_chk_14 : (chkP noPins noPins [] (xT 14) (xNF 14) [] (xCs.getD 14 [])).2 = some (xT 15, xNF 15) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 14) (xNF 14) [] (xCs.getD 14 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

end

end LeanVM.Guest.B1.Sig.PlacedZero
