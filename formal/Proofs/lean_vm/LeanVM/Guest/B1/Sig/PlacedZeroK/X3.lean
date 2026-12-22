/-
  LeanVM.Guest.B1.Sig.PlacedZeroK.X3

  `main_loop3`'s placed-write analysis and check over its chunks `15` to `19`, by the kernel.
-/

module

public import LeanVM.Guest.B1.Sig.PlacedZeroDefs

namespace LeanVM.Guest.B1.Sig.PlacedZero

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

theorem x_pass_15 : anL noPins [] (xS1 15) (xCs.getD 15 []) = (some (xS1 16), none) := by
  decide +kernel

theorem x_chk_15 : (chkP noPins noPins [] (xT 15) (xNF 15) [] (xCs.getD 15 [])).2 = some (xT 16, xNF 16) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 15) (xNF 15) [] (xCs.getD 15 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

theorem x_pass_16 : anL noPins [] (xS1 16) (xCs.getD 16 []) = (some (xS1 17), none) := by
  decide +kernel

theorem x_chk_16 : (chkP noPins noPins [] (xT 16) (xNF 16) [] (xCs.getD 16 [])).2 = some (xT 17, xNF 17) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 16) (xNF 16) [] (xCs.getD 16 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

theorem x_pass_17 : anL noPins [] (xS1 17) (xCs.getD 17 []) = (some (xS1 18), none) := by
  decide +kernel

theorem x_chk_17 : (chkP noPins noPins [] (xT 17) (xNF 17) [] (xCs.getD 17 [])).2 = some (xT 18, xNF 18) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 17) (xNF 17) [] (xCs.getD 17 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

theorem x_pass_18 : anL noPins [] (xS1 18) (xCs.getD 18 []) = (some (xS1 19), none) := by
  decide +kernel

theorem x_chk_18 : (chkP noPins noPins [] (xT 18) (xNF 18) [] (xCs.getD 18 [])).2 = some (xT 19, xNF 19) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 18) (xNF 18) [] (xCs.getD 18 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

theorem x_pass_19 : anL noPins [] (xS1 19) (xCs.getD 19 []) = (some (xS1 20), none) := by
  decide +kernel

theorem x_chk_19 : (chkP noPins noPins [] (xT 19) (xNF 19) [] (xCs.getD 19 [])).2 = some (xT 20, xNF 20) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 19) (xNF 19) [] (xCs.getD 19 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

end

end LeanVM.Guest.B1.Sig.PlacedZero
