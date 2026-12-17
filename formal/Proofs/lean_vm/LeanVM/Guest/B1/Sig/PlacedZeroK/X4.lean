/-
  LeanVM.Guest.B1.Sig.PlacedZeroK.X4

  `main_loop2`'s placed-write analysis and check over its chunks `20` to `24`, by the kernel.
-/

module

public import LeanVM.Guest.B1.Sig.PlacedZeroDefs

namespace LeanVM.Guest.B1.Sig.PlacedZero

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

theorem x_pass_20 : anL noPins [] (xS1 20) (xCs.getD 20 []) = (some (xS1 21), none) := by
  decide +kernel

theorem x_chk_20 : (chkP noPins noPins [] (xT 20) (xNF 20) [] (xCs.getD 20 [])).2 = some (xT 21, xNF 21) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 20) (xNF 20) [] (xCs.getD 20 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

theorem x_pass_21 : anL noPins [] (xS1 21) (xCs.getD 21 []) = (some (xS1 22), none) := by
  decide +kernel

theorem x_chk_21 : (chkP noPins noPins [] (xT 21) (xNF 21) [] (xCs.getD 21 [])).2 = some (xT 22, xNF 22) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 21) (xNF 21) [] (xCs.getD 21 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

theorem x_pass_22 : anL noPins [] (xS1 22) (xCs.getD 22 []) = (some (xS1 23), none) := by
  decide +kernel

theorem x_chk_22 : (chkP noPins noPins [] (xT 22) (xNF 22) [] (xCs.getD 22 [])).2 = some (xT 23, xNF 23) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 22) (xNF 22) [] (xCs.getD 22 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

theorem x_pass_23 : anL noPins [] (xS1 23) (xCs.getD 23 []) = (some (xS1 24), none) := by
  decide +kernel

theorem x_chk_23 : (chkP noPins noPins [] (xT 23) (xNF 23) [] (xCs.getD 23 [])).2 = some (xT 24, xNF 24) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 23) (xNF 23) [] (xCs.getD 23 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

theorem x_pass_24 : anL noPins [] (xS1 24) (xCs.getD 24 []) = (some (xS1 25), none) := by
  decide +kernel

theorem x_chk_24 : (chkP noPins noPins [] (xT 24) (xNF 24) [] (xCs.getD 24 [])).2 = some (xT 25, xNF 25) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT 24) (xNF 24) [] (xCs.getD 24 [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

end

end LeanVM.Guest.B1.Sig.PlacedZero
