/-
  LeanVM.Guest.CoreMode.Fn.pcs_queries.FamDefs

  The check of the own residual family of `pcs_queries`' loop: under a tie other than the first's, `0 < e(xi)`.
-/

module

public import LeanVM.Guest.CoreMode.Defs
public import LeanVM.Guest.CoreMode.HeapCSig
public import LeanVM.Guest.B1.Pcs.QueriesT
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.pcs_queries__L_loop0

/-!
# The loop's tie family

A path tied other than as the level's first has a path before it, so the loop's counter `xi` is not `1`. `tieFam` takes
that fact: the residual `0 < e(xi)` under a condition that the tie's dispatch is in an arm `c`, `0 < c < capE`.
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_queries

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.B1.Pcs

@[expose] public section

/-- **Under a dispatch arm `0 < c < capE` of the tie, `0 < e(xi)`.** -/
noncomputable def tieFam (_fn : Fn) : CRes → Bool
  | .under g (.lt (.num 0) (.val v)) => Nat.beq v (valf% «pcs_queries» «_loop0» "xi") && g.any fun
      | .arm t c => Nat.beq t (pqSlot + 1) && Nat.blt 0 c && Nat.blt c capE
      | _ => false
  | _ => false

end

end LeanVM.Guest.CoreMode.Own.pcs_queries
