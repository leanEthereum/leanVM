/-
  LeanVM.Guest.CoreMode.Fn.pcs_queries.FamDefs

  The checks of `pcs_queries`' own residual families: the loop's tie and the count's bounds.
-/

module

public import LeanVM.Guest.CoreMode.Defs
public import LeanVM.Guest.CoreMode.HeapCSig
public import LeanVM.Guest.B1.Pcs.QueriesT
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.pcs_queries__L_loop0

/-!
# The loop's tie family and the count family

A path tied other than as the level's first has a path before it, so the loop's counter `xi` is not `1`. `tieFam` takes
that fact: the residual `0 < e(xi)` under a condition that the tie's dispatch is in an arm `c`, `0 < c < capE`.

`countFam` takes `e(n_last) < e(n_g) < e(n_last·g^countOff)`, in the function and in its loops, and the last query's
bound `e(n_last) < b`, `countCap - 1 ≤ b`, which gives the exponent of a callee's run bound `n_last·g`.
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

/-- The offset of the upper bound's cell, `n_last·g^countOff`. -/
def countOff : ℕ := 2

/-- A level's queries are fewer than `countCap`. -/
def countCap : ℕ := 512

/-- `e(nl) < e(ng)`, `e(ng) < e(nl·g^countOff)`, or `e(nl) < b` for a constant `countCap - 1 ≤ b < capE`. -/
noncomputable def countRes (ng nl : ℕ) : CRes → Bool
  | .lt (.val a) (.val b) => Nat.beq a nl && Nat.beq b ng
  | .lt (.val a) (.mono c) => Nat.beq a ng && c.eqK ⟨[(nl, 1)], countOff⟩
  | .lt (.val a) (.num b) => Nat.beq a nl && Nat.ble (countCap - 1) b && Nat.blt b capE
  | _ => false

/-- **The count's bounds**, bare or under any conditions, of the count's value `ng` and the last query's `nl`. -/
noncomputable def countFam (ng nl : ℕ) : CRes → Bool
  | .under _ r => countRes ng nl r
  | r => countRes ng nl r

end

end LeanVM.Guest.CoreMode.Own.pcs_queries
