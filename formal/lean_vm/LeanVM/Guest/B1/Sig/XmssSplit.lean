/-
  LeanVM.Guest.B1.Sig.XmssSplit

  `main_loop2`'s body around the leanXMSS check: `l2Pre`, the check `xSeg`, then `l2Post`.
-/

module

public import LeanVM.Guest.B1.Sig.XmssLinks

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- `main_loop2`'s statements before the check. -/
noncomputable def l2Pre : List Stmt := Fn.«main_loop2».core.body.take xLo

/-- `main_loop2`'s statements after the check. -/
noncomputable def l2Post : List Stmt := Fn.«main_loop2».core.body.drop (xLo + xLen)

/-- **`main_loop2`'s body**: the check `xSeg` between `l2Pre` and `l2Post`. -/
theorem loop2_split : (Fn.«main_loop2».core).body = l2Pre ++ (xSeg ++ l2Post) := by
  have e : xSeg ++ l2Post = Fn.«main_loop2».core.body.drop xLo := by
    rw [xSeg, l2Post, ← List.drop_drop]
    exact List.take_append_drop _ _
  rw [e, l2Pre]
  exact (List.take_append_drop _ _).symm

end
end LeanVM.Guest.B1.Sig
