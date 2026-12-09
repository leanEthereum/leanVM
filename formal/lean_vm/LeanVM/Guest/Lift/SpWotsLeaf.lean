/-
  LeanVM.Guest.Lift.SpWotsLeaf

  `sp_wots`'s body is a leaf body that loads nothing: atoms, branches and arms, placing nothing,
  no load, by the kernel over the core data.
-/

module

public import LeanVM.Guest.Memory.LiftPure
import LeanVM.Guest.Lift.LeafOkR
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.sp_wots

namespace LeanVM.Guest.Lift

open LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- An atom that is not a load. -/
def noLoad : Atom → Bool
  | .load .. => false
  | _ => true

/-- `atomUnplaced a && noLoad a` in one dispatch. -/
private noncomputable def noLoadK : Atom → Bool
  | .load .. => false
  | .frameAddr .. => false
  | .hint (.alloc ..) => false
  | .hint (.allocDyn ..) => false
  | _ => true

private theorem noLoadK_eq (a : Atom) : noLoadK a = (atomUnplaced a && noLoad a) := by
  cases a
  case hint h => cases h <;> rfl
  all_goals rfl

set_option maxRecDepth 100000 in
/-- **`sp_wots`'s body is a leaf loading nothing.** -/
theorem spWots_leafOk : Stmt.leafOkList noLoad (fn% «sp_wots»).body = true := by
  rw [← leafOkListT_eq noLoadK_eq]
  decide +kernel

end
end LeanVM.Guest.Lift
