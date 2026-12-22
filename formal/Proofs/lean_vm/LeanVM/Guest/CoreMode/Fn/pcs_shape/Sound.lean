/-
  LeanVM.Guest.CoreMode.Fn.pcs_shape.Sound

  The rows families, sound (`CoreMode/FnReg.lean`): at every honest instance of a function that reads the leanPCS
  shape record, its listed count values are at one row of the tables.
-/

module

public import LeanVM.Guest.CoreMode.Fn.pcs_shape.Fam
public import LeanVM.Guest.CoreMode.Fn.pcs_shape.ShapeDefs
public import LeanVM.Guest.EndExecCoreFn
import LeanVM.Guest.CoreMode.Fn.pcs_shape.RowFns

namespace LeanVM.Guest.CoreMode.Own.pcs_shape

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.EndExec

public section

/-- **`pcs_shape`'s meaning**, the family's base (`B1.Pcs.pcs_shape_sound`). -/
theorem shapeSound : ShapeSound := fun _ hi _ _ _ h ↦ (B1.Pcs.pcs_shape_sound hi h).2

/-- **The families** (`rowFams_ok`). -/
theorem fams_ok : ∀ c ∈ fams, OwnOk c := rowFams_ok shapeSound

end

end LeanVM.Guest.CoreMode.Own.pcs_shape
