/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.Sound

  The rows families, sound (`CoreMode/FnReg.lean`): at every honest instance of a function that
  reads the leanPCS shape record, its listed count values are at one row of the tables. And the
  semantic obligations and families of the functions with a passed stream.
-/

module

public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.Fam
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.Data
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.ShapeDefs
public import LeanVM.Guest.EndExecCoreFn
import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.RowFns
import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.StreamSem
import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.StreamLk

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_shape

open LeanVM.Guest LeanVM.Core LeanVM.Guest.EndExec

public section

/-- **`lean_pcs_shape`'s meaning**, the family's base (`B1.LeanPcs.lean_pcs_shape_sound`). -/
theorem shapeSound : ShapeSound := fun _ hi _ _ _ h ↦ (B1.LeanPcs.lean_pcs_shape_sound hi h).2

/-- **The families** (`rowFams_ok`). -/
theorem fams_ok : ∀ c ∈ fams, OwnOk c := rowFams_ok shapeSound

/-- **The levels' semantic contracts' obligations** (`streamSem_ok`). -/
theorem semFns_ok : ∀ c ∈ semFns, SemFnOk c := streamSem_ok shapeSound

/-- **The passed stream's families** (`streamLk_ok`). -/
theorem lkFams_ok : ∀ c ∈ lkFams, LkFnOk c := streamLk_ok shapeSound

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_shape
