/-
  LeanVM.Guest.B1.Place.ArmFree5

  Group 5 of the arms' callees (from `350` on, `armGrp`): exact for free or `armExactS`, and free of witness hints or
  `level_queries`, by the kernel, in one evaluation.
-/

module

public import LeanVM.Guest.B1.Place.ArmExactDef
public import LeanVM.Guest.B1.Place.ArmMuteDef

namespace LeanVM.Guest.B1.Arm

open LeanVM.Core

@[expose] public section

/-- Group 5's two checks in one kernel evaluation, which shares each function's callees' check (`idxdCallees`). -/
theorem armFree5 : armGrpOk exLocR exRootS 5 true = true ∧ armGrpOk nwLocR lqRootS 5 true = true := by
  decide +kernel

theorem armFreeE5 : armGrpOk exLoc exRootS 5 true = true := armGrpOk_of exLocR_eq (fun h ↦ h) armFree5.1

theorem armFreeM5 : armGrpOk nwLoc lqRootS 5 true = true := armGrpOk_of nwLocR_eq (fun h ↦ h) armFree5.2

end
end LeanVM.Guest.B1.Arm
