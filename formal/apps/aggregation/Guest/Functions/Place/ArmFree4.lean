/-
  Guest.Functions.Place.ArmFree4

  Group 4 of the arms' callees (from `70 * 4`, `armGrp`): exact for free or `armExactS`, and free of witness hints or
  `level_queries`, by the kernel, in one evaluation.
-/

module

public import Guest.Functions.Place.ArmExactDef
public import Guest.Functions.Place.ArmMuteDef
import Guest.Functions.Place.ArmK

namespace LeanVM.Guest.Functions.Arm

@[expose] public section

/-- Group 4's two checks in one kernel evaluation, which shares each function's callees' check (`idxdCallees`). -/
theorem armFree4 : armGrpOk exLocR exRootS 4 = true ∧ armGrpOk nwLocR lqRootS 4 = true :=
  armFree_kc (by decide +kernel)

theorem armFreeE4 : armGrpOk exLoc exRootS 4 = true := armGrpOk_of exLocR_eq (fun h ↦ h) armFree4.1

theorem armFreeM4 : armGrpOk nwLoc lqRootS 4 = true := armGrpOk_of nwLocR_eq (fun h ↦ h) armFree4.2

end
end LeanVM.Guest.Functions.Arm
