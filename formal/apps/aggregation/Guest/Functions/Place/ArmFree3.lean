/-
  Guest.Functions.Place.ArmFree3

  Group 3 of the arms' callees (from `70 * 3`, `armGrp`): exact for free or `armExactS`, and free of witness hints or
  `level_queries`, by the kernel, in one evaluation.
-/

module

public import Guest.Functions.Place.ArmExactDef
public import Guest.Functions.Place.ArmMuteDef
import Guest.Functions.Place.ArmK

namespace LeanVM.Guest.Functions.Arm

@[expose] public section

/-- Group 3's two checks in one kernel evaluation, which shares each function's callees' check (`idxdCallees`). -/
theorem armFree3 : armGrpOk exLocR exRootS 3 = true ∧ armGrpOk nwLocR lqRootS 3 = true :=
  armFree_kc (by decide +kernel)

theorem armFreeE3 : armGrpOk exLoc exRootS 3 = true := armGrpOk_of exLocR_eq (fun h ↦ h) armFree3.1

theorem armFreeM3 : armGrpOk nwLoc lqRootS 3 = true := armGrpOk_of nwLocR_eq (fun h ↦ h) armFree3.2

end
end LeanVM.Guest.Functions.Arm
