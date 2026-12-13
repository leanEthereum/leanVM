/-
  Guest.Functions.Place.ArmFree1

  Group 1 of the arms' callees (from `70 * 1`, `armGrp`): exact for free or `armExactS`, and free of witness hints or
  `level_queries`, by the kernel, in one evaluation.
-/

module

public import Guest.Functions.Place.ArmExactDef
public import Guest.Functions.Place.ArmMuteDef
import Guest.Functions.Place.ArmK

namespace LeanVM.Guest.Functions.Arm

@[expose] public section

/-- Group 1's two checks in one kernel evaluation, which shares each function's callees' check (`idxdCallees`). -/
theorem armFree1 : armGrpOk exLocR exRootS 1 = true ∧ armGrpOk nwLocR lqRootS 1 = true :=
  armFree_kc (by decide +kernel)

theorem armFreeE1 : armGrpOk exLoc exRootS 1 = true := armGrpOk_of exLocR_eq (fun h ↦ h) armFree1.1

theorem armFreeM1 : armGrpOk nwLoc lqRootS 1 = true := armGrpOk_of nwLocR_eq (fun h ↦ h) armFree1.2

end
end LeanVM.Guest.Functions.Arm
