/-
  LeanVM.Guest.B1.Place.ArmFree0

  Group 0 of the arms' callees (from `70 * 0`, `armGrp`): exact for free or `armExactS`, and free of witness hints or
  `level_queries`, by the kernel, in one evaluation.
-/

module

public import LeanVM.Guest.B1.Place.ArmExactDef
public import LeanVM.Guest.B1.Place.ArmMuteDef
import LeanVM.Guest.B1.Place.ArmK

namespace LeanVM.Guest.B1.Arm

open LeanVM.Core

@[expose] public section

/-- Group 0's two checks in one kernel evaluation, which shares each function's callees' check (`idxdCallees`). -/
theorem armFree0 : armGrpOk exLocR exRootS 0 = true ∧ armGrpOk nwLocR lqRootS 0 = true :=
  armFree_kc (by decide +kernel)

theorem armFreeE0 : armGrpOk exLoc exRootS 0 = true := armGrpOk_of exLocR_eq (fun h ↦ h) armFree0.1

theorem armFreeM0 : armGrpOk nwLoc lqRootS 0 = true := armGrpOk_of nwLocR_eq (fun h ↦ h) armFree0.2

end
end LeanVM.Guest.B1.Arm
