/-
  LeanVM.Guest.B1.Place.ArmFree2

  Group 2 of the arms' callees (from `70 * 2`, `armGrp`): exact for free or `armExactS`, and free of witness hints or
  `level_queries`, by the kernel, in one evaluation.
-/

module

public import LeanVM.Guest.B1.Place.ArmExactDef
public import LeanVM.Guest.B1.Place.ArmMuteDef
import LeanVM.Guest.B1.Place.ArmK

namespace LeanVM.Guest.B1.Arm

open LeanVM.Core

@[expose] public section

/-- Group 2's two checks in one kernel evaluation, which shares each function's callees' check (`idxdCallees`). -/
theorem armFree2 : armGrpOk exLocR exRootS 2 = true ∧ armGrpOk nwLocR lqRootS 2 = true :=
  armFree_kc (by decide +kernel)

theorem armFreeE2 : armGrpOk exLoc exRootS 2 = true := armGrpOk_of exLocR_eq (fun h ↦ h) armFree2.1

theorem armFreeM2 : armGrpOk nwLoc lqRootS 2 = true := armGrpOk_of nwLocR_eq (fun h ↦ h) armFree2.2

end
end LeanVM.Guest.B1.Arm
