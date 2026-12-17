/-
  LeanVM.Guest.B1.Place.ArmFree4

  Group 4 of the arms' callees (from `70 * 4`, `armGrp`): exact for free or `armExactS`, and free of witness hints or
  `level_queries`, by the kernel, in one evaluation.
-/

module

public import LeanVM.Guest.B1.Place.ArmExactDef
public import LeanVM.Guest.B1.Place.ArmMuteDef
import LeanVM.Guest.B1.Place.ArmK

namespace LeanVM.Guest.B1.Arm

open LeanVM.Core

@[expose] public section

/-- Group 4's two checks in one kernel evaluation, which shares each function's callees' check (`idxdCallees`). -/
theorem armFree4 : armGrpOk exLocR exRootS 4 = true ∧ armGrpOk nwLocR lqRootS 4 = true :=
  armFree_kc (by decide +kernel)

theorem armFreeE4 : armGrpOk exLoc exRootS 4 = true := armGrpOk_of exLocR_eq (fun h ↦ h) armFree4.1

theorem armFreeM4 : armGrpOk nwLoc lqRootS 4 = true := armGrpOk_of nwLocR_eq (fun h ↦ h) armFree4.2

end
end LeanVM.Guest.B1.Arm
