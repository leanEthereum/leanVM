/-
  LeanVM.Guest.B1.Place.ArmOkC

  `armExactOk` and `armMuteOk` of `open_stacked`'s arms 11 and 12, by the kernel, an arm's two in one evaluation
  of its body and callees.
-/

module

public import LeanVM.Guest.B1.Place.ArmExactDef
public import LeanVM.Guest.B1.Place.ArmMuteDef

namespace LeanVM.Guest.B1.Arm

open LeanVM.Core LeanVM.Guest.B1.Whir

@[expose] public section

theorem armOk11 :
    armExactOk (openStackedName 11) idx% «open_stacked__L11» = true ∧
      armMuteOk (openStackedName 11) idx% «open_stacked__L11» = true := by
  rw [← armExactOkR_eq, ← armMuteOkR_eq]
  decide +kernel

theorem armOk12 :
    armExactOk (openStackedName 12) idx% «open_stacked__L12» = true ∧
      armMuteOk (openStackedName 12) idx% «open_stacked__L12» = true := by
  rw [← armExactOkR_eq, ← armMuteOkR_eq]
  decide +kernel

end
end LeanVM.Guest.B1.Arm
