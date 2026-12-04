/-
  Guest.Functions.Place.ArmOkA

  `armExactOk` and `armMuteOk` of `open_stacked`'s arms 0 to 5, by the kernel, an arm's two in one evaluation
  of its body and callees.
-/

module

public import Guest.Functions.Place.ArmExactDef
public import Guest.Functions.Place.ArmMuteDef

namespace LeanVM.Guest.Functions.Arm

open LeanVM.Guest.Core LeanVM.Guest.Functions.Whir

@[expose] public section

theorem armOk0 :
    armExactOk (openStackedName 0) idx% «open_stacked__L0» = true ∧
      armMuteOk (openStackedName 0) idx% «open_stacked__L0» = true := by
  rw [← armExactOkR_eq, ← armMuteOkR_eq]
  decide +kernel

theorem armOk1 :
    armExactOk (openStackedName 1) idx% «open_stacked__L1» = true ∧
      armMuteOk (openStackedName 1) idx% «open_stacked__L1» = true := by
  rw [← armExactOkR_eq, ← armMuteOkR_eq]
  decide +kernel

theorem armOk2 :
    armExactOk (openStackedName 2) idx% «open_stacked__L2» = true ∧
      armMuteOk (openStackedName 2) idx% «open_stacked__L2» = true := by
  rw [← armExactOkR_eq, ← armMuteOkR_eq]
  decide +kernel

theorem armOk3 :
    armExactOk (openStackedName 3) idx% «open_stacked__L3» = true ∧
      armMuteOk (openStackedName 3) idx% «open_stacked__L3» = true := by
  rw [← armExactOkR_eq, ← armMuteOkR_eq]
  decide +kernel

theorem armOk4 :
    armExactOk (openStackedName 4) idx% «open_stacked__L4» = true ∧
      armMuteOk (openStackedName 4) idx% «open_stacked__L4» = true := by
  rw [← armExactOkR_eq, ← armMuteOkR_eq]
  decide +kernel

theorem armOk5 :
    armExactOk (openStackedName 5) idx% «open_stacked__L5» = true ∧
      armMuteOk (openStackedName 5) idx% «open_stacked__L5» = true := by
  rw [← armExactOkR_eq, ← armMuteOkR_eq]
  decide +kernel

end
end LeanVM.Guest.Functions.Arm
