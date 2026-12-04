/-
  Guest.Functions.Place.ArmOkB

  `armExactOk` and `armMuteOk` of `open_stacked`'s arms 6 to 10, by the kernel, an arm's two in one evaluation
  of its body and callees.
-/

module

public import Guest.Functions.Place.ArmExactDef
public import Guest.Functions.Place.ArmMuteDef

namespace LeanVM.Guest.Functions.Arm

open LeanVM.Guest.Core LeanVM.Guest.Functions.Whir

@[expose] public section

theorem armOk6 :
    armExactOk (openStackedName 6) idx% «open_stacked__L6» = true ∧
      armMuteOk (openStackedName 6) idx% «open_stacked__L6» = true := by
  rw [← armExactOkR_eq, ← armMuteOkR_eq]
  decide +kernel

theorem armOk7 :
    armExactOk (openStackedName 7) idx% «open_stacked__L7» = true ∧
      armMuteOk (openStackedName 7) idx% «open_stacked__L7» = true := by
  rw [← armExactOkR_eq, ← armMuteOkR_eq]
  decide +kernel

theorem armOk8 :
    armExactOk (openStackedName 8) idx% «open_stacked__L8» = true ∧
      armMuteOk (openStackedName 8) idx% «open_stacked__L8» = true := by
  rw [← armExactOkR_eq, ← armMuteOkR_eq]
  decide +kernel

theorem armOk9 :
    armExactOk (openStackedName 9) idx% «open_stacked__L9» = true ∧
      armMuteOk (openStackedName 9) idx% «open_stacked__L9» = true := by
  rw [← armExactOkR_eq, ← armMuteOkR_eq]
  decide +kernel

theorem armOk10 :
    armExactOk (openStackedName 10) idx% «open_stacked__L10» = true ∧
      armMuteOk (openStackedName 10) idx% «open_stacked__L10» = true := by
  rw [← armExactOkR_eq, ← armMuteOkR_eq]
  decide +kernel

end
end LeanVM.Guest.Functions.Arm
