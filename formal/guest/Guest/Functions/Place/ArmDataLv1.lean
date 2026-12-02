/-
  Guest.Functions.Place.ArmDataLv1

  The kernel's check of `open_stacked`'s levels at arms 8 to 10, every rate.
-/

module

public import Guest.Functions.Place.ArmDataDefs

namespace LeanVM.Guest.Functions.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Functions LeanVM.Guest.Functions.Whir

@[expose] public section

set_option maxRecDepth 100000 in
theorem armLv_8 : ∀ ri < 4, ∀ l < (osCfgR 8 ri).levels.length, LvFacts (osCfgR 8 ri) l := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem armLv_9 : ∀ ri < 4, ∀ l < (osCfgR 9 ri).levels.length, LvFacts (osCfgR 9 ri) l := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem armLv_10 : ∀ ri < 4, ∀ l < (osCfgR 10 ri).levels.length, LvFacts (osCfgR 10 ri) l := by
  decide +kernel

end
end LeanVM.Guest.Functions.Arm
