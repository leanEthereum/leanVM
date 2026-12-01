/-
  LeanVM.Guest.B1.Place.ArmDataLv1

  The kernel's check of `open_stacked`'s levels at arms 8 to 10, every rate.
-/

module

public import LeanVM.Guest.B1.Place.ArmDataDefs

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir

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
end LeanVM.Guest.B1.Arm
