/-
  LeanVM.Guest.B1.Place.ArmDataLv2

  The kernel's check of `open_stacked`'s levels at arms 11 and 12, every rate.
-/

module

public import LeanVM.Guest.B1.Place.ArmDataDefs

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir

@[expose] public section

theorem armLv_11 : ∀ ri < 4, ∀ l < (osCfgR 11 ri).levels.length, LvFacts (osCfgR 11 ri) l := by
  decide +kernel

theorem armLv_12 : ∀ ri < 4, ∀ l < (osCfgR 12 ri).levels.length, LvFacts (osCfgR 12 ri) l := by
  decide +kernel

end
end LeanVM.Guest.B1.Arm
