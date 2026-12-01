/-
  LeanVM.Guest.B1.Place.ArmDataLv0

  The kernel's check of `open_stacked`'s levels at arms 0 to 7, every rate.
-/

module

public import LeanVM.Guest.B1.Place.ArmDataDefs

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir

@[expose] public section

set_option maxRecDepth 100000 in
theorem armLv_0 : ∀ ri < 4, ∀ l < (osCfgR 0 ri).levels.length, LvFacts (osCfgR 0 ri) l := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem armLv_1 : ∀ ri < 4, ∀ l < (osCfgR 1 ri).levels.length, LvFacts (osCfgR 1 ri) l := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem armLv_2 : ∀ ri < 4, ∀ l < (osCfgR 2 ri).levels.length, LvFacts (osCfgR 2 ri) l := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem armLv_3 : ∀ ri < 4, ∀ l < (osCfgR 3 ri).levels.length, LvFacts (osCfgR 3 ri) l := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem armLv_4 : ∀ ri < 4, ∀ l < (osCfgR 4 ri).levels.length, LvFacts (osCfgR 4 ri) l := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem armLv_5 : ∀ ri < 4, ∀ l < (osCfgR 5 ri).levels.length, LvFacts (osCfgR 5 ri) l := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem armLv_6 : ∀ ri < 4, ∀ l < (osCfgR 6 ri).levels.length, LvFacts (osCfgR 6 ri) l := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem armLv_7 : ∀ ri < 4, ∀ l < (osCfgR 7 ri).levels.length, LvFacts (osCfgR 7 ri) l := by
  decide +kernel

end
end LeanVM.Guest.B1.Arm
