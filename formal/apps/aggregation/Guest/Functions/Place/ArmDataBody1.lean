/-
  Guest.Functions.Place.ArmDataBody1

  The kernel's check of `open_stacked`'s body at arms 4 to 6.
-/

module

public import Guest.Functions.Place.ArmDataDefs

namespace LeanVM.Guest.Functions.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Functions LeanVM.Guest.Functions.Whir

@[expose] public section

theorem armBody_4 : BodyOk (osCfg 4) := by decide +kernel
theorem armBody_5 : BodyOk (osCfg 5) := by decide +kernel
theorem armBody_6 : BodyOk (osCfg 6) := by decide +kernel

end
end LeanVM.Guest.Functions.Arm
