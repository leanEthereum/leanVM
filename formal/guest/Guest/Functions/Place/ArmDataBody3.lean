/-
  Guest.Functions.Place.ArmDataBody3

  The kernel's check of `open_stacked`'s body at arms 9 to 10.
-/

module

public import Guest.Functions.Place.ArmDataDefs

namespace LeanVM.Guest.Functions.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Functions LeanVM.Guest.Functions.Whir

@[expose] public section

theorem armBody_9 : BodyOk (osCfg 9) := by decide +kernel
theorem armBody_10 : BodyOk (osCfg 10) := by decide +kernel

end
end LeanVM.Guest.Functions.Arm
