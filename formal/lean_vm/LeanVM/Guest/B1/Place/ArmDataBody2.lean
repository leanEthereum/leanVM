/-
  LeanVM.Guest.B1.Place.ArmDataBody2

  The kernel's check of `open_stacked`'s body at arms 7 to 8.
-/

module

public import LeanVM.Guest.B1.Place.ArmDataDefs

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir

@[expose] public section

theorem armBody_7 : BodyOk (osCfg 7) := by decide +kernel
theorem armBody_8 : BodyOk (osCfg 8) := by decide +kernel

end
end LeanVM.Guest.B1.Arm
