/-
  LeanVM.Guest.B1.Place.ArmDataBody1

  The kernel's check of `open_stacked`'s body at arms 4 to 6.
-/

module

public import LeanVM.Guest.B1.Place.ArmDataDefs

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir

@[expose] public section

theorem armBody_4 : BodyOk (osCfg 4) := by decide +kernel
theorem armBody_5 : BodyOk (osCfg 5) := by decide +kernel
theorem armBody_6 : BodyOk (osCfg 6) := by decide +kernel

end
end LeanVM.Guest.B1.Arm
