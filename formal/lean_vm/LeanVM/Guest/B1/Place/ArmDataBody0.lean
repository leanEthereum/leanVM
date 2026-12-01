/-
  LeanVM.Guest.B1.Place.ArmDataBody0

  The kernel's check of `open_stacked`'s body at arms 0 to 3.
-/

module

public import LeanVM.Guest.B1.Place.ArmDataDefs

-- The linter whnfs the type of every binder, which unfolds the big statements here.
set_option linter.constructorNameAsVariable false

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir

@[expose] public section

theorem armBody_0 : BodyOk (osCfg 0) := by decide +kernel
theorem armBody_1 : BodyOk (osCfg 1) := by decide +kernel
theorem armBody_2 : BodyOk (osCfg 2) := by decide +kernel
theorem armBody_3 : BodyOk (osCfg 3) := by decide +kernel

end
end LeanVM.Guest.B1.Arm
