/-
  LeanVM.Guest.B1.Place.ArmDataBody3

  The kernel's check of `open_stacked`'s body at arms 9 to 10.
-/

module

public import LeanVM.Guest.B1.Place.ArmDataDefs

-- The linter whnfs the type of every binder, which unfolds the big statements here.
set_option linter.constructorNameAsVariable false

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir

@[expose] public section

theorem armBody_9 : BodyOk (osCfg 9) := by decide +kernel
theorem armBody_10 : BodyOk (osCfg 10) := by decide +kernel

end
end LeanVM.Guest.B1.Arm
