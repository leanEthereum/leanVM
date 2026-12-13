/-
  Guest.Functions.Place.ArmDataBody2

  The kernel's check of `open_stacked`'s body at arms 7 to 8.
-/

module

public import Guest.Functions.Place.ArmDataDefs
import Guest.Functions.Place.ArmK
import Guest.Functions.Whir.Data7
import Guest.Functions.Whir.Data8

namespace LeanVM.Guest.Functions.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Functions LeanVM.Guest.Functions.Whir

@[expose] public section

theorem armBody_7 : BodyOk (osCfg 7) := bodyOk_of os_body_7 (bodyOkB_kc (by decide +kernel))
theorem armBody_8 : BodyOk (osCfg 8) := bodyOk_of os_body_8 (bodyOkB_kc (by decide +kernel))

end
end LeanVM.Guest.Functions.Arm
