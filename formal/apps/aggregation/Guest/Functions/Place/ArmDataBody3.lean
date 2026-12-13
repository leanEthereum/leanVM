/-
  Guest.Functions.Place.ArmDataBody3

  The kernel's check of `open_stacked`'s body at arms 9 to 10.
-/

module

public import Guest.Functions.Place.ArmDataDefs
import Guest.Functions.Place.ArmK
import Guest.Functions.Whir.Data9
import Guest.Functions.Whir.Data10

namespace LeanVM.Guest.Functions.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Functions LeanVM.Guest.Functions.Whir

@[expose] public section

theorem armBody_9 : BodyOk (osCfg 9) := bodyOk_of os_body_9 (bodyOkB_kc (by decide +kernel))
theorem armBody_10 : BodyOk (osCfg 10) := bodyOk_of os_body_10 (bodyOkB_kc (by decide +kernel))

end
end LeanVM.Guest.Functions.Arm
