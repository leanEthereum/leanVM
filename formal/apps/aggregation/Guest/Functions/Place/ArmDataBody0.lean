/-
  Guest.Functions.Place.ArmDataBody0

  The kernel's check of `open_stacked`'s body at arms 0 to 3.
-/

module

public import Guest.Functions.Place.ArmDataDefs
import Guest.Functions.Place.ArmK
import Guest.Functions.Whir.Data0
import Guest.Functions.Whir.Data1
import Guest.Functions.Whir.Data2
import Guest.Functions.Whir.Data3

namespace LeanVM.Guest.Functions.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Functions LeanVM.Guest.Functions.Whir

@[expose] public section

theorem armBody_0 : BodyOk (osCfg 0) := bodyOk_of os_body_0 (bodyOkB_kc (by decide +kernel))
theorem armBody_1 : BodyOk (osCfg 1) := bodyOk_of os_body_1 (bodyOkB_kc (by decide +kernel))
theorem armBody_2 : BodyOk (osCfg 2) := bodyOk_of os_body_2 (bodyOkB_kc (by decide +kernel))
theorem armBody_3 : BodyOk (osCfg 3) := bodyOk_of os_body_3 (bodyOkB_kc (by decide +kernel))

end
end LeanVM.Guest.Functions.Arm
