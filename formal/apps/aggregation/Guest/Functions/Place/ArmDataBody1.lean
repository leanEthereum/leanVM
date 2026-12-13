/-
  Guest.Functions.Place.ArmDataBody1

  The kernel's check of `open_stacked`'s body at arms 4 to 6.
-/

module

public import Guest.Functions.Place.ArmDataDefs
import Guest.Functions.Place.ArmK
import Guest.Functions.Whir.Data4
import Guest.Functions.Whir.Data5
import Guest.Functions.Whir.Data6

namespace LeanVM.Guest.Functions.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Functions LeanVM.Guest.Functions.Whir

@[expose] public section

theorem armBody_4 : BodyOk (osCfg 4) := bodyOk_of os_body_4 (bodyOkB_kc (by decide +kernel))
theorem armBody_5 : BodyOk (osCfg 5) := bodyOk_of os_body_5 (bodyOkB_kc (by decide +kernel))
theorem armBody_6 : BodyOk (osCfg 6) := bodyOk_of os_body_6 (bodyOkB_kc (by decide +kernel))

end
end LeanVM.Guest.Functions.Arm
