/-
  LeanVM.Guest.B1.Place.ArmDataBody1

  The kernel's check of `open_stacked`'s body at arms 4 to 6.
-/

module

public import LeanVM.Guest.B1.Place.ArmDataDefs
import LeanVM.Guest.B1.Place.ArmK
import LeanVM.Guest.B1.Whir.Data4
import LeanVM.Guest.B1.Whir.Data5
import LeanVM.Guest.B1.Whir.Data6

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir

@[expose] public section

theorem armBody_4 : BodyOk (osCfg 4) := bodyOk_of os_body_4 (bodyOkB_kc (by decide +kernel))
theorem armBody_5 : BodyOk (osCfg 5) := bodyOk_of os_body_5 (bodyOkB_kc (by decide +kernel))
theorem armBody_6 : BodyOk (osCfg 6) := bodyOk_of os_body_6 (bodyOkB_kc (by decide +kernel))

end
end LeanVM.Guest.B1.Arm
