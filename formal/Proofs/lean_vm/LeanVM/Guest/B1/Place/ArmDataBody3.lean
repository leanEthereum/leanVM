/-
  LeanVM.Guest.B1.Place.ArmDataBody3

  The kernel's check of `open_stacked`'s body at arms 9 to 10.
-/

module

public import LeanVM.Guest.B1.Place.ArmDataDefs
import LeanVM.Guest.B1.Place.ArmK
import LeanVM.Guest.B1.Whir.Data9
import LeanVM.Guest.B1.Whir.Data10

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir

@[expose] public section

theorem armBody_9 : BodyOk (osCfg 9) := bodyOk_of os_body_9 (bodyOkB_kc (by decide +kernel))
theorem armBody_10 : BodyOk (osCfg 10) := bodyOk_of os_body_10 (bodyOkB_kc (by decide +kernel))

end
end LeanVM.Guest.B1.Arm
