/-
  LeanVM.Guest.B1.Place.ArmDataBody5

  The kernel's check of `open_stacked`'s body at arm 12.
-/

module

public import LeanVM.Guest.B1.Place.ArmDataDefs
import LeanVM.Guest.B1.Place.ArmK
import LeanVM.Guest.B1.Whir.Data12

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir

@[expose] public section

theorem armBody_12 : BodyOk (osCfg 12) := bodyOk_of os_body_12 (bodyOkB_kc (by decide +kernel))

end
end LeanVM.Guest.B1.Arm
