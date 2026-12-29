/-
  LeanVM.Guest.B1.Place.ArmDataBody4

  The kernel's check of `open_stacked`'s body at arm 11.
-/

module

public import LeanVM.Guest.B1.Place.ArmDataDefs
import LeanVM.Guest.B1.Place.ArmK
import LeanVM.Guest.B1.Whir.Data11

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir

@[expose] public section

theorem armBody_11 : BodyOk (osCfg 11) := bodyOk_of os_body_11 (bodyOkB_kc (by decide +kernel))

end
end LeanVM.Guest.B1.Arm
