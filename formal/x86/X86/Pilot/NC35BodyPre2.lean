module

public import X86.Pilot.NC35BodyPre1
import all X86.Pilot.NC35BodyWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): the prelude's first step

From the task head (32) to `from_elem`'s return (61): `w32` to the `DIV`, `div_ok`, `w40` to the call, the call.
-/

namespace X86.Pilot.NC35BodyPre2

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_77bcc9ac X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1

@[expose] public section

variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem f32 (m : MachineData) : F m + BitVec.ofNat 64 32 = G m := BitVec.sub_add_cancel _ _

end

end X86.Pilot.NC35BodyPre2
