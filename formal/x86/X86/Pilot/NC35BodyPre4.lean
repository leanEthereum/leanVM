module

public import X86.Pilot.NC35BodyPre3
import all X86.Pilot.NC35BodyWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): the rings' allocation

From `from_elem`'s return (61): no rings, to 104 (`C104`, the runs' pointer dangling at 32), or `posix_memalign` of
`3136 rings.len()` bytes aligned to 32, back at 73 (`A73`).
-/

namespace X86.Pilot.NC35BodyPre4

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_77bcc9ac X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3

@[expose] public section

variable [AllocModel] [XHostV]

end

end X86.Pilot.NC35BodyPre4
