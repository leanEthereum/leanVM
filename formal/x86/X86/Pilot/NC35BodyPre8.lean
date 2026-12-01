module

public import X86.Pilot.NC35BodyPre7
import all X86.Pilot.NC35BodyWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): the `Projection`'s fields stored

From 104: `q`, the runs, `terms`, `blocks` stored in the `Projection`, `last` `None`, `words` zeroed by `memset`, back
at 121 (`step104`).
-/

namespace X86.Pilot.NC35BodyPre8

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_77bcc9ac X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre5 X86.Pilot.NC35BodyPre6
open X86.Pilot.NC35BodyPre7

@[expose] public section

variable [AllocModel] [XHostV]

end

end X86.Pilot.NC35BodyPre8
