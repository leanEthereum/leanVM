module

public import X86.Pilot.NC35BodyPre8
public import X86.Pilot.NC35BodyTask
import all X86.Pilot.NC35BodyWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): the prelude

From 121 to the `h` loop's head at the range's first block (`step121`: the copies of `q`'s and the runs' fields, `e`,
`last`'s tag), the initialization loop (`iloop`), and the prelude composed (`preludeOk`), the body then by
`NC35BodyTask.taskOk`.
-/

namespace X86.Pilot.NC35BodyPre9

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_77bcc9ac X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre4 X86.Pilot.NC35BodyPre5
open X86.Pilot.NC35BodyPre6 X86.Pilot.NC35BodyPre7 X86.Pilot.NC35BodyPre8 X86.Pilot.NC35BodyTask

@[expose] public section

variable [AllocModel] [XHostV]

end

end X86.Pilot.NC35BodyPre9
