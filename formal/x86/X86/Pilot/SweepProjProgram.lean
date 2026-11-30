module

public import X86.Pilot.Program
public import X86.Pilot.FromElemLvProgram
public import X86.Pilot.ProjSpec
public import X86.Pilot.ProjXAdapt
public import X86.Pilot.SweepNC35Program
public import X86.Pilot.NC35TurnPatT5
public import X86.Pilot.MbuFrame
public import X86.Pilot.NC35TurnWalks
public import X86.Pilot.NC35TurnPatTW
public import X86.Pilot.NC35TurnRingTDefs
public import X86.Pilot.NC35TurnRingTW
public import X86.Pilot.NC35FinRingKit
public import X86.Pilot.NC35TurnRingTFD
public import X86.Pilot.NC35TurnRingTWF
public import X86.Pilot.NC35TurnConst
public import Kraken.Mem
public import X86.Code.F.Project_97fe86b2
public import X86.Code.Placed

/-!
# Sweep Proj in the program

`stack_open::basis::Terms::project` (`Project`) by `Proj.spec`: `__rust_alloc`, `from_elem` and libc's `free`
discharged, given `dispatch`'s contract for allocating families and `New_call_35`'s over the per-task semantics `X`
(`Proj.TaskSpec`); `termsProjectX`: the task's contract discharged by `New_call_35`'s (`ProjX.taskSpec`), its semantics
`ProjX.X` (`V35` at the canonical task entry).
-/

namespace X86.Pilot

@[expose] public section

end

end X86.Pilot
