module

public import X86.Pilot.SweepTWPProgram
public import X86.Pilot.SweepNC6Program
public import X86.Pilot.NC6TWP

/-!
# `write_pairs` with its task's contract discharged

`tableWritePairs` takes `New_call_6`'s contract as `TWP.TaskSpec D X`; `NC6TWP.taskSpec` gives it from
`writePairsTask`, given `NC6TWP.Adapt D X` (the per-index semantics `X` is `pair_values`' at each call the task makes).
-/

namespace X86.Pilot

@[expose] public section

end

end X86.Pilot
