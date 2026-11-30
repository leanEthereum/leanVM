module

public import X86.Pilot.Program
public import X86.Pilot.NewCall0Spec
public import X86.Code.F.New_call_8b9d0ddb
public import X86.Code.Placed

/-!
# `__aggregate_with`'s witness task in the program

`New_call` (`Task::new::call` of `map_collect` over `__aggregate_with`'s `closure#10`) at its address, given its three
branches (`NewCall0Model.ChildOk`, `XmssOk`, `SphOk`) for a slot meaning `RV`, its blocks `BL` and an extra
precondition `P`. The branches' callees are listed in `NewCall0Model`'s plan; their contracts enter through the branch
hypotheses once proved.
-/

namespace X86.Pilot

@[expose] public section

end

end X86.Pilot
