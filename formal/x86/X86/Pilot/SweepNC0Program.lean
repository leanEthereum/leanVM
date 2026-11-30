module

public import X86.Pilot.Program
public import X86.Pilot.NewCall0Spec
public import X86.Code.F.New_call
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

/-- `__aggregate_with`'s witness task (`New_call`): its contract at its address in the program, given its three
branches. -/
theorem newCall0 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {P : MachineData → Prop}
    {RV : NewCall0Model.SlotV} {BL : NewCall0Model.SlotB}
    (hc : NewCall0Model.ChildOk X86.Code.F.New_call.offset P RV BL)
    (hx : NewCall0Model.XmssOk X86.Code.F.New_call.offset P RV BL)
    (hs : NewCall0Model.SphOk X86.Code.F.New_call.offset P RV BL) :
    Spec (Host.addrOf X86.Code.F.New_call.offset) (fun m => NewCall0Model.Pre m ∧ P m)
      (NewCall0Model.Post RV BL) :=
  NewCall0Spec.spec_of (X86.Code.F.New_call.placed h) hc hx hs

end

end X86.Pilot
