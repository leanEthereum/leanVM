module

public import X86.Pilot.SweepNC0Program
public import X86.Pilot.NewCall0XComp

/-!
# `__aggregate_with`'s witness task in the program, its leanXMSS arm by steps

`newCall0` with the leanXMSS branch from its steps (`NewCall0XComp.Steps`): the slots' meaning `RVg` (a leanXMSS slot
is `lean_xmss_hints`' result, `NewCall0XModel.RVx`), the child's and the leanSPHINCS slots' meaning still parameters.
-/

namespace X86.Pilot

@[expose] public section

/-- `__aggregate_with`'s witness task (`New_call`): its contract at its address in the program, given the child and
leanSPHINCS branches and the leanXMSS branch's steps. -/
theorem newCall0X [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {Pc Ps : MachineData → Prop}
    {RVc RVs : NewCall0Model.SlotV} {BLc BLs : NewCall0Model.SlotB}
    (hc : NewCall0Model.ChildOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs))
    (hx : NewCall0XComp.Steps X86.Code.F.New_call.offset)
    (hs : NewCall0Model.SphOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs)) :
    Spec (Host.addrOf X86.Code.F.New_call.offset) (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg Pc Ps m)
      (NewCall0Model.Post (NewCall0XModel.RVg RVc RVs) (NewCall0XModel.BLg BLc BLs)) :=
  newCall0 h hc (NewCall0XComp.xmssOk_of hx) hs

end

end X86.Pilot
