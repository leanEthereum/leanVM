module

public import X86.Pilot.NewCall0XProgram12
public import X86.Pilot.NewCall0XS42c

/-!
# `__aggregate_with`'s witness task in the program, its leanXMSS arm with its head

`newCall0X12` with the head discharged (`NewCall0XS42c.s42`): the leanXMSS branch from `chain_ends`' loop alone
(`NewCall0XComp.SCh`).
-/

namespace X86.Pilot

@[expose] public section

/-- `__aggregate_with`'s witness task (`New_call`): its contract at its address in the program, given the child and
leanSPHINCS branches, the C library, a nonempty registry and `chain_ends`' loop on the leanXMSS branch. -/
theorem newCall0X13 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hsz : 0 < AllocModel.size) {Pc Ps : MachineData → Prop} {RVc RVs : NewCall0Model.SlotV}
    {BLc BLs : NewCall0Model.SlotB}
    (hc : NewCall0Model.ChildOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs))
    (hx : NewCall0XComp.SCh X86.Code.F.New_call.offset)
    (hs : NewCall0Model.SphOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs)) :
    Spec (Host.addrOf X86.Code.F.New_call.offset) (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg Pc Ps m)
      (NewCall0Model.Post (NewCall0XModel.RVg RVc RVs) (NewCall0XModel.BLg BLc BLs)) :=
  newCall0X12 h hlibc hsz hc ⟨NewCall0XS42c.s42 (X86.Code.F.New_call.placed h), hx⟩ hs

end

end X86.Pilot
