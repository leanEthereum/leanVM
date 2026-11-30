module

public import X86.Pilot.NewCall0XProgram15
public import X86.Pilot.NewCall0XChSteps10

/-!
# `__aggregate_with`'s witness task in the program, its leanXMSS arm with `chain_ends`' digit scan and pushes

`newCall0X15` with `chain_ends`' loop steps `t247` (`malloc`), `t256`, `t283` discharged: the leanXMSS branch from the
steps left (`NewCall0XChRest16.Rest16`).
-/

namespace X86.Pilot.NewCall0XChRest16

open X86.AllocModel X86.Pilot.NewCall0XChComp X86.Code.F.New_call

@[expose] public section

variable [AllocModel] [XHost]

/-- `chain_ends`' loop's steps not yet proved. -/
structure Rest16 (k : Nat) : Prop where
  t268 : T268 k
  t425 : T425 k
  t442 : T442 k
  t453 : T453 k
  t478 : T478 k
  t292 : T292 k
  t334 : T334 k
  t374 : T374 k

/-- `Rest15` from those left. -/
theorem rest15_of (hlibc : Alloc.Libc) {k : Nat} (hp : X86.Placed code k) (r : Rest16 k) :
    NewCall0XChRest15.Rest15 k :=
  ⟨NewCall0XChSteps10.t247 hp hlibc.mallocOk, NewCall0XChSteps9.t256 hp, r.t268, NewCall0XChSteps9.t283 hp, r.t425,
    r.t442, r.t453, r.t478, r.t292, r.t334, r.t374⟩

end

end X86.Pilot.NewCall0XChRest16

namespace X86.Pilot

@[expose] public section

/-- `__aggregate_with`'s witness task (`New_call`): its contract at its address in the program, given the child and
leanSPHINCS branches, the C library, a nonempty registry and `chain_ends`' loop's steps left on the leanXMSS
branch. -/
theorem newCall0X16 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hsz : 0 < AllocModel.size) {Pc Ps : MachineData → Prop} {RVc RVs : NewCall0Model.SlotV}
    {BLc BLs : NewCall0Model.SlotB}
    (hc : NewCall0Model.ChildOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs))
    (hx : NewCall0XChRest16.Rest16 X86.Code.F.New_call.offset)
    (hs : NewCall0Model.SphOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs)) :
    Spec (Host.addrOf X86.Code.F.New_call.offset) (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg Pc Ps m)
      (NewCall0Model.Post (NewCall0XModel.RVg RVc RVs) (NewCall0XModel.BLg BLc BLs)) :=
  newCall0X15 h hlibc hsz hc
    (NewCall0XChRest16.rest15_of hlibc (X86.Code.F.New_call.placed h) hx) hs

end

end X86.Pilot
