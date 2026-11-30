module

public import X86.Pilot.NewCall0XProgram16
public import X86.Pilot.NewCall0XChSteps11
public import X86.Pilot.NewCall0XChSteps12

/-!
# `__aggregate_with`'s witness task in the program, its leanXMSS arm with `chain_ends`' scatter and digests' copy

`newCall0X16` with `chain_ends`' loop steps `t374`, `t334` (`free`) discharged: the leanXMSS branch from the steps
left (`NewCall0XChRest17.Rest17`: the collection with `grow_amortized`, the inputs' `spec_extend`s, `hash_many`).
-/

namespace X86.Pilot.NewCall0XChRest17

open X86.AllocModel X86.Pilot.NewCall0XChComp X86.Code.F.New_call

@[expose] public section

variable [AllocModel] [XHost]

/-- `chain_ends`' loop's steps not yet proved. -/
structure Rest17 (k : Nat) : Prop where
  t268 : T268 k
  t425 : T425 k
  t442 : T442 k
  t453 : T453 k
  t478 : T478 k
  t292 : T292 k

/-- `Rest16` from those left. -/
theorem rest16_of (hlibc : Alloc.Libc) {k : Nat} (hp : X86.Placed code k) (r : Rest17 k) :
    NewCall0XChRest16.Rest16 k :=
  ⟨r.t268, r.t425, r.t442, r.t453, r.t478, r.t292, NewCall0XChSteps12.t334 hp hlibc.free,
    NewCall0XChSteps11.t374 hp⟩

end

end X86.Pilot.NewCall0XChRest17

namespace X86.Pilot

@[expose] public section

/-- `__aggregate_with`'s witness task (`New_call`): its contract at its address in the program, given the child and
leanSPHINCS branches, the C library, a nonempty registry and `chain_ends`' loop's steps left on the leanXMSS
branch. -/
theorem newCall0X17 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hsz : 0 < AllocModel.size) {Pc Ps : MachineData → Prop} {RVc RVs : NewCall0Model.SlotV}
    {BLc BLs : NewCall0Model.SlotB}
    (hc : NewCall0Model.ChildOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs))
    (hx : NewCall0XChRest17.Rest17 X86.Code.F.New_call.offset)
    (hs : NewCall0Model.SphOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs)) :
    Spec (Host.addrOf X86.Code.F.New_call.offset) (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg Pc Ps m)
      (NewCall0Model.Post (NewCall0XModel.RVg RVc RVs) (NewCall0XModel.BLg BLc BLs)) :=
  newCall0X16 h hlibc hsz hc (NewCall0XChRest17.rest16_of hlibc (X86.Code.F.New_call.placed h) hx) hs

end

end X86.Pilot
