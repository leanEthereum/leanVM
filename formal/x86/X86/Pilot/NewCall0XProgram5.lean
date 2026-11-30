module

public import X86.Pilot.NewCall0XProgram4
public import X86.Pilot.NewCall0XSteps8

/-!
# `__aggregate_with`'s witness task in the program, its leanXMSS arm with the layers' head

`newCall0X4` with the layers' head (`NewCall0XSteps8.s1482`) discharged: the leanXMSS branch from the steps left
(`NewCall0XRest5.Rest5`).
-/

namespace X86.Pilot.NewCall0XRest5

open X86.AllocModel X86.Pilot.NewCall0XComp X86.Code.F.New_call

@[expose] public section

variable [AllocModel] [XHost]

/-- The leanXMSS branch's steps not yet proved. -/
structure Rest5 (k : Nat) : Prop where
  s42 : S42 k
  s153 : S153 k
  s158 : S158 k
  s168 : S168 k
  s174 : S174 k
  s199 : S199 k
  s204 : S204 k
  s212 : S212 k
  s217 : S217 k
  sch : SCh k
  s1334 : S1334 k
  s1367 : S1367 k
  s1393 : S1393 k
  s1438 : S1438 k
  s1442 : S1442 k

/-- The steps `NewCall0XRest4.Rest4` names, from those left. -/
theorem rest_of {k : Nat} (hp : X86.Placed code k) (r : Rest5 k) : NewCall0XRest4.Rest4 k :=
  ⟨r.s42, r.s153, r.s158, r.s168, r.s174, r.s199, r.s204, r.s212, r.s217, r.sch, r.s1334, r.s1367, r.s1393,
    r.s1438, r.s1442, NewCall0XSteps8.s1482 hp⟩

end

end X86.Pilot.NewCall0XRest5

namespace X86.Pilot

@[expose] public section

/-- `__aggregate_with`'s witness task (`New_call`): its contract at its address in the program, given the child and
leanSPHINCS branches, the C library, a nonempty registry and the leanXMSS branch's steps left. -/
theorem newCall0X5 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hsz : 0 < AllocModel.size) {Pc Ps : MachineData → Prop} {RVc RVs : NewCall0Model.SlotV}
    {BLc BLs : NewCall0Model.SlotB}
    (hc : NewCall0Model.ChildOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs))
    (hx : NewCall0XRest5.Rest5 X86.Code.F.New_call.offset)
    (hs : NewCall0Model.SphOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs)) :
    Spec (Host.addrOf X86.Code.F.New_call.offset) (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg Pc Ps m)
      (NewCall0Model.Post (NewCall0XModel.RVg RVc RVs) (NewCall0XModel.BLg BLc BLs)) :=
  newCall0X4 h hlibc hsz hc (NewCall0XRest5.rest_of (X86.Code.F.New_call.placed h) hx) hs

end

end X86.Pilot
