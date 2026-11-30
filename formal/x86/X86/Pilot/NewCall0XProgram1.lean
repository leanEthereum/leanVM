module

public import X86.Pilot.NewCall0XProgram
public import X86.Pilot.NewCall0XSteps2
public import X86.Pilot.NewCall0XSteps3
public import X86.Pilot.NewCall0XSteps4

/-!
# `__aggregate_with`'s witness task in the program, its leanXMSS arm by its remaining steps

`newCall0X` with the proved steps discharged (`NewCall0XSteps1.s1522`, `s1184`, `NewCall0XSteps2.s1180`,
`NewCall0XSteps3.s1344`, `NewCall0XSteps4.s1530`): the leanXMSS branch from the steps left (`NewCall0XRest.Rest`)
and the C library (`free`).
-/

namespace X86.Pilot.NewCall0XRest

open X86.AllocModel X86.Pilot.NewCall0XComp X86.Code.F.New_call

@[expose] public section

variable [AllocModel] [XHost]

/-- The leanXMSS branch's steps not yet proved. -/
structure Rest (k : Nat) : Prop where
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
  s1482 : S1482 k
  s1496 : S1496 k
  s1504 : S1504 k
  s1511 : S1511 k
  s1517 : S1517 k
  s1524 : S1524 k

/-- The steps, from those left. -/
theorem steps_of {k : Nat} (hp : X86.Placed code k)
    (hfree : Spec (Labels.label "free") X86.Alloc.FreePre X86.Alloc.FreePost) (r : Rest k) : Steps k :=
  ⟨r.s42, r.s153, r.s158, r.s168, r.s174, r.s199, r.s204, r.s212, r.s217, r.sch, r.s1334, NewCall0XSteps3.s1344 hp,
    r.s1367, r.s1393, r.s1438, r.s1442, r.s1482, r.s1496, r.s1504, r.s1511, r.s1517, NewCall0XSteps1.s1522 hp,
    r.s1524, NewCall0XSteps4.s1530 hp, NewCall0XSteps2.s1180 hp hfree, NewCall0XSteps1.s1184 hp⟩

end

end X86.Pilot.NewCall0XRest

namespace X86.Pilot

@[expose] public section

/-- `__aggregate_with`'s witness task (`New_call`): its contract at its address in the program, given the child and
leanSPHINCS branches, the C library and the leanXMSS branch's steps left. -/
theorem newCall0X1 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {Pc Ps : MachineData → Prop} {RVc RVs : NewCall0Model.SlotV} {BLc BLs : NewCall0Model.SlotB}
    (hc : NewCall0Model.ChildOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs))
    (hx : NewCall0XRest.Rest X86.Code.F.New_call.offset)
    (hs : NewCall0Model.SphOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs)) :
    Spec (Host.addrOf X86.Code.F.New_call.offset) (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg Pc Ps m)
      (NewCall0Model.Post (NewCall0XModel.RVg RVc RVs) (NewCall0XModel.BLg BLc BLs)) :=
  newCall0X h hc (NewCall0XRest.steps_of (X86.Code.F.New_call.placed h) hlibc.free hx) hs

end

end X86.Pilot
