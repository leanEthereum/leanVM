module

public import X86.Pilot.NewCall0XProgram5
public import X86.Pilot.NewCall0XSteps9
public import X86.Pilot.Program

/-!
# `__aggregate_with`'s witness task in the program, its leanXMSS arm with the path's nodes

`newCall0X5` with a path node (`NewCall0XSteps9.s1367`) discharged by `xmssTh`: the leanXMSS branch from the steps
left (`NewCall0XRest6.Rest6`).
-/

namespace X86.Pilot.NewCall0XRest6

open X86.AllocModel X86.Pilot.NewCall0XComp X86.Code.F.New_call

@[expose] public section

variable [AllocModel] [XHost]

/-- The leanXMSS branch's steps not yet proved. -/
structure Rest6 (k : Nat) : Prop where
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
  s1393 : S1393 k
  s1438 : S1438 k
  s1442 : S1442 k

/-- The steps `NewCall0XRest5.Rest5` names, from those left and `th`. -/
theorem rest_of {k : Nat} (hp : X86.Placed code k)
    (hth : X86.Spec (Labels.label X86.Code.F.Hash_th_2.sym) XmssTh.Pre XmssTh.Post) (r : Rest6 k) :
    NewCall0XRest5.Rest5 k :=
  ⟨r.s42, r.s153, r.s158, r.s168, r.s174, r.s199, r.s204, r.s212, r.s217, r.sch, r.s1334,
    NewCall0XSteps9.s1367 hp hth, r.s1393, r.s1438, r.s1442⟩

end

end X86.Pilot.NewCall0XRest6

namespace X86.Pilot

@[expose] public section

/-- `__aggregate_with`'s witness task (`New_call`): its contract at its address in the program, given the child and
leanSPHINCS branches, the C library, a nonempty registry and the leanXMSS branch's steps left. -/
theorem newCall0X6 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hsz : 0 < AllocModel.size) {Pc Ps : MachineData → Prop} {RVc RVs : NewCall0Model.SlotV}
    {BLc BLs : NewCall0Model.SlotB}
    (hc : NewCall0Model.ChildOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs))
    (hx : NewCall0XRest6.Rest6 X86.Code.F.New_call.offset)
    (hs : NewCall0Model.SphOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs)) :
    Spec (Host.addrOf X86.Code.F.New_call.offset) (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg Pc Ps m)
      (NewCall0Model.Post (NewCall0XModel.RVg RVc RVs) (NewCall0XModel.BLg BLc BLs)) :=
  newCall0X5 h hlibc hsz hc (NewCall0XRest6.rest_of (X86.Code.F.New_call.placed h)
    (Spec.at_entry (X86.Code.F.Hash_th_2.placed h) X86.Code.F.Hash_th_2.entry_at (xmssTh h)) hx) hs

end

end X86.Pilot
