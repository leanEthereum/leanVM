module

public import X86.Pilot.NewCall0XProgram3
public import X86.Pilot.NewCall0XSteps7
public import X86.Pilot.SweepPSProgram

/-!
# `__aggregate_with`'s witness task in the program, its leanXMSS arm with `digit_hints`

`newCall0X3` with `digit_hints` into the digits' vector (`NewCall0XSteps7.s1511`) discharged by `hintsDigitHints`
(`g_pow`'s tables from the image, `PX.gT`): the leanXMSS branch from the steps left (`NewCall0XRest4.Rest4`).
-/

namespace X86.Pilot.NewCall0XRest4

open X86.AllocModel X86.Pilot.NewCall0XComp X86.Code.F.New_call

@[expose] public section

variable [AllocModel] [XHost]

/-- The leanXMSS branch's steps not yet proved. -/
structure Rest4 (k : Nat) : Prop where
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

/-- The steps `NewCall0XRest3.Rest3` names, from those left and `digit_hints`. -/
theorem rest_of {k : Nat} (hp : X86.Placed code k) (hsz : 0 < size)
    (hdh : X86.Spec (Labels.label X86.Code.F.Hints_digit_hints.sym) DigH.Pre DigH.Post) (r : Rest4 k) :
    NewCall0XRest3.Rest3 k :=
  ⟨r.s42, r.s153, r.s158, r.s168, r.s174, r.s199, r.s204, r.s212, r.s217, r.sch, r.s1334, r.s1367, r.s1393,
    r.s1438, r.s1442, r.s1482, NewCall0XSteps7.s1511 hp hsz hdh⟩

end

end X86.Pilot.NewCall0XRest4

namespace X86.Pilot

@[expose] public section

/-- `__aggregate_with`'s witness task (`New_call`): its contract at its address in the program, given the child and
leanSPHINCS branches, the C library, a nonempty registry and the leanXMSS branch's steps left. -/
theorem newCall0X4 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hsz : 0 < AllocModel.size) {Pc Ps : MachineData → Prop} {RVc RVs : NewCall0Model.SlotV}
    {BLc BLs : NewCall0Model.SlotB}
    (hc : NewCall0Model.ChildOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs))
    (hx : NewCall0XRest4.Rest4 X86.Code.F.New_call.offset)
    (hs : NewCall0Model.SphOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs)) :
    Spec (Host.addrOf X86.Code.F.New_call.offset) (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg Pc Ps m)
      (NewCall0Model.Post (NewCall0XModel.RVg RVc RVs) (NewCall0XModel.BLg BLc BLs)) :=
  newCall0X3 h hlibc hsz hc (NewCall0XRest4.rest_of (X86.Code.F.New_call.placed h) hsz
    (Spec.at_entry (X86.Code.F.Hints_digit_hints.placed h) X86.Code.F.Hints_digit_hints.entry_at
      (hintsDigitHints h hlibc)) hx) hs

end

end X86.Pilot
