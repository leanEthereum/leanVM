module

public import X86.Pilot.NewCall0XProgram11
public import X86.Pilot.NewCall0XSteps18
public import X86.Pilot.NewCall0XSteps19
public import X86.Pilot.NewCall0XSteps21
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.Program

/-!
# `__aggregate_with`'s witness task in the program, its leanXMSS arm with the index loop

`newCall0X11` with the index loop discharged (`NewCall0XSteps18.s153`, `s158`, `NewCall0XSteps19.s168`,
`NewCall0XSteps21.s174`, by `GrowNN.growOne_12`, `fieldGPow` and `hintsPushLv`): the leanXMSS branch from the steps
left (`NewCall0XRest12.Rest12`).
-/

namespace X86.Pilot.NewCall0XRest12

open X86.AllocModel X86.Pilot.NewCall0XComp X86.Code.F.New_call

@[expose] public section

variable [AllocModel] [XHost]

/-- The leanXMSS branch's steps not yet proved. -/
structure Rest12 (k : Nat) : Prop where
  s42 : S42 k
  sch : SCh k

/-- The steps `NewCall0XRest11.Rest11` names, from those left, `grow_one`, `g_pow` and `Hints::push`. -/
theorem rest_of {k : Nat} (hp : X86.Placed code k)
    (hg : X86.Spec (Labels.label X86.Code.F.Grow_one_12.sym) (GrowOne.PreNN 8 16) (GrowOne.Post 8 16))
    (hgp : X86.Spec (Labels.label X86.Code.F.Field_g_pow.sym) GPow.Pre GPow.Post) (hph : STHLv.PH 328)
    (r : Rest12 k) : NewCall0XRest11.Rest11 k :=
  ⟨r.s42, NewCall0XSteps18.s153 hp hg hgp, NewCall0XSteps18.s158 hp hgp, NewCall0XSteps19.s168 hp hg,
    NewCall0XSteps21.s174 hp hph, r.sch⟩

end

end X86.Pilot.NewCall0XRest12

namespace X86.Pilot

@[expose] public section

/-- `__aggregate_with`'s witness task (`New_call`): its contract at its address in the program, given the child and
leanSPHINCS branches, the C library, a nonempty registry and the leanXMSS branch's steps left. -/
theorem newCall0X12 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hsz : 0 < AllocModel.size) {Pc Ps : MachineData → Prop} {RVc RVs : NewCall0Model.SlotV}
    {BLc BLs : NewCall0Model.SlotB}
    (hc : NewCall0Model.ChildOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs))
    (hx : NewCall0XRest12.Rest12 X86.Code.F.New_call.offset)
    (hs : NewCall0Model.SphOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs)) :
    Spec (Host.addrOf X86.Code.F.New_call.offset) (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg Pc Ps m)
      (NewCall0Model.Post (NewCall0XModel.RVg RVc RVs) (NewCall0XModel.BLg BLc BLs)) :=
  newCall0X11 h hlibc hsz hc (NewCall0XRest12.rest_of (X86.Code.F.New_call.placed h)
    (Spec.at_entry (X86.Code.F.Grow_one_12.placed h) X86.Code.F.Grow_one_12.entry_at (GrowNN.growOne_12 h hlibc))
    (Spec.at_entry (X86.Code.F.Field_g_pow.placed h) X86.Code.F.Field_g_pow.entry_at (fieldGPow h))
    (hintsPushLv h hlibc hsz (Nat.le_refl _)) hx) hs

end

end X86.Pilot
