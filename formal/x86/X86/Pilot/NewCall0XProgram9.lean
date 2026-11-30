module

public import X86.Pilot.NewCall0XProgram8
public import X86.Pilot.NewCall0XSteps12
public import X86.Pilot.NewCall0XSteps13
public import X86.Pilot.SweepSTLvProgram

/-!
# `__aggregate_with`'s witness task in the program, its leanXMSS arm with `lx_windows` and the bottom digest

`newCall0X8` with `lx_windows`' push (`NewCall0XSteps12.s199`, by `hintsPushLv`) and the bottom digest
(`NewCall0XSteps13.s204`, by `wotsMessageDigest`) discharged: the leanXMSS branch from the steps left
(`NewCall0XRest9.Rest9`).
-/

namespace X86.Pilot.NewCall0XRest9

open X86.AllocModel X86.Pilot.NewCall0XComp X86.Code.F.New_call

@[expose] public section

variable [AllocModel] [XHost]

/-- The leanXMSS branch's steps not yet proved. -/
structure Rest9 (k : Nat) : Prop where
  s42 : S42 k
  s153 : S153 k
  s158 : S158 k
  s168 : S168 k
  s174 : S174 k
  s217 : S217 k
  sch : SCh k
  s1393 : S1393 k
  s1442 : S1442 k

/-- The steps `NewCall0XRest8.Rest8` names, from those left, `Hints::push` and `message_digest`. -/
theorem rest_of {k : Nat} (hp : X86.Placed code k)
    (hph : STHLv.PH 328)
    (hmd : X86.Spec (Labels.label X86.Code.F.Wots_message_digest.sym) WotsMessageDigest.Pre WotsMessageDigest.Post)
    (r : Rest9 k) : NewCall0XRest8.Rest8 k :=
  ⟨r.s42, r.s153, r.s158, r.s168, r.s174, NewCall0XSteps12.s199 hp hph, NewCall0XSteps13.s204 hp hmd, r.s217, r.sch,
    r.s1393, r.s1442⟩

end

end X86.Pilot.NewCall0XRest9

namespace X86.Pilot

@[expose] public section

/-- `__aggregate_with`'s witness task (`New_call`): its contract at its address in the program, given the child and
leanSPHINCS branches, the C library, a nonempty registry and the leanXMSS branch's steps left. -/
theorem newCall0X9 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hsz : 0 < AllocModel.size) {Pc Ps : MachineData → Prop} {RVc RVs : NewCall0Model.SlotV}
    {BLc BLs : NewCall0Model.SlotB}
    (hc : NewCall0Model.ChildOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs))
    (hx : NewCall0XRest9.Rest9 X86.Code.F.New_call.offset)
    (hs : NewCall0Model.SphOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs)) :
    Spec (Host.addrOf X86.Code.F.New_call.offset) (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg Pc Ps m)
      (NewCall0Model.Post (NewCall0XModel.RVg RVc RVs) (NewCall0XModel.BLg BLc BLs)) :=
  newCall0X8 h hlibc hsz hc (NewCall0XRest9.rest_of (X86.Code.F.New_call.placed h)
    (hintsPushLv h hlibc hsz (Nat.le_refl _))
    (Spec.at_entry (X86.Code.F.Wots_message_digest.placed h) X86.Code.F.Wots_message_digest.entry_at
      (wotsMessageDigest h)) hx) hs

end

end X86.Pilot
