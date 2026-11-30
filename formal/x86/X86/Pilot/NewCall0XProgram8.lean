module

public import X86.Pilot.NewCall0XProgram7
public import X86.Pilot.NewCall0XSteps11

/-!
# `__aggregate_with`'s witness task in the program, its leanXMSS arm with the codewords

`newCall0X7` with both layers' codewords (`NewCall0XSteps11.s212`, `s1438`) discharged by `wotsCodeword`: the leanXMSS
branch from the steps left (`NewCall0XRest8.Rest8`).
-/

namespace X86.Pilot.NewCall0XRest8

open X86.AllocModel X86.Pilot.NewCall0XComp X86.Code.F.New_call

@[expose] public section

variable [AllocModel] [XHost]

/-- The leanXMSS branch's steps not yet proved. -/
structure Rest8 (k : Nat) : Prop where
  s42 : S42 k
  s153 : S153 k
  s158 : S158 k
  s168 : S168 k
  s174 : S174 k
  s199 : S199 k
  s204 : S204 k
  s217 : S217 k
  sch : SCh k
  s1393 : S1393 k
  s1442 : S1442 k

/-- The steps `NewCall0XRest7.Rest7` names, from those left and `codeword`. -/
theorem rest_of {k : Nat} (hp : X86.Placed code k)
    (hcw : X86.Spec (Labels.label X86.Code.F.Wots_codeword.sym) WotsCodeword.Pre WotsCodeword.Post) (r : Rest8 k) :
    NewCall0XRest7.Rest7 k :=
  ⟨r.s42, r.s153, r.s158, r.s168, r.s174, r.s199, r.s204, NewCall0XSteps11.s212 hp hcw, r.s217, r.sch, r.s1393,
    NewCall0XSteps11.s1438 hp hcw, r.s1442⟩

end

end X86.Pilot.NewCall0XRest8

namespace X86.Pilot

@[expose] public section

/-- `__aggregate_with`'s witness task (`New_call`): its contract at its address in the program, given the child and
leanSPHINCS branches, the C library, a nonempty registry and the leanXMSS branch's steps left. -/
theorem newCall0X8 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hsz : 0 < AllocModel.size) {Pc Ps : MachineData → Prop} {RVc RVs : NewCall0Model.SlotV}
    {BLc BLs : NewCall0Model.SlotB}
    (hc : NewCall0Model.ChildOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs))
    (hx : NewCall0XRest8.Rest8 X86.Code.F.New_call.offset)
    (hs : NewCall0Model.SphOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs)) :
    Spec (Host.addrOf X86.Code.F.New_call.offset) (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg Pc Ps m)
      (NewCall0Model.Post (NewCall0XModel.RVg RVc RVs) (NewCall0XModel.BLg BLc BLs)) :=
  newCall0X7 h hlibc hsz hc (NewCall0XRest8.rest_of (X86.Code.F.New_call.placed h)
    (Spec.at_entry (X86.Code.F.Wots_codeword.placed h) X86.Code.F.Wots_codeword.entry_at (wotsCodeword h)) hx) hs

end

end X86.Pilot
