module

public import X86.Pilot.NewCall0XProgram10
public import X86.Pilot.NewCall0XSteps15
public import X86.Pilot.NewCall0XSteps16
public import X86.Pilot.DropCall3Program

/-!
# `__aggregate_with`'s witness task in the program, its leanXMSS arm with both codewords' tests

`newCall0X10` with the codewords' tests discharged (`NewCall0XSteps16.s217`, `NewCall0XSteps15.s1442`, by `drop_d5`
and `memcpy`): the leanXMSS branch from the steps left (`NewCall0XRest11.Rest11`).
-/

namespace X86.Pilot.NewCall0XRest11

open X86.AllocModel X86.Pilot.NewCall0XComp X86.Code.F.New_call

@[expose] public section

variable [AllocModel] [XHost]

/-- The leanXMSS branch's steps not yet proved. -/
structure Rest11 (k : Nat) : Prop where
  s42 : S42 k
  s153 : S153 k
  s158 : S158 k
  s168 : S168 k
  s174 : S174 k
  sch : SCh k

/-- The steps `NewCall0XRest10.Rest10` names, from those left, the streams' drop and `memcpy`. -/
theorem rest_of {k : Nat} (hp : X86.Placed code k)
    (hdv : X86.Spec (Labels.label X86.Code.F.Drop_5.sym) Drop5.Pre Drop5.Post)
    (hmc : X86.Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) (r : Rest11 k) : NewCall0XRest10.Rest10 k :=
  ⟨r.s42, r.s153, r.s158, r.s168, r.s174, NewCall0XSteps16.s217 hp hdv hmc, r.sch, NewCall0XSteps15.s1442 hp hdv⟩

end

end X86.Pilot.NewCall0XRest11

namespace X86.Pilot

@[expose] public section

/-- `__aggregate_with`'s witness task (`New_call`): its contract at its address in the program, given the child and
leanSPHINCS branches, the C library, a nonempty registry and the leanXMSS branch's steps left. -/
theorem newCall0X11 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hsz : 0 < AllocModel.size) {Pc Ps : MachineData → Prop} {RVc RVs : NewCall0Model.SlotV}
    {BLc BLs : NewCall0Model.SlotB}
    (hc : NewCall0Model.ChildOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs))
    (hx : NewCall0XRest11.Rest11 X86.Code.F.New_call.offset)
    (hs : NewCall0Model.SphOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs)) :
    Spec (Host.addrOf X86.Code.F.New_call.offset) (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg Pc Ps m)
      (NewCall0Model.Post (NewCall0XModel.RVg RVc RVs) (NewCall0XModel.BLg BLc BLs)) :=
  newCall0X10 h hlibc hsz hc (NewCall0XRest11.rest_of (X86.Code.F.New_call.placed h)
    (Spec.at_entry (X86.Code.F.Drop_5.placed h) X86.Code.F.Drop_5.entry_at (drop_d5 h hlibc)) (memcpy h) hx) hs

end

end X86.Pilot
