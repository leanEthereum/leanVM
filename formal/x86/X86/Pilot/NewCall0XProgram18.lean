module

public import X86.Pilot.NewCall0XProgram17
public import X86.Pilot.NewCall0XChSteps13
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.NewCall0XChSteps15
public import X86.Pilot.SpecExtendLvProgram

/-!
# `__aggregate_with`'s witness task in the program, its leanXMSS arm with `chain_ends`' collection

`newCall0X17` with `chain_ends`' loop steps `t268` (`grow_amortized`), `t425`, `t442`, `t453` (`spec_extend`)
discharged: the leanXMSS branch from the steps left (`NewCall0XChRest18.Rest18`: the zero fill and `hash_many`).
-/

namespace X86.Pilot.NewCall0XChRest18

open X86.AllocModel X86.Pilot.NewCall0XChComp X86.Code.F.New_call

@[expose] public section

variable [AllocModel] [XHost]

/-- `chain_ends`' loop's steps not yet proved. -/
structure Rest18 (k : Nat) : Prop where
  t478 : T478 k
  t292 : T292 k

/-- `Rest17` from those left. -/
theorem rest17_of (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {k : Nat} (hp : X86.Placed code k)
    (r : Rest18 k) : NewCall0XChRest17.Rest17 k :=
  ⟨NewCall0XChSteps13.t268 hp (Spec.at_entry (X86.Code.F.Grow_amortized.placed h)
    X86.Code.F.Grow_amortized.entry_at (GrowNN.growAmortized h hlibc)),
    NewCall0XChSteps15.t425 hp hse, NewCall0XChSteps14.t442 hp hse, NewCall0XChSteps14.t453 hp hse, r.t478, r.t292⟩
  where hse := Spec.at_entry (X86.Code.F.Spec_extend.placed h) X86.Code.F.Spec_extend.entry_at (specExtendLv h hlibc)

end

end X86.Pilot.NewCall0XChRest18

namespace X86.Pilot

@[expose] public section

/-- `__aggregate_with`'s witness task (`New_call`): its contract at its address in the program, given the child and
leanSPHINCS branches, the C library, a nonempty registry and `chain_ends`' loop's steps left on the leanXMSS
branch. -/
theorem newCall0X18 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hsz : 0 < AllocModel.size) {Pc Ps : MachineData → Prop} {RVc RVs : NewCall0Model.SlotV}
    {BLc BLs : NewCall0Model.SlotB}
    (hc : NewCall0Model.ChildOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs))
    (hx : NewCall0XChRest18.Rest18 X86.Code.F.New_call.offset)
    (hs : NewCall0Model.SphOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs)) :
    Spec (Host.addrOf X86.Code.F.New_call.offset) (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg Pc Ps m)
      (NewCall0Model.Post (NewCall0XModel.RVg RVc RVs) (NewCall0XModel.BLg BLc BLs)) :=
  newCall0X17 h hlibc hsz hc (NewCall0XChRest18.rest17_of h hlibc (X86.Code.F.New_call.placed h) hx) hs

end

end X86.Pilot
