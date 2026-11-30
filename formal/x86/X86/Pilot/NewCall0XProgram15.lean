module

public import X86.Pilot.NewCall0XProgram14
public import X86.Pilot.NewCall0XChSteps4
public import X86.Pilot.NewCall0XChSteps8

/-!
# `__aggregate_with`'s witness task in the program, its leanXMSS arm with `chain_ends`' frees, allocations and ends

`newCall0X14` with `chain_ends`' loop steps `t317`, `t388`, `t393` (`free`), `t321`, `t342`, `t457`
(`__rust_alloc`), `t355`, `t401` (`memcpy`) discharged: the leanXMSS branch from the steps left
(`NewCall0XChRest15.Rest15`).
-/

namespace X86.Pilot.NewCall0XChRest15

open X86.AllocModel X86.Pilot.NewCall0XChComp X86.Code.F.New_call

@[expose] public section

variable [AllocModel] [XHost]

/-- `chain_ends`' loop's steps not yet proved. -/
structure Rest15 (k : Nat) : Prop where
  t247 : T247 k
  t256 : T256 k
  t268 : T268 k
  t283 : T283 k
  t425 : T425 k
  t442 : T442 k
  t453 : T453 k
  t478 : T478 k
  t292 : T292 k
  t334 : T334 k
  t374 : T374 k

/-- `Rest14` from those left. -/
theorem rest14_of (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {k : Nat} (hp : X86.Placed code k)
    (r : Rest15 k) : NewCall0XChRest14.Rest14 k :=
  have hra := Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
    (rustAllocNN h hlibc)
  ⟨r.t247, r.t256, r.t268, r.t283, NewCall0XChSteps5.t342 hp hra, NewCall0XChSteps6.t355 hp, r.t425, r.t442,
    r.t453, NewCall0XChSteps7.t457 hp hra, r.t478, r.t292, NewCall0XChSteps4.t317 hp hlibc.free,
    NewCall0XChSteps5.t321 hp hra, r.t334, r.t374, NewCall0XChSteps4.t388 hp hlibc.free,
    NewCall0XChSteps4.t393 hp hlibc.free, NewCall0XChSteps8.t401 hp (memcpy h)⟩

end

end X86.Pilot.NewCall0XChRest15

namespace X86.Pilot

@[expose] public section

/-- `__aggregate_with`'s witness task (`New_call`): its contract at its address in the program, given the child and
leanSPHINCS branches, the C library, a nonempty registry and `chain_ends`' loop's steps left on the leanXMSS
branch. -/
theorem newCall0X15 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hsz : 0 < AllocModel.size) {Pc Ps : MachineData → Prop} {RVc RVs : NewCall0Model.SlotV}
    {BLc BLs : NewCall0Model.SlotB}
    (hc : NewCall0Model.ChildOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs))
    (hx : NewCall0XChRest15.Rest15 X86.Code.F.New_call.offset)
    (hs : NewCall0Model.SphOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs)) :
    Spec (Host.addrOf X86.Code.F.New_call.offset) (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg Pc Ps m)
      (NewCall0Model.Post (NewCall0XModel.RVg RVc RVs) (NewCall0XModel.BLg BLc BLs)) :=
  newCall0X14 h hlibc hsz hc
    (NewCall0XChRest15.rest14_of h hlibc (X86.Code.F.New_call.placed h) hx) hs

end

end X86.Pilot
