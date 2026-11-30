module

public import X86.Pilot.NewCall0XProgram13
public import X86.Pilot.NewCall0XChSteps1
public import X86.Pilot.NewCall0XChSteps2
public import X86.Pilot.NewCall0XChSteps3

/-!
# `__aggregate_with`'s witness task in the program, its leanXMSS arm with `chain_ends`' loop split

`newCall0X13` with `chain_ends`' loop (`NewCall0XComp.SCh`) from its steps (`NewCall0XChComp.sch_of`), those proved
discharged (`NewCall0XChSteps1.t241`, `t242`, `NewCall0XChSteps2.t317e`, `t367`, `NewCall0XChSteps3.t329`, `t474`):
the leanXMSS branch from the loop's steps left (`NewCall0XChRest14.Rest14`).
-/

namespace X86.Pilot.NewCall0XChRest14

open X86.AllocModel X86.Pilot.NewCall0XChComp X86.Code.F.New_call

@[expose] public section

variable [AllocModel] [XHost]

/-- `chain_ends`' loop's steps not yet proved. -/
structure Rest14 (k : Nat) : Prop where
  t247 : T247 k
  t256 : T256 k
  t268 : T268 k
  t283 : T283 k
  t342 : T342 k
  t355 : T355 k
  t425 : T425 k
  t442 : T442 k
  t453 : T453 k
  t457 : T457 k
  t478 : T478 k
  t292 : T292 k
  t317 : T317 k
  t321 : T321 k
  t334 : T334 k
  t374 : T374 k
  t388 : T388 k
  t393 : T393 k
  t401 : T401 k

/-- The loop's steps from those left. -/
theorem steps_of {k : Nat} (hp : X86.Placed code k) (r : Rest14 k) : ChSteps k :=
  ⟨NewCall0XChSteps1.t241 hp, NewCall0XChSteps1.t242 hp, r.t247, r.t256, r.t268, r.t283, r.t342, r.t355, r.t425,
    r.t442, r.t453, r.t457, NewCall0XChSteps3.t474 hp, r.t478, r.t292, NewCall0XChSteps2.t317e hp, r.t317, r.t321,
    NewCall0XChSteps3.t329 hp, r.t334, NewCall0XChSteps2.t367 hp, r.t374, r.t388, r.t393, r.t401⟩

end

end X86.Pilot.NewCall0XChRest14

namespace X86.Pilot

@[expose] public section

/-- `__aggregate_with`'s witness task (`New_call`): its contract at its address in the program, given the child and
leanSPHINCS branches, the C library, a nonempty registry and `chain_ends`' loop's steps left on the leanXMSS
branch. -/
theorem newCall0X14 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hsz : 0 < AllocModel.size) {Pc Ps : MachineData → Prop} {RVc RVs : NewCall0Model.SlotV}
    {BLc BLs : NewCall0Model.SlotB}
    (hc : NewCall0Model.ChildOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs))
    (hx : NewCall0XChRest14.Rest14 X86.Code.F.New_call.offset)
    (hs : NewCall0Model.SphOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs)) :
    Spec (Host.addrOf X86.Code.F.New_call.offset) (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg Pc Ps m)
      (NewCall0Model.Post (NewCall0XModel.RVg RVc RVs) (NewCall0XModel.BLg BLc BLs)) :=
  newCall0X13 h hlibc hsz hc
    (NewCall0XChComp.sch_of (NewCall0XChRest14.steps_of (X86.Code.F.New_call.placed h) hx)) hs

end

end X86.Pilot
