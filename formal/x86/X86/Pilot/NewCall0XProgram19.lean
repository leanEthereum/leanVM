module

public import X86.Pilot.NewCall0XProgram18
public import X86.Pilot.NewCall0XChHmSteps2

/-!
# `__aggregate_with`'s witness task in the program, its leanXMSS arm whole

`newCall0X18` with `chain_ends`' last steps discharged: `t478` (the zero fill, `hash_many` of the round's inputs) and
`t292` (`hash_many` of none), `hash_many`'s contract at its address. The leanXMSS branch takes no step hypothesis;
it needs the labels `hash_many` reads (`NewCall0XChHmLab.Lab`, which `Lab.of_atBinary` gives where every data item is
at its address in the binary) and live blocks ending at an address (`Sd.TopOk`).
-/

namespace X86.Pilot

@[expose] public section

/-- **`__aggregate_with`'s witness task** (`New_call`): its contract at its address in the program, given the child
and leanSPHINCS branches, the C library, a nonempty registry, the labels `hash_many` reads and live blocks ending at
an address. -/
theorem newCall0X19 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hsz : 0 < AllocModel.size) (hL : NewCall0XChHmLab.Lab) (htop : Sd.TopOk) {Pc Ps : MachineData → Prop}
    {RVc RVs : NewCall0Model.SlotV} {BLc BLs : NewCall0Model.SlotB}
    (hc : NewCall0Model.ChildOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs))
    (hs : NewCall0Model.SphOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc Ps) (NewCall0XModel.RVg RVc RVs)
      (NewCall0XModel.BLg BLc BLs)) :
    Spec (Host.addrOf X86.Code.F.New_call.offset) (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg Pc Ps m)
      (NewCall0Model.Post (NewCall0XModel.RVg RVc RVs) (NewCall0XModel.BLg BLc BLs)) :=
  newCall0X18 h hlibc hsz hc ⟨NewCall0XChHmSteps.t478 (X86.Code.F.New_call.placed h) hhm hL htop,
    NewCall0XChHmSteps2.t292 (X86.Code.F.New_call.placed h) hhm hL⟩ hs
  where
    hhm := Spec.at_entry (X86.Code.F.Lanes_hash_many_from_state_uninit.placed h)
      X86.Code.F.Lanes_hash_many_from_state_uninit.entry_at (hashMany h)

end

end X86.Pilot
