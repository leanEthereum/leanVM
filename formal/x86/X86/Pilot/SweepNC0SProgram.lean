module

public import X86.Pilot.NewCall0XProgram
public import X86.Pilot.NewCall0SSteps1
public import X86.Pilot.NewCall0SSteps2
public import X86.Pilot.NewCall0SSteps3
public import X86.Pilot.NewCall0SSteps4

/-!
# `__aggregate_with`'s witness task in the program, its leanXMSS and leanSPHINCS arms by steps

`newCall0X` with the leanSPHINCS branch from its steps (`NewCall0SComp.Steps`): the slots' meaning
`NewCall0XModel.RVg` with a leanSPHINCS slot's `lean_sphincs_hints` result (`NewCall0SModel.RVs`), the precondition
`NewCall0XModel.Pg` with `NewCall0SModel.PS`; the child's meaning and precondition still parameters (`newCall0XS`).
The leanSPHINCS steps proved so far are discharged in the program (`steps_of`, their callees `memset`, `memcpy`,
`Hasher::update` by their program theorems), the rest assumed (`Rest`, `newCall0XSR`).
-/

namespace X86.Pilot

@[expose] public section

/-- `__aggregate_with`'s witness task (`New_call`): its contract at its address in the program, given the child
branch and the leanXMSS and leanSPHINCS branches' steps. -/
theorem newCall0XS [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {Pc : MachineData → Prop}
    {RVc : NewCall0Model.SlotV} {BLc : NewCall0Model.SlotB}
    (hc : NewCall0Model.ChildOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc NewCall0SModel.PS)
      (NewCall0XModel.RVg RVc NewCall0SModel.RVs) (NewCall0XModel.BLg BLc NewCall0SModel.BLs))
    (hx : NewCall0XComp.Steps X86.Code.F.New_call.offset)
    (hs : NewCall0SComp.Steps X86.Code.F.New_call.offset) :
    Spec (Host.addrOf X86.Code.F.New_call.offset)
      (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg Pc NewCall0SModel.PS m)
      (NewCall0Model.Post (NewCall0XModel.RVg RVc NewCall0SModel.RVs)
        (NewCall0XModel.BLg BLc NewCall0SModel.BLs)) :=
  newCall0X h hc hx (NewCall0SComp.sphOk_of hs)

end

namespace NewCall0SProgram

@[expose] public section

variable [XHost] [AllocModel]

/-- **The steps not yet proved**. -/
structure Rest (k : Nat) : Prop where
  s42 : NewCall0SComp.S42 k
  s557 : NewCall0SComp.S557 k
  s562 : NewCall0SComp.S562 k
  s565 : NewCall0SComp.S565 k
  s624 : NewCall0SComp.S624 k
  s628 : NewCall0SComp.S628 k
  s635 : NewCall0SComp.S635 k
  s641 : NewCall0SComp.S641 k
  s654 : NewCall0SComp.S654 k
  s678 : NewCall0SComp.S678 k
  s682 : NewCall0SComp.S682 k
  s704 : NewCall0SComp.S704 k
  s720 : NewCall0SComp.S720 k
  s740 : NewCall0SComp.S740 k
  s761 : NewCall0SComp.S761 k
  s775 : NewCall0SComp.S775 k
  s782 : NewCall0SComp.S782 k
  s790 : NewCall0SComp.S790 k
  s831 : NewCall0SComp.S831 k
  s835 : NewCall0SComp.S835 k
  s839 : NewCall0SComp.S839 k
  s843 : NewCall0SComp.S843 k
  s847 : NewCall0SComp.S847 k
  s851 : NewCall0SComp.S851 k
  s858 : NewCall0SComp.S858 k
  s861 : NewCall0SComp.S861 k
  s895 : NewCall0SComp.S895 k
  s917 : NewCall0SComp.S917 k
  s938 : NewCall0SComp.S938 k
  s959 : NewCall0SComp.S959 k
  s974 : NewCall0SComp.S974 k
  s1019 : NewCall0SComp.S1019 k
  s1024 : NewCall0SComp.S1024 k
  s1029 : NewCall0SComp.S1029 k
  s1038 : NewCall0SComp.S1038 k
  s1043 : NewCall0SComp.S1043 k
  s1055 : NewCall0SComp.S1055 k
  s1063 : NewCall0SComp.S1063 k
  s1067 : NewCall0SComp.S1067 k
  s1074 : NewCall0SComp.S1074 k
  s1079 : NewCall0SComp.S1079 k
  s1092 : NewCall0SComp.S1092 k
  s1109 : NewCall0SComp.S1109 k
  s1123 : NewCall0SComp.S1123 k
  s1138 : NewCall0SComp.S1138 k
  s1233 : NewCall0SComp.S1233 k
  s1237 : NewCall0SComp.S1237 k

/-- **The steps**: the proved ones in the program, the rest assumed. -/
theorem steps_of (h : Host.prog = X86.Code.prog) (hr : Rest X86.Code.F.New_call.offset) :
    NewCall0SComp.Steps X86.Code.F.New_call.offset := by
  have hp := X86.Code.F.New_call.placed h
  have hup := Spec.at_entry (X86.Code.F.Update.placed h) X86.Code.F.Update.entry_at (hasherUpdate h)
  exact {
    s42 := hr.s42, s520 := NewCall0SSteps2.s520 hp (memset h), s527 := NewCall0SSteps3.s527 hp hup,
    s531 := NewCall0SSteps3.s531 hp hup, s536 := NewCall0SSteps3.s536 hp hup, s540 := NewCall0SSteps3.s540 hp hup,
    s544 := NewCall0SSteps1.s544 hp, s549 := NewCall0SSteps4.s549 hp (memcpy h), s557 := hr.s557, s562 := hr.s562,
    s565 := hr.s565, s624 := hr.s624, s628 := hr.s628, s634 := NewCall0SSteps1.s634 hp, s635 := hr.s635,
    s641 := hr.s641, s654 := hr.s654, s678 := hr.s678, s682 := hr.s682, s704 := hr.s704, s720 := hr.s720,
    s740 := hr.s740, s761 := hr.s761, s775 := hr.s775, s782 := hr.s782, s790 := hr.s790, s831 := hr.s831,
    s835 := hr.s835, s839 := hr.s839, s843 := hr.s843, s847 := hr.s847, s851 := hr.s851, s858 := hr.s858,
    s861 := hr.s861, s895 := hr.s895, s917 := hr.s917, s938 := hr.s938, s959 := hr.s959, s974 := hr.s974,
    s1019 := hr.s1019, s1024 := hr.s1024, s1029 := hr.s1029, s1038 := hr.s1038, s1043 := hr.s1043, s1055 := hr.s1055,
    s1063 := hr.s1063, s1067 := hr.s1067, s1074 := hr.s1074, s1079 := hr.s1079, s1092 := hr.s1092, s1109 := hr.s1109,
    s1123 := hr.s1123, s1138 := hr.s1138, s1233 := hr.s1233, s1237 := hr.s1237 }

end

end NewCall0SProgram

@[expose] public section

/-- `newCall0XS` with the leanSPHINCS steps proved so far discharged: given the child branch, the leanXMSS steps and
the leanSPHINCS steps not yet proved (`NewCall0SProgram.Rest`). -/
theorem newCall0XSR [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {Pc : MachineData → Prop}
    {RVc : NewCall0Model.SlotV} {BLc : NewCall0Model.SlotB}
    (hc : NewCall0Model.ChildOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc NewCall0SModel.PS)
      (NewCall0XModel.RVg RVc NewCall0SModel.RVs) (NewCall0XModel.BLg BLc NewCall0SModel.BLs))
    (hx : NewCall0XComp.Steps X86.Code.F.New_call.offset)
    (hr : NewCall0SProgram.Rest X86.Code.F.New_call.offset) :
    Spec (Host.addrOf X86.Code.F.New_call.offset)
      (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg Pc NewCall0SModel.PS m)
      (NewCall0Model.Post (NewCall0XModel.RVg RVc NewCall0SModel.RVs)
        (NewCall0XModel.BLg BLc NewCall0SModel.BLs)) :=
  newCall0XS h hc hx (NewCall0SProgram.steps_of h hr)

end

end X86.Pilot
