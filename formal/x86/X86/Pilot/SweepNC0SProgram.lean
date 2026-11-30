module

public import X86.Pilot.NewCall0XProgram
public import X86.Pilot.NewCall0SSteps1
public import X86.Pilot.NewCall0SSteps2
public import X86.Pilot.NewCall0SSteps3
public import X86.Pilot.NewCall0SSteps4
public import X86.Pilot.NewCall0SSteps8
public import X86.Pilot.NewCall0SSteps9
public import X86.Pilot.NewCall0SSteps10
public import X86.Pilot.NewCall0SSteps11
public import X86.Pilot.NewCall0SSteps12
public import X86.Pilot.NewCall0SSteps13
public import X86.Pilot.NewCall0SSteps14
public import X86.Pilot.NewCall0SSteps15
public import X86.Pilot.NewCall0SSteps16
public import X86.Pilot.NewCall0SSteps17
public import X86.Pilot.NewCall0SSteps18
public import X86.Pilot.NewCall0SSteps19
public import X86.Pilot.NewCall0SSteps20
public import X86.Pilot.NewCall0SSteps21
public import X86.Pilot.NewCall0SSteps22
public import X86.Pilot.NewCall0SSteps23
public import X86.Pilot.NewCall0SSteps24
public import X86.Pilot.NewCall0SSteps25
public import X86.Pilot.NewCall0SSteps26
public import X86.Pilot.NewCall0SSteps28
public import X86.Pilot.NewCall0SSteps29
public import X86.Pilot.NewCall0SSteps30
public import X86.Pilot.NewCall0SSteps31
public import X86.Pilot.NewCall0SSteps32
public import X86.Pilot.NewCall0SSteps34
public import X86.Pilot.NewCall0SSteps35
public import X86.Pilot.NewCall0SSteps37
public import X86.Pilot.NewCall0SSteps38
public import X86.Pilot.NewCall0SSteps39
public import X86.Pilot.NewCall0SS42c
public import X86.Pilot.DropCall3Program
public import X86.Pilot.SweepKProgram
public import X86.Pilot.SweepPSProgram
public import X86.Pilot.SweepSTLvProgram

/-!
# `__aggregate_with`'s witness task in the program, its leanXMSS and leanSPHINCS arms by steps

`newCall0X` with the leanSPHINCS branch from its steps (`NewCall0SComp.Steps`): the slots' meaning
`NewCall0XModel.RVg` with a leanSPHINCS slot's `lean_sphincs_hints` result (`NewCall0SModel.RVs`), the precondition
`NewCall0XModel.Pg` with `NewCall0SModel.PS`; the child's meaning and precondition still parameters (`newCall0XS`).
All the leanSPHINCS steps are discharged in the program (`steps_of`, their callees `memset`, `memcpy`,
`Hasher::update`, `finalize`, `th`, `path_range`, `Hints::push`, `push_packed` and the streams' drop by their program
theorems, `malloc` and `free` by libc's; `newCall0XSP`). `Rest` is empty; `newCall0XSR` keeps its former signature
for its callers.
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

/-- **The steps not yet proved**: none. -/
structure Rest (k : Nat) : Prop

/-- **The steps**, in the program. -/
theorem steps_of (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    NewCall0SComp.Steps X86.Code.F.New_call.offset := by
  have hp := X86.Code.F.New_call.placed h
  have hup := Spec.at_entry (X86.Code.F.Update.placed h) X86.Code.F.Update.entry_at (hasherUpdate h)
  have hfin := Spec.at_entry (X86.Code.F.Finalize.placed h) X86.Code.F.Finalize.entry_at (finalize h)
  have hph := fun hsz => hintsPushLv h hlibc hsz (Nat.le_refl _)
  have hpp := hintsPushPackedPk h hlibc
  have hpr := Spec.at_entry (X86.Code.F.Scheme_path_range.placed h) X86.Code.F.Scheme_path_range.entry_at
    (pathRange h)
  have hth := Spec.at_entry (X86.Code.F.Hash_th.placed h) X86.Code.F.Hash_th.entry_at (hashTh h)
  have hfi := Spec.at_entry (X86.Code.F.From_iter.placed h) X86.Code.F.From_iter.entry_at (fromIterGp h hlibc)
  have hdh := Spec.at_entry (X86.Code.F.Hints_digit_hints.placed h) X86.Code.F.Hints_digit_hints.entry_at
    (hintsDigitHints h hlibc)
  have hdv := Spec.at_entry (X86.Code.F.Drop_5.placed h) X86.Code.F.Drop_5.entry_at (drop_d5 h hlibc)
  exact {
    s42 := NewCall0SS42c.s42 hp hpp, s520 := NewCall0SSteps2.s520 hp (memset h), s527 := NewCall0SSteps3.s527 hp hup,
    s531 := NewCall0SSteps3.s531 hp hup, s536 := NewCall0SSteps3.s536 hp hup, s540 := NewCall0SSteps3.s540 hp hup,
    s544 := NewCall0SSteps1.s544 hp, s549 := NewCall0SSteps4.s549 hp (memcpy h), s557 := NewCall0SSteps8.s557 hp hup,
    s562 := NewCall0SSteps8.s562 hp hfin, s565 := NewCall0SSteps39.s565 hp (memcpy h),
    s624 := NewCall0SSteps30.s624 hp hfi, s628 := NewCall0SSteps17.s628 hp hph, s634 := NewCall0SSteps1.s634 hp,
    s635 := NewCall0SSteps18.s635 hp hpp, s641 := NewCall0SSteps26.s641 hp, s654 := NewCall0SSteps32.s654 hp hth,
    s678 := NewCall0SSteps10.s678 hp, s682 := NewCall0SSteps12.s682 hp hlibc.mallocOk,
    s704 := NewCall0SSteps15.s704 hp hph, s720 := NewCall0SSteps19.s720 hp hth,
    s740 := NewCall0SSteps35.s740 hp (memcpy h), s761 := NewCall0SSteps21.s761 hp hth,
    s775 := NewCall0SSteps10.s775 hp, s782 := NewCall0SSteps37.s782 hp (memset h),
    s790 := NewCall0SSteps37.s790 hp (memset h), s831 := NewCall0SSteps5.s831 hp hup,
    s835 := NewCall0SSteps5.s835 hp hup, s839 := NewCall0SSteps6.s839 hp (memcpy h),
    s843 := NewCall0SSteps5.s843 hp hup, s847 := NewCall0SSteps6.s847 hp (memcpy h),
    s851 := NewCall0SSteps7.s851 hp hup, s858 := NewCall0SSteps7.s858 hp hfin, s861 := NewCall0SSteps38.s861 hp hdv,
    s895 := NewCall0SSteps34.s895 hp (memcpy h), s917 := NewCall0SSteps23.s917 hp hth,
    s938 := NewCall0SSteps33.s938 hp (memcpy h), s959 := NewCall0SSteps22.s959 hp hth,
    s974 := NewCall0SSteps31.s974 hp hfi, s1019 := NewCall0SSteps17.s1019 hp hph,
    s1024 := NewCall0SSteps29.s1024 hp hdh, s1029 := NewCall0SSteps11.s1029 hp,
    s1038 := NewCall0SSteps14.s1038 hp hlibc.mallocOk, s1043 := NewCall0SSteps27.s1043 hp hph,
    s1055 := NewCall0SSteps28.s1055 hp hlibc.free, s1063 := NewCall0SSteps10.s1063 hp,
    s1067 := NewCall0SSteps18.s1067 hp hpp, s1074 := NewCall0SSteps24.s1074 hp hpr, s1079 := NewCall0SSteps10.s1079 hp,
    s1092 := NewCall0SSteps13.s1092 hp hlibc.mallocOk, s1109 := NewCall0SSteps16.s1109 hp hph,
    s1123 := NewCall0SSteps20.s1123 hp hth, s1138 := NewCall0SSteps25.s1138 hp,
    s1233 := NewCall0SSteps9.s1233 hp hlibc.free, s1237 := NewCall0SSteps9.s1237 hp }

end

end NewCall0SProgram

@[expose] public section

/-- **`__aggregate_with`'s witness task** with its leanSPHINCS steps discharged: given the child branch and the
leanXMSS steps. -/
theorem newCall0XSP [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {Pc : MachineData → Prop} {RVc : NewCall0Model.SlotV} {BLc : NewCall0Model.SlotB}
    (hc : NewCall0Model.ChildOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc NewCall0SModel.PS)
      (NewCall0XModel.RVg RVc NewCall0SModel.RVs) (NewCall0XModel.BLg BLc NewCall0SModel.BLs))
    (hx : NewCall0XComp.Steps X86.Code.F.New_call.offset) :
    Spec (Host.addrOf X86.Code.F.New_call.offset)
      (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg Pc NewCall0SModel.PS m)
      (NewCall0Model.Post (NewCall0XModel.RVg RVc NewCall0SModel.RVs)
        (NewCall0XModel.BLg BLc NewCall0SModel.BLs)) :=
  newCall0XS h hc hx (NewCall0SProgram.steps_of h hlibc)

/-- `newCall0XSP` with the former `Rest` argument (now empty). -/
theorem newCall0XSR [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {Pc : MachineData → Prop} {RVc : NewCall0Model.SlotV} {BLc : NewCall0Model.SlotB}
    (hc : NewCall0Model.ChildOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc NewCall0SModel.PS)
      (NewCall0XModel.RVg RVc NewCall0SModel.RVs) (NewCall0XModel.BLg BLc NewCall0SModel.BLs))
    (hx : NewCall0XComp.Steps X86.Code.F.New_call.offset)
    (_hr : NewCall0SProgram.Rest X86.Code.F.New_call.offset) :
    Spec (Host.addrOf X86.Code.F.New_call.offset)
      (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg Pc NewCall0SModel.PS m)
      (NewCall0Model.Post (NewCall0XModel.RVg RVc NewCall0SModel.RVs)
        (NewCall0XModel.BLg BLc NewCall0SModel.BLs)) :=
  newCall0XSP h hlibc hc hx

end

end X86.Pilot
