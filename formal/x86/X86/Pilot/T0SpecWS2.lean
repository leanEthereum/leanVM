module

public import X86.Pilot.MTLiftS
public import X86.Cfg.SpecWProgram2
public import X86.Cfg.SpecWProgram
public import X86.Pilot.LayoutBuildQfFam
public import X86.Pilot.LayoutBuildGpFam
public import X86.Pilot.WitPFill16
public import X86.Pilot.WhirCommitPBFam

/-!
# Families' tasks with their stores named (`TasksWS`), 2

As `T0SpecWS1`: `filled`'s three families (`LayoutBuild.qfF`, `New_call_21`; `WitPFill.fF`, `New_call_2`;
`FillFam.fam`, `New_call_34`) and `g_powers`' (`LayoutBuild.gpF`, `New_call_40`).
-/

namespace X86.Pilot.T0SpecWS

open X86 X86.Sym X86.Pilot.DispatchKit X86.Pilot.MTLiftS
open X86.End (stackWin)

@[expose] public section

variable [XHostV]

/-! ## `filled`, 8-byte slots -/

section

open X86.Pilot.LayoutBuild

variable {d m1 : MachineData} {C Q : BitVec 64} {n s e : Nat}

omit [XHostV] in
/-- `New_call_21`'s write set lies in the family's: the range's slots. -/
theorem wt_qf (hD : QfD d C Q n) (hi : TaskIn qfF d s e m1) (hs : s < e) (he : e ≤ nOf d) {p : BitVec 64}
    (hp : Filled.Wt m1 p) : TaskW qfF d s e m1 p := by
  obtain ⟨hs1, he1, hb1, -, -⟩ := qf_se hD hi hs he
  refine .inl ⟨he, ?_⟩
  show InRange (word d.dmem (dataOf d + _) + _) _ p
  unfold Filled.Wt Filled.outOf at hp
  rw [hb1, hs1, he1] at hp
  rw [hD.base]
  exact hp

/-- **`filled`'s tasks (8-byte slots), their stores named.** -/
theorem tasksWS_qf {a : Int64} (h21 : SpecWS a Filled.Pre Filled.Wt Filled.Post) (hD : QfD d C Q n)
    (hc : callOf d = a) : TasksWS qfF d := by
  subst hc
  exact tasksWS_of h21 (fun _ _ _ hs he hi ↦ qf_pre hD hi hs he) (fun _ _ _ _ hs he hi hp ↦ wt_qf hD hi hs he hp)
    fun _ _ _ _ hs he hi hq ↦ ⟨(qf_out hD hi hs he hq).1, (qf_out hD hi hs he hq).2.2⟩

theorem tasksWS_qf_prog (h : Host.prog = X86.Code.prog) (hD : QfD d C Q n)
    (hc : callOf d = Host.addrOf X86.Code.F.New_call_02b4ebba.offset) : TasksWS qfF d :=
  tasksWS_qf (ProgramW.filledTaskW h).specWS hD hc

end

/-! ## `g_powers` -/

section

open X86.Pilot.LayoutBuild

variable {d m1 : MachineData} {G : BitVec 64} {n s e : Nat}

/-- `New_call_40`'s write set lies in the family's: the range's slots and the task's stack. -/
theorem wt_gp (hD : GpD d G n) (hi : TaskIn gpF d s e m1) (hs : s < e) (he : e ≤ nOf d) {p : BitVec 64}
    (hp : GPowersTask.Wt m1 p) : TaskW gpF d s e m1 p := by
  obtain ⟨hs1, he1, hb1⟩ := gp_se hD hi hs he
  rcases hp with hp | hp
  · refine .inl ⟨he, ?_⟩
    show InRange (word d.dmem (dataOf d) + _) _ p
    unfold GPowersTask.outOf at hp
    rw [hb1, hs1, he1] at hp
    rw [hD.clo]
    exact hp
  · exact .inr hp

/-- **`g_powers`' tasks, their stores named.** -/
theorem tasksWS_gp {a : Int64} (h40 : SpecWS a GPowersTask.Pre GPowersTask.Wt GPowersTask.Post) (hD : GpD d G n)
    (hc : callOf d = a) : TasksWS gpF d := by
  subst hc
  exact tasksWS_of h40 (fun _ _ _ hs he hi ↦ gp_pre hD hi hs he) (fun _ _ _ _ hs he hi hp ↦ wt_gp hD hi hs he hp)
    fun _ _ _ _ hs he hi hq ↦ ⟨(gp_out hD hi hs he hq).1, (gp_out hD hi hs he hq).2.2⟩

theorem tasksWS_gp_prog (h : Host.prog = X86.Code.prog) (hD : GpD d G n)
    (hc : callOf d = Host.addrOf X86.Code.F.New_call_390ccfe5.offset) : TasksWS gpF d :=
  tasksWS_gp (ProgramW.gPowersTaskW h).specWS hD hc

end

/-! ## `filled`, 16-byte slots -/

section

open X86.Pilot.WitPFill

variable {d m1 : MachineData} {C Q : BitVec 64} {n s e : Nat}

omit [XHostV] in
/-- `New_call_2`'s write set lies in the family's: the range's slots. -/
theorem wt_f16 (hD : FD d C Q n) (hi : TaskIn fF d s e m1) (hs : s < e) (he : e ≤ nOf d) {p : BitVec 64}
    (hp : Filled16b.Wt m1 p) : TaskW fF d s e m1 p := by
  obtain ⟨hs1, he1, hb1, -⟩ := f_se hD hi hs he
  refine .inl ⟨he, ?_⟩
  show InRange (word d.dmem (dataOf d + _) + _) _ p
  unfold Filled16b.Wt Filled16b.outOf at hp
  rw [hb1, hs1, he1] at hp
  rw [hD.base]
  exact hp

/-- **`filled`'s tasks (16-byte slots), their stores named.** -/
theorem tasksWS_f16 {a : Int64} (h2 : SpecWS a Filled16b.Pre Filled16b.Wt Filled16b.Post) (hD : FD d C Q n)
    (hc : callOf d = a) : TasksWS fF d := by
  subst hc
  exact tasksWS_of h2 (fun _ _ _ hs he hi ↦ f_pre hD hi hs he) (fun _ _ _ _ hs he hi hp ↦ wt_f16 hD hi hs he hp)
    fun _ _ _ _ hs he hi hq ↦ ⟨(f_out hD hi hs he hq).1, (f_out hD hi hs he hq).2.2⟩

theorem tasksWS_f16_prog (h : Host.prog = X86.Code.prog) (hD : FD d C Q n)
    (hc : callOf d = Host.addrOf X86.Code.F.New_call_bc1a32db.offset) : TasksWS fF d :=
  tasksWS_f16 (ProgramW.filled16bTaskW h).specWS hD hc

end

/-! ## `filled`, 32-byte slots -/

section

open X86.Pilot.FillFam

variable {m m1 : MachineData} {s e : Nat}

omit [XHostV] in
/-- `New_call_34`'s write set lies in the family's: the range's slots. -/
theorem wt_f32 (hA : At m) (hi : TaskIn fam m s e m1) (hs : s < e) (he : e ≤ nOf m) {p : BitVec 64}
    (hp : Filled32.Wt m1 p) : TaskW fam m s e m1 p := by
  have hs1 := sOf_eq hA hi hs he
  have he1 := eOf_eq hi he
  have hout := out_eq hA hi hs he
  refine .inl ⟨he, ?_⟩
  unfold Filled32.Wt at hp
  rw [hout, hs1, he1] at hp
  exact hp

/-- **`filled`'s tasks (32-byte slots), their stores named.** -/
theorem tasksWS_f32 {a : Int64} (h34 : SpecWS a Filled32.Pre Filled32.Wt Filled32.Post) (hc : callOf m = a)
    (hA : At m) : TasksWS fam m := by
  subst hc
  exact tasksWS_of h34 (fun _ _ _ hs he hi ↦ pre_of hA hi hs he) (fun _ _ _ _ hs he hi hp ↦ wt_f32 hA hi hs he hp)
    fun _ _ _ _ hs he hi hq ↦ ⟨(out_of hA hi hs he hq).1, (out_of hA hi hs he hq).2.2⟩

theorem tasksWS_f32_prog (h : Host.prog = X86.Code.prog)
    (hc : callOf m = Host.addrOf X86.Code.F.New_call_2d27f094.offset) (hA : At m) : TasksWS fam m :=
  tasksWS_f32 (ProgramW.filled32TaskW h).specWS hc hA

end

end

end X86.Pilot.T0SpecWS
