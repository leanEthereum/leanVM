module

public import X86.Pilot.MTLiftS
public import X86.Cfg.SpecWProgram5
public import X86.Pilot.FoldDispFam
public import X86.Pilot.FoldReduceTasks

/-!
# Families' tasks with their stores named (`TasksWS`), 1

A `SpecW` names its stores in its write set (`SpecW.specWS`), so a family's `TasksWS` is `MTLiftS.tasksWS_of` over
the task's confined contract in the program: the family's `pre_of` and `out_of`, and the task's write set inside the
range's outputs and the task's stack (`wt_*`).

`Lanes::fold` (`FoldDispFam.famB`, `New_call_33`, `ProgramW.foldTaskW`); the grinding family (`FoldReduce.famG`,
`New_call_29`, `ProgramW.grindTaskW`).
-/

namespace X86.Pilot.T0SpecWS

open X86 X86.Sym X86.Pilot.DispatchKit X86.Pilot.MTLiftS
open X86.End (stackWin)

@[expose] public section

variable [XHostV]

/-! ## `Lanes::fold` -/

section

open X86.Pilot.FoldDispFam X86.Pilot.FoldDispVal

/-- `New_call_33`'s write set lies in the family's: the range's chunks and the task's stack. -/
theorem wt_fold {m m1 : MachineData} {s e : Nat} (hA : At m) (hi : TaskIn famB m s e m1) (hs : s < e)
    (he : e ≤ nOf m) {p : BitVec 64} (hp : NC33Model.Wt m1 p) : TaskW famB m s e m1 p := by
  have hs1 := sOf_eq hA hi hs he
  have he1 := eOf_eq hA hi he
  have hS := same hA hi
  have hout : NC33Model.oA m1 = rowQ m s := by
    unfold NC33Model.oA NC33Model.outE rowQ; rw [hS.out, hs1]
  rcases hp with hp | hp
  · rw [hout, hs1, he1] at hp
    exact .inl ⟨he, hp⟩
  · refine .inr ?_
    have hk : StackOk m1 1376 := hi.stack
    obtain ⟨h1, h2, -⟩ := hk
    have e1 : (NC33Model.T m1).toNat = (rspOf m1).toNat - 1368 := toNat_below (by omega)
    have e2 : (stackWin 1376 m1).toNat = (rspOf m1).toNat - 1376 := toNat_below h1
    show InRange (stackWin 1376 m1) 1376 p
    have h' := (inRange_iff (x := NC33Model.T m1) (n := 1368) (by rw [e1]; omega)).mp hp
    rw [e1, show (rspOf m1).toNat - 1368 + 1368 = (rspOf m1).toNat by omega] at h'
    obtain ⟨a, b⟩ := h'
    refine (inRange_iff (x := stackWin 1376 m1) (n := 1376) (by rw [e2]; omega)).mpr ?_
    rw [e2, show (rspOf m1).toNat - 1376 + 1376 = (rspOf m1).toNat by omega]
    exact ⟨Nat.le_trans (Nat.sub_le_sub_left (by decide) _) a, b⟩

/-- **`Lanes::fold`'s tasks, their stores named**, from `New_call_33`'s contract at the closure's code pointer. -/
theorem tasksWS_fold {m : MachineData} {a : Int64}
    (h33 : SpecWS a NC33Model.Pre NC33Model.Wt NC33Model.Post) (hc : callOf m = a) (hA : At m) :
    TasksWS famB m := by
  subst hc
  exact tasksWS_of h33 (fun _ _ _ hs he hi ↦ pre_of hA hi hs he) (fun _ _ _ _ hs he hi hp ↦ wt_fold hA hi hs he hp)
    fun _ _ _ _ hs he hi hq ↦ ⟨(out_of hA hi hs he hq).1, (out_of hA hi hs he hq).2.2⟩

/-- **`Lanes::fold`'s tasks in the program**, no hypothesis beyond the call site. -/
theorem tasksWS_fold_prog (h : Host.prog = X86.Code.prog) {m : MachineData}
    (hc : callOf m = Host.addrOf X86.Code.F.New_call_e2812849.offset) (hA : At m) : TasksWS famB m :=
  tasksWS_fold (ProgramW.foldTaskW h).specWS hc hA

end

/-! ## The grinding family -/

section

open X86.Pilot.FoldReduce

variable [AllocModel] {D : Nat} {m d : MachineData} {q : BitVec 64}

/-- `New_call_29`'s write set lies in the family's: the range's slots and the task's stack. -/
theorem wt_grind (h : Pre D m) (hA : AtCall D m q d) {s e : Nat} {m1 : MachineData}
    (hi : TaskIn famG d s e m1) (hs : s < e) (he : e ≤ nb m) {p : BitVec 64} (hp : GrindTask.Wt m1 p) :
    TaskW famG d s e m1 p := by
  have hS := same h hA hi hs he
  have hO := outR_eq h hA hi hs he
  rcases hp with hp | hp
  · rw [hO, hS.e, hS.s] at hp
    exact .inl (oIn h hA he hp)
  · exact .inr hp

/-- **The grinding family's tasks, their stores named**, from `New_call_29`'s contract at the code pointer. -/
theorem tasksWS_grind (h : Pre D m) (hA : AtCall D m q d) {a : Int64}
    (hG : SpecWS a GrindTask.Pre GrindTask.Wt GrindTask.Post) (hc : callOf d = a) : TasksWS famG d := by
  subst hc
  have hn : nOf d = nb m := (vals h hA).n
  exact tasksWS_of hG (fun _ _ _ hs he hi ↦ pre_of h hA hi hs (hn ▸ he))
    (fun _ _ _ _ hs he hi hp ↦ wt_grind h hA hi hs (hn ▸ he) hp)
    fun _ _ _ _ hs he hi hq ↦ ⟨(out_of h hA hi hs (hn ▸ he) hq).1, (out_of h hA hi hs (hn ▸ he) hq).2.2⟩

/-- **The grinding family's tasks in the program.** -/
theorem tasksWS_grind_prog (hp : Host.prog = X86.Code.prog) (h : Pre D m) (hA : AtCall D m q d)
    (hc : callOf d = Host.addrOf X86.Code.F.New_call_6d209e4f.offset) : TasksWS famG d :=
  tasksWS_grind h hA (ProgramW.grindTaskW hp).specWS hc

end

end

end X86.Pilot.T0SpecWS
