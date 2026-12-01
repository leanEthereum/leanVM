module

public import X86.Pilot.MTLiftS
public import X86.Cfg.SpecWProgram5
public import X86.Pilot.ConstraintsProveFoldFam

/-!
# Families' tasks with their stores named (`TasksWS`), 5

As `T0SpecWS1`: `fold_state`'s family (`ConstraintsProveFoldFam.fsF`, `New_call_f5c4ae36`), its task's confined
contract on the task's own elements (`FoldStateTask.specWR`, `PreR`, `WtR`, `PostR`) in the program
(`foldStateTaskWR`).
-/

namespace X86.Pilot.T0SpecWS

open X86 X86.Sym X86.Pilot.DispatchKit X86.Pilot.MTLiftS
open X86.End (stackWin)

@[expose] public section

variable [XHostV]

/-- **`fold_state`'s pool task on its own elements**, its callees' confined contracts discharged. -/
theorem foldStateTaskWR (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_f5c4ae36.offset) FoldStateTask.PreR FoldStateTask.WtR
      FoldStateTask.PostR :=
  FoldStateTask.specWR (X86.Code.F.New_call_f5c4ae36.placed h)
    (SpecW.at_entry (X86.Code.F.Mul_unreduced_f67eb49f.placed h) X86.Code.F.Mul_unreduced_f67eb49f.entry_at
      (ProgramW.mulUnreducedW h))
    (SpecW.at_entry (X86.Code.F.Reduce_52eedc55.placed h) X86.Code.F.Reduce_52eedc55.entry_at
      (ProgramW.accReduceW h))

/-! ## `fold_state` -/

section

open X86.Pilot.ConstraintsProveFoldFam

variable {d m1 : MachineData} {s e : Nat}

/-- `New_call_f5c4ae36`'s write set lies in the family's: the range's elements and the task's stack. -/
theorem wt_fs (h : FsOk d) (hi : TaskIn fsF d s e m1) (hs : s < e) (he : e ≤ nOf d) {p : BitVec 64}
    (hp : FoldStateTask.WtR m1 p) : TaskW fsF d s e m1 p := by
  have hS := same h hi hs he
  rcases hp with hp | hp
  · refine .inl ?_
    have hO := outR_eq hS
    show InRange (outR d s e).1 (outR d s e).2 p
    rw [← hO]
    exact hp
  · exact .inr hp

/-- **`fold_state`'s tasks, their stores named.** -/
theorem tasksWS_fs (hfs : SpecWS (callOf d) FoldStateTask.PreR FoldStateTask.WtR FoldStateTask.PostR)
    (h : FsOk d) : TasksWS fsF d :=
  tasksWS_of hfs (fun _ _ _ hs he hi ↦ pre_of h hi hs he) (fun _ _ _ _ hs he hi hp ↦ wt_fs h hi hs he hp)
    fun _ _ _ _ hs he hi hq ↦ ⟨(out_of h hi hs he hq).1, (out_of h hi hs he hq).2.2⟩

theorem tasksWS_fs_prog (hp : Host.prog = X86.Code.prog) (h : FsOk d)
    (hc : callOf d = Host.addrOf X86.Code.F.New_call_f5c4ae36.offset) : TasksWS fsF d :=
  tasksWS_fs (hc ▸ (foldStateTaskWR hp).specWS) h

end

end

end X86.Pilot.T0SpecWS
