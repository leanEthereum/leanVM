module

public import X86.Pilot.NC35RegEntry
public import X86.Pilot.NC35RegStore
public import X86.Pilot.DispatchAllocProject

/-!
# `Terms::project`'s pool task (`New_call_35`): the contract with the registry

`NC35Spec.spec` with the registry's effect (`DispatchAllocProject.PostR`: `NC35Model.Post` and `RegKept`): at every
address that was data memory at the entry, the registry is as it was. The loop carries it (`RK`): the entry and the
store leave the registry (`NC35RegEntry`, `NC35RegStore`), a task's body keeps it at the head's data memory
(`At852.lv`), which holds the entry's (`CallFrame.kept`). `tasksP` feeds it to the dispatch contract.
-/

namespace X86.Pilot.NC35SpecR

open X86.Sym X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model

@[expose] public section

variable [AllocModel]

/-- The registry at the entry's data memory, as at the entry `m`. -/
def RK (m : MachineData) (d : DataMem) : Prop := ∀ q, (m.dmem.get? q).isSome → live d q = live m.dmem q

variable [XHost]

/-- **A task**, the registry carried. -/
theorem taskR {k : Nat} (hp : Placed code k) {P : MachineData → Prop} {V : MachineData → Nat → Nat → BitVec 64}
    (htask : TaskOk k P V) {m : MachineData} (hpre : Pre m) (hP : P m) {t : Nat} (st : MachineState)
    (hH : At32 k m V t st) (hr : RK m st.data.dmem) :
    Eventually (stepX) (fun st' => (At32 k m V (t + 1) st' ∨ EX k m V st') ∧ RK m st'.data.dmem) st :=
  Eventually.bind (htask m hpre hP t st hH.h) fun st1 h1 =>
    Eventually.mono (NC35RegStore.sstepR hp hpre hH.h.lo hH.h.hi hH.done hH.h.frame hH.h.cf.kept st1 h1)
      fun _ ⟨h2, hl⟩ => ⟨h2, fun q hq => by rw [hl, h1.lv q (hH.h.cf.kept q hq)]; exact hr q hq⟩

/-- **The contract with the registry**: `NC35Spec.spec`'s, and `RegKept`. -/
theorem specR {k : Nat} (hp : Placed code k) {P : MachineData → Prop} {V : MachineData → Nat → Nat → BitVec 64}
    (htask : TaskOk k P V) : Spec (Host.addrOf k) (fun m => Pre m ∧ P m) (DispatchAllocProject.PostR V) := by
  intro m ⟨hpre, hP⟩
  have htasks : ∀ {n : Nat} {st : MachineState}, (∃ t, n = eOf m - t ∧ At32 k m V t st ∧ RK m st.data.dmem) →
      Eventually (stepX) (fun st => EX k m V st ∧ RK m st.data.dmem) st :=
    Sym.loop (Q := fun st => EX k m V st ∧ RK m st.data.dmem)
      (fun n st => ∃ t, n = eOf m - t ∧ At32 k m V t st ∧ RK m st.data.dmem)
      (fun _ st ⟨t, hn, hH, hr⟩ => Eventually.mono (taskR hp htask hpre hP st hH hr) fun _ ⟨h', hr'⟩ =>
        h'.elim (fun h' => .inr ⟨_, by have := hH.h.hi; have := h'.h.hi; omega, t + 1, rfl, h', hr'⟩)
          fun h' => .inl ⟨h', hr'⟩)
  refine Eventually.bind (NC35RegEntry.entryR hp hpre V) fun st ⟨h, hl⟩ => ?_
  have hr : RK m st.data.dmem := fun q _ => by rw [hl]
  refine Eventually.bind (h.elim (fun h => htasks ⟨_, rfl, h, hr⟩) fun h => .done _ ⟨h, hr⟩) fun st' ⟨h', hr'⟩ => ?_
  exact Eventually.mono (NC35RegEntry.exitR hp hpre st' h') fun _ ⟨⟨h1, h2, h3⟩, hd⟩ =>
    ⟨h1, h2, h3, fun q hq => by rw [hd]; exact hr' q hq⟩

open X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc DispatchAllocProject in
/-- **`TasksA` from the contract** at the closure's code pointer (`DispatchAllocProject.tasks` with the body's extra
precondition `P`, which the caller shows at each range's entry). -/
theorem tasksP {P : MachineData → Prop} {V : MachineData → Nat → Nat → BitVec 64} {m : MachineData} {a : Int64}
    (h35 : Spec a (fun m1 => Pre m1 ∧ P m1) (PostR V)) (hc : callOf m = a) (hA : At m)
    (hP : ∀ s e m1, s < e → e ≤ nOf m → TaskInA (fam V) m s e m1 → P m1) : TasksA (fam V) m := by
  subst hc
  exact tasksA_of h35 (fun s e m1 hs he hi => ⟨pre_of hA hi hs he, hP s e m1 hs he hi⟩)
    fun _ _ _ _ hs he hi hq => out_of hA hi hs he hq

end

end X86.Pilot.NC35SpecR
