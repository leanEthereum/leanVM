module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35SpecR
public import X86.Cfg.SpecWNC35RegEntry
public import X86.Cfg.SpecWNC35RegStore

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35SpecR`

`taskR`, `specR` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35SpecR

open X86.Sym X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model
open X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc DispatchAllocProject in
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **A task**, the registry carried. -/
theorem taskRW {k : Nat} (hp : Placed code k) {P : MachineData → Prop} {V : MachineData → Nat → Nat → BitVec 64}
    (htask : TaskOkW k P V) {m : MachineData} (hpre : Pre m) (hP : P m) {t : Nat} (st : MachineState)
    (hH : At32 k m V t st) (hr : RK m st.data.dmem) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => (At32 k m V (t + 1) st' ∨ EX k m V st') ∧ RK m st'.data.dmem) st :=
  Eventually.bindWX (htask m hpre hP t st hH.h) fun st1 h1 =>
    Eventually.monoWX (NC35RegStore.sstepRW hp hpre hH.h.lo hH.h.hi hH.done hH.h.frame hH.h.cf.kept st1 h1)
      fun _ ⟨h2, hl⟩ => ⟨h2, fun q hq => by rw [hl, h1.lv q (hH.h.cf.kept q hq)]; exact hr q hq⟩

/-- **The contract with the registry**: `NC35Spec.spec`'s, and `RegKept`. -/
theorem specRW {k : Nat} (hp : Placed code k) {P : MachineData → Prop} {V : MachineData → Nat → Nat → BitVec 64}
    (htask : TaskOkW k P V) : SpecWX Alloc.Reg (Host.addrOf k) (fun m => Pre m ∧ P m) Wt
        (DispatchAllocProject.PostR V) := by
  intro m ⟨hpre, hP⟩
  have htasks : ∀ {n : Nat} {st : MachineState}, (∃ t, n = eOf m - t ∧ At32 k m V t st ∧ RK m st.data.dmem) →
      Eventually (wstepX Alloc.Reg (Wt m)) (fun st => EX k m V st ∧ RK m st.data.dmem) st :=
    Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := fun st => EX k m V st ∧ RK m st.data.dmem)
      (fun n st => ∃ t, n = eOf m - t ∧ At32 k m V t st ∧ RK m st.data.dmem)
      (fun _ st ⟨t, hn, hH, hr⟩ => Eventually.monoWX (taskRW hp htask hpre hP st hH hr) fun _ ⟨h', hr'⟩ =>
        h'.elim (fun h' => .inr ⟨_, by have := hH.h.hi; have := h'.h.hi; omega, t + 1, rfl, h', hr'⟩)
          fun h' => .inl ⟨h', hr'⟩)
  refine Eventually.bindWX (NC35RegEntry.entryRW hp hpre V) fun st ⟨h, hl⟩ => ?_
  have hr : RK m st.data.dmem := fun q _ => by rw [hl]
  refine Eventually.bindWX (h.elim (fun h => htasks ⟨_, rfl, h, hr⟩) fun h => .done _ ⟨h, hr⟩) fun st' ⟨h', hr'⟩ => ?_
  exact Eventually.monoWX (NC35RegEntry.exitRW hp hpre st' h') fun _ ⟨⟨h1, h2, h3⟩, hd⟩ =>
    ⟨h1, h2, h3, fun q hq => by rw [hd]; exact hr' q hq⟩

end

end X86.Pilot.NC35SpecR

end
