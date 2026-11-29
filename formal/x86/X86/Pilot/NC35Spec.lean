module

public import X86.Pilot.NC35Steps4

/-!
# `Terms::project`'s pool task (`New_call_35`): the contract

The task loop over `s..e`, joined by the entry and the exit (`NC35Steps1`) and the store (`NC35Steps4`), given the
task's body (`NC35Model.TaskOk`, from directive 32 to 852) for an extra precondition `P` and the values `V`.
-/

namespace X86.Pilot.NC35Spec

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps4

@[expose] public section

variable [AllocModel] [Host]

/-- **A task**: from its head, its body and the store, to the next task's head or the exit. -/
theorem task {k : Nat} (hp : Placed code k) {P : MachineData → Prop} {V : MachineData → Nat → Nat → BitVec 64}
    (htask : TaskOk k P V) {m : MachineData} (hpre : Pre m) (hP : P m) {t : Nat} (st : MachineState)
    (hH : At32 k m V t st) : Eventually (step1 Host.exe) (fun st' => At32 k m V (t + 1) st' ∨ EX k m V st') st :=
  Eventually.bind (htask m hpre hP t st hH.h) fun st1 h1 =>
    sstep hp hpre hH.h.lo hH.h.hi hH.done hH.h.frame hH.h.cf.kept st1 h1

/-- **The contract**: placed anywhere, the task stores at each output slot of `s..e` the vector its body leaves
(`n_terms` values `V`, a fresh live block), given the body (`TaskOk`). -/
theorem spec {k : Nat} (hp : Placed code k) {P : MachineData → Prop} {V : MachineData → Nat → Nat → BitVec 64}
    (htask : TaskOk k P V) : Spec (Host.addrOf k) (fun m => Pre m ∧ P m) (Post V) := by
  intro m ⟨hpre, hP⟩
  have htasks : ∀ {n : Nat} {st : MachineState}, (∃ t, n = eOf m - t ∧ At32 k m V t st) →
      Eventually (step1 Host.exe) (EX k m V) st :=
    Sym.loop (Q := EX k m V) (fun n st => ∃ t, n = eOf m - t ∧ At32 k m V t st)
      (fun _ st ⟨t, hn, hH⟩ => Eventually.mono (task hp htask hpre hP st hH) fun st' h' =>
        h'.elim (fun h' => .inr ⟨_, by have := hH.h.hi; have := h'.h.hi; omega, t + 1, rfl, h'⟩) .inl)
  refine Eventually.bind (entry hp hpre V) fun st h => ?_
  refine Eventually.bind (h.elim (fun h => htasks ⟨_, rfl, h⟩) fun h => .done _ h) fun st' h' => ?_
  exact exitStep hp hpre st' h'

end

end X86.Pilot.NC35Spec
