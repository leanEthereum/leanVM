module

public import X86.Pilot.NC10Entry

/-!
# `FillCtx::fill`'s pool task (`New_call_10`): the contract from one task's turn

The entry (`NC10Entry.entry`), then the task loop over `e - t`, each turn `TaskOk` (from directive 39 to 39 or the
return).
-/

namespace X86.Pilot.NC10Spec

open X86.Sym X86.Alloc X86.AllocModel X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10Entry

@[expose] public section

variable [AllocModel] [Host]

/-- **The task loop**: from task `t`'s head to the return. -/
theorem tasks {k : Nat} {cv : Cv} {BP : MachineData → Prop} (htask : TaskOk k cv BP) {m : MachineData}
    (hpre : Pre m) (hbp : BP m) {t : Nat} (st : MachineState) (hT : At39 k cv m t st) :
    Eventually (step1 Host.exe) (AtRet cv m) st :=
  Sym.loop (Q := AtRet cv m) (fun n st => ∃ t, At39 k cv m t st ∧ n = eOf m - t)
    (fun _ st ⟨t, hT, hn⟩ => Eventually.mono (htask m hpre hbp t st hT) fun _ h => h.elim
      (fun hT' => .inr ⟨eOf m - (t + 1), by have := hT.hi; have := hT'.hi; omega, t + 1, hT', rfl⟩) .inl)
    ⟨t, hT, rfl⟩

/-- **The contract**: placed anywhere, the task writes every row `r` of its tasks' columns `k` as `cv m r k` and keeps
everything outside its frame, the registry, fresh bytes and its columns, given one turn of the task loop. -/
theorem spec {k : Nat} (hp : Placed code k) {cv : Cv} {BP : MachineData → Prop} (htask : TaskOk k cv BP) :
    Spec (Host.addrOf k) (fun m => Pre m ∧ BP m) (Post cv) := fun _ ⟨hpre, hbp⟩ =>
  Eventually.bind (entry hp cv hpre) fun st h => h.elim (fun h => .done _ h) (tasks htask hpre hbp st)

end

end X86.Pilot.NC10Spec
