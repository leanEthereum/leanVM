module

public import X86.Pilot.NC10TaskFree
public import X86.Pilot.NC10Spec

/-!
# `New_call_10`'s task turn from its stage turn

One task (`TaskOk`): `vec!` (`NC10TaskCall.s39`), `tasks[t]` read (`NC10TaskMid.s56`), column 0's length deciding
(`s61`), the stage loop over `nst - j` (`stages`, each turn `StageOk`), the tail with `free` (`NC10TaskFree.tail`).
The callees are `from_elem` (`FromElemF64`) and libc's `free`; `from_elem`'s precondition asks the ABI's stack
alignment at the call, which `Pre` does not state, so it is asked of the stage body's precondition `BP` (`hal`).
-/

namespace X86.Pilot.NC10Task

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10TaskKit
  X86.Pilot.NC10TaskCall X86.Pilot.NC10TaskMid X86.Pilot.NC10TaskFree

@[expose] public section

variable [AllocModel] [Host]

/-- **The stage loop**: from stage `j`'s head, every stage, to the task's tail. -/
theorem stages {k : Nat} {cv : Cv} {BP : MachineData → Prop} (hst : StageOk k cv BP) {m : MachineData}
    (hpre : Pre m) (hbp : BP m) {t j : Nat} {c p : BitVec 64} (st : MachineState) (h : At86 k cv m t j c p st) :
    Eventually (step1 Host.exe) (At464 k cv m t c p) st :=
  Sym.loop (Q := At464 k cv m t c p) (fun n st => ∃ j, At86 k cv m t j c p st ∧ n = nst m t - j)
    (fun _ st ⟨j, hJ, hn⟩ => Eventually.mono (hst m hpre hbp t j c p st hJ) fun _ h => h.elim
      (fun hJ' => .inr ⟨nst m t - (j + 1), by have := hJ.jlt; have := hJ'.jlt; omega, j + 1, hJ', rfl⟩) .inl)
    ⟨j, h, rfl⟩

/-- **One task from one stage**: given `from_elem`'s and `free`'s contracts and the stack's alignment from `BP`. -/
theorem taskOk_of_stageOk {k : Nat} (hp : Placed code k)
    (hfe : Spec (Labels.label feL) FromElemF64.Pre FromElemF64.Post)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) {cv : Cv} {BP : MachineData → Prop}
    (hal : ∀ m, BP m → (rspOf m).toNat % 16 = 8) (hst : StageOk k cv BP) : TaskOk k cv BP := by
  intro m hpre hbp t st hT
  refine Eventually.bind (s39 hp hfe hpre (hal m hbp) st hT) fun st1 ⟨c, p, h1⟩ => ?_
  refine Eventually.bind (s56 hp hpre st1 h1) fun st2 h2 => ?_
  refine Eventually.bind (s61 hp hpre st2 h2) fun st3 h3 => ?_
  refine Eventually.bind (h3.elim (fun h86 => Eventually.mono (stages hst hpre hbp st3 h86) fun _ h =>
    AtTail.of_464 h) fun h => .done _ h) fun st4 h4 => ?_
  exact tail hp hfree hpre st4 h4

/-- **The contract** placed anywhere, given one stage (`StageOk`), `from_elem`, `free` and the alignment. -/
theorem spec {k : Nat} (hp : Placed code k) (hfe : Spec (Labels.label feL) FromElemF64.Pre FromElemF64.Post)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) {cv : Cv} {BP : MachineData → Prop}
    (hal : ∀ m, BP m → (rspOf m).toNat % 16 = 8) (hst : StageOk k cv BP) :
    Spec (Host.addrOf k) (fun m => Pre m ∧ BP m) (Post cv) :=
  NC10Spec.spec hp (taskOk_of_stageOk hp hfe hfree hal hst)

end

end X86.Pilot.NC10Task
