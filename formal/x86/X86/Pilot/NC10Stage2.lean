module

public import X86.Pilot.NC10Stage2Head

/-!
# `New_call_10`'s stage: `StageOk` from one row

The stage head to the rows loop (`s86`), the rows loop by `RowOk`, the rows' end to the column loop (`s404`), each
column's head (`s414`) and its rows loop (`s440`), to the next stage's head or the task's tail.
-/

namespace X86.Pilot.NC10Stage2

open X86.Sym X86.Alloc X86.AllocModel X86.Code.F.New_call_f142c997 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10StageCols X86.Pilot.NC10StageCol X86.Pilot.NC10Stage2Col X86.Pilot.NC10Stage2Head

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The rows loop**: from row `i`'s head to the rows' end. -/
theorem rows {k : Nat} {cv : Cv} {BP : MachineData → Prop} (hrow : RowOk k cv BP) {m : MachineData} (hpre : Pre m)
    (hbp : BP m) {t j : Nat} {c p : BitVec 64} {i : Nat} {st : MachineState} (h : At116 k cv m t j c p i st) :
    Eventually (stepX) (At404 k cv m t j c p) st :=
  Sym.loop (Q := At404 k cv m t j c p) (fun n st => ∃ i, At116 k cv m t j c p i st ∧ n = sl m t j - i)
    (fun _ st ⟨i, hI, hn⟩ => Eventually.mono (hrow m hpre hbp t j c p i st hI) fun _ h => h.elim
      (fun hI' => .inr ⟨sl m t j - (i + 1), by have := hI.ilt; omega, i + 1, hI', rfl⟩) .inl)
    ⟨i, h, rfl⟩

end

end X86.Pilot.NC10Stage2
