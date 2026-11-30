module

public import X86.Pilot.NC10Stage2Head

/-!
# `New_call_10`'s stage: `StageOk` from one row

The stage head to the rows loop (`s86`), the rows loop by `RowOk`, the rows' end to the column loop (`s404`), each
column's head (`s414`) and its rows loop (`s440`), to the next stage's head or the task's tail.
-/

namespace X86.Pilot.NC10Stage2

open X86.Sym X86.Alloc X86.AllocModel X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10StageCols X86.Pilot.NC10StageCol X86.Pilot.NC10Stage2Col X86.Pilot.NC10Stage2Head

@[expose] public section

variable [AllocModel] [Host]

/-- **The rows loop**: from row `i`'s head to the rows' end. -/
theorem rows {k : Nat} {cv : Cv} {BP : MachineData → Prop} (hrow : RowOk k cv BP) {m : MachineData} (hpre : Pre m)
    (hbp : BP m) {t j : Nat} {c p : BitVec 64} {i : Nat} {st : MachineState} (h : At116 k cv m t j c p i st) :
    Eventually (step1 Host.exe) (At404 k cv m t j c p) st :=
  Sym.loop (Q := At404 k cv m t j c p) (fun n st => ∃ i, At116 k cv m t j c p i st ∧ n = sl m t j - i)
    (fun _ st ⟨i, hI, hn⟩ => Eventually.mono (hrow m hpre hbp t j c p i st hI) fun _ h => h.elim
      (fun hI' => .inr ⟨sl m t j - (i + 1), by have := hI.ilt; omega, i + 1, hI', rfl⟩) .inl)
    ⟨i, h, rfl⟩

/-- **A column's rows loop**: from row `i` to the next column's head, the next stage's head or the tail. -/
theorem colRows {k : Nat} (hp : Placed code k) {cv : Cv} {m : MachineData} (hpre : Pre m) (hb : BPc m) {t j : Nat}
    {c p : BitVec 64} {q i : Nat} {st : MachineState} (h : At440 k cv m t j c p q i st) :
    Eventually (step1 Host.exe) (fun st' => At414 k cv m t j c p (q + 1) st' ∨ At86 k cv m t (j + 1) c p st' ∨
      At464 k cv m t c p st') st :=
  Sym.loop (fun n st => ∃ i, At440 k cv m t j c p q i st ∧ n = sl m t j - i)
    (fun _ st ⟨i, hI, hn⟩ => Eventually.mono (s440 hp hpre hb hI) fun _ h => h.elim
      (fun hI' => .inr ⟨sl m t j - (i + 1), by have := hI.ilt; omega, i + 1, hI', rfl⟩) .inl)
    ⟨i, h, rfl⟩

/-- **The column loop**: from column `q`'s head to the next stage's head or the tail. -/
theorem cols {k : Nat} (hp : Placed code k) {cv : Cv} {m : MachineData} (hpre : Pre m) (hb : BPc m) {t j : Nat}
    {c p : BitVec 64} {q : Nat} {st : MachineState} (h : At414 k cv m t j c p q st) :
    Eventually (step1 Host.exe) (fun st' => At86 k cv m t (j + 1) c p st' ∨ At464 k cv m t c p st') st :=
  Sym.loop (fun n st => ∃ q, At414 k cv m t j c p q st ∧ n = nch m t - q)
    (fun _ st ⟨q, hQ, hn⟩ => Eventually.bind (s414 hp hpre hb hQ) fun _ h1 =>
      Eventually.mono (colRows hp hpre hb h1) fun _ h => h.elim
        (fun hQ' => .inr ⟨nch m t - (q + 1), by have := hQ.qlt; omega, q + 1, hQ', rfl⟩) .inl)
    ⟨q, h, rfl⟩

/-- **One stage**, given one row: `StageOk` for any row model `cv` whose precondition `BP` gives `BPc`. -/
theorem stageOk {k : Nat} (hp : Placed code k) {cv : Cv} {BP : MachineData → Prop} (hc : ∀ m, BP m → BPc m)
    (hrow : RowOk k cv BP) : StageOk k cv BP := fun m hpre hbp _ _ _ _ _ h =>
  Eventually.bind (s86 hp hpre (hc m hbp) h) fun _ h1 =>
    Eventually.bind (rows hrow hpre hbp h1) fun _ h2 =>
      Eventually.bind (s404 hp hpre (hc m hbp) h2) fun _ h3 => cols hp hpre (hc m hbp) h3

end

end X86.Pilot.NC10Stage2
