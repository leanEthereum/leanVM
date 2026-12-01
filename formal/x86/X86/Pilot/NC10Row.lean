module

public import X86.Pilot.NC10RowCuts

/-!
# `New_call_10`'s row: `RowOk` from its steps

The padding or the trace row's head, the operands loop over `opEnd - 2 - n`, the counts loop over `cntN - q`, the
dispatch, `KECCAK` or the reads loop over `len - e`, then the row's tail.
-/

namespace X86.Pilot.NC10Row

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC10Model X86.Pilot.NC10StageModel X86.Pilot.NC10RowModel
open X86.Pilot.NC10RowCuts

@[expose] public section

variable [AllocModel] [XHostV]

/-- The steps of a row. -/
structure Steps (k : Nat) (cv : Cv) (BP : MachineData → Prop) : Prop where
  row : Row116 k cv BP
  pad : Pad116 k cv BP
  s170 : Op170 k cv BP
  s208 : Cnt208 k cv BP
  s217 : Disp217 k cv BP
  kec : Kec217 k cv BP
  s335 : Rd335 k cv BP
  jmp : Jmp335 k cv BP
  s393 : Tail393 k cv BP

section
variable {k : Nat} {cv : Cv} {BP : MachineData → Prop} (hs : Steps k cv BP) {m : MachineData} (hpre : Pre m)
  (hbp : BP m) {t j : Nat} {c p : BitVec 64} {i : Nat}
include hs hpre hbp

/-- **The reads loop**, from read `e` to the tail. -/
theorem reads {e : Nat} {st : MachineState} (h : At335 k cv m t j c p i e st) :
    Eventually (stepX) (At393 k cv m t j c p i) st :=
  Sym.loop (Q := At393 k cv m t j c p i) (fun n st => ∃ e, At335 k cv m t j c p i e st ∧
      n = (readsT (tabOf m)).length - e)
    (fun _ st ⟨e, hE, hn⟩ => by
      by_cases hj : tabOf m = 4 ∧ e = 2
      · exact Eventually.mono (hs.jmp m hpre hbp t j c p i st (hj.2 ▸ hE) hj.1) fun _ h => .inl h
      · exact Eventually.mono (hs.s335 m hpre hbp t j c p i e st hE hj) fun _ h => h.elim
          (fun hE' => .inr ⟨(readsT (tabOf m)).length - (e + 1), by have := hE.elt; omega, e + 1, hE', rfl⟩) .inl)
    ⟨e, h, rfl⟩

/-- **The counts loop and the dispatch**, from count `q` to the tail. -/
theorem counts {q : Nat} {st : MachineState} (h : At208 k cv m t j c p i q st) :
    Eventually (stepX) (At393 k cv m t j c p i) st := by
  refine Eventually.bind (Sym.loop (Q := At217 k cv m t j c p i)
    (fun n st => ∃ q, At208 k cv m t j c p i q st ∧ n = cntN (tabOf m) - q)
    (fun _ st ⟨q, hQ, hn⟩ => Eventually.mono (hs.s208 m hpre hbp t j c p i q st hQ) fun _ h => h.elim
      (fun hQ' => .inr ⟨cntN (tabOf m) - (q + 1), by have := hQ.qlt; omega, q + 1, hQ', rfl⟩) .inl)
    ⟨q, h, rfl⟩) fun st1 h1 => ?_
  by_cases h5 : tabOf m = 5
  · exact hs.kec m hpre hbp t j c p i st1 h1 h5
  · exact Eventually.bind (hs.s217 m hpre hbp t j c p i st1 h1 h5) fun st2 h2 =>
      h2.elim (fun h => .done _ h) fun h => reads hs hpre hbp h

/-- **A trace row**, from operand `n` to the tail. -/
theorem operands {n : Nat} {st : MachineState} (h : At170 k cv m t j c p i n st) :
    Eventually (stepX) (At393 k cv m t j c p i) st :=
  Eventually.bind (Sym.loop (Q := At208 k cv m t j c p i 0)
    (fun x st => ∃ n, At170 k cv m t j c p i n st ∧ x = tget opEndT (tabOf m) - 2 - n)
    (fun _ st ⟨n, hN, hx⟩ => Eventually.mono (hs.s170 m hpre hbp t j c p i n st hN) fun _ h => h.elim
      (fun hN' => .inr ⟨tget opEndT (tabOf m) - 2 - (n + 1), by have := hN.nlt; omega, n + 1, hN', rfl⟩) .inl)
    ⟨n, h, rfl⟩) fun _ h1 => counts hs hpre hbp h1

end

/-- **One row from its steps.** -/
theorem rowOk {k : Nat} {cv : Cv} {BP : MachineData → Prop} (hs : Steps k cv BP) : RowOk k cv BP :=
  fun m hpre hbp t j c p i st h => by
    have tail : ∀ st', At393 k cv m t j c p i st' →
        Eventually (stepX) (fun st'' => At116 k cv m t j c p (i + 1) st'' ∨ At404 k cv m t j c p st'') st' :=
      fun st' h' => hs.s393 m hpre hbp t j c p i st' h'
    by_cases hr : rowOf t j i < nRows m
    · exact Eventually.bind (hs.row m hpre hbp t j c p i st h hr) fun _ h1 =>
        Eventually.bind (operands hs hpre hbp h1) tail
    · exact Eventually.bind (hs.pad m hpre hbp t j c p i st h (by omega)) tail

end

end X86.Pilot.NC10Row
