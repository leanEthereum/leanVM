/-
  Rv64mcFaithful.ProofF.Layout.AddScaled.InsertForm

  **The insert's terms, as `TermAtH`s** (`Shared/Repr/Layout.lean`): after the shift (`ShiftMem`: each term from `idx`
  one term up, word by word) and the new term's stores (`insMem`), the buffer holds `ts.insertIdx idx t`
  (`arr_insert`), which is `addTermRust`'s insert case (`addTermRust_ins`). A term is read only through its five
  words and its monomial's buffer (`termAtH_move`), so word-level relations suffice: no byte of a term is read.

  ## Main results

  * `termAtH_move`: a term moved by its five words
  * `arr_insert`: the array after an insert at `idx`
  * `addTermRust_ins`: `addTermRust` where the monomial at the partition point differs
-/

import Rv64mcFaithful.ProofF.Layout.AddScaled.Insert
import Rv64mcFaithful.ProofF.Layout.CloneLemmas

namespace Rv64mc.ProofF.Layout.AddScaled

open RiscvZkvm.Rv64 Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Layout (ArrH InBlocks addN)

/-- **A term moved by its five words**: from the term at `p'` in `M`, the same at `p` in `M'` where each of the five
words at `p + 8 o` is `p'`'s and every word inside the monomial's buffer is kept. -/
theorem termAtH_move {M M' : MachineState} {p p' : Word} {t : List Nat × LeanVM.Parameters.E} {eb : List Hole}
    (h : TermAtH M p' t eb)
    (hw : ∀ o, o < 5 → M'.getMem (p + BitVec.ofNat 64 (8 * o)) = M.getMem (p' + BitVec.ofNat 64 (8 * o)))
    (hb : ∀ y, InBlocks eb y → M'.getMem y = M.getMem y) : TermAtH M' p t eb := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [TermAtH, EAtH, GenF.Layouts.VecUsizeE.f0, GenF.Layouts.VecUsizeE.f1, GenF.Layouts.E.c0,
    GenF.Layouts.E.c1, addN] at h1 h2 h3 ⊢
  refine ⟨Rv64mc.ProofF.Layout.usizeVecAtH_move h1 ?_ ?_ ?_ hb, ?_, ?_⟩
  · simp only [GenF.Layouts.Vec.cap, addN]; exact hw 0 (by omega)
  · simp only [GenF.Layouts.Vec.ptr, addN]; exact hw 1 (by omega)
  · simp only [GenF.Layouts.Vec.len, addN]; exact hw 2 (by omega)
  · rw [← h2]; exact hw 3 (by omega)
  · rw [← h3]; exact hw 4 (by omega)

/-- **The array after an insert at `idx`**: the terms below `idx` kept word by word, those from `idx` one term up,
the old terms' monomial buffers kept, and the new term `t` at `p + 40 idx`. -/
theorem arr_insert {M M' : MachineState} {p : Word} {ts : List (List Nat × LeanVM.Parameters.E)}
    {ebs : List (List Hole)} {idx : Nat} {t : List Nat × LeanVM.Parameters.E} {eb : List Hole}
    (h : ArrH 40 TermAtH M p ts ebs) (hidx : idx ≤ ts.length)
    (hlo : ∀ j o, j < idx → o < 5 →
      M'.getMem (p + BitVec.ofNat 64 (40 * j + 8 * o)) = M.getMem (p + BitVec.ofNat 64 (40 * j + 8 * o)))
    (hhi : ∀ j o, idx ≤ j → j < ts.length → o < 5 →
      M'.getMem (p + BitVec.ofNat 64 (40 * (j + 1) + 8 * o)) = M.getMem (p + BitVec.ofNat 64 (40 * j + 8 * o)))
    (hb : ∀ y, InBlocks ebs.flatten y → M'.getMem y = M.getMem y)
    (ht : TermAtH M' (p + BitVec.ofNat 64 (40 * idx)) t eb) :
    ArrH 40 TermAtH M' p (ts.insertIdx idx t) (ebs.insertIdx idx eb) := by
  obtain ⟨hl, he⟩ := h
  have hl' : (ts.insertIdx idx t).length = ts.length + 1 := List.length_insertIdx_of_le_length hidx t
  have hle' : (ebs.insertIdx idx eb).length = ebs.length + 1 := List.length_insertIdx_of_le_length (by omega) eb
  refine ⟨by rw [hl', hle', hl], fun k hk hk' => ?_⟩
  have hbk : ∀ {j} (hj : j < ebs.length), ∀ y, InBlocks ebs[j] y → M'.getMem y = M.getMem y := fun hj y hy =>
    hb y (Rv64mc.ProofF.Layout.inBlocks_flatten hj hy)
  rcases Nat.lt_trichotomy k idx with hki | rfl | hki
  · rw [List.getElem_insertIdx_of_lt hki, List.getElem_insertIdx_of_lt hki]
    refine termAtH_move (he k (by omega) (by omega)) (fun o ho => ?_) (hbk (by omega))
    simpa only [addN] using hlo k o hki ho
  · rw [List.getElem_insertIdx_self, List.getElem_insertIdx_self]; exact ht
  · rw [List.getElem_insertIdx_of_gt hki, List.getElem_insertIdx_of_gt hki]
    refine termAtH_move (he (k - 1) (by omega) (by omega)) (fun o ho => ?_) (hbk (by omega))
    have := hhi (k - 1) o (by omega) (by omega) ho
    rw [show k - 1 + 1 = k by omega] at this
    simpa only [addN] using this

/-- **`addTermRust`'s insert case**: where no term at the partition point has the monomial, the term is inserted
there. -/
theorem addTermRust_ins {terms : List (List Nat × LeanVM.Parameters.E)} {monomial : List Nat}
    {c : LeanVM.Parameters.E}
    (h : ∀ hlt : Model.partitionPointRust terms (fun t ↦ decide (t.1 < monomial)) < terms.length,
      (terms[Model.partitionPointRust terms (fun t ↦ decide (t.1 < monomial))]'hlt).1 ≠ monomial) :
    Model.addTermRust terms monomial c =
      terms.insertIdx (Model.partitionPointRust terms (fun t ↦ decide (t.1 < monomial))) (monomial, c) := by
  unfold Model.addTermRust
  simp only
  split
  · rename_i m c' heq
    rw [List.getElem?_eq_some_iff] at heq
    obtain ⟨hlt, he⟩ := heq
    have := h hlt
    rw [he] at this
    simp [this]
  · rfl

end Rv64mc.ProofF.Layout.AddScaled

/-- info: 'Rv64mc.ProofF.Layout.AddScaled.arr_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.AddScaled.arr_insert
