/-
  LeanVM.Guest.B1.Digest.ChainCat

  Chains of `KECCAK`s joined end to end through their states.
-/

module

public import LeanVM.Guest.B1.Digest.Chain

/-!
# Joining chains

A chain of whole blocks without padding (`last = .state .even`) ends on the thirteen cells of its state;
a chain continuing that state reads on where it stopped. When the first chain's blocks are an even
number `B1`, its cells are `17 B1 / 2` and the second chain's block `k` lies at block `B1 + k` of
the joined cells, in the same layout (`ChainR.append`), so frames hashed one after the other are one
chain (`ChainR.frames`). Cells of whole blocks before a padded message leave its padding in place
(`padCells_append`). A chain continuing thirteen zero words is the fresh one
(`ChainR.replicate_zero`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

private theorem getD_append_lt {l l' : List E} {i : ℕ} (h : i < l.length) :
    (l ++ l').getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_append_ge {l l' : List E} {i : ℕ} (h : l.length ≤ i) :
    (l ++ l').getD i 0 = l'.getD (i - l.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- **Two chains joined**: `B1 > 0` even blocks over the `17 B1 / 2` cells `P1` without padding,
then a chain continuing the state they wrote. -/
theorem ChainR.append {init P1 P2 : List E} {B1 B2 : ℕ} {last : KeccakWrite} {o1 o2 : List E}
    (h1 : ChainR init P1 B1 (.state .even) o1) (h2 : ChainR o1 P2 B2 last o2)
    (hB1 : 0 < B1) (hB2 : 0 < B2) (hev : B1 % 2 = 0) (hlen : 2 * P1.length = 17 * B1) :
    ChainR init (P1 ++ P2) (B1 + B2) last o2 := by
  obtain ⟨ws1, lo1, hi1, hs1, hw1⟩ := h1
  obtain ⟨ws2, lo2, hi2, hs2, hw2⟩ := h2
  let ws : ℕ → List E := fun k => if k < B1 then (if k + 1 = B1 then o1 else ws1 k) else ws2 (k - B1)
  let lo : ℕ → E := fun j => if 2 * j < B1 then lo1 j else lo2 (j - B1 / 2)
  let hi : ℕ → E := fun j => if 2 * j < B1 then hi1 j else hi2 (j - B1 / 2)
  refine ⟨ws, lo, hi, fun j hj => ?_, fun k hk => ?_⟩
  · by_cases h : 2 * j < B1
    · simp only [lo, hi, ite_pos' h]
      rw [getD_append_lt (by omega)]
      exact hs1 j (by omega)
    · simp only [lo, hi, ite_neg' h]
      rw [getD_append_ge (by omega), show 17 * j + 8 - P1.length = 17 * (j - B1 / 2) + 8 by omega]
      exact hs2 _ (by omega)
  by_cases hk1 : k < B1
  · have e1 : blockIns init (P1 ++ P2) lo hi (B1 + B2) ws k = blockIns init P1 lo1 hi1 B1 ws1 k := by
      refine List.map_congr_left fun c hc => ?_
      rw [List.mem_range] at hc
      congr 1
      · unfold prevCell
        by_cases hk0 : k = 0
        · simp [hk0]
        · simp only [hk0, ↓reduceIte, ws, ite_pos' (show k - 1 < B1 by omega),
            ite_neg' (show ¬ k - 1 + 1 = B1 by omega)]
      · split
        · unfold chainWord
          split_ifs <;> first
            | omega
            | (simp only [lo, hi]; rw [ite_pos' (by omega)])
            | rw [getD_append_lt (by omega)]
        · rfl
    have e3 : (if k + 1 = B1 + B2 then o2 else ws k) = (if k + 1 = B1 then o1 else ws1 k) := by
      rw [ite_neg' (by omega)]
      simp only [ws, ite_pos' hk1]
    have e4 : Ref.absorbFlags last (B1 + B2) k = Ref.absorbFlags (.state .even) B1 k := by
      simp only [Ref.absorbFlags, show ¬ k + 1 = B1 + B2 by omega, ↓reduceIte]
      split
      · rw [show inLayout (k + 1) = false by simp [inLayout, show (k + 1) % 2 = 0 by omega]]
        rfl
      · rfl
    rw [e1, e3, e4]
    exact hw1 k hk1
  · obtain ⟨i, rfl⟩ : ∃ i, k = B1 + i := ⟨k - B1, by omega⟩
    have hi' : i < B2 := by omega
    have e1 : blockIns init (P1 ++ P2) lo hi (B1 + B2) ws (B1 + i) = blockIns o1 P2 lo2 hi2 B2 ws2 i := by
      refine List.map_congr_left fun c hc => ?_
      rw [List.mem_range] at hc
      congr 1
      · unfold prevCell
        by_cases hi0 : i = 0
        · subst hi0
          simp [ws, show B1 ≠ 0 by omega, show B1 - 1 < B1 by omega, show B1 - 1 + 1 = B1 by omega]
        · simp only [show B1 + i ≠ 0 by omega, hi0, ↓reduceIte, ws,
            ite_neg' (show ¬ B1 + i - 1 < B1 by omega), show B1 + i - 1 - B1 = i - 1 by omega]
      · split
        · unfold chainWord
          split_ifs <;> first
            | omega
            | (simp only [lo, hi]; rw [ite_neg' (by omega), show (B1 + i) / 2 - B1 / 2 = i / 2 by omega])
            | (rw [getD_append_ge (by omega)]; congr 1; omega)
        · rfl
    have e3 : (if B1 + i + 1 = B1 + B2 then o2 else ws (B1 + i)) = (if i + 1 = B2 then o2 else ws2 i) := by
      by_cases h : i + 1 = B2
      · rw [ite_pos' (by omega), ite_pos' h]
      · rw [ite_neg' (by omega), ite_neg' h]
        simp only [ws, ite_neg' (show ¬ B1 + i < B1 by omega), show B1 + i - B1 = i by omega]
    have e4 : Ref.absorbFlags last (B1 + B2) (B1 + i) = Ref.absorbFlags last B2 i := by
      have hl : ∀ i, inLayout (B1 + i) = inLayout i := fun i => by
        simp only [inLayout, show (B1 + i) % 2 = i % 2 by omega]
      simp only [Ref.absorbFlags, hl, Nat.add_assoc, Nat.add_left_cancel_iff]
    rw [e1, e3, e4]
    exact hw2 i hi'

/-- **Frames joined**: `N` chains of `Bf > 0` even blocks over the `17 Bf / 2` cells `F j`, each
continuing the state the one before wrote (`t (j + 1)`), then a chain continuing the last. -/
theorem ChainR.frames {Bf : ℕ} (hBf : 0 < Bf) (hev : Bf % 2 = 0) {P out : List E} {B : ℕ}
    {last : KeccakWrite} (hB : 0 < B) :
    ∀ (N : ℕ) (t : ℕ → List E) (F : ℕ → List E),
      (∀ j < N, 2 * (F j).length = 17 * Bf ∧ ChainR (t j) (F j) Bf (.state .even) (t (j + 1))) →
      ChainR (t N) P B last out →
      ChainR (t 0) ((List.range N).flatMap F ++ P) (N * Bf + B) last out
  | 0, t, F, _, h => by simpa using h
  | N + 1, t, F, hf, h => by
    have ih := ChainR.frames hBf hev hB N (fun j => t (j + 1)) (fun j => F (j + 1))
      (fun j hj => hf (j + 1) (by omega)) h
    obtain ⟨hl, h0⟩ := hf 0 (by omega)
    have := ChainR.append h0 ih hBf (by omega) hev hl
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.append_assoc,
      show (N + 1) * Bf + B = Bf + (N * Bf + B) by rw [Nat.succ_mul]; omega]
    exact this

/-- **A chain from thirteen zero words is the fresh chain**: both read the zero state. -/
theorem ChainR.replicate_zero {P : List E} {B : ℕ} {last : KeccakWrite} {out : List E} :
    ChainR (List.replicate 13 0) P B last out ↔ ChainR [] P B last out := by
  have h : ∀ lo hi ws k, blockIns (List.replicate 13 0) P lo hi B ws k = blockIns [] P lo hi B ws k :=
    fun lo hi ws k => List.map_congr_left fun c _ => by
      unfold prevCell
      split
      · rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
        split <;> rfl
      · rfl
  unfold ChainR
  simp only [h]

private theorem modify_append_ge {α : Type} (r : List α) (f : α → α) :
    ∀ (l : List α) {i : ℕ}, l.length ≤ i → (l ++ r).modify i f = l ++ r.modify (i - l.length) f
  | [], i, _ => by simp
  | a :: l, i + 1, h => by
    simp [List.modify_succ_cons, modify_append_ge r f l (i := i) (by simpa using h)]

/-- **Whole blocks before a padded message**: `A`, of a multiple of `17` cells (an even number of
blocks), leaves the padding of the `l` bytes after it in place. -/
theorem padCells_append (A C : List E) (l : ℕ) (hA : A.length % 17 = 0) :
    padCells (A ++ C) (16 * A.length + l) = A ++ padCells C l := by
  obtain ⟨q, hq⟩ : ∃ q, A.length = 17 * q := ⟨A.length / 17, by omega⟩
  have hr : padRead (16 * A.length + l) - (A ++ C).length = padRead l - C.length := by
    simp only [padRead, rate, List.length_append]; omega
  have hb : ∀ (p : ℕ) (v : ℕ), byteCell (16 * A.length + p) v = byteCell p v := fun p v => by
    simp only [byteCell, show (16 * A.length + p) % 16 = p % 16 by omega]
  have h2 : rate * ((16 * A.length + l) / rate + 1) - 1 = 16 * A.length + (rate * (l / rate + 1) - 1) := by
    simp only [rate]; omega
  have i1 : (16 * A.length + l) / 16 = A.length + l / 16 := by omega
  have i2 : (rate * ((16 * A.length + l) / rate + 1) - 1) / 16 =
      A.length + (rate * (l / rate + 1) - 1) / 16 := by rw [h2]; omega
  unfold padCells padCellsWith xorByte
  rw [hr, List.append_assoc, i1, i2, modify_append_ge _ _ A (by omega),
    modify_append_ge _ _ A (by omega), h2, hb, hb, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]

end
end LeanVM.Guest.B1.Digest
