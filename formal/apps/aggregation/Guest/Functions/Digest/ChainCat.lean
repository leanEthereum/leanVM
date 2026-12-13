/-
  Guest.Functions.Digest.ChainCat

  Chains of `KECCAK`s joined end to end through their states.
-/

module

public import Guest.Functions.Digest.Chain

/-!
# Joining chains

A chain of whole blocks without padding (`final = false`) ends on the thirteen cells of its state;
a chain continuing that state reads on where it stopped. When the first chain's blocks are an even
number `B1`, its cells are `17 B1 / 2` and the second chain's block `k` lies at block `B1 + k` of
the joined cells, in the same layout (`ChainR.append`), so frames hashed one after the other are one
chain (`ChainR.frames`). Cells of whole blocks before a padded message leave its padding in place
(`padCells_append`). A chain continuing thirteen zero words is the fresh one
(`ChainR.replicate_zero`).
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open Common.KeccakHash
open Common.Parameters

@[expose] public section

private theorem getD_append_lt {l l' : List E} {i : ℕ} (h : i < l.length) :
    (l ++ l').getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_append_ge {l l' : List E} {i : ℕ} (h : l.length ≤ i) :
    (l ++ l').getD i 0 = l'.getD (i - l.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- **Two chains joined**: `B1 > 0` even blocks over the `17 B1 / 2` cells `P1` without padding,
then a chain continuing the state they wrote. -/
theorem ChainR.append {init P1 P2 : List E} {B1 B2 : ℕ} {fin : Bool} {o1 o2 : List E}
    (h1 : ChainR init P1 B1 false o1) (h2 : ChainR o1 P2 B2 fin o2)
    (hB1 : 0 < B1) (hB2 : 0 < B2) (hev : B1 % 2 = 0) (hlen : 2 * P1.length = 17 * B1) :
    ChainR init (P1 ++ P2) (B1 + B2) fin o2 := by
  obtain ⟨ws1, hw1⟩ := h1
  obtain ⟨ws2, hw2⟩ := h2
  let ws : ℕ → List E := fun k => if k < B1 then (if k + 1 = B1 then o1 else ws1 k) else ws2 (k - B1)
  refine ⟨ws, fun k hk => ?_⟩
  by_cases hk1 : k < B1
  · have e1 : blockIns init (P1 ++ P2) ws k = blockIns init P1 ws1 k := by
      unfold blockIns prevCell
      refine congrArg (· ++ List.replicate 4 0) (List.map_congr_left fun c hc => ?_)
      rw [List.mem_range] at hc
      congr 1
      · by_cases hk0 : k = 0
        · simp [hk0]
        · simp only [hk0, ↓reduceIte, ws, ite_pos' (show k - 1 < B1 by omega),
            ite_neg' (show ¬ k - 1 + 1 = B1 by omega)]
      · split
        · rw [getD_append_lt (by omega)]
        · rfl
    have e3 : (if k + 1 = B1 + B2 then o2 else ws k) = (if k + 1 = B1 then o1 else ws1 k) := by
      rw [ite_neg' (by omega)]
      simp only [ws, ite_pos' hk1]
    have e4 : chainFlags fin o2.length (B1 + B2) k = chainFlags false o1.length B1 k := by
      have hl : k + 1 = B1 → inLayout k = true := fun h => by
        simp only [inLayout]; rw [show k = B1 - 1 by omega]; simp; omega
      by_cases h : k + 1 = B1
      · have hk' := hl h
        subst h
        cases fin
        · simp [chainFlags, hk']
        · simp [chainFlags, hk']; omega
      · simp [chainFlags, h, show k + 1 ≠ B1 + B2 by omega]
    rw [e1, e3, e4]
    exact hw1 k hk1
  · obtain ⟨i, rfl⟩ : ∃ i, k = B1 + i := ⟨k - B1, by omega⟩
    have hi : i < B2 := by omega
    have e1 : blockIns init (P1 ++ P2) ws (B1 + i) = blockIns o1 P2 ws2 i := by
      unfold blockIns prevCell
      refine congrArg (· ++ List.replicate 4 0) (List.map_congr_left fun c hc => ?_)
      rw [List.mem_range] at hc
      congr 1
      · by_cases hi0 : i = 0
        · subst hi0
          simp [ws, show B1 ≠ 0 by omega, show B1 - 1 < B1 by omega, show B1 - 1 + 1 = B1 by omega]
        · simp only [show B1 + i ≠ 0 by omega, hi0, ↓reduceIte, ws,
            ite_neg' (show ¬ B1 + i - 1 < B1 by omega), show B1 + i - 1 - B1 = i - 1 by omega]
      · split
        · rw [getD_append_ge (by omega)]
          congr 1
          omega
        · rfl
    have e3 : (if B1 + i + 1 = B1 + B2 then o2 else ws (B1 + i)) = (if i + 1 = B2 then o2 else ws2 i) := by
      by_cases h : i + 1 = B2
      · rw [ite_pos' (by omega), ite_pos' h]
      · rw [ite_neg' (by omega), ite_neg' h]
        simp only [ws, ite_neg' (show ¬ B1 + i < B1 by omega), show B1 + i - B1 = i by omega]
    have e4 : chainFlags fin o2.length (B1 + B2) (B1 + i) = chainFlags fin o2.length B2 i := by
      have hl : inLayout (B1 + i) = inLayout i := by
        simp only [inLayout]
        congr 1
        omega
      have hp : (B1 + i + 1 = B1 + B2) ↔ (i + 1 = B2) := by omega
      simp [chainFlags, hl, hp]
    rw [e1, e3, e4]
    exact hw2 i hi

/-- **Frames joined**: `N` chains of `Bf > 0` even blocks over the `17 Bf / 2` cells `F j`, each
continuing the state the one before wrote (`t (j + 1)`), then a chain continuing the last. -/
theorem ChainR.frames {Bf : ℕ} (hBf : 0 < Bf) (hev : Bf % 2 = 0) {P out : List E} {B : ℕ}
    {fin : Bool} (hB : 0 < B) :
    ∀ (N : ℕ) (t : ℕ → List E) (F : ℕ → List E),
      (∀ j < N, 2 * (F j).length = 17 * Bf ∧ ChainR (t j) (F j) Bf false (t (j + 1))) →
      ChainR (t N) P B fin out →
      ChainR (t 0) ((List.range N).flatMap F ++ P) (N * Bf + B) fin out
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
theorem ChainR.replicate_zero {P : List E} {B : ℕ} {fin : Bool} {out : List E} :
    ChainR (List.replicate 13 0) P B fin out ↔ ChainR [] P B fin out := by
  have h : ∀ ws k, blockIns (List.replicate 13 0) P ws k = blockIns [] P ws k := fun ws k => by
    unfold blockIns prevCell
    congr 1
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
  unfold padCells xorByte
  rw [hr, List.append_assoc, i1, i2, modify_append_ge _ _ A (by omega),
    modify_append_ge _ _ A (by omega), h2, hb, hb, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]

end
end LeanVM.Guest.Functions.Digest
