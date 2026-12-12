module

import LeanVM.Prover.Mle
public import Statement.Prover.Whir
public import LeanVM.Protocol.Whir.NovelBasis
import LeanVM.ToMathlib.Finset

/-!
# An honest fold round

A fold round folds the table of a level's polynomial, coefficient `c` of lane `l` at
`c·2^m + l`, at its low coordinate, the lane bit (`foldPairsA`): lane `l` of the folded table at a
domain point is `(1 + α)` times lane `2l` plus `α` times lane `2l + 1` there (`laneVal_fold`),
which is the verifier's fold of an opened row (`getD_foldLanes`).
-/

namespace LeanVM.Protocol.Whir.Complete

@[expose] public section

section

open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Verifier LeanVM.Prover Finset

/-! ### The novel basis on bits -/

/-- `X_(2^m a + r) = X_(2^m a) X_r` for `r < 2^m`. -/
theorem novelAt_two_pow_mul_add (m a r : ℕ) (hr : r < 2 ^ m) (x : K) :
    novelAt (2 ^ m * a + r) x = novelAt (2 ^ m * a) x * novelAt r x := by
  simp only [novelAt, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [Nat.testBit_two_pow_mul_add _ hr,
    show 2 ^ m * a = 2 ^ m * a + 0 from rfl, Nat.testBit_two_pow_mul_add _ (Nat.two_pow_pos m)]
  by_cases hi : i < m
  · simp [hi]
  · have : r.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hi, this]

/-- `X_(2^s − 2^k)(x) = Ŵ_k(x) ⋯ Ŵ_(s−1)(x)` for `k ≤ s ≤ 64`. -/
theorem novelAt_two_pow_sub (k s : ℕ) (hks : k ≤ s) (hs : s ≤ 64) (x : K) :
    novelAt (2 ^ s - 2 ^ k) x = ∏ i ∈ Ico k s, normVanishingAt i x := by
  have hbits : ∀ i, (2 ^ s - 2 ^ k).testBit i = decide (k ≤ i ∧ i < s) := by
    intro i
    have : 2 ^ s - 2 ^ k = (2 ^ (s - k) - 1) * 2 ^ k := by
      rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hks]
    rw [this, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases h : k ≤ i
    · simp only [h, decide_true, Bool.true_and, true_and]
      exact decide_eq_decide.mpr (by omega)
    · simp [h]
  have hsub : Ico k s ⊆ range 64 := fun i hi ↦ by
    rw [mem_Ico] at hi; rw [mem_range]; omega
  rw [novelAt, ← prod_subset hsub]
  · refine prod_congr rfl fun i hi ↦ ?_
    rw [mem_Ico] at hi
    simp [hbits, hi.1, hi.2]
  · intro i _ hi
    rw [mem_Ico] at hi
    simp only [hbits]
    split
    · next h => exact absurd (by simpa using h) hi
    · rfl

/-! ### Index arithmetic -/

theorem two_pow_succ_div_two (m : ℕ) : 2 ^ (m + 1) / 2 = 2 ^ m := by
  rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]

theorem getD_of_size_le {a : Array E} {i : ℕ} (h : a.size ≤ i) : a.getD i 0 = 0 := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]

/-! ### Lanes -/

/-- Lane `l` of a table of `2^m` lanes at the domain point `x`. -/
noncomputable def laneVal (t : Array E) (m l : ℕ) (x : K) : E :=
  ∑ c ∈ range (t.size / 2 ^ m), t.getD (c * 2 ^ m + l) 0 * ofK (novelAt c x)

/-- **The folded lane** is `(1 + α)` times lane `2l` plus `α` times lane `2l + 1`. -/
theorem laneVal_fold (f : Array E) {m cols : ℕ} (hf : f.size = cols * 2 ^ (m + 1)) (α : E) {l : ℕ}
    (hl : l < 2 ^ m) (x : K) :
    laneVal (foldPairsA α f) m l x =
      laneVal f (m + 1) (2 * l) x + α * (laneVal f (m + 1) (2 * l) x + laneVal f (m + 1) (2 * l + 1) x) := by
  have hpos := Nat.two_pow_pos m
  have hsz : (foldPairsA α f).size = cols * 2 ^ m := by
    simp [foldPairsA, hf, pow_succ, ← mul_assoc]
  have hfdiv : f.size / 2 ^ (m + 1) = cols := by rw [hf, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hidx : ∀ c, 2 * (c * 2 ^ m + l) = c * 2 ^ (m + 1) + 2 * l := fun c ↦ by rw [pow_succ]; ring
  rw [laneVal, laneVal, laneVal, hsz, hfdiv, Nat.mul_div_cancel _ hpos, ← sum_add_distrib, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun c hc ↦ ?_
  have hc' : c * 2 ^ m + l < f.size / 2 := by
    rw [hf, pow_succ, ← mul_assoc, Nat.mul_div_cancel _ (by norm_num)]
    have := mem_range.mp hc; nlinarith
  rw [getD_foldPairsA α f hc', hidx, show c * 2 ^ (m + 1) + 2 * l + 1 = c * 2 ^ (m + 1) + (2 * l + 1)
    by ring]
  ring

/-! ### The verifier's lane fold -/

theorem length_foldLanes (α : E) : ∀ v : List E, (foldLanes α v).length = v.length / 2
  | f :: g :: rest => by
    rw [foldLanes, List.length_cons, length_foldLanes α rest]; simp; omega
  | [] => rfl
  | [_] => by simp [foldLanes]

theorem getD_foldLanes (α : E) : ∀ (v : List E) (l : ℕ), 2 * l + 1 < v.length →
    (foldLanes α v).getD l 0 = v.getD (2 * l) 0 + α * (v.getD (2 * l) 0 + v.getD (2 * l + 1) 0)
  | f :: g :: rest, 0, _ => by simp [foldLanes]
  | f :: g :: rest, l + 1, h => by
    rw [foldLanes, List.getD_cons_succ, getD_foldLanes α rest l (by simp at h; omega)]
    simp only [show 2 * (l + 1) = 2 * l + 1 + 1 by ring, List.getD_cons_succ]
  | [], _, h => by simp at h
  | [_], _, h => by simp at h

end

end

end LeanVM.Protocol.Whir.Complete
