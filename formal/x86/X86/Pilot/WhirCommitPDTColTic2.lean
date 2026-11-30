module

public import X86.Pilot.WhirCommitPDTColTic

/-!
# `layers`' pairs are `tic`'s top layers: the induction

`rest`: the pairs of layers `1..i` of `preP (g + 1)`. Below `2^g` they are `preP g` at `x + x` (`filter_lo_rest`),
from `2^g` on, moved down, `preP g` at `x + x + 1` (`map_hi_rest`). `col_tic_all`: `colF (preP g) = tic` on `2^g`
words, every `g < 63`.
-/

namespace X86.Pilot.WhirCommit.CT

open X86.Pilot.Lay X86.Pilot.TransformCache X86.Pilot.TfB
open X86.Pilot.NttButterfly (fwdU fwdV)

@[expose] public section

/-- The pairs of layers `1..i` of `preP (g + 1)`. -/
def rest (tw : Nat → BitVec 64 → BitVec 64) (g L : Nat) (x : BitVec 64) : Nat → List Pair
  | 0 => []
  | i + 1 => rest tw g L x i ++ pairsI tw (g + 1) L x (i + 1) (2 ^ (g + 1))

theorem preP_split (tw : Nat → BitVec 64 → BitVec 64) (g L : Nat) (x : BitVec 64) :
    ∀ i, preP tw (g + 1) L x (i + 1) = pairsI tw (g + 1) L x 0 (2 ^ (g + 1)) ++ rest tw g L x i
  | 0 => by simp [preP, rest]
  | i + 1 => by rw [preP, preP_split tw g L x i, rest, List.append_assoc]

theorem hf_eq {g i : Nat} (_hi : i < g) : hf (g + 1) (i + 1) = 2 ^ (g - 1 - i) := by
  rw [hf_succ]; rfl

/-- A pair of layer `i + 1 ≤ g` is below `2^g` or from it. -/
theorem rest_cls (tw : Nat → BitVec 64 → BitVec 64) (g L : Nat) (x : BitVec 64) :
    ∀ i, i ≤ g → ∀ p ∈ rest tw g L x i, p.1 + p.2.1 < 2 ^ g ∨ 2 ^ g ≤ p.1
  | 0, _, p, h => by simp [rest] at h
  | i + 1, hi, p, h => by
    simp only [rest, List.mem_append] at h
    rcases h with h | h
    · exact rest_cls tw g L x i (by omega) p h
    · obtain ⟨j, -, hj, rfl⟩ := mem_pairsI tw (g + 1) L x (i + 1) _ p h
      rw [hf_eq (by omega)] at hj
      unfold pr
      rw [hf_eq (by omega)]
      by_cases hl : j < 2 ^ g
      · exact .inl (lo_lt (by omega) hl hj)
      · exact .inr (by simp only; omega)

theorem filter_hi_nil (tw : Nat → BitVec 64 → BitVec 64) (g L : Nat) (x : BitVec 64) (i : Nat) :
    ∀ n, n ≤ 2 ^ g → (pairsI tw (g + 1) L x (i + 1) n).filter (Hi (2 ^ g)) = []
  | 0, _ => rfl
  | n + 1, hn => by
    rw [pairsI, List.filter_append, filter_hi_nil tw g L x i n (by omega), List.nil_append]
    split
    · rw [List.filter_cons_of_neg (by unfold pr; simp only [decide_eq_true_eq]; omega)]; rfl
    · simp

theorem filter_lo_pairsI (tw : Nat → BitVec 64 → BitVec 64) {g : Nat} (L : Nat) (x : BitVec 64) {i : Nat}
    (hi : i < g) : ∀ n, (pairsI tw (g + 1) L x (i + 1) n).filter (Lo (2 ^ g)) = pairsI tw g (L + 1) (x + x) i
      (min n (2 ^ g))
  | 0 => rfl
  | n + 1 => by
    rw [pairsI, List.filter_append, filter_lo_pairsI tw L x hi n, hf_succ]
    by_cases hn : n < 2 ^ g
    · rw [show min (n + 1) (2 ^ g) = min n (2 ^ g) + 1 by omega, pairsI, show min n (2 ^ g) = n by omega]
      congr 1
      split
      · rename_i h0
        rw [List.filter_cons_of_pos, pr_lo]; · rfl
        unfold pr
        rw [hf_succ]
        unfold hf at h0 ⊢
        simp only [decide_eq_true_eq]
        exact lo_lt (by omega) hn h0
      · simp
    · rw [show min (n + 1) (2 ^ g) = min n (2 ^ g) by omega]
      split
      · rw [List.filter_cons_of_neg (by unfold pr; simp only [decide_eq_true_eq]; omega)]; simp
      · simp

theorem map_hi_pairsI (tw : Nat → BitVec 64 → BitVec 64) {g : Nat} (hg : g < 63) (L : Nat) (x : BitVec 64)
    {i : Nat} (hi : i < g) : ∀ n, n ≤ 2 ^ g →
      ((pairsI tw (g + 1) L x (i + 1) (2 ^ g + n)).filter (Hi (2 ^ g))).map (dn (2 ^ g)) =
        pairsI tw g (L + 1) (x + x + 1) i n
  | 0, _ => by
    show List.map _ (List.filter _ (pairsI tw (g + 1) L x (i + 1) (2 ^ g))) = _
    rw [filter_hi_nil tw g L x i _ (Nat.le_refl _)]; rfl
  | n + 1, hn => by
    rw [← Nat.add_assoc, pairsI, List.filter_append, List.map_append, map_hi_pairsI tw hg L x hi n (by omega),
      pairsI]
    congr 1
    have hc : (2 ^ g + n &&& hf (g + 1) (i + 1) = 0) ↔ (n &&& hf g i = 0) := by
      rw [hf_eq hi, top_and (by omega)]; rfl
    by_cases h0 : n &&& hf g i = 0
    · simp only [iff_true_intro (hc.2 h0), h0, ite_true]
      rw [List.filter_cons_of_pos (by unfold pr; simp only [decide_eq_true_eq]; omega)]
      simp only [List.filter_nil, List.map_cons, List.map_nil]
      rw [pr_hi tw hg L x hi (by omega)]
    · simp only [iff_false_intro (fun h => h0 (hc.1 h)), h0, ite_false]
      rfl

theorem filter_lo_rest (tw : Nat → BitVec 64 → BitVec 64) (g L : Nat) (x : BitVec 64) :
    ∀ i, i ≤ g → (rest tw g L x i).filter (Lo (2 ^ g)) = preP tw g (L + 1) (x + x) i
  | 0, _ => rfl
  | i + 1, hi => by
    rw [rest, List.filter_append, filter_lo_rest tw g L x i (by omega), filter_lo_pairsI tw L x (by omega),
      show min (2 ^ (g + 1)) (2 ^ g) = 2 ^ g by rw [Nat.pow_succ]; omega]
    rfl

theorem map_hi_rest (tw : Nat → BitVec 64 → BitVec 64) {g : Nat} (hg : g < 63) (L : Nat) (x : BitVec 64) :
    ∀ i, i ≤ g → ((rest tw g L x i).filter (Hi (2 ^ g))).map (dn (2 ^ g)) = preP tw g (L + 1) (x + x + 1) i
  | 0, _ => rfl
  | i + 1, hi => by
    rw [rest, List.filter_append, List.map_append, map_hi_rest tw hg L x i (by omega),
      show 2 ^ (g + 1) = 2 ^ g + 2 ^ g by rw [Nat.pow_succ]; omega, map_hi_pairsI tw hg L x (by omega) _
        (Nat.le_refl _)]
    rfl

/-- **`layers`' pairs on a column are `tic`'s top `g` layers**, every `g < 63`. -/
theorem col_tic_all (tw : Nat → BitVec 64 → BitVec 64) :
    ∀ g, g < 63 → ∀ (L : Nat) (x : BitVec 64) (c : Nat → BitVec 64) (k : Nat), k < 2 ^ g →
      colF (preP tw g L x g) c k = tic tw 1 g L x c k
  | 0, _, L, x, c, k, hk => by
    have : k = 0 := by simp at hk; omega
    subst this
    rfl
  | g + 1, hg, L, x, c, k, hk => by
    have hP1 : 2 ^ (g + 1) = 2 ^ g + 2 ^ g := by rw [Nat.pow_succ]; omega
    rw [preP_split, colF_append]
    have hc1 := colF_l0 tw (g := g) (by omega) L x c (2 ^ (g + 1)) (Nat.le_refl _)
    rw [show min (2 ^ (g + 1)) (2 ^ g) = 2 ^ g by omega] at hc1
    have hcl := rest_cls tw g L x g (Nat.le_refl _)
    simp only [tic, Nat.one_mul]
    by_cases hk2 : k < 2 ^ g
    · rw [loc_lo _ hcl _ k hk2, filter_lo_rest tw g L x g (Nat.le_refl _),
        col_tic_all tw g (by omega) (L + 1) (x + x) _ k hk2]
      simp only [hk2, ite_true]
      refine tic_congr tw 1 g (L + 1) (x + x) _ _ (fun j hj => ?_) k (by omega)
      rw [hc1]
      simp only [show j < 2 ^ g by omega, ite_true]
    · rw [loc_hi _ hcl _ k (by omega), map_hi_rest tw (by omega) L x g (Nat.le_refl _),
        col_tic_all tw g (by omega) (L + 1) (x + x + 1) _ (k - 2 ^ g) (by omega)]
      simp only [hk2, ite_false]
      refine tic_congr tw 1 g (L + 1) (x + x + 1) _ _ (fun j hj => ?_) _ (by omega)
      rw [hc1]
      simp only [show ¬(j + 2 ^ g < 2 ^ g) by omega, show 2 ^ g ≤ j + 2 ^ g ∧ j + 2 ^ g < 2 ^ g + 2 ^ g by omega,
        and_self, ite_true, ite_false, Nat.add_sub_cancel]

end

end X86.Pilot.WhirCommit.CT
