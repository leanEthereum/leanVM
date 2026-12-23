module

public import ProverAsm.Model.KeccakGkr.Open.Lemmas

/-!
# `slot_weights` is the statement's `slotWeightOf`

`slotWeights_getD`: entry `64·o + z` of `slot_weights` is `slotWeightOf` at slot `o`, slice `z`.
-/

namespace ProverAsm.Model.KeccakGkr

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr LeanVM.Protocol.Verifier

@[expose] public section

theorem getD_setIfInBounds (a : Array E) (i x : ℕ) (v : E) :
    (a.setIfInBounds i v).getD x 0 = if i = x ∧ i < a.size then v else a.getD x 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : i = x
  · subst h
    by_cases hs : i < a.size
    · simp [hs]
    · simp [hs]
  · simp [h]

/-- A loop writing `v j` at `b + j` for `j < m`. -/
theorem foldl_set_range (b : ℕ) (v : ℕ → E) :
    ∀ (m : ℕ) (a : Array E), ((List.range m).foldl (fun out j ↦ out.setIfInBounds (b + j) (v j)) a).size =
      a.size ∧ ∀ x < a.size,
        ((List.range m).foldl (fun out j ↦ out.setIfInBounds (b + j) (v j)) a).getD x 0 =
          if b ≤ x ∧ x < b + m then v (x - b) else a.getD x 0
  | 0, a => by simp
  | m + 1, a => by
    obtain ⟨h1, h2⟩ := foldl_set_range b v m a
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by rw [Array.size_setIfInBounds, h1], fun x hx ↦ ?_⟩
    rw [getD_setIfInBounds, h2 x hx, h1]
    by_cases hx' : b + m = x
    · subst hx'; simp [hx]
    · have : ¬(b + m = x ∧ b + m < a.size) := fun h ↦ hx' h.1
      rw [if_neg' this]
      by_cases h : b ≤ x ∧ x < b + m
      · rw [if_pos' h, if_pos' ⟨h.1, by omega⟩]
      · rw [if_neg' h, if_neg' fun h' ↦ hx' (by omega)]

private theorem slotWeights_go (sh : Shape) (claim : KeccakClaim) (first : ℕ) :
    ∀ count : ℕ, ∀ idx < 64 * 2 ^ sh.slotLog,
      ((List.range count).foldl (fun out segment ↦
        (List.range 1600).foldl (fun out j ↦
          out.setIfInBounds (64 * 25 * (first + segment) + j)
            ((eqTable (claim.point.drop sh.packVars)).getD segment 0 * claim.weights.getD j 0)) out)
        (Array.replicate (64 * 2 ^ sh.slotLog) 0)).size = 64 * 2 ^ sh.slotLog ∧
      ((List.range count).foldl (fun out segment ↦
        (List.range 1600).foldl (fun out j ↦
          out.setIfInBounds (64 * 25 * (first + segment) + j)
            ((eqTable (claim.point.drop sh.packVars)).getD segment 0 * claim.weights.getD j 0)) out)
        (Array.replicate (64 * 2 ^ sh.slotLog) 0)).getD idx 0 =
      if 1600 * first ≤ idx ∧ idx < 1600 * (first + count) then
        (eqTable (claim.point.drop sh.packVars)).getD (idx / 1600 - first) 0 *
          claim.weights.getD (idx % 1600) 0
      else 0
  | 0, idx, _ => by
    refine ⟨by simp, ?_⟩
    rw [List.range_zero, List.foldl_nil, getD_replicate_zero, if_neg' (by omega)]
  | count + 1, idx, hidx => by
    obtain ⟨h1, h2⟩ := slotWeights_go sh claim first count idx hidx
    rw [List.range_succ (n := count), List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨h3, h4⟩ := foldl_set_range (64 * 25 * (first + count))
      (fun j ↦ (eqTable (claim.point.drop sh.packVars)).getD count 0 * claim.weights.getD j 0) 1600 _
    refine ⟨by rw [h3, h1], ?_⟩
    rw [h4 idx (by rw [h1]; exact hidx), h2]
    by_cases hin : 64 * 25 * (first + count) ≤ idx ∧ idx < 64 * 25 * (first + count) + 1600
    · rw [if_pos' hin, if_pos' ⟨by omega, by omega⟩,
        show idx / 1600 - first = count by omega, show idx % 1600 = idx - 64 * 25 * (first + count) by omega]
    · rw [if_neg' hin]
      by_cases h : 1600 * first ≤ idx ∧ idx < 1600 * (first + count)
      · rw [if_pos' h, if_pos' ⟨h.1, by omega⟩]
      · rw [if_neg' h, if_neg' fun h' ↦ by omega]

/-- **`slot_weights` entry by entry**: entry `idx` below the length is `eq[idx / 1600 - first]`
times `weights[idx % 1600]` for `idx` among the `count` segments' entries from `1600 first`, else
`0`. -/
theorem slotWeights_getD_flat (sh : Shape) (claim : KeccakClaim) (first count : ℕ) {idx : ℕ}
    (hidx : idx < 64 * 2 ^ sh.slotLog) :
    (slotWeights sh claim first count).getD idx 0 =
      if 1600 * first ≤ idx ∧ idx < 1600 * (first + count) then
        (eqTable (claim.point.drop sh.packVars)).getD (idx / 1600 - first) 0 *
          claim.weights.getD (idx % 1600) 0
      else 0 :=
  (slotWeights_go sh claim first count idx hidx).2

theorem size_slotWeights (sh : Shape) (claim : KeccakClaim) (first count : ℕ) :
    (slotWeights sh claim first count).size = 64 * 2 ^ sh.slotLog :=
  (slotWeights_go sh claim first count 0 (by have := Nat.two_pow_pos sh.slotLog; omega)).1

/-- **`slot_weights` is `slotWeightOf`**: entry `64·o + z`, for `o` below the slots' power of two
and `z < 64`. -/
theorem slotWeights_getD (sh : Shape) (claim : KeccakClaim) (first count : ℕ) {o z : ℕ}
    (ho : o < 2 ^ sh.slotLog) (hz : z < 64) :
    (slotWeights sh claim first count).getD (64 * o + z) 0 =
      slotWeightOf (eqKernel (claim.point.drop sh.packVars)) claim.weights.toArray first count o z := by
  rw [slotWeights, (slotWeights_go sh claim first count (64 * o + z) (by omega)).2, slotWeightOf,
    eqTable_eq]
  have e1 : (64 * o + z) / 1600 = o / 25 := by omega
  have e2 : (64 * o + z) % 1600 = 64 * (o % 25) + z := by omega
  rw [e1, e2]
  by_cases h : 25 * first ≤ o ∧ o < 25 * (first + count)
  · rw [if_pos' ⟨by omega, by omega⟩, if_pos' ⟨h.1, h.2, hz⟩]
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  · rw [if_neg' fun h' ↦ h ⟨by omega, by omega⟩, if_neg' fun h' ↦ h ⟨h'.1, h'.2.1⟩]

end

end ProverAsm.Model.KeccakGkr
