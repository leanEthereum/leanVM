module

public import ProverAsm.Model.KeccakGkr.Open.StepSums

/-!
# `step_sums`' sums group by group

`stepSums_getD_groups`: entry `K·x + k` of `stepSums` is the sum, over the table `k`'s groups in
their order, of each group's fold at step `x`: row `stepInv (x % 64)` of `fold_group` on the block
from `x / 64 · 64`. Both sides are the weighted bits of the table's slots (`stepSums_getD`,
`foldGroup_getD`); the groups of a table cover its weighted slots, and the other slots weigh nothing.
-/

namespace ProverAsm.Model.KeccakGkr

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr Finset

public section

/-- **`step_sums`, entry `K·x + k`, group by group**: the folds of the table `k`'s groups at step
`x`, each its row `stepInv (x % 64)` of `fold_group` on the block from `x / 64 · 64`, in the groups'
order. -/
theorem stepSums_getD_groups (sh : Shape) (hn : 9 ≤ sh.nLog) (committed : Array K)
    (weights : List (Array E)) {x k : ℕ} (hx : x < sh.n) (hk : k < weights.length) :
    (stepSums sh committed weights).getD (weights.length * x + k) 0 =
      ((stepGroups weights).map fun a ↦ if a.1 = k then
        (foldGroup (groupChunks a.2.length) (BitFold.new (groupRow (weights.getD a.1 #[]) a.2))
          committed sh.n a.2 (x / 64 * 64)).getD (stepInv (x % 64)) 0 else 0).sum := by
  rw [stepSums_getD sh hn committed weights hx hk]
  symm
  set n := sh.n
  set wk := weights.getD k #[]
  have hs0 : x / 64 * 64 + stepOf (stepInv (x % 64)) = x := by
    rw [stepOf_stepInv' (Nat.mod_lt _ (by omega))]; omega
  -- a group's fold at step `x`: its slots' weighted bits
  have hgroup : ∀ a ∈ stepGroups weights,
      (if a.1 = k then
        (foldGroup (groupChunks a.2.length) (BitFold.new (groupRow (weights.getD a.1 #[]) a.2))
          committed n a.2 (x / 64 * 64)).getD (stepInv (x % 64)) 0
      else 0) = if a.1 = k then (a.2.map fun o ↦ slotBits committed n wk o x).sum else 0 := by
    intro a ha
    obtain ⟨-, h1, h8⟩ := mem_stepGroups ha
    by_cases h : a.1 = k
    · rw [if_pos' h, if_pos' h, foldGroup_getD _ _ _ _ _ _ (groupChunks_ge h1 h8)
        (stepInv_lt _), hs0, sum_map_eq_sum_getD, h]
    · rw [if_neg' h, if_neg' h]
  rw [List.map_congr_left hgroup, stepGroups, sum_map_flatMap]
  simp only [List.map_map, Function.comp_def]
  rw [sum_range_list, Finset.sum_eq_single k]
  rotate_left
  · intro k' _ hk'; exact sum_map_eq_zero fun g _ ↦ if_neg' hk'
  · intro h; exact absurd (Finset.mem_range.mpr hk) h
  simp only [ite_true]
  rw [← sum_map_flatten, (splitGroups_spec _ _ le_rfl).1, weightedSlots, sum_map_filter,
    sum_range_list]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  by_cases hp : ((List.range 64).any fun z ↦ wk.getD (64 * o + z) 0 != 0) = true
  · exact if_pos' hp
  · rw [if_neg' hp, slotBits]
    simp only [Bool.not_eq_true, List.any_eq_false, List.mem_range, bne_iff_ne, ne_eq,
      Decidable.not_not] at hp
    exact (Finset.sum_eq_zero fun z hz ↦ by rw [hp z (Finset.mem_range.mp hz)]; simp).symm

end

end ProverAsm.Model.KeccakGkr
