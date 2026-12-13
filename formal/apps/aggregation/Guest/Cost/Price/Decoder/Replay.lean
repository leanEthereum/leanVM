module

import Guest.Cost.Price.Decoder.Key
public import Guest.DecoderTables.Bounds
public import Guest.DecodeR.Decode
public import Cost.Price
import Isa.Parameters.Generator

/-!
# The fast decoder's prices: the pc table and the entry map's key

* **the pc table**: at most one function at a pc (`pcTable_getD_length_le_one`: the guest's entry
  pcs increase, `pcFold_getD_le` as filled so far), so a pc's word is at most `nFns`
  (`le_of_unpackFns`);
* **an entry's key**, plus one, has at most `151` limbs (`limbs_entryAddrR_le`), read and
  written at `472` and `478` (`dict_entry_le`).

The compiled replay is bounded in `LinkReplay.lean`.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Ram LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Located LeanVM.Extraction.Fast
  Common.Parameters Cost.Ram
open Cost.Machine
open Cost.Machine (Op limbs)

@[expose] public section

/-! ## The pc table -/

set_option maxRecDepth 100000 in
/-- The guest's entry pcs are distinct: one function at most at a pc's code. -/
theorem countP_pcCode_le_one (k : ℕ) :
    (List.range nFns).countP (fun j ↦ decide (Guest.DecoderTables.pcCode j = k)) ≤ 1 := by
  have hlen : Guest.DecoderTables.guestEntriesList.length = nFns := rfl
  have hn : Guest.DecoderTables.guestEntriesList.Nodup :=
    (List.isChain_iff_pairwise.mp Guest.DecoderTables.guestEntriesList_chain).imp Nat.ne_of_lt
  by_cases h0 : ∃ j0 ∈ List.range nFns, Guest.DecoderTables.pcCode j0 = k
  · obtain ⟨j0, hj0, hk⟩ := h0
    have hmono : (List.range nFns).countP (fun j ↦ decide (Guest.DecoderTables.pcCode j = k)) ≤
        (List.range nFns).countP (fun j ↦ decide (Guest.DecoderTables.guestEntriesList.getD j 0 =
          Guest.DecoderTables.guestEntriesList.getD j0 0)) := by
      refine List.countP_mono_left fun j _ hj ↦ ?_
      rw [decide_eq_true_iff] at hj ⊢
      have hc : Guest.DecoderTables.pcCode j = Guest.DecoderTables.pcCode j0 := hj.trans hk.symm
      unfold Guest.DecoderTables.pcCode at hc
      have := gpow_injOn (show Guest.DecoderTables.guestEntries.getD j 0 ∈ Set.Iio (2 ^ 64 - 1) by
          have := Guest.DecoderTables.entry_lt j; simp only [Set.mem_Iio]; omega)
        (show Guest.DecoderTables.guestEntries.getD j0 0 ∈ Set.Iio (2 ^ 64 - 1) by
          have := Guest.DecoderTables.entry_lt j0; simp only [Set.mem_Iio]; omega)
        (laneCode_injective hc)
      rwa [Guest.DecoderTables.guestEntries_getD, Guest.DecoderTables.guestEntries_getD] at this
    have hcnt : (List.range nFns).countP (fun j ↦
        decide (Guest.DecoderTables.guestEntriesList.getD j 0 =
          Guest.DecoderTables.guestEntriesList.getD j0 0)) =
        Guest.DecoderTables.guestEntriesList.count
          (Guest.DecoderTables.guestEntriesList.getD j0 0) := by
      rw [← hlen]; exact Guest.DecoderTables.range_countP_getD _ _
    have := List.nodup_iff_count_le_one.mp hn (Guest.DecoderTables.guestEntriesList.getD j0 0)
    omega
  · simp only [not_exists, not_and] at h0
    have : (List.range nFns).countP (fun j ↦ decide (Guest.DecoderTables.pcCode j = k)) = 0 :=
      List.countP_eq_zero.2 fun j hj ↦ by simpa using h0 j hj
    omega

/-- **The functions filed so far at a pc's code**: at most one, each below `j`. -/
theorem pcFold_getD_le {j : ℕ} (hj : j ≤ nFns) (k : ℕ) :
    (((List.range j).foldl Guest.DecoderTables.addEntry .empty).getD k []).length ≤ 1 ∧
      ∀ i ∈ ((List.range j).foldl Guest.DecoderTables.addEntry .empty).getD k [], i < j := by
  rw [Guest.DecoderTables.pcFold_getD, SortedMap.getD_empty, List.append_nil]
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [List.length_reverse, ← List.countP_eq_length_filter]
    exact (List.range_sublist.2 hj).countP_le.trans (countP_pcCode_le_one k)
  · simp only [List.mem_reverse, List.mem_filter, List.mem_range] at hi
    exact hi.1

/-- **At most one function at a pc.** -/
theorem pcTable_getD_length_le_one (k : ℕ) : (pcTable.getD k []).length ≤ 1 := by
  rw [← Guest.DecoderTables.pcTableT_eq]
  exact (pcFold_getD_le le_rfl k).1

/-- A word unpacking to at most one function below `N` is at most `N`. -/
theorem le_of_unpackFns {v N : ℕ} (h1 : (unpackFns v).length ≤ 1)
    (h2 : ∀ j ∈ unpackFns v, j < N) : v ≤ N := by
  rw [unpackFns] at h1 h2
  split_ifs at h1 h2 with hv
  · omega
  · have hj := h2 _ List.mem_cons_self
    rw [List.length_cons] at h1
    have h0 : unpackFns (v / 2 ^ 64) = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [unpackFns] at h0
    split_ifs at h0 with hq
    · omega

/-! ## The entry map's key -/

/-- The entry map's key of function `j < nFns`, plus one: at most `151` limbs (`147` digits). -/
theorem limbs_entryAddrR_le (d : Dict) {κ : ℕ} (L : MemoryImage κ) (fp : K) {j : ℕ}
    (hj : j < nFns) : limbs (entryAddrR d L fp j + 1) ≤ 151 := by
  have ha := Guest.DecoderTables.argCount_le j
  have hr := Guest.DecoderTables.retCount_le j
  have hj' := nFns_lt
  unfold entryAddrR
  generalize Guest.DecoderTables.guestArgCounts.getD j 0 = na at *
  generalize Guest.DecoderTables.guestRetCounts.getD j 0 = nr at *
  have h0 : keyBase + j < keyBase ^ 2 := by
    have : keyBase * 2 ≤ keyBase * keyBase := Nat.mul_le_mul_left _ keyBase_pos
    rw [pow_two]; unfold keyBase at this ⊢; omega
  have hv1 := packWordsR_lt d L na (fp * Common.Parameters.g * Common.Parameters.g) (keyBase + j) 2 h0
    (by omega)
  generalize packWordsR d L (fp * Common.Parameters.g * Common.Parameters.g) na (keyBase + j) = p at *
  have hsep : p.1 * keyBase + keySep < keyBase ^ (2 + 2 * na + 1) :=
    push_lt (by unfold keySep keyBase; omega) hv1
  have hv2 := packWordsR_lt d L nr p.2 (p.1 * keyBase + keySep) (2 + 2 * na + 1) hsep
    (by omega)
  have hP := keyBase_pow_le (show 2 + 2 * na + 1 + 2 * nr ≤ 192 by omega)
  have := mul256_lt (Nat.lt_of_lt_of_le hv2 hP)
  refine (Price.limbs_le (m := 2 + 2 * na + 1 + 2 * nr + 3 + 1) (by omega) ?_).trans (by omega)
  dsimp only
  rw [tagKey_eq (by decide)]
  exact Nat.lt_of_le_of_lt (by unfold tagEntries; omega) this

theorem dict_entry_le (d : Dict) {κ : ℕ} (L : MemoryImage κ) (fp : K) {j : ℕ} (hj : j < nFns) :
    Price.dictGet (entryAddrR d L fp j) ≤ 472 ∧ Price.dictSet (entryAddrR d L fp j) ≤ 478 := by
  have := limbs_entryAddrR_le d L fp hj
  simp only [Price.dictGet, Price.dictSet, Price.dictCell, Glue.values, A]
  omega

end

end LeanVM.Guest.DecodeR
