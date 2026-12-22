module

public import ProverAsm.Model.Witness.Columns.Placed
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sigma
import Mathlib.Tactic.SplitIfs

/-!
# `split_stack`'s windows

At the placements `layout_of` gives (`stackedPlacements`), `split_stack`'s sorted order is the order
in which the blocks lie (`placedOrder_eq`), so its loop hands each column with a block of its own
that block, and every other column the empty window (`carve_placed`).
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Columns

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

variable (ks : List Nat)

/-- A column with a block of its own, with its placement. -/
def placedPair (c : Nat) : Nat × Placement := (c, ⟨ks.getD c 0, offOf ks c⟩)

theorem stackedPlacements_getElem? (L : Layout) (hpl : L.placements = (placementsOf ks).1) (c : Nat) :
    (stackedPlacements L)[c]? =
      if c < ks.length then some (if c ∈ blockColsOf ks then some (placedPair ks c).2 else none)
      else none := by
  have hlen : L.placements.length = ks.length := by rw [hpl, placementsOf_length]
  have hget : L.placements[c]? = if c < ks.length then some (placementOf ks (ks.getD c 0) c) else none := by
    have := placementsOf_getD ks c
    rw [← hpl, List.getD_eq_getElem?_getD] at this
    split_ifs with h
    · rw [List.getElem?_eq_getElem (by omega)] at this ⊢
      simpa [h] using this
    · exact List.getElem?_eq_none (by omega)
  simp only [stackedPlacements, List.getElem?_map, List.getElem?_zipIdx, hget]
  split_ifs with h1 h2 <;> simp_all [placementOf, mem_blockColsOf, placedPair]

/-- `split_stack`'s list before its sort: the columns with a block of their own. -/
theorem perm_placedList (L : Layout) (hpl : L.placements = (placementsOf ks).1) :
    ((stackedPlacements L).zipIdx.filterMap fun (p?, i) ↦ p?.map (i, ·)).Perm
      ((blockColsOf ks).map (placedPair ks)) := by
  refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr fun ⟨i, p⟩ ↦ ?_
  · refine List.Nodup.filterMap ?_ ((List.nodup_zipIdx_map_snd _).of_map _)
    rintro ⟨a, i⟩ ⟨a', i'⟩ b h h'
    rcases a with _ | a <;> rcases a' with _ | a' <;> simp_all
    obtain ⟨rfl, rfl⟩ := h
    simp_all
  · exact (nodup_blockColsOf ks).map fun a b h ↦ congrArg Prod.fst h
  · simp only [List.mem_filterMap, List.mem_zipIdx_iff_getElem?, List.mem_map, Prod.exists]
    constructor
    · rintro ⟨a, j, hj, ha⟩
      rcases a with _ | a <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
        Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨h1, h2⟩ := ha
      subst h1 h2
      rw [stackedPlacements_getElem? ks L hpl] at hj
      by_cases h1 : j < ks.length <;> by_cases h2 : j ∈ blockColsOf ks <;> simp [h1, h2] at hj
      exact ⟨j, h2, by rw [← hj]; rfl⟩
    · rintro ⟨c, hc, h⟩
      simp only [placedPair, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨some ⟨ks.getD c 0, offOf ks c⟩, c, ?_, rfl⟩
      rw [stackedPlacements_getElem? ks L hpl]
      simp [((mem_blockColsOf ks).mp hc).1, hc, placedPair]

/-- **`split_stack`'s order is the blocks' order.** -/
theorem placedOrder_eq (L : Layout) (hpl : L.placements = (placementsOf ks).1) {corder : List Nat}
    (hperm : corder.Perm (blockColsOf ks))
    (hoff : ∀ k (hk : k < corder.length), offOf ks corder[k] = prefixSum (2 ^ ks.getD · 0) corder k) :
    placedOrder (stackedPlacements L) = corder.map (placedPair ks) := by
  have htile := blocks_tile ks
  apply List.Perm.eq_of_pairwise (le := fun a b ↦ decide (a.2.index ≤ b.2.index))
  · intro a b ha hb h1 h2
    simp only [decide_eq_true_eq] at h1 h2
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ((List.mergeSort_perm _ _).trans
      (perm_placedList ks L hpl) |>.subset ha)
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hb
    have hc'' := hperm.subset hc'
    simp only [placedPair] at h1 h2
    rw [htile.2.1 c hc c' hc'' (offOf ks c) ⟨le_rfl, by have := Nat.two_pow_pos (ks.getD c 0); omega⟩ ⟨by omega, by
      have := Nat.one_le_two_pow (n := ks.getD c' 0); omega⟩]
  · exact List.pairwise_mergeSort (fun a b c h1 h2 ↦ by simp_all; omega)
      (fun a b ↦ by simp; omega) _
  · rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij
    show decide (offOf ks corder[i] ≤ offOf ks corder[j]) = true
    apply decide_eq_true
    rw [hoff i hi, hoff j hj]
    exact prefixSum_mono _ _ (Nat.le_of_lt hij)
  · exact (List.mergeSort_perm _ _).trans ((perm_placedList ks L hpl).trans (hperm.symm.map _))

/-- The windows a fold of `set!`s along distinct columns hands out. -/
theorem getD_foldl_set (l : List (Nat × Placement)) (hl : (l.map Prod.fst).Nodup) :
    ∀ (wins : Array Win) (c : Nat), (∀ e ∈ l, e.1 < wins.size) →
    (l.foldl (fun wins (i, p) ↦ wins.set! i ⟨.stack, p.index, 2 ^ p.variableCount⟩) wins).getD c Win.empty =
      match l.find? (·.1 == c) with
      | some (_, p) => ⟨.stack, p.index, 2 ^ p.variableCount⟩
      | none => wins.getD c Win.empty := by
  induction l with
  | nil => intro wins c _; simp
  | cons e l ih =>
    intro wins c hlt
    obtain ⟨i, p⟩ := e
    simp only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists] at hl
    rw [List.foldl_cons, ih hl.2 _ c (fun e he ↦ by simpa using hlt e (by simp [he]))]
    simp only [List.find?_cons]
    by_cases hic : i = c
    · subst hic
      have : l.find? (·.1 == i) = none := by
        rw [List.find?_eq_none]
        intro e he h
        simp only [beq_iff_eq] at h
        exact hl.1 e.2 (by rw [← h]; exact he)
      simp [this, Array.getD_eq_getD_getElem?, hlt (i, p) (by simp)]
    · have : (i == c) = false := by simpa using hic
      simp only [this]
      rcases List.find? (fun x ↦ x.fst == c) l with _ | ⟨_, _⟩ <;>
        simp [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, hic]

/-- **`split_stack`'s windows**: a column with a block of its own gets its block, every other
column the empty window, and the stack's tail is zeroed from the total of the blocks. -/
theorem splitStack_placed (L : Layout) (hpl : L.placements = (placementsOf ks).1) (b : Bufs)
    (hfit : placedTotal ks ≤ b.q.size) :
    ∃ wins, splitStack b (stackedPlacements L) = some (zeroTail b (placedTotal ks), wins) ∧
      wins.size = ks.length ∧
      ∀ c, wins.getD c Win.empty =
        if c ∈ blockColsOf ks then ⟨.stack, offOf ks c, 2 ^ ks.getD c 0⟩ else Win.empty := by
  obtain ⟨corder, hperm, hoff⟩ := exists_corder ks
  have hlen : (stackedPlacements L).length = ks.length := by
    simp [stackedPlacements, hpl, placementsOf_length]
  let l := corder.map (placedPair ks)
  have hvar : l.map (·.2.variableCount) = corder.map (ks.getD · 0) := by
    simp [l, placedPair, Function.comp_def]
  have hsum : ((l.map (·.2.variableCount)).map (2 ^ ·)).sum = placedTotal ks := by
    rw [hvar, List.map_map, placedTotal]; exact (hperm.map _).sum_nat
  have hc := carve_prefix b.q.size l (Array.replicate (stackedPlacements L).length Win.empty) 0
    (fun k hk ↦ by
      simp only [l, List.length_map] at hk
      simp only [l, List.getElem_map, placedPair, hvar, Nat.zero_add]
      rw [hoff k hk]
      exact prefixSum_map_of_mem (2 ^ ks.getD · 0) (2 ^ ·) (ks.getD · 0) corder (fun _ _ ↦ rfl) k)
    (by rw [hsum]; omega)
  rw [hsum, Nat.zero_add] at hc
  have hsize : ∀ (l' : List (Nat × Placement)) (wins : Array Win),
      (l'.foldl (fun wins (i, p) ↦ wins.set! i ⟨.stack, p.index, 2 ^ p.variableCount⟩) wins).size =
        wins.size := by
    intro l'
    induction l' with
    | nil => intro; rfl
    | cons e l' ih => intro wins; rw [List.foldl_cons, ih]; simp
  refine ⟨l.foldl (fun wins (i, p) ↦ wins.set! i ⟨.stack, p.index, 2 ^ p.variableCount⟩)
    (Array.replicate (stackedPlacements L).length Win.empty), ?_,
    by rw [hsize, Array.size_replicate, hlen], fun c ↦ ?_⟩
  · unfold splitStack
    rw [placedOrder_eq ks L hpl hperm hoff, hc]
  · have hnd : (l.map Prod.fst).Nodup := by
      simpa [l, placedPair, Function.comp_def] using hperm.nodup_iff.mpr (nodup_blockColsOf ks)
    rw [getD_foldl_set l hnd _ c (fun e he ↦ by
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp he
      simpa [placedPair, hlen] using ((mem_blockColsOf ks).mp (hperm.subset hc')).1)]
    rcases hf : l.find? (·.1 == c) with _ | ⟨i, p⟩
    · have : c ∉ blockColsOf ks := fun h ↦ by
        rw [List.find?_eq_none] at hf
        simpa [placedPair] using hf (placedPair ks c)
          (List.mem_map.mpr ⟨c, hperm.symm.subset h, rfl⟩)
      rw [hf]
      simp only [this, ↓reduceIte]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
      split <;> rfl
    · have h1 := List.mem_of_find?_eq_some hf
      have h2 := List.find?_some hf
      simp only [beq_iff_eq] at h2
      subst h2
      obtain ⟨c', hc', he⟩ := List.mem_map.mp h1
      simp only [placedPair, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [hf]
      simp [hperm.subset hc', List.getD_eq_getElem?_getD]

end ProverAsm.Model.Witness.Columns

end
