module

public import LeanVM.Privacy.Paths

/-!
# Routing the query indices and their weights together

A checked switch in `doc/zk/recursion/prototype/src/opening.rs` either exchanges
two entries or leaves them alone. Projecting away a component commutes with
any sequence of these switches. The discarded tail is checked only on the
indices. No check on its weights is necessary.
-/

@[expose] public section

namespace LeanVM.Privacy.Paths

open LeanVM.Protocol LeanVM.Protocol.Compile

/-- The two addresses and the Boolean control of each switch, in execution order. -/
abbrev Network := List (ℕ × ℕ × Bool)

/-- The action of the checked Boolean switches on an arbitrary list. -/
def route {α : Type} : Network → List α → List α
  | [], xs => xs
  | (i, j, b) :: steps, xs => route steps (if b then xs.swap i j else xs)

/-- A routed list has exactly the original entries with multiplicity. -/
theorem route_perm {α : Type} (steps : Network) (xs : List α) : (route steps xs).Perm xs := by
  induction steps generalizing xs with
  | nil => exact List.Perm.refl _
  | cons st steps ih =>
    obtain ⟨i, j, b⟩ := st
    rw [route]
    refine (ih _).trans ?_
    split
    · exact List.swap_perm xs i j
    · exact List.Perm.refl _

/-- The same bit on two lists routes their pairs. -/
theorem route_map {α β : Type} (steps : Network) (xs : List α) (f : α → β) :
    (route steps xs).map f = route steps (xs.map f) := by
  induction steps generalizing xs with
  | nil => rfl
  | cons st steps ih =>
    obtain ⟨i, j, b⟩ := st
    rw [route, route, ih]
    split
    · rw [List.swap_eq, List.swap_eq]
      by_cases h : i < xs.length ∧ j < xs.length
      · have hm : i < (xs.map f).length ∧ j < (xs.map f).length := by simpa using h
        rw [dite_eq_left h, dite_eq_left hm, List.map_set, List.map_set,
          List.getElem_map, List.getElem_map]
      · have hm : ¬ (i < (xs.map f).length ∧ j < (xs.map f).length) := by simpa using h
        rw [dite_eq_right h, dite_eq_right hm]
    · rfl

variable {α : Type} {H : Bytes → Digest256} {root : Digest256} {height width row : ℕ}

/-- Erase the full paths, keeping the paired indices and weights. -/
def indexWeight (entry : Opening × α) : ℕ × α := (entry.1.leafIndex, entry.2)

/-- Real indices survive truncation. This uses the out-of-range sentinel on the
input and the checked suffix on the output. The weights on that suffix are free. -/
theorem route_unpad {steps : Network} {input tail : List (ℕ × α)}
    {routed : List (Opening × α)} {pad : ℕ} {zero : α}
    (hc : Checked H root height width row (routed.map Prod.fst))
    (hb : ∀ p ∈ input, p.1 < 2 ^ height)
    (hr : route steps (input ++ List.replicate pad (2 ^ height, zero)) =
      routed.map indexWeight ++ tail)
    (ht : ∀ p ∈ tail, p.1 = 2 ^ height) :
    input.Perm (routed.map indexWeight) := by
  let real := fun p : ℕ × α ↦ decide (p.1 < 2 ^ height)
  have hi : input.filter real = input :=
    List.filter_eq_self.mpr fun p hp ↦ decide_eq_true (hb p hp)
  have ho : (routed.map indexWeight).filter real = routed.map indexWeight := by
    refine List.filter_eq_self.mpr fun p hp ↦ ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact decide_eq_true (hc.bound x.1 (List.mem_map_of_mem hx))
  have hpad : (List.replicate pad (2 ^ height, zero)).filter real = [] := by
    refine List.filter_eq_nil_iff.mpr fun p hp ↦ ?_
    rw [(List.mem_replicate.mp hp).2]
    simp [real]
  have hd : tail.filter real = [] := by
    refine List.filter_eq_nil_iff.mpr fun p hp ↦ ?_
    simp [real, ht p hp]
  have hp := (route_perm steps (input ++ List.replicate pad (2 ^ height, zero))).symm.filter real
  rwa [hr, List.filter_append, List.filter_append, hi, ho, hd, hpad,
    List.append_nil, List.append_nil] at hp

/-- Restoring by index preserves the weight attached to each query occurrence,
even when several occurrences have different weights at a common index. -/
theorem restore_tagged {input : List (ℕ × α)} {routed : List (Opening × α)}
    (hc : Checked H root height width row (routed.map Prod.fst))
    (hp : input.Perm (routed.map indexWeight)) :
    (input.map fun p ↦ (atIndex (routed.map Prod.fst) p.1, p.2)).Perm routed := by
  let read := fun p : ℕ × α ↦ (atIndex (routed.map Prod.fst) p.1, p.2)
  have he : routed.map (read ∘ indexWeight) = routed.map id := by
    refine List.map_congr_left fun p hp' ↦ ?_
    exact Prod.ext (hc.atIndex_eq (List.mem_map_of_mem hp')) rfl
  have h := hp.map read
  rwa [List.map_map, he, List.map_id] at h

/-- Any additive batch of checked openings, with per-query weights, is unchanged
by sorting. No cancellation or nonzero-weight assumption enters the result. -/
theorem batch_eq {β : Type} [AddCommMonoid β]
    {input : List (ℕ × α)} {routed : List (Opening × α)}
    (hc : Checked H root height width row (routed.map Prod.fst))
    (hp : input.Perm (routed.map indexWeight)) (term : Opening → α → β) :
    (input.map fun p ↦ term (atIndex (routed.map Prod.fst) p.1) p.2).sum =
      (routed.map fun p ↦ term p.1 p.2).sum := by
  have h := ((restore_tagged hc hp).map fun p ↦ term p.1 p.2).sum_eq
  rwa [List.map_map] at h

end LeanVM.Privacy.Paths

end
