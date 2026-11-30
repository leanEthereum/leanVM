module

public import Statement.LeanVmGuestProver

/-!
# `coveragePlan`'s shape: its slots' counts and bounds

`coveragePlan declared raw children` gives a slot to each raw claim (`directSlots`, as many as `raw`) and to each
child's claims (`childSlots`, one list per child, as long as its claims), each slot below the declared claims' and the
duplicates' count (`slot_lt`). The list of a child's slots is the stretch of the flattened slots after the earlier
children's (`flatten_drop_take`).
-/

@[expose] public section

namespace X86Bridge.Wit

open LeanVM.Guest.Prover

section
variable {α : Type} [BEq α] (D : List α)

theorem takeSlot_lt (st : List Bool × List α) (c : α) :
    (takeSlot D st c).1 < D.length + (takeSlot D st c).2.2.length ∧
      st.2.length ≤ (takeSlot D st c).2.2.length := by
  unfold takeSlot
  cases h : (List.range D.length).find? fun j ↦ D[j]? == some c && !(st.1.getD j true) with
  | some j =>
    have hj := List.mem_range.mp (List.mem_of_find?_eq_some h)
    simp only
    omega
  | none =>
    simp only [List.length_append, List.length_singleton]
    omega

theorem takeSlots_lt : ∀ (cs : List α) (st : List Bool × List α),
    (∀ o ∈ (takeSlots D st cs).1, o < D.length + (takeSlots D st cs).2.2.length) ∧
      st.2.length ≤ (takeSlots D st cs).2.2.length ∧ (takeSlots D st cs).1.length = cs.length
  | [], st => by simp [takeSlots]
  | c :: cs, st => by
    have h1 := takeSlot_lt D st c
    have h2 := takeSlots_lt cs (takeSlot D st c).2
    simp only [takeSlots, List.mem_cons, List.length_cons]
    refine ⟨fun o ho => ?_, by omega, by omega⟩
    rcases ho with rfl | ho
    · omega
    · exact h2.1 o ho

theorem takeSlotsAll_lt : ∀ (css : List (List α)) (st : List Bool × List α),
    (∀ o ∈ (takeSlotsAll D st css).1.flatten, o < D.length + (takeSlotsAll D st css).2.2.length) ∧
      st.2.length ≤ (takeSlotsAll D st css).2.2.length ∧
      (takeSlotsAll D st css).1.map List.length = css.map List.length
  | [], st => by simp [takeSlotsAll]
  | cs :: css, st => by
    have h1 := takeSlots_lt D cs st
    have h2 := takeSlotsAll_lt css (takeSlots D st cs).2
    simp only [takeSlotsAll, List.flatten_cons, List.mem_append, List.map_cons, List.cons.injEq]
    refine ⟨fun o ho => ?_, by omega, h1.2.2, h2.2.2⟩
    rcases ho with ho | ho
    · have := h1.1 o ho
      omega
    · exact h2.1 o ho

/-- **Each slot is below the declared claims' and the duplicates' count.** -/
theorem slot_lt (raw : List α) (children : List (List α)) :
    ∀ o ∈ (coveragePlan D raw children).directSlots ++ (coveragePlan D raw children).childSlots.flatten,
      o < D.length + (coveragePlan D raw children).duplicates.length := by
  have h1 := takeSlots_lt D raw (D.map fun _ ↦ false, [])
  have h2 := takeSlotsAll_lt D children (takeSlots D (D.map fun _ ↦ false, []) raw).2
  intro o ho
  simp only [coveragePlan, List.mem_append] at ho ⊢
  rcases ho with ho | ho
  · have := h1.1 o ho
    omega
  · exact h2.1 o ho

/-- A raw claim's slot each. -/
theorem directSlots_length (raw : List α) (children : List (List α)) :
    (coveragePlan D raw children).directSlots.length = raw.length :=
  (takeSlots_lt D raw _).2.2

/-- A child's slots: one per claim. -/
theorem childSlots_lengths (raw : List α) (children : List (List α)) :
    (coveragePlan D raw children).childSlots.map List.length = children.map List.length :=
  (takeSlotsAll_lt D children _).2.2

/-- As many children's slot lists as children. -/
theorem childSlots_len (raw : List α) (children : List (List α)) :
    (coveragePlan D raw children).childSlots.length = children.length := by
  simpa using congrArg List.length (childSlots_lengths D raw children)

end

/-- **The `i`-th list of a flattening**, after the earlier ones' entries. -/
theorem flatten_drop_take {β : Type} : ∀ (L : List (List β)) (i : ℕ) (hi : i < L.length),
    (L.flatten.drop ((L.take i).map List.length).sum).take L[i].length = L[i]
  | [], _, hi => absurd hi (by simp)
  | l :: L, 0, _ => by simp
  | l :: L, i + 1, hi => by
    simp only [List.flatten_cons, List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
    rw [List.drop_length_add_append]
    exact flatten_drop_take L i (by simpa using hi)

theorem getD_lt {β : Type} (l : List β) (d : β) {i : ℕ} (h : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- `flatMap` over a list is over its indices. -/
theorem flatMap_range {β γ : Type} (f : ℕ → List γ) (g : β → List γ) :
    ∀ (l : List β), (∀ i (hi : i < l.length), f i = g l[i]) → (List.range l.length).flatMap f = l.flatMap g
  | [], _ => rfl
  | b :: l, h => by
    have ih := flatMap_range (fun i => f (i + 1)) g l fun i hi => h (i + 1) (by simpa using hi)
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.flatMap_cons,
      h 0 (by simp), ← ih]
    rfl

end X86Bridge.Wit

end
