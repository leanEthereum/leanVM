module

public import ProverAsm.Model.Witness.Columns.Bufs

/-!
# The specification's stack, word by word

`stackArray` writes every placed column at its placement over zeros. When every placed column
agrees with one function `T` on its words (`stackArray_getD`), a word of the stack is `T`'s if a
placed column covers it, and zero otherwise.
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Columns

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

/-- One column written at its placement (`stackArray`'s step). -/
def stackStep (stack : Array K) : Option Placement × Array K → Array K
  | (some placement, col) =>
    Nat.fold col.size (fun i _ stack ↦ stack.set! (placement.index + i) col[i]) stack
  | (none, _) => stack

theorem stackArray_eq_foldl (layout : Layout) (cols : Array (Array K)) :
    stackArray layout cols = (layout.placements.zip cols.toList).foldl stackStep
      (Array.replicate (2 ^ layout.stackLog) 0) := by
  unfold stackArray
  congr 1
  funext stack e
  rcases e with ⟨_ | _, _⟩ <;> rfl

private theorem getD_set! (s : Array K) (i p : Nat) (v : K) :
    (s.set! i v).getD p 0 = if p = i ∧ p < s.size then v else s.getD p 0 := by
  simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  grind

theorem size_stackStep (s : Array K) (e : Option Placement × Array K) :
    (stackStep s e).size = s.size := by
  rcases e with ⟨_ | pl, col⟩
  · rfl
  · show (Nat.fold col.size (fun i _ stack ↦ stack.set! (pl.index + i) col[i]) s).size = s.size
    refine fold_inv (fun _ s' ↦ s'.size = s.size) col.size
      (fun i _ stack ↦ stack.set! (pl.index + i) col[i]) s rfl ?_
    intro i hi a ha
    simpa [Array.set!_eq_setIfInBounds] using ha

theorem getD_stackStep (s : Array K) (pl : Placement) (col : Array K) (p : Nat) :
    (stackStep s (some pl, col)).getD p 0 =
      if pl.index ≤ p ∧ p < pl.index + col.size ∧ p < s.size then col.getD (p - pl.index) 0
      else s.getD p 0 := by
  refine (fold_inv (fun i s' ↦ s'.size = s.size ∧ s'.getD p 0 =
      if pl.index ≤ p ∧ p < pl.index + i ∧ p < s.size then col.getD (p - pl.index) 0
      else s.getD p 0) _ _ s ⟨rfl, by grind⟩ fun i hi a ⟨hs, ha⟩ ↦ ⟨by simp [hs], ?_⟩).2
  rw [getD_set!, ha, hs]
  by_cases h : p = pl.index + i
  · subst h; simp [Array.getD_eq_getD_getElem?, hi]
  · grind

/-- A word some column of `E` covers. -/
def Covered (E : List (Option Placement × Array K)) (p : Nat) : Prop :=
  ∃ e ∈ E, ∃ pl, e.1 = some pl ∧ pl.index ≤ p ∧ p < pl.index + e.2.size

/-- **The stack's fold, word by word**: over an array whose words are `T`'s where `C` holds and
zero elsewhere, writing columns that agree with `T` leaves `T` where `C` holds or a column covers,
and zero elsewhere. -/
theorem foldl_stackStep (T : Nat → K) (N : Nat) :
    ∀ (E : List (Option Placement × Array K)), (∀ e ∈ E, ∀ pl, e.1 = some pl → ∀ j < e.2.size,
      pl.index + j < N ∧ e.2.getD j 0 = T (pl.index + j)) →
    ∀ (s : Array K) (C : Nat → Prop), s.size = N →
    (∀ p < N, (C p → s.getD p 0 = T p) ∧ (¬ C p → s.getD p 0 = 0)) →
    ∀ p < N, ((C p ∨ Covered E p) → (E.foldl stackStep s).getD p 0 = T p) ∧
      (¬ (C p ∨ Covered E p) → (E.foldl stackStep s).getD p 0 = 0)
  | [], _, s, C, _, hs, p, hp => by simpa [Covered] using hs p hp
  | (pl?, col) :: E, hE, s, C, hsz, hs, p, hp => by
    rw [List.foldl_cons]
    have hstep : ∀ q < N, ((C q ∨ Covered [(pl?, col)] q) → (stackStep s (pl?, col)).getD q 0 = T q) ∧
        (¬ (C q ∨ Covered [(pl?, col)] q) → (stackStep s (pl?, col)).getD q 0 = 0) := by
      intro q hq
      have hsq := hs q hq
      rcases pl? with _ | pl
      · simpa [stackStep, Covered] using hsq
      · rw [getD_stackStep, hsz]
        have hcol := hE _ List.mem_cons_self pl rfl
        by_cases hin : pl.index ≤ q ∧ q < pl.index + col.size
        · have := (hcol (q - pl.index) (show q - pl.index < col.size by omega)).2
          rw [Nat.add_sub_cancel' hin.1] at this
          have hc : Covered [(some pl, col)] q := ⟨_, List.mem_singleton_self _, pl, rfl, hin⟩
          have hc' : pl.index ≤ q ∧ q < pl.index + col.size ∧ q < N := ⟨hin.1, hin.2, hq⟩
          simp only [hc', and_self, ↓reduceIte, this]
          exact ⟨fun _ ↦ trivial, fun h ↦ absurd (Or.inr hc) h⟩
        · have hnc : ¬ Covered [(some pl, col)] q := by
            rintro ⟨e, he, pl', h1, h2⟩
            simp only [List.mem_singleton] at he
            subst he; cases h1; exact hin h2
          have : ¬ (pl.index ≤ q ∧ q < pl.index + col.size ∧ q < N) := fun h ↦ hin ⟨h.1, h.2.1⟩
          simp only [this, ↓reduceIte]
          exact ⟨fun h ↦ hsq.1 (h.resolve_right hnc), fun h ↦ hsq.2 (fun hc ↦ h (Or.inl hc))⟩
    have ih := foldl_stackStep T N E (fun e he ↦ hE e (List.mem_cons_of_mem _ he)) _
      (fun q ↦ C q ∨ Covered [(pl?, col)] q) (by rw [size_stackStep, hsz]) hstep p hp
    have hcov : Covered ((pl?, col) :: E) p ↔ Covered [(pl?, col)] p ∨ Covered E p := by
      simp only [Covered, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨e, he | he, h⟩
        · exact Or.inl ⟨e, he, h⟩
        · exact Or.inr ⟨e, he, h⟩
      · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
        · exact ⟨e, Or.inl he, h⟩
        · exact ⟨e, Or.inr he, h⟩
    rw [hcov, ← or_assoc]
    exact ih

end ProverAsm.Model.Witness.Columns

end
