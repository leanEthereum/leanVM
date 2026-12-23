module

public import ProverAsm.Layout.FillJob.Model

/-!
# A fill's windows, as the trampoline indexes them

The trampolines stream column `c` of a block into window `c` of the windows' array, skipping the
empty ones; the effect (`fillEff`) indexes the windows of the height alone (`fillCols`, the nonempty
ones in order). `fillCols_getD`: window `c` of the height is entry `(take c).countP` of `fillCols`,
with its column of the model's fill; `fillCols_mem`: every entry of `fillCols` is such a window.
-/

namespace ProverAsm.Contract.Layout

open ProverAsm.Model.Witness.Tables LeanVM.Parameters

@[expose] public section

/-- **An element of a list that the filter keeps** is the filtered list's entry at the count of
the kept ones before it. -/
theorem getElem_filter_countP {γ : Type} (p : γ → Bool) :
    ∀ (l : List γ) (i : Nat) (hi : i < l.length), p l[i] = true →
      ∃ h : (l.take i).countP p < (l.filter p).length, (l.filter p)[(l.take i).countP p] = l[i]
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | x :: l, 0, _, hp => by
    simp only [List.getElem_cons_zero] at hp
    simp [hp]
  | x :: l, i + 1, hi, hp => by
    obtain ⟨h, e⟩ := getElem_filter_countP p l i (by simp at hi; omega) hp
    by_cases hx : p x = true
    · refine ⟨by simp [hx]; omega, ?_⟩
      simp only [List.take_succ_cons, List.countP_cons, hx, ↓reduceIte, List.filter_cons,
        List.getElem_cons_succ, e]
    · refine ⟨by simpa [List.filter_cons, hx, List.countP_cons] using h, ?_⟩
      simp only [List.take_succ_cons, List.countP_cons, hx, List.filter_cons, List.getElem_cons_succ]
      simpa using e

/-- **Every entry of a filtered list is at the count of the kept ones before some kept element.** -/
theorem exists_countP_eq {γ : Type} (p : γ → Bool) :
    ∀ (l : List γ) (k : Nat), k < (l.filter p).length →
      ∃ c, ∃ hc : c < l.length, p l[c] = true ∧ (l.take c).countP p = k
  | [], k, hk => by simp at hk
  | x :: l, k, hk => by
    by_cases hx : p x = true
    · cases k with
      | zero => exact ⟨0, by simp, by simpa using hx, by simp⟩
      | succ k =>
        obtain ⟨c, hc, h1, h2⟩ := exists_countP_eq p l k (by simp [hx] at hk; omega)
        exact ⟨c + 1, by simp; omega, by simpa using h1, by
          rw [List.take_succ_cons, List.countP_cons, h2]; simp [hx]⟩
    · obtain ⟨c, hc, h1, h2⟩ := exists_countP_eq p l k (by simpa [hx] using hk)
      exact ⟨c + 1, by simp; omega, by simpa using h1, by
        rw [List.take_succ_cons, List.countP_cons, h2]; simp [hx]⟩

theorem size_fillBlock {N : Nat} (padding : Buf N) (n nRows : Nat) (f : Nat → Nat → Buf N → Buf N)
    (out : Array (Array K)) (b : Nat) : (fillBlock padding n nRows f out b).size = out.size := by
  simp [fillBlock]

theorem size_runs (ctx : FillCtx) (N nRows : Nat) (f : Nat → Nat → Buf N → Buf N) (out : Array (Array K)) :
    (ctx.runs N nRows f out).size = out.size := by
  unfold FillCtx.runs
  generalize (List.range ((ctx.height + runRows - 1) / runRows)) = l
  induction l generalizing out with
  | nil => rfl
  | cons b l ih => simp only [List.foldl_cons]; rw [ih, size_fillBlock]

/-- **A fill keeps the windows' count.** -/
theorem size_fill (kind : TableKind) (ctx : FillCtx) (out : Array (Array K)) :
    (kind.fill ctx out).size = out.size := by
  cases kind <;> exact size_runs ..

theorem size_out (a : FillArgs) : a.out.size = a.windows.length := by simp [FillArgs.out]

variable {kind : TableKind} {a : FillArgs}

/-- The fill's windows paired with the model's columns. -/
abbrev winCols (kind : TableKind) (a : FillArgs) : List ((BitVec 64 × Nat) × Array K) :=
  a.windows.zip (kind.fill (a.ctx kind) a.out).toList

theorem length_winCols : (winCols kind a).length = a.windows.length := by
  simp [winCols, size_fill, size_out]

/-- The index in `fillCols` of window `c`. -/
def colIdx (kind : TableKind) (a : FillArgs) (c : Nat) : Nat :=
  ((winCols kind a).take c).countP (fun x ↦ decide (x.1.2 ≠ 0))

theorem getElem_winCols {c : Nat} (hc : c < (winCols kind a).length) :
    (winCols kind a)[c] = (a.windows[c]'(by rw [length_winCols] at hc; exact hc),
      (kind.fill (a.ctx kind) a.out).getD c #[]) := by
  simp only [winCols, List.getElem_zip, Array.getElem_toList, Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_eq_getElem (by rw [size_fill, size_out]; rw [length_winCols] at hc; exact hc)]
  rfl

/-- **Window `c` of the height is entry `colIdx c` of `fillCols`**, with column `c` of the fill. -/
theorem fillCols_getD {c : Nat} (hc : c < a.windows.length) (hne : a.windows[c].2 ≠ 0) :
    colIdx kind a c < (fillCols kind a).length ∧
      (fillCols kind a).getD (colIdx kind a c) default =
        (a.windows[c].1, (kind.fill (a.ctx kind) a.out).getD c #[]) := by
  have hc' : c < (winCols kind a).length := by rw [length_winCols]; exact hc
  obtain ⟨h, e⟩ := getElem_filter_countP (fun x : (BitVec 64 × Nat) × Array K ↦ decide (x.1.2 ≠ 0))
    (winCols kind a) c hc' (by rw [getElem_winCols hc']; simpa using hne)
  have hl : (fillCols kind a).length = ((winCols kind a).filter fun x ↦ decide (x.1.2 ≠ 0)).length := by
    simp [fillCols, winCols]
  refine ⟨by rw [hl]; exact h, ?_⟩
  simp only [fillCols, List.getD_eq_getElem?_getD, List.getElem?_map]
  show (Option.map _ ((winCols kind a).filter fun x ↦ decide (x.1.2 ≠ 0))[colIdx kind a c]?).getD _ = _
  rw [show colIdx kind a c = (List.take c (winCols kind a)).countP (fun x ↦ decide (x.1.2 ≠ 0)) from rfl,
    List.getElem?_eq_getElem h, e, getElem_winCols hc']
  rfl

/-- **Every entry of `fillCols` is a window of the height**, at its `colIdx`. -/
theorem fillCols_mem {k : Nat} (hk : k < (fillCols kind a).length) :
    ∃ c, ∃ hc : c < a.windows.length, a.windows[c].2 ≠ 0 ∧ colIdx kind a c = k := by
  have hl : (fillCols kind a).length = ((winCols kind a).filter fun x ↦ decide (x.1.2 ≠ 0)).length := by
    simp [fillCols, winCols]
  rw [hl] at hk
  obtain ⟨c, hc, h1, h2⟩ := exists_countP_eq _ _ k hk
  have hc' : c < a.windows.length := by rw [length_winCols] at hc; exact hc
  refine ⟨c, hc', ?_, h2⟩
  rw [getElem_winCols hc] at h1
  simpa using h1

/-- **A window of the height's address is one of `fillAddrs`.** -/
theorem mem_fillAddrs {c : Nat} (hc : c < a.windows.length) (hne : a.windows[c].2 ≠ 0) :
    a.windows[c].1 ∈ fillAddrs kind a := by
  obtain ⟨hk, e⟩ := fillCols_getD (kind := kind) hc hne
  have := List.getElem_mem hk
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at e
  rw [e] at this
  exact List.mem_map.mpr ⟨_, this, rfl⟩

/-- `fillAddrs`' entry `colIdx c` is window `c`'s address. -/
theorem fillAddrs_getD {c : Nat} (hc : c < a.windows.length) (hne : a.windows[c].2 ≠ 0) :
    (fillAddrs kind a).getD (colIdx kind a c) 0 = a.windows[c].1 := by
  obtain ⟨hk, e⟩ := fillCols_getD (kind := kind) hc hne
  simp only [List.getD_eq_getElem?_getD] at e ⊢
  simp only [fillAddrs, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
    Option.getD_some] at e ⊢
  rw [e]

/-- **Word `j` of window `c` of the height**: the fill's word, word `j % 32` of column `c` of block
`j / 32`'s buffer. -/
theorem fillVal_colIdx {c : Nat} (hc : c < a.windows.length) (hne : a.windows[c].2 ≠ 0)
    {j : Nat} (hj : j < a.height) :
    fillVal kind a (colIdx kind a c) j =
      kWord (((blockOut kind a (j / runRows))[c]?.getD (Vector.replicate _ 0))[j % runRows]?.getD 0) := by
  obtain ⟨-, e⟩ := fillCols_getD (kind := kind) hc hne
  unfold fillVal
  rw [e]
  congr 1
  refine fill_getD kind a ?_ hj
  simp only [FillArgs.out, Array.getD_eq_getD_getElem?, Array.getElem?_map, List.getElem?_toArray,
    List.getElem?_eq_getElem hc, Option.map_some, Option.getD_some, hne, ↓reduceIte, Array.size_replicate]

end

end ProverAsm.Contract.Layout
