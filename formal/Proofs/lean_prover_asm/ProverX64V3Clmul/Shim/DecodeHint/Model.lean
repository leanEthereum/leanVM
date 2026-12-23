module

public import ProverAsm.Model.Shim.Consumes

/-!
# `decodeHint` on a record's words, step by step

The rewriting lemmas a leaf of `decode_hint`'s walk uses to run the model on the record's words
`recOf w` (`w j` the record's word `j`): `decodeHint_kind` selects the kind's branch; `u32Of_pos`,
`u32Of_neg`, `bitsDest_*`, `nameAt_*`, `fail_bind` run its checks; `unused_recOf` the last one, on
the words from `n` on (`Zero11`). `Dec`'s `pure_bind` is the standard monad law.
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open ProverAsm.Model.Shim ProverAsm.Model.Execute

@[expose] public section

/-- The record's eleven words. -/
abbrev recOf (w : Nat → Nat) : List Nat := (List.range 11).map w

theorem getD_recOf (w : Nat → Nat) {i : Nat} (hi : i < 11) : (recOf w).getD i 0 = w i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- The words from `n` on are zero. -/
def Zero11 (w : Nat → Nat) (n : Nat) : Prop := ∀ k, n ≤ k → k < 11 → w k = 0

instance (w : Nat → Nat) (n : Nat) : Decidable (Zero11 w n) :=
  decidable_of_iff (∀ k < 11, n ≤ k → w k = 0) ⟨fun h k h1 h2 ↦ h k h2 h1, fun h k h2 h1 ↦ h k h1 h2⟩

theorem drop_all_zero (w : Nat → Nat) (n : Nat) :
    ((recOf w).drop n).all (· == 0) = decide (Zero11 w n) := by
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
  constructor
  · intro h k h1 h2
    have := h (w k) (by
      rw [List.mem_iff_getElem?]
      refine ⟨k - n, ?_⟩
      rw [List.getElem?_drop, show n + (k - n) = k by omega, List.getElem?_map,
        List.getElem?_range h2]
      rfl)
    simpa using this
  · intro h x hx
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
    rw [List.getElem?_drop, List.getElem?_map] at hj
    by_cases hj' : n + j < 11
    · rw [List.getElem?_range hj'] at hj
      simp only [Option.map_some, Option.some.injEq] at hj
      subst hj
      simpa using h (n + j) (by omega) hj'
    · rw [List.getElem?_eq_none (by simp; omega)] at hj
      cases hj

/-- Zero from `n` is the word `n` zero and zero from `n + 1`. -/
theorem zero11_step (w : Nat → Nat) {n : Nat} (hn : n < 11) :
    Zero11 w n ↔ w n = 0 ∧ Zero11 w (n + 1) :=
  ⟨fun h ↦ ⟨h n (Nat.le_refl _) hn, fun k h1 h2 ↦ h k (by omega) h2⟩,
    fun ⟨h0, h⟩ k h1 h2 ↦ (Nat.eq_or_lt_of_le h1).elim (fun e ↦ e ▸ h0) fun h1 ↦ h k h1 h2⟩

theorem zero11_end (w : Nat → Nat) : Zero11 w 11 := fun _ h1 h2 ↦ absurd h1 (by omega)

theorem unused_recOf (w : Nat → Nat) (n : Nat) :
    unused (recOf w) n = if Zero11 w n then pure () else fail badInput := by
  unfold unused
  rw [drop_all_zero]
  by_cases h : Zero11 w n <;> simp [h]

/-! ## The checks in `Dec` -/

theorem fail_bind {α β : Type} (s : Nat) (f : α → Dec β) : (fail s >>= f : Dec β) = fail s := rfl

theorem u32Of_pos {x : Nat} (h : x < 2 ^ 32) : (u32Of x : Dec Nat) = pure x := by
  unfold u32Of; simp only [h, ↓reduceIte]

theorem u32Of_neg {x : Nat} (h : ¬ x < 2 ^ 32) : (u32Of x : Dec Nat) = fail badInput := by
  unfold u32Of; simp only [h, ↓reduceIte]; rfl

theorem bitsDest_stack {off : Nat} (h : off < 2 ^ 32) : bitsDest 0 off = pure (.stack off) := by
  simp only [bitsDest, u32Of_pos h]; rfl

theorem bitsDest_heap {off : Nat} (h : off < 2 ^ 32) : bitsDest 1 off = pure (.heap off) := by
  simp only [bitsDest, u32Of_pos h]; rfl

theorem bitsDest_off {kind off : Nat} (hk : kind < 2) (h : ¬ off < 2 ^ 32) :
    bitsDest kind off = fail badInput := by
  obtain rfl | rfl : kind = 0 ∨ kind = 1 := by omega
  all_goals simp only [bitsDest, u32Of_neg h]; rfl

theorem bitsDest_kind {kind off : Nat} (hk : 2 ≤ kind) : bitsDest kind off = fail badInput := by
  unfold bitsDest
  split
  · omega
  · omega
  · rfl

theorem nameAt_ok {names : List String} {i : Nat} (h : i < names.length) :
    nameAt names i = (reserve >>= fun _ ↦ pure names[i]) := by
  simp only [nameAt, List.getElem?_eq_getElem h]

theorem nameAt_bad {names : List String} {i : Nat} (h : ¬ i < names.length) :
    nameAt names i = fail badInput := by
  simp only [nameAt, List.getElem?_eq_none (Nat.le_of_not_lt h)]

/-- `mapM u32Of` of words below `2^32` is the words. -/
theorem mapM_u32Of_pos {xs : List Nat} (h : ∀ x ∈ xs, x < 2 ^ 32) :
    (xs.mapM u32Of : Dec (List Nat)) = pure xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, u32Of_pos (h x (List.mem_cons_self ..)),
      ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)]
    rfl

/-- `mapM u32Of` of words one of which is not below `2^32` fails. -/
theorem mapM_u32Of_neg {xs : List Nat} (h : ∃ x ∈ xs, ¬ x < 2 ^ 32) :
    (xs.mapM u32Of : Dec (List Nat)) = fail badInput := by
  induction xs with
  | nil => obtain ⟨x, hx, -⟩ := h; cases hx
  | cons x xs ih =>
    rw [List.mapM_cons]
    by_cases hx : x < 2 ^ 32
    · rw [u32Of_pos hx]
      have h' : ∃ y ∈ xs, ¬ y < 2 ^ 32 := by
        obtain ⟨y, hy, hy'⟩ := h
        rcases List.mem_cons.mp hy with rfl | hy
        · exact absurd hx hy'
        · exact ⟨y, hy, hy'⟩
      rw [ih h']
      rfl
    · rw [u32Of_neg hx]
      rfl

/-- The record's word `i` in `decodeHint`'s reads, for the leaves' `simp only`. -/
theorem getD_recOf' (w : Nat → Nat) (i : Nat) (hi : i < 11 := by decide) :
    (recOf w).getD i 0 = w i := getD_recOf w hi

end

end ProverX64V3Clmul.Shim.DecodeHint
