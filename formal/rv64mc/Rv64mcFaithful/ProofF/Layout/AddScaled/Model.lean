/-
  Rv64mcFaithful.ProofF.Layout.AddScaled.Model

  **The Model's side of `Form::add_scaled`**, as the compiled loops read it.

  * `pre f g w k`: `self`'s terms after the first `k` terms of `other`, the outer loop's invariant (`addScaledRust`'s
    fold cut at `k`); `pre_succ` is one iteration, `pre_all` the result, `pre_length_le` the length bound.
  * `capTo c n`: the capacity `grow_one`'s chain from `c` reaches when a vector of length `n` is full at most once
    per push; `capTo_succ`, `growsP_succ` are one push, `growsP_mono` the monotonicity the final peak reads.
  * `cmpFrom a b i`: the compiled lexicographic comparison of two `Vec<usize>` from index `i` (the word loop, then the
    lengths), which is `List`'s `<` on the suffixes (`cmpFrom_eq`).

  ## Main definitions

  * `step`, `pre`, `capTo`, `cmpFrom`

  ## Main results

  * `pre_zero`, `pre_succ`, `pre_all`, `addTermRust_length_le`, `pre_length_le`
  * `le_capTo`, `capTo_succ`, `growsP_succ`, `growsP_mono`
  * `cmpFrom_eq`, `cmpFrom_zero`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Layout

namespace Rv64mc.ProofF.Layout.AddScaled

open LeanVM.Protocol.Verifier Rv64mc.Model Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared.Contracts (growsP)

/-! ## The outer fold -/

/-- One term of `other`, scaled by `w`, added into `self`'s terms. -/
def step (w : LeanVM.Parameters.E) (ts : List (List ℕ × LeanVM.Parameters.E)) (t : List ℕ × LeanVM.Parameters.E) :
    List (List ℕ × LeanVM.Parameters.E) :=
  addTermRust ts t.1 (w * t.2)

/-- **`self`'s terms after `k` terms of `other`.** -/
def pre (f g : Form) (w : LeanVM.Parameters.E) (k : ℕ) : List (List ℕ × LeanVM.Parameters.E) :=
  (g.terms.take k).foldl (step w) f.terms

variable {f g : Form} {w : LeanVM.Parameters.E} {k : ℕ}

theorem pre_zero : pre f g w 0 = f.terms := rfl

theorem pre_succ (h : k < g.terms.length) : pre f g w (k + 1) = step w (pre f g w k) g.terms[k] := by
  unfold pre
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

theorem pre_all : pre f g w g.terms.length = (addScaledRust f g w).terms := by
  unfold pre addScaledRust step; rw [List.take_length]

/-- **An added term grows the terms by at most one.** -/
theorem addTermRust_length_le (ts : List (List ℕ × LeanVM.Parameters.E)) (m : List ℕ) (c : LeanVM.Parameters.E) :
    (addTermRust ts m c).length ≤ ts.length + 1 := by
  have hle := partitionPointRust_le ts fun t ↦ decide (t.1 < m)
  unfold addTermRust
  dsimp only
  split
  · split
    · rw [List.length_set]; omega
    · rw [List.length_insertIdx_of_le_length hle]
  · rw [List.length_insertIdx_of_le_length hle]

theorem pre_length_le (hk : k ≤ g.terms.length) : (pre f g w k).length ≤ f.terms.length + k := by
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    rw [pre_succ (by omega)]
    have := addTermRust_length_le (pre f g w k) g.terms[k].1 (w * g.terms[k].2)
    have := ih (by omega)
    unfold step; omega

/-! ## `grow_one`'s chain -/

/-- **The capacity the chain from `c` reaches for `n` elements**: `c` if it holds them, else the chain's next. -/
def capTo (c n : ℕ) : ℕ := if n ≤ c then c else capTo (max (2 * c) 4) n
termination_by n - c
decreasing_by omega

theorem capTo_of_le {c n : ℕ} (h : n ≤ c) : capTo c n = c := by rw [capTo]; simp only [h, ↓reduceIte]

theorem capTo_of_lt {c n : ℕ} (h : c < n) : capTo c n = capTo (max (2 * c) 4) n := by
  rw [capTo]; simp only [show ¬ n ≤ c by omega, ↓reduceIte]

theorem growsP_of_le {sz c n : ℕ} (h : n ≤ c) : growsP sz c n = 0 := by rw [growsP]; simp only [h, ↓reduceIte]

theorem growsP_of_lt {sz c n : ℕ} (h : c < n) :
    growsP sz c n = alignSize (sz * max (2 * c) 4) + growsP sz (max (2 * c) 4) n := by
  rw [growsP]; simp only [show ¬ n ≤ c by omega, ↓reduceIte]

theorem le_capTo (c n : ℕ) : n ≤ capTo c n := by
  induction c using capTo.induct n with
  | case1 c h => rw [capTo_of_le h]; exact h
  | case2 c h ih => rw [capTo_of_lt (by omega)]; exact ih

/-- **One push**: the capacity holds `n + 1` unless the vector was full (`n = capTo c n`), when it grows once. -/
theorem capTo_succ (c n : ℕ) :
    capTo c (n + 1) = if n = capTo c n then max (2 * capTo c n) 4 else capTo c n := by
  induction c using capTo.induct n with
  | case1 c h =>
    rw [capTo_of_le h]
    by_cases e : n = c
    · subst e
      simp only [↓reduceIte]; rw [capTo_of_lt (by omega), capTo_of_le (by omega)]
    · simp only [e, ↓reduceIte]; rw [capTo_of_le (by omega)]
  | case2 c h ih =>
    rw [capTo_of_lt (n := n + 1) (by omega), capTo_of_lt (n := n) (by omega), ih]

/-- **One push's allocation**: none unless the vector was full, then the next capacity's buffer. -/
theorem growsP_succ (sz c n : ℕ) : growsP sz c (n + 1) =
    growsP sz c n + if n = capTo c n then alignSize (sz * max (2 * capTo c n) 4) else 0 := by
  induction c using capTo.induct n with
  | case1 c h =>
    rw [capTo_of_le h, growsP_of_le h]
    by_cases e : n = c
    · subst e
      simp only [↓reduceIte]; rw [growsP_of_lt (by omega), growsP_of_le (by omega)]
      omega
    · simp only [e, ↓reduceIte]; rw [growsP_of_le (by omega)]
  | case2 c h ih =>
    rw [growsP_of_lt (n := n + 1) (by omega), growsP_of_lt (n := n) (by omega), capTo_of_lt (n := n) (by omega),
      ih]
    omega

theorem growsP_mono (sz c : ℕ) {n n' : ℕ} (h : n ≤ n') : growsP sz c n ≤ growsP sz c n' := by
  induction n', h using Nat.le_induction with
  | base => exact le_refl _
  | succ n' _ ih => rw [growsP_succ]; omega

/-! ## The lexicographic comparison -/

/-- **The compiled comparison of `a` and `b` from index `i`**: the first index below both lengths where they differ
decides by `<`, else the lengths do. -/
def cmpFrom (a b : List ℕ) (i : ℕ) : Bool :=
  if h : i < a.length ∧ i < b.length then
    if a[i] = b[i] then cmpFrom a b (i + 1) else decide (a[i] < b[i])
  else decide (a.length < b.length)
termination_by a.length - i

theorem cmpFrom_eq (a b : List ℕ) (i : ℕ) (ha : i ≤ a.length) (hb : i ≤ b.length) :
    cmpFrom a b i = decide (a.drop i < b.drop i) := by
  induction i using cmpFrom.induct a b with
  | case1 i h e ih =>
    rw [cmpFrom]; simp only [h, e, and_self, ↓reduceDIte, ↓reduceIte]; rw [ih (by omega) (by omega)]
    refine decide_eq_decide.2 ?_
    rw [List.drop_eq_getElem_cons h.1 (i := i), List.drop_eq_getElem_cons h.2 (i := i), List.cons_lt_cons_iff, e]
    constructor
    · exact fun x => .inr ⟨rfl, x⟩
    · rintro (x | ⟨-, x⟩)
      · exact absurd x (Nat.lt_irrefl _)
      · exact x
  | case2 i h e =>
    rw [cmpFrom]; simp only [h, e, and_self, ↓reduceDIte, ↓reduceIte]
    refine decide_eq_decide.2 ?_
    rw [List.drop_eq_getElem_cons h.1 (i := i), List.drop_eq_getElem_cons h.2 (i := i), List.cons_lt_cons_iff]
    constructor
    · exact .inl
    · rintro (x | ⟨x, -⟩)
      · exact x
      · exact absurd x e
  | case3 i h =>
    rw [cmpFrom]; simp only [h, ↓reduceDIte]
    refine decide_eq_decide.2 ?_
    rcases Nat.lt_or_ge i b.length with hb' | hb'
    · have e : i = a.length := by omega
      rw [List.drop_eq_nil_of_le (show a.length ≤ i by omega), List.drop_eq_getElem_cons hb']
      exact ⟨fun _ => List.nil_lt_cons _ _, fun _ => by omega⟩
    · rw [List.drop_eq_nil_of_le hb']
      exact ⟨fun x => by omega, fun x => absurd x (List.not_lt_nil _)⟩

theorem cmpFrom_zero (a b : List ℕ) : cmpFrom a b 0 = decide (a < b) := by
  rw [cmpFrom_eq a b 0 (Nat.zero_le _) (Nat.zero_le _)]; rfl

end Rv64mc.ProofF.Layout.AddScaled
