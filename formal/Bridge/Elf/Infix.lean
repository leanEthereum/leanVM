module

/-!
# Where a list sits in a concatenation

`List.IsInfixAt l₁ l₂ k`: `l₁` sits in `l₂` from index `k`. Kraken defined it with its weakest
precondition `Program.wp` and removed both (upstream pull request 339); this is its transcription,
with the lemmas the proofs use.

`List.isInfixAt_flatten_of`: the `i`th list of `ls` sits in `ls.flatten` after the lengths of the
lists before it; `List.IsInfixAt.trans` (`trans_of`) composes two such facts, and
`List.IsInfixAt.getElem?_of` carries an element of an infix to the whole list. The generated code modules of both
architectures (`NativeRustcX64.Code.*`, `NativeRustcArm.Code.*`) import this module and give each
block's index in its function and in the whole program by them.
-/

namespace List

variable {α : Type _}

/-- The first list is a contiguous sub-list of the second list, from index `k`: `l₂` has the form
`s ++ l₁ ++ t` with `s` of length `k`. -/
@[expose] public def IsInfixAt (l₁ l₂ : List α) (k : Nat) : Prop := l₁.IsPrefix (l₂.drop k)

public theorem isInfixAt_iff_getElem? {l₁ l₂ : List α} {k : Nat} :
    l₁.IsInfixAt l₂ k ↔ ∀ i (h : i < l₁.length), l₂[k + i]? = some l₁[i] := by
  simp [IsInfixAt, prefix_iff_getElem?, getElem?_drop]

/-- An element of an infix is the element of the whole list at the infix's index plus its own, `n`. -/
public theorem IsInfixAt.getElem?_of {l₁ l₂ : List α} {k i n : Nat} {x : α} (h : l₁.IsInfixAt l₂ k)
    (hx : l₁[i]? = some x) (hn : k + i = n) : l₂[n]? = some x := by
  obtain ⟨hi, rfl⟩ := getElem?_eq_some_iff.mp hx
  exact hn ▸ isInfixAt_iff_getElem?.mp h i hi

public theorem IsInfixAt.cons {d : α} {l₁ l₂ : List α} {k : Nat}
    (h : (d :: l₁).IsInfixAt l₂ k) : l₂[k]? = some d ∧ l₁.IsInfixAt l₂ (k + 1) := by
  have hk : k < l₂.length := by
    have := h.length_le; grind
  unfold IsInfixAt at h ⊢
  rw [drop_eq_getElem_cons hk, cons_prefix_iff] at h
  grind

public theorem IsInfixAt.append {a b l₂ : List α} {k : Nat} (h : (a ++ b).IsInfixAt l₂ k) :
    a.IsInfixAt l₂ k ∧ b.IsInfixAt l₂ (k + a.length) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨⟨b ++ t, by rw [← ht, append_assoc]⟩, ⟨t, ?_⟩⟩
  rw [← drop_drop, ← ht, append_assoc, drop_left]

/-- A nonempty infix of an infix is an infix. -/
public theorem IsInfixAt.trans {a b c : List α} {j k : Nat} (h₁ : a.IsInfixAt b j)
    (h₂ : b.IsInfixAt c k) (ha : a ≠ []) : a.IsInfixAt c (k + j) := by
  obtain ⟨t₁, ht₁⟩ := h₁
  obtain ⟨t₂, ht₂⟩ := h₂
  have hj : j ≤ b.length := by
    refine Nat.le_of_not_lt fun hlt => ha ?_
    rw [List.drop_eq_nil_of_le (Nat.le_of_lt hlt)] at ht₁
    exact List.append_eq_nil_iff.mp ht₁ |>.1
  refine ⟨t₁ ++ t₂, ?_⟩
  rw [← List.drop_drop, ← ht₂, List.drop_append_of_le_length hj, ← ht₁, List.append_assoc]

/-- `IsInfixAt.trans` at an index `n` given as the sum. -/
public theorem IsInfixAt.trans_of {a b c : List α} {j k n : Nat} (h₁ : a.IsInfixAt b j)
    (h₂ : b.IsInfixAt c k) (ha : a ≠ []) (hn : k + j = n) : a.IsInfixAt c n :=
  hn ▸ h₁.trans h₂ ha

public theorem isInfixAt_flatten {ls : List (List α)} {i : Nat} {b : List α}
    (h : ls[i]? = some b) : b.IsInfixAt ls.flatten ((ls.take i).map List.length).sum := by
  induction ls generalizing i with
  | nil => simp at h
  | cons l ls ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨ls.flatten, by simp⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨t, ht⟩ := ih h
      refine ⟨t, ?_⟩
      simp [List.flatten_cons, ← List.drop_drop, ht]

public theorem isInfixAt_flatten_of {ls : List (List α)} {i k : Nat} {b : List α}
    (h : ls[i]? = some b) (hk : ((ls.take i).map List.length).sum = k) :
    b.IsInfixAt ls.flatten k :=
  hk ▸ isInfixAt_flatten h

end List
