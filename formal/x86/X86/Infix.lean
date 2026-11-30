module

public import Kraken.Data.List.Infix

/-!
# Where a list sits in a concatenation

`List.isInfixAt_flatten_of`: the `i`th list of `ls` sits in `ls.flatten` after the lengths of the
lists before it, which `List.sum_lengths_take_succ` gives block after block; `List.IsInfixAt.trans`
composes two such facts. The ingested programs (`X86.Code.F.*`) give each block's index in its
function by them. From leanVM PR #837 (Kevaundray Wedderburn).
-/

namespace List

variable {α : Type _}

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

/-- An element of an infix is the whole list's element at the offset. -/
public theorem IsInfixAt.getElem? {a b : List α} {k i : Nat} {d : α} (h : a.IsInfixAt b k) (hd : a[i]? = some d) :
    b[k + i]? = some d := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hd
  exact List.isInfixAt_iff_getElem?.mp h i hi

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

/-- The element at the head of a suffix. -/
public theorem getElem?_of_drop {β : Type _} {ls t : List β} {i : Nat} {a : β} (h : ls.drop i = a :: t) :
    ls[i]? = some a := by
  have h0 : (ls.drop i)[0]? = (a :: t)[0]? := by rw [h]
  rwa [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at h0

/-- The suffix after it. -/
public theorem drop_succ_of {β : Type _} {ls t : List β} {i : Nat} {a : β} (h : ls.drop i = a :: t) :
    ls.drop (i + 1) = t := by
  have h1 : (ls.drop i).tail = (a :: t).tail := by rw [h]
  rwa [List.tail_drop, List.tail_cons] at h1

/-- The lengths of the first `i + 1` lists: those of the first `i`, then the `i`th's. -/
public theorem sum_lengths_take_succ {ls : List (List α)} {i k : Nat} {a : List α} (ha : ls[i]? = some a)
    (hk : ((ls.take i).map List.length).sum = k) : ((ls.take (i + 1)).map List.length).sum = k + a.length := by
  rw [List.take_add_one, ha, ← hk]
  simp

public theorem isInfixAt_flatten_of {ls : List (List α)} {i k : Nat} {b : List α}
    (h : ls[i]? = some b) (hk : ((ls.take i).map List.length).sum = k) :
    b.IsInfixAt ls.flatten k :=
  hk ▸ isInfixAt_flatten h

end List
