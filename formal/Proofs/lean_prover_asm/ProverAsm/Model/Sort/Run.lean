module

/-!
# `ipnsort`'s presorted run, on lists

`ipnsort` scans the slice's first run: strictly descending when its second element is below its first, else
non-descending. A run over the whole slice ends the sort: a non-descending one is sorted as it is, a strictly
descending one once reversed. The reverse swaps the elements `k` and `n - 1 - k` for `k` below `n / 2`, one pair a
step: after `k` steps the slice holds `revK xs k`.

- `Adj R xs i`: each element below `i` (but the first) is `R`-related to the one before it.
- `pairwise_of_adj`: `Adj R xs xs.length`, `R` transitive, gives `xs.Pairwise R`.
- `revK`, `revK_zero`, `revK_half` (`xs.reverse`), `revK_succ` (one swap).
-/

@[expose] public section

namespace ProverAsm.Model.Sort

variable {α : Type}

/-- Each element of `xs` below `i` but the first is `R`-related to the one before it. -/
def Adj (R : α → α → Prop) (xs : List α) (i : Nat) : Prop :=
  ∀ j a b, j + 1 < i → xs[j]? = some a → xs[j + 1]? = some b → R a b

theorem adj_two {R : α → α → Prop} {xs : List α} {a b : α} (ha : xs[0]? = some a) (hb : xs[1]? = some b)
    (h : R a b) : Adj R xs 2 := fun j a' b' hj h1 h2 => by
  obtain rfl : j = 0 := by omega
  rw [ha] at h1; rw [hb] at h2
  cases h1; cases h2; exact h

theorem adj_succ {R : α → α → Prop} {xs : List α} {i : Nat} {a b : α} (h : Adj R xs i) (hi : 1 ≤ i)
    (ha : xs[i - 1]? = some a) (hb : xs[i]? = some b) (hab : R a b) : Adj R xs (i + 1) :=
  fun j a' b' hj h1 h2 => by
    by_cases hj' : j + 1 < i
    · exact h j a' b' hj' h1 h2
    · obtain rfl : j = i - 1 := by omega
      rw [ha] at h1; rw [show i - 1 + 1 = i by omega, hb] at h2
      cases h1; cases h2; exact hab

/-- **A run over the whole list**, its relation transitive, is sorted by it. -/
theorem pairwise_of_adj {R : α → α → Prop} (htrans : ∀ a b c, R a b → R b c → R a c) :
    ∀ {xs : List α}, Adj R xs xs.length → xs.Pairwise R
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    have ht : Adj R (b :: t) (b :: t).length := fun j a' b' hj h1 h2 =>
      h (j + 1) a' b' (by simp at hj ⊢; omega) h1 h2
    have hab : R a b := h 0 a b (by simp) rfl rfl
    have hrest := pairwise_of_adj htrans ht
    refine List.pairwise_cons.2 ⟨fun c hc => ?_, hrest⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hab
    · exact htrans _ _ _ hab (List.rel_of_pairwise_cons hrest hc)

/-- **A strictly descending run, reversed**, is sorted by any order `Le` the strict order implies. -/
theorem pairwise_reverse_of_adj {Lt Le : α → α → Prop} (hle : ∀ {a b}, Lt a b → Le a b)
    (htrans : ∀ a b c, Le a b → Le b c → Le a c) {xs : List α}
    (h : Adj (fun a b => Lt b a) xs xs.length) : xs.reverse.Pairwise Le := by
  rw [List.pairwise_reverse]
  exact pairwise_of_adj (R := fun a b => Le b a) (fun _ _ _ h1 h2 => htrans _ _ _ h2 h1)
    (fun j a b hj h1 h2 => hle (h j a b hj h1 h2))

/-- After `k` swaps of the reverse: the elements below `k` and from `n - k` swapped, those between as they were. -/
def revK (xs : List α) (k : Nat) : List α :=
  List.ofFn (n := xs.length) fun j =>
    if j.1 < k ∨ xs.length - k ≤ j.1 then xs[xs.length - 1 - j.1]'(by omega) else xs[j.1]

theorem revK_length (xs : List α) (k : Nat) : (revK xs k).length = xs.length := List.length_ofFn

theorem getElem_revK (xs : List α) (k j : Nat) (h : j < (revK xs k).length) :
    (revK xs k)[j] = if j < k ∨ xs.length - k ≤ j then xs[xs.length - 1 - j]'(by rw [revK_length] at h; omega)
      else xs[j]'(by rw [revK_length] at h; omega) := by
  simp only [revK, List.getElem_ofFn]

theorem revK_zero (xs : List α) : revK xs 0 = xs := by
  refine List.ext_getElem (revK_length _ _) fun j h1 h2 => ?_
  rw [getElem_revK]
  split
  · omega
  · rfl

theorem revK_half (xs : List α) : revK xs (xs.length / 2) = xs.reverse := by
  refine List.ext_getElem (by rw [revK_length, List.length_reverse]) fun j h1 h2 => ?_
  rw [getElem_revK, List.getElem_reverse]
  split
  · rfl
  · congr 1; rw [revK_length] at h1; omega

/-- **One swap**: the step from `k` to `k + 1` writes `xs[n - 1 - k]` at `k` and `xs[k]` at `n - 1 - k`. -/
theorem revK_succ (xs : List α) {k : Nat} (hk : k < xs.length / 2) :
    revK xs (k + 1) =
      ((revK xs k).set k (xs[xs.length - 1 - k]'(by omega))).set (xs.length - 1 - k) (xs[k]'(by omega)) := by
  refine List.ext_getElem (by simp [revK_length]) fun j h1 h2 => ?_
  rw [revK_length] at h1
  rw [getElem_revK, List.getElem_set, List.getElem_set, getElem_revK]
  by_cases e1 : xs.length - 1 - k = j
  · subst e1
    simp only [↓reduceIte, show xs.length - 1 - k < k + 1 ∨ xs.length - (k + 1) ≤ xs.length - 1 - k by omega]
    congr 1; omega
  · by_cases e2 : k = j
    · subst e2
      simp only [e1, ↓reduceIte, show k < k + 1 ∨ xs.length - (k + 1) ≤ k by omega]
    · have e : (j < k + 1 ∨ xs.length - (k + 1) ≤ j) ↔ (j < k ∨ xs.length - k ≤ j) := by omega
      simp only [e1, e2, e, ↓reduceIte]

end ProverAsm.Model.Sort

end
