/-
  LeanVM.Compiler.Kernel.Trie

  Maps from positions for the kernel's evaluation: a list's entries by index in a trie, read in
  logarithmic steps where `Array.getD` and `List.getD` take linear ones.
-/

module

public import LeanVM.Compiler.Map

/-!
# Lists by index

The kernel evaluates an `Array` as the list it wraps: reading entry `i` walks `i` cells, and a
loop over the indices of an array reads each entry so, quadratic in its length. `NMap.ofList l`
holds entry `i` of `l` at key `i` of a trie (`Compiler.Map`), whose reads take as many steps as
the key has binary digits (`get?_ofList`).
-/

namespace LeanVM.Compiler.NMap

variable {α : Type}

/-- The entries of `l` stored from key `k` on, into `m`. -/
@[expose] public def ofListFrom (m : NMap α) (k : ℕ) : List α → NMap α
  | [] => m
  | a :: as => ofListFrom (m.insert k a) (k + 1) as

/-- The entries of `l`, entry `i` at key `i`. -/
@[expose] public def ofList (l : List α) : NMap α := ofListFrom {} 0 l

public theorem get?_ofListFrom : ∀ (l : List α) (m : NMap α) (k i : ℕ),
    (ofListFrom m k l).get? i = if k ≤ i then l[i - k]?.or (m.get? i) else m.get? i
  | [], m, k, i => by simp [ofListFrom]
  | a :: as, m, k, i => by
      rw [ofListFrom, get?_ofListFrom as, get?_insert]
      by_cases h : i = k
      · subst h
        simp
      · by_cases h' : k ≤ i
        · obtain ⟨d, rfl⟩ : ∃ d, i = k + (d + 1) := ⟨i - k - 1, by omega⟩
          simp [show k + 1 ≤ k + (d + 1) by omega, show k + (d + 1) - (k + 1) = d by omega,
            show k + (d + 1) - k = d + 1 by omega]
        · simp [h, h', show ¬k + 1 ≤ i by omega]

/-- **Entry `i` of `l` is at key `i`.** -/
public theorem get?_ofList (l : List α) (i : ℕ) : (ofList l).get? i = l[i]? := by
  rw [ofList, get?_ofListFrom]
  simp

end LeanVM.Compiler.NMap
