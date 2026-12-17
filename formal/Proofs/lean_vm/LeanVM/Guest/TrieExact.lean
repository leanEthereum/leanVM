/-
  LeanVM.Guest.TrieExact

  The certificate's tries of cells, read exactly.
-/

module

import LeanVM.Guest.TrieFacts
public import LeanVM.Guest.Check

/-!
# Exact tries

A trie of cells built by `setF`, `locTrieFrom` or `insTrie` reads exactly what was stored
(`getF_setF_eq`, `locTrieFrom_getF`, `insTrie_getF_of_not`).
-/

namespace LeanVM.Guest.Check

open LeanVM.Core LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Exec

@[expose] public section

theorem getF_setF_eq {α : Type} (a : α) {d : ℕ} (t : Exec.Trie α) {n : ℕ} (m : ℕ)
    (h : n + 1 < 2 ^ d) : getF (setF a d t n) m = if m = n then some a else getF t m := by
  rw [getF_eq, setF_eq, get_set_eq a d t n m h, getF_eq]

/-- The cells from value `k` on, read exactly. -/
theorem locTrieFrom_getF : ∀ (cs : List ℕ) (k : ℕ) (t : Exec.Trie ℕ) (x : ℕ),
    k + cs.length < 2 ^ indexDepth →
      getF (locTrieFrom cs k t) x = if k ≤ x ∧ x < k + cs.length then cs[x - k]? else getF t x
  | [], k, t, x, _ => by
    rw [ite_eq_right (show ¬(k ≤ x ∧ x < k + [].length) by simp only [List.length_nil]; omega)]
    rfl
  | c :: cs, k, t, x, h => by
    simp only [locTrieFrom, natSeq_eq, Exec.Trie.seq_eq]
    rw [locTrieFrom_getF cs (k + 1) _ x (by simp at h; omega),
      getF_setF_eq c t x (by simp at h; omega)]
    simp only [List.length_cons]
    by_cases hx : x = k
    · subst hx
      rw [ite_eq_right (show ¬(x + 1 ≤ x ∧ x < x + 1 + cs.length) by omega), ite_eq_left rfl,
        ite_eq_left (show x ≤ x ∧ x < x + (cs.length + 1) by omega), Nat.sub_self]
      rfl
    · by_cases hr : k + 1 ≤ x ∧ x < k + 1 + cs.length
      · have h2 : k ≤ x ∧ x < k + (cs.length + 1) := ⟨by omega, by omega⟩
        simp only [hr, h2, and_self, ↓reduceIte]
        rw [show x - k = (x - (k + 1)) + 1 by omega, List.getElem?_cons_succ]
      · have h2 : ¬ (k ≤ x ∧ x < k + (cs.length + 1)) := by omega
        simp only [hr, h2, hx, ↓reduceIte]

/-- A value not stored by `insTrie` reads as before. -/
theorem insTrie_getF_of_not : ∀ (ps : List (ℕ × ℕ × ℕ)) (t : Exec.Trie ℕ) (x : ℕ),
    (∀ p ∈ ps, p.1 + 1 < 2 ^ indexDepth) → x ∉ ps.map (·.1) →
      getF (insTrie ps t) x = getF t x
  | [], _, _, _, _ => rfl
  | p :: ps, t, x, hf, hx => by
    simp only [insTrie, Exec.Trie.seq_eq]
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    rw [insTrie_getF_of_not ps _ x (fun q hq ↦ hf q (List.mem_cons_of_mem _ hq)) hx.2,
      getF_setF_eq _ t x (hf p List.mem_cons_self)]
    simp [hx.1]

end
end LeanVM.Guest.Check
