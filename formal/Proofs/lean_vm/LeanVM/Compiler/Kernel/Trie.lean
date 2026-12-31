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
loop over the indices of an array reads each entry so, quadratic in its length. `NMap.ofListK l`
holds entry `i` of `l` at key `i` of a trie (`Compiler.Map`), whose reads take as many steps as
the key has binary digits (`get?_ofListK`). It is built down from the root, entry `0` there and the
others split between the children (`halves`), only as far as a read reaches: stored one by one, the
entries would each rebuild the path from the root.
-/

namespace LeanVM.Compiler.NMap

open LeanVM.Core (Trie)
variable {α : Type}

/-- The cells of a list at even and at odd positions. -/
@[expose] public noncomputable def halves (l : List α) : List α × List α :=
  List.rec (motive := fun _ => List α × List α) ([], []) (fun a _ r => (a :: r.2, r.1)) l

public theorem halves_get : ∀ (l : List α) (m : ℕ),
    (halves l).1[m]? = l[2 * m]? ∧ (halves l).2[m]? = l[2 * m + 1]?
  | [], _ => ⟨rfl, rfl⟩
  | a :: l, m => by
      change (a :: (halves l).2)[m]? = _ ∧ (halves l).1[m]? = _
      refine ⟨?_, by rw [(halves_get l m).1, List.getElem?_cons_succ]⟩
      cases m with
      | zero => rfl
      | succ m =>
        rw [List.getElem?_cons_succ, (halves_get l m).2, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
          List.getElem?_cons_succ]

public theorem halves_length (l : List α) :
    (halves l).1.length ≤ l.length ∧ (halves l).2.length ≤ l.length := by
  induction l with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons a l ih =>
    change (halves l).2.length + 1 ≤ l.length + 1 ∧ (halves l).1.length ≤ l.length + 1
    omega

/-- The trie of `l`, entry `i` at key `i`, built down from the root, `f` levels at most. -/
@[expose] public noncomputable def trieOf : ℕ → List α → Trie α :=
  Nat.rec (motive := fun _ => List α → Trie α) (fun _ => .nil)
    (fun _ ih l => List.casesOn (motive := fun _ => Trie α) l .nil fun a t =>
      .node (some a) (ih (halves t).1) (ih (halves t).2))

public theorem get_trieOf : ∀ (f : ℕ) (l : List α), l.length ≤ f → ∀ i, (trieOf f l).get i = l[i]?
  | 0, [], _, _ => rfl
  | 0, _ :: _, h, _ => absurd h (by simp)
  | _ + 1, [], _, _ => rfl
  | f + 1, a :: t, h, i => by
      have ht := halves_length t
      have h1 : (halves t).1.length ≤ f := by simp at h; omega
      have h2 : (halves t).2.length ≤ f := by simp at h; omega
      change Trie.get (.node (some a) (trieOf f (halves t).1) (trieOf f (halves t).2)) i = _
      rw [Trie.get_node]
      by_cases h0 : i = 0
      · subst h0
        rfl
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [ite_eq_right h0, List.getElem?_cons_succ]
        by_cases hj : (j + 1) % 2 = 1
        · rw [ite_eq_left hj, get_trieOf f _ h1, (halves_get t _).1, show 2 * ((j + 1) / 2) = j by omega]
        · rw [ite_eq_right hj, get_trieOf f _ h2, (halves_get t _).2, show 2 * ((j + 1) / 2 - 1) + 1 = j by omega]

/-- **Entry `i` of `l` at key `i`**, the trie built down from its root. -/
@[expose] public noncomputable def ofListK (l : List α) : NMap α := ⟨trieOf l.length l⟩

public theorem get?_ofListK (l : List α) (i : ℕ) : (ofListK l).get? i = l[i]? := by
  change (trieOf l.length l).get i = _
  rw [get_trieOf _ _ (Nat.le_refl _)]

end LeanVM.Compiler.NMap
