/-
  LeanVM.Guest.Bridge.ListTrie

  A list as a trie by index, built by halves: entry `n` of the list is the trie's at key `n`.
-/

module

public import LeanVM.Guest.Check
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs

/-!
# Lists as tries

The kernel reads entry `n` of a list in `n` steps from its start, and entry `n` of a trie by index
(`Check.getF`) in about `log₂ n`. `buildT d L` is `L` as a trie of `d` levels, built by halves (the
entries at even and at odd positions after the head), evaluated as it is built. `getF_buildT`: it holds
entry `n` of `L` for `n < 2^d - 1`; `getF_buildT_none`: nothing past; `getF_buildT_of_length`: so it is
`L` by index when `L` is shorter than `2^d`.
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Core

open LeanVM.Guest.Exec (Trie)
open LeanVM.Guest.Check (getF getF_eq)

@[expose] public section

/-- The entries at even positions. -/
def evens {α : Type} : List α → List α
  | a :: _ :: l => a :: evens l
  | l => l

/-- **A list as a trie**, entry `i` at key `i`, within `d` levels: built by halves, not by stores,
and evaluated. -/
def buildT {α : Type} : ℕ → List α → Trie α
  | 0, _ => .nil
  | _ + 1, [] => .nil
  | d + 1, a :: l => (buildT d (evens l)).seq fun lt ↦ (buildT d (evens l.tail)).seq fun rt ↦ .node (some a) lt rt

end

public section

theorem evens_getElem? {α : Type} : ∀ (l : List α) (i : ℕ), (evens l)[i]? = l[2 * i]?
  | [], _ => by simp [evens]
  | [_], 0 => rfl
  | [_], _ + 1 => by simp [evens]
  | _ :: _ :: _, 0 => rfl
  | a :: b :: l, i + 1 => by
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
    simp only [evens, List.getElem?_cons_succ]
    exact evens_getElem? l i

theorem getF_node_succ {α : Type} (v : Option α) (l r : Trie α) (m : ℕ) :
    getF (.node v l r) (m + 1) = if m % 2 = 0 then getF l (m / 2) else getF r (m / 2) := by
  show @Bool.rec (fun _ ↦ Option α) (getF r (Nat.div m 2)) (getF l (Nat.div m 2)) (Nat.beq (Nat.mod m 2) 0) = _
  cases hb : Nat.beq (Nat.mod m 2) 0
  · have h : ¬ m % 2 = 0 := Nat.ne_of_beq_eq_false hb
    rw [ite_eq_right h]; rfl
  · have h : m % 2 = 0 := Nat.eq_of_beq_eq_true hb
    rw [ite_eq_left h]; rfl

/-- **A list as a trie by halves finds its entries**, those below `2^d - 1`. -/
theorem getF_buildT {α : Type} : ∀ (d : ℕ) (L : List α) (n : ℕ), n + 1 < 2 ^ d → getF (buildT d L) n = L[n]?
  | 0, _, _, h => by simp at h
  | _ + 1, [], _, _ => by simp [buildT, getF_eq, Trie.get]
  | d + 1, a :: l, n, h => by
    simp only [buildT, Trie.seq_eq]
    cases n with
    | zero => rfl
    | succ m =>
      rw [getF_node_succ, List.getElem?_cons_succ]
      rw [pow_succ] at h
      split_ifs with hm
      · rw [getF_buildT d _ _ (by omega), evens_getElem?]
        congr 1
        omega
      · rw [getF_buildT d _ _ (by omega), evens_getElem?, List.getElem?_tail]
        congr 1
        omega

/-- A list as a trie of `d` levels holds nothing from `2^d - 1` on. -/
theorem getF_buildT_none {α : Type} : ∀ (d : ℕ) (L : List α) (n : ℕ), 2 ^ d ≤ n + 1 → getF (buildT d L) n = none
  | 0, _, _, _ => by simp [buildT, getF_eq, Trie.get]
  | _ + 1, [], _, _ => by simp [buildT, getF_eq, Trie.get]
  | d + 1, a :: l, n, h => by
    simp only [buildT, Trie.seq_eq]
    cases n with
    | zero => simp at h
    | succ m =>
      rw [getF_node_succ]
      rw [pow_succ] at h
      split_ifs <;> exact getF_buildT_none d _ _ (by omega)

/-- **A list shorter than `2^d` is its trie of `d` levels by index.** -/
theorem getF_buildT_of_length {α : Type} {d : ℕ} {L : List α} (h : L.length < 2 ^ d) (n : ℕ) :
    getF (buildT d L) n = L[n]? := by
  by_cases hn : n + 1 < 2 ^ d
  · exact getF_buildT d L n hn
  · rw [getF_buildT_none d L n (by omega), List.getElem?_eq_none (by omega)]

end

end LeanVM.Guest.Bridge
