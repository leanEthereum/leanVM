module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Contract

/-!
# `dying_next`'s model: where the front is in a node

`pick cs k` places the front after `k` entries of a node whose children have the counts `cs`, a
child's entries before the node's key that follows it. One more entry moves the front inside its
child or, past the child's last entry, to the next child's start (`pick_succ_in`, `pick_succ_next`);
the node has an entry left exactly when one of the two applies (`lt_total_iff`).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open ProverAsm.Bus.X64.LayoutTables

theorem pick_nil (k : Nat) : pick [] k = (0, k) := by unfold pick; rfl

theorem pick_one (c k : Nat) : pick [c] k = (0, k) := by unfold pick; rfl

theorem pick_cons_cons (c c' : Nat) (cs : List Nat) (k : Nat) :
    pick (c :: c' :: cs) k = if k ≤ c then (0, k) else
      ((pick (c' :: cs) (k - c - 1)).1 + 1, (pick (c' :: cs) (k - c - 1)).2) := by
  rw [pick]

theorem pick_zero : ∀ cs : List Nat, pick cs 0 = (0, 0)
  | [] => pick_nil 0
  | [_] => pick_one _ 0
  | _ :: _ :: _ => by rw [pick_cons_cons]; simp

/-- The front's child is one of the node's. -/
theorem pick_lt : ∀ {cs : List Nat} (_ : cs ≠ []) (k : Nat), (pick cs k).1 < cs.length
  | [], h, _ => absurd rfl h
  | [_], _, _ => by simp [pick_one]
  | c :: c' :: cs, _, k => by
    rw [pick_cons_cons]
    split
    · simp
    · have := pick_lt (cs := c' :: cs) (by simp) (k - c - 1)
      simp only [List.length_cons] at this ⊢
      omega

/-- Before the last child, the front is within its child's entries. -/
theorem pick_le : ∀ {cs : List Nat} (k : Nat) (h : (pick cs k).1 + 1 < cs.length),
    (pick cs k).2 ≤ cs[(pick cs k).1]'(by omega)
  | [], _, h => by simp at h
  | [_], _, h => by simp [pick_one] at h
  | c :: c' :: cs, k, h => by
    by_cases hk : k ≤ c
    · simp only [pick_cons_cons, hk, ↓reduceIte, List.getElem_cons_zero]
    · simp only [pick_cons_cons, hk, ↓reduceIte, List.getElem_cons_succ] at h ⊢
      exact pick_le (cs := c' :: cs) (k - c - 1) (by simp only [List.length_cons] at h ⊢; omega)

/-- **One more entry inside the child**, or in the last child. -/
theorem pick_succ_in : ∀ {cs : List Nat} (k : Nat) (_ : cs ≠ [])
    (_ : (pick cs k).2 < cs.getD (pick cs k).1 0 ∨ (pick cs k).1 + 1 = cs.length),
    pick cs (k + 1) = ((pick cs k).1, (pick cs k).2 + 1)
  | [], _, hne, _ => absurd rfl hne
  | [_], _, _, _ => by simp [pick_one]
  | c :: c' :: cs, k, _, h => by
    by_cases hk : k ≤ c
    · simp only [pick_cons_cons, hk, ↓reduceIte, List.getD_cons_zero, List.length_cons] at h ⊢
      have : k + 1 ≤ c := by omega
      simp only [this, ↓reduceIte]
    · simp only [pick_cons_cons, hk, ↓reduceIte, List.getD_cons_succ, List.length_cons] at h ⊢
      simp only [show ¬(k + 1 ≤ c) by omega, ↓reduceIte]
      rw [show k + 1 - c - 1 = k - c - 1 + 1 by omega,
        pick_succ_in (cs := c' :: cs) (k - c - 1) (by simp) (by simp only [List.length_cons]; omega)]

/-- **Past the child's last entry**: the next child's start. -/
theorem pick_succ_next : ∀ {cs : List Nat} (k : Nat) (_ : (pick cs k).1 + 1 < cs.length)
    (_ : (pick cs k).2 = cs.getD (pick cs k).1 0), pick cs (k + 1) = ((pick cs k).1 + 1, 0)
  | [], _, h, _ => by simp at h
  | [_], _, h, _ => by simp [pick_one] at h
  | c :: c' :: cs, k, h, he => by
    by_cases hk : k ≤ c
    · simp only [pick_cons_cons, hk, ↓reduceIte, List.getD_cons_zero] at he ⊢
      simp only [show ¬(k + 1 ≤ c) by omega, ↓reduceIte]
      rw [show k + 1 - c - 1 = 0 by omega, pick_zero]
    · simp only [pick_cons_cons, hk, ↓reduceIte, List.getD_cons_succ, List.length_cons] at h he ⊢
      simp only [show ¬(k + 1 ≤ c) by omega, ↓reduceIte]
      rw [show k + 1 - c - 1 = k - c - 1 + 1 by omega,
        pick_succ_next (cs := c' :: cs) (k - c - 1) (by simp only [List.length_cons]; omega) he]

/-- **An entry left**: below the node's count (its children's and its keys', one fewer than its
children), exactly when the front's child has one left or a child follows. -/
theorem lt_total_iff : ∀ {cs : List Nat} (_ : cs ≠ []) (k : Nat),
    k < cs.sum + (cs.length - 1) ↔
      (pick cs k).2 < cs.getD (pick cs k).1 0 ∨ (pick cs k).1 + 1 < cs.length
  | [], hne, _ => absurd rfl hne
  | [c], _, k => by simp [pick_one]
  | c :: c' :: cs, _, k => by
    have ih := lt_total_iff (cs := c' :: cs) (by simp) (k - c - 1)
    simp only [List.sum_cons, List.length_cons] at ih ⊢
    by_cases hk : k ≤ c
    · simp only [pick_cons_cons, hk, ↓reduceIte, List.getD_cons_zero]
      omega
    · simp only [pick_cons_cons, hk, ↓reduceIte, List.getD_cons_succ]
      omega

/-- At the node's count the front is at the last child's end. -/
theorem pick_total : ∀ {cs : List Nat} (_ : cs ≠ []),
    pick cs (cs.sum + (cs.length - 1)) = (cs.length - 1, cs.getD (cs.length - 1) 0)
  | [], hne => absurd rfl hne
  | [c], _ => by simp [pick_one]
  | c :: c' :: cs, _ => by
    rw [pick_cons_cons]
    simp only [show ¬(c :: c' :: cs).sum + ((c :: c' :: cs).length - 1) ≤ c by
      simp only [List.sum_cons, List.length_cons]; omega, ↓reduceIte]
    have := pick_total (cs := c' :: cs) (by simp)
    simp only [List.sum_cons, List.length_cons] at this ⊢
    rw [show c + (c' + cs.sum) + (cs.length + 1 + 1 - 1) - c - 1 = c' + cs.sum + (cs.length + 1 - 1)
      by omega, this]
    simp

end ProverAsm.Bus.X64.LayoutOf.DyingNext

end
