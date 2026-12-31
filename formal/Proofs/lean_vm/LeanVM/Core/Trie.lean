/-
  LeanVM.Core.Trie

  A map from `ℕ` that the kernel evaluates: a binary trie of the keys' bits.
-/

module

public import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.SplitIfs

/-!
# Tries keyed by `ℕ`

Key `0` is at the root, `2m+1` at key `m` of the left child, `2m+2` at key `m` of the right one. The reads and stores
are on the recursors and raw `Nat` operations, which the kernel reduces fastest (hence `noncomputable`); compiled code
runs their structural twins (`getC`, `setDC`, `setC`, `@[csimp]`). The kernel shares no evaluation between the copies of a term,
so a store keeps its result evaluated, and a walk hands a trie on evaluated (`seq`), not as an unevaluated store.

The proofs read a trie by `get_nil`, `get_node`, and after a store by `get_setD` and `get_set`.
-/

namespace LeanVM.Core

@[expose] public section

/-- A map from `ℕ`: key `0` at the root, `2m+1` at key `m` of the left child, `2m+2` at key `m` of the right one. -/
inductive Trie (α : Type) where
  | nil
  | node (v : Option α) (l r : Trie α)
  deriving Inhabited

namespace Trie

variable {α β : Type}

/-- `k t`, `t` evaluated first. -/
noncomputable def seq (t : Trie α) (k : Trie α → β) : β :=
  Trie.rec (motive := fun _ ↦ β) (k nil) (fun v l r _ _ ↦ k (node v l r)) t

/-- The value at key `n`. -/
noncomputable def get (t : Trie α) : ℕ → Option α :=
  Trie.rec (motive := fun _ ↦ ℕ → Option α) (fun _ ↦ none)
    (fun v _ _ gl gr n ↦ Nat.rec (motive := fun _ ↦ Option α) v
      (fun m _ ↦ Bool.rec (gr (Nat.div m 2)) (gl (Nat.div m 2)) (Nat.beq (Nat.mod m 2) 0)) n) t

/-- Store `a` at key `n`, within `d` levels (a deeper key is dropped, `get_setD`), each new child evaluated first. -/
noncomputable def setD (a : α) (d : ℕ) : Trie α → ℕ → Trie α :=
  Nat.rec (motive := fun _ ↦ Trie α → ℕ → Trie α) (fun t _ ↦ t)
    (fun _ s t n ↦ Trie.casesOn (motive := fun _ ↦ Trie α) t
      (Nat.rec (motive := fun _ ↦ Trie α) (.node (some a) .nil .nil)
        (fun m _ ↦ Bool.rec ((s .nil (Nat.div m 2)).seq fun r ↦ .node none .nil r)
          ((s .nil (Nat.div m 2)).seq fun l ↦ .node none l .nil) (Nat.beq (Nat.mod m 2) 0)) n)
      (fun v l r ↦ Nat.rec (motive := fun _ ↦ Trie α) (.node (some a) l r)
        (fun m _ ↦ Bool.rec ((s r (Nat.div m 2)).seq fun r ↦ .node v l r)
          ((s l (Nat.div m 2)).seq fun l ↦ .node v l r) (Nat.beq (Nat.mod m 2) 0)) n)) d

/-- Store `a` at key `n`. -/
noncomputable def set (t : Trie α) (n : ℕ) (a : α) : Trie α := setD a (n + 1) t n

/-- The root value. -/
def val : Trie α → Option α
  | nil => none
  | node v _ _ => v

/-- The left child. -/
def left : Trie α → Trie α
  | nil => nil
  | node _ l _ => l

/-- The right child. -/
def right : Trie α → Trie α
  | nil => nil
  | node _ _ r => r

theorem seq_eq (t : Trie α) (k : Trie α → β) : t.seq k = k t := by cases t <;> rfl

/-! ### One level -/

/-- The child a key `m + 1` goes to, by `m`'s parity. -/
theorem rec_parity {γ : Type} (x y : ℕ → γ) (m : ℕ) :
    @Bool.rec (fun _ ↦ γ) (y (Nat.div m 2)) (x (Nat.div m 2)) (Nat.beq (Nat.mod m 2) 0) =
      if (m + 1) % 2 = 1 then x ((m + 1) / 2) else y ((m + 1) / 2 - 1) := by
  change @Bool.rec (fun _ ↦ γ) (y (m / 2)) (x (m / 2)) (Nat.beq (m % 2) 0) = _
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · rw [h, ite_eq_left (by omega), show (m + 1) / 2 = m / 2 by omega]; rfl
  · rw [h, ite_eq_right (by omega), show (m + 1) / 2 - 1 = m / 2 by omega]; rfl

@[simp] theorem get_nil (n : ℕ) : (nil : Trie α).get n = none := rfl

theorem get_node (v : Option α) (l r : Trie α) (n : ℕ) :
    (node v l r).get n = if n = 0 then v else if n % 2 = 1 then l.get (n / 2) else r.get (n / 2 - 1) := by
  cases n with
  | zero => rfl
  | succ m => rw [ite_eq_right m.succ_ne_zero]; exact rec_parity l.get r.get m

/-- Every trie reads as a node. -/
theorem get_eq_node (t : Trie α) (n : ℕ) : t.get n = (node t.val t.left t.right).get n := by
  cases t with
  | nil => simp [get_node, val, left, right]
  | node v l r => rfl

theorem setD_succ (a : α) (d : ℕ) (t : Trie α) (n : ℕ) :
    setD a (d + 1) t n =
      if n = 0 then node (some a) t.left t.right
      else if n % 2 = 1 then node t.val (setD a d t.left (n / 2)) t.right
      else node t.val t.left (setD a d t.right (n / 2 - 1)) := by
  cases n with
  | zero => cases t <;> rfl
  | succ m =>
    rw [ite_eq_right m.succ_ne_zero, ← rec_parity (fun k ↦ node t.val (setD a d t.left k) t.right)
      (fun k ↦ node t.val t.left (setD a d t.right k))]
    cases t with
    | nil =>
      change @Bool.rec (fun _ ↦ Trie α) ((setD a d nil (Nat.div m 2)).seq fun r ↦ node none nil r)
        ((setD a d nil (Nat.div m 2)).seq fun l ↦ node none l nil) (Nat.beq (Nat.mod m 2) 0) = _
      rw [seq_eq, seq_eq]; rfl
    | node v l r =>
      change @Bool.rec (fun _ ↦ Trie α) ((setD a d r (Nat.div m 2)).seq fun r ↦ node v l r)
        ((setD a d l (Nat.div m 2)).seq fun l ↦ node v l r) (Nat.beq (Nat.mod m 2) 0) = _
      rw [seq_eq, seq_eq]; rfl

/-! ### The compiled twins -/

/-- `seq` by a `match`. -/
def seqC (t : Trie α) (k : Trie α → β) : β :=
  match t with
  | nil => k nil
  | node v l r => k (node v l r)

@[csimp] theorem seq_eq_seqC : @seq = @seqC := by
  funext α β t k; cases t <;> rfl

/-- `get` by structural recursion. -/
def getC : Trie α → ℕ → Option α
  | nil, _ => none
  | node v l r, n => if n = 0 then v else if n % 2 = 1 then getC l (n / 2) else getC r (n / 2 - 1)

@[csimp] theorem get_eq_getC : @get = @getC := by
  funext α t n
  induction t generalizing n with
  | nil => rfl
  | node v l r ihl ihr => rw [get_node, getC, ihl, ihr]

/-- `setD` by structural recursion. -/
def setDC (a : α) : ℕ → Trie α → ℕ → Trie α
  | 0, t, _ => t
  | d + 1, t, n =>
      if n = 0 then node (some a) t.left t.right
      else if n % 2 = 1 then node t.val (setDC a d t.left (n / 2)) t.right
      else node t.val t.left (setDC a d t.right (n / 2 - 1))

@[csimp] theorem setD_eq_setDC : @setD = @setDC := by
  funext α a d t n
  induction d generalizing t n with
  | zero => rfl
  | succ d ih => rw [setD_succ, setDC, ih, ih]

/-- `set` by structural recursion. -/
def setC (t : Trie α) (n : ℕ) (a : α) : Trie α := setDC a (n + 1) t n

@[csimp] theorem set_eq_setC : @set = @setC := by
  funext α t n a; rw [set, setC, setD_eq_setDC]

/-! ### Reads after a store -/

/-- What a key reads after a store: the stored value at its key, if it is within the `d` levels, else what it read
before. -/
theorem get_setD (a : α) : ∀ (d : ℕ) (t : Trie α) (n m : ℕ),
    (setD a d t n).get m = if m = n ∧ n + 1 < 2 ^ d then some a else t.get m
  | 0, _, _, _ => (ite_eq_right (by simp)).symm
  | d + 1, t, n, m => by
    have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [setD_succ, get_eq_node t m]
    by_cases h0 : n = 0
    · subst h0
      rw [ite_eq_left rfl, get_node, get_node]
      by_cases hm : m = 0
      · rw [ite_eq_left hm, ite_eq_left ⟨hm, by omega⟩]
      · rw [ite_eq_right hm, ite_eq_right (c := m = 0 ∧ _) fun h ↦ hm h.1, ite_eq_right hm]
    · rw [ite_eq_right h0]
      by_cases h2 : n % 2 = 1
      · rw [ite_eq_left h2, get_node, get_node, get_setD a d]
        by_cases hm : m = 0
        · rw [ite_eq_left hm, ite_eq_left hm, ite_eq_right (by omega)]
        · by_cases hm1 : m % 2 = 1
          · rw [ite_eq_right hm, ite_eq_right hm, ite_eq_left hm1, ite_eq_left hm1]; congr 1; exact propext (by omega)
          · rw [ite_eq_right hm, ite_eq_right hm, ite_eq_right hm1, ite_eq_right hm1, ite_eq_right (by omega)]
      · rw [ite_eq_right h2, get_node, get_node, get_setD a d]
        by_cases hm : m = 0
        · rw [ite_eq_left hm, ite_eq_left hm, ite_eq_right (by omega)]
        · by_cases hm1 : m % 2 = 1
          · rw [ite_eq_right hm, ite_eq_right hm, ite_eq_left hm1, ite_eq_left hm1, ite_eq_right (by omega)]
          · rw [ite_eq_right hm, ite_eq_right hm, ite_eq_right hm1, ite_eq_right hm1]; congr 1; exact propext (by omega)

theorem get_set (t : Trie α) (n : ℕ) (a : α) (m : ℕ) : (t.set n a).get m = if m = n then some a else t.get m := by
  rw [set, get_setD]
  simp only [Nat.lt_two_pow_self, and_true]

/-- A read after a store reads the stored value or what was there. -/
theorem get_setD_some {a b : α} {d n m : ℕ} {t : Trie α} (h : (setD a d t n).get m = some b) :
    (m = n ∧ b = a) ∨ t.get m = some b := by
  rw [get_setD] at h
  split_ifs at h with hm
  · exact .inl ⟨hm.1, (Option.some.inj h).symm⟩
  · exact .inr h

end Trie

end
end LeanVM.Core
