/-
  LeanVM.Guest.ExecCore

  Data the kernel evaluates: tries keyed by `ℕ`, and the search tree of the powers of `g`.
-/

module

public import LeanVM.Core.Code
import Mathlib.Tactic.SplitIfs

/-!
# Tries and the powers' search tree

`Trie`, a map from `ℕ`, and `PowTree`, the pairs of a word's bits and its exponent (`PowTree.Ok`, decided by the
kernel), written for the kernel: the hot functions use the recursors directly (hence `noncomputable`; compiled code
runs their structural twins, linked by `@[csimp]`), and a walk passes its state evaluated (`seq`), the kernel sharing
no evaluation between the copies of a term.
-/

namespace LeanVM.Guest.Exec

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Guest

@[expose] public section

/-! ## Evaluation order

The kernel evaluates by substitution and does not share the evaluation of a term between its
copies, so a value that a walk inspects at every step is passed on evaluated: each `seq`
evaluates its argument to a constructor and hands that on, and the functions that build the
walk's state build it evaluated. Each `seq` is the identity (`seq_eq`). -/

section

variable {α β : Type}

/-- `k n`, `n` evaluated first: by the recursor, the successor handed on as `Nat.succ m`, which the kernel
computes on a literal at once, where `m + 1` would unfold the instances of `+` at every use. -/
def natSeq (n : ℕ) (k : ℕ → β) : β := Nat.rec (motive := fun _ ↦ β) (k 0) (fun m _ ↦ k (Nat.succ m)) n

/-- `k l`, the spine of `l` evaluated first. -/
def listSeq : List α → (List α → β) → β
  | [], k => k []
  | a :: as, k => listSeq as fun as ↦ k (a :: as)

theorem natSeq_eq (n : ℕ) (k : ℕ → β) : natSeq n k = k n := by cases n <;> rfl

theorem listSeq_eq (l : List α) (k : List α → β) : listSeq l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a as ih => exact ih _

end

/-! ## Tries keyed by `ℕ` -/

/-- A map from `ℕ`: key `0` at the root, `2m+1` at key `m` of the left child, `2m+2` at key `m`
of the right one. -/
inductive Trie (α : Type) where
  | nil
  | node (v : Option α) (l r : Trie α)

namespace Trie

variable {α β : Type}

/-- `k t`, `t` evaluated first, by the recursor (`seqC` compiled). -/
noncomputable def seq (t : Trie α) (k : Trie α → β) : β :=
  Trie.rec (motive := fun _ ↦ β) (k nil) (fun v l r _ _ ↦ k (node v l r)) t

/-- `seq` by a `match`. -/
def seqC (t : Trie α) (k : Trie α → β) : β :=
  match t with
  | nil => k nil
  | node v l r => k (node v l r)

@[csimp] theorem seq_eq_seqC : @seq = @seqC := by
  funext α β t k; cases t <;> rfl

theorem seq_eq (t : Trie α) (k : Trie α → β) : t.seq k = k t := by cases t <;> rfl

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

/-! Written with the recursors, which the kernel reduces much faster than the compiled form of
structural recursion; hence `noncomputable`: compiled code runs their structural twins instead
(`getC`, …, `@[csimp]`), which the kernel never unfolds. -/

/-- The value at key `n`, on the kernel's own operations of literals, branching by `Bool.rec` (`cond` would
unfold through its matcher at every level). -/
noncomputable def get (t : Trie α) : ℕ → Option α :=
  Trie.rec (motive := fun _ ↦ ℕ → Option α) (fun _ ↦ none)
    (fun v _ _ gl gr n ↦ Bool.rec (motive := fun _ ↦ Option α)
      (Bool.rec (motive := fun _ ↦ Option α) (gr (Nat.sub (Nat.div n 2) 1)) (gl (Nat.div n 2)) (Nat.beq (Nat.mod n 2) 1))
      v (Nat.beq n 0)) t

/-- Store `a` at key `n`, within `d` levels (a deeper key is dropped), on the kernel's own operations of literals,
branching as `get`. -/
noncomputable def set (a : α) (d : ℕ) : Trie α → ℕ → Trie α :=
  Nat.rec (motive := fun _ ↦ Trie α → ℕ → Trie α) (fun t _ ↦ t)
    (fun _ s t n ↦ Trie.casesOn (motive := fun _ ↦ Trie α) t
      (Bool.rec (motive := fun _ ↦ Trie α)
        (Bool.rec (motive := fun _ ↦ Trie α) ((s nil (Nat.sub (Nat.div n 2) 1)).seq fun r ↦ node none nil r)
          ((s nil (Nat.div n 2)).seq fun l ↦ node none l nil) (Nat.beq (Nat.mod n 2) 1))
        (node (some a) nil nil) (Nat.beq n 0))
      (fun v l r ↦ Bool.rec (motive := fun _ ↦ Trie α)
        (Bool.rec (motive := fun _ ↦ Trie α) ((s r (Nat.sub (Nat.div n 2) 1)).seq fun r ↦ node v l r)
          ((s l (Nat.div n 2)).seq fun l ↦ node v l r) (Nat.beq (Nat.mod n 2) 1))
        (node (some a) l r) (Nat.beq n 0))) d

/-! ### The compiled twins -/

/-- `get` by structural recursion. -/
def getC : Trie α → ℕ → Option α
  | nil, _ => none
  | node v l r, n => bif Nat.beq n 0 then v
      else bif Nat.beq (Nat.mod n 2) 1 then getC l (Nat.div n 2) else getC r (Nat.sub (Nat.div n 2) 1)

@[csimp] theorem get_eq_getC : @get = @getC := by
  funext α t n
  induction t generalizing n with
  | nil => rfl
  | node v l r ihl ihr =>
    simp only [get, getC] at ihl ihr ⊢; rw [ihl, ihr]
    cases Nat.beq n 0 <;> cases Nat.beq (Nat.mod n 2) 1 <;> rfl

/-- `set` by structural recursion. -/
def setC (a : α) : ℕ → Trie α → ℕ → Trie α
  | 0, t, _ => t
  | d + 1, nil, n => bif Nat.beq n 0 then node (some a) nil nil
      else bif Nat.beq (Nat.mod n 2) 1 then (setC a d nil (Nat.div n 2)).seq fun l ↦ node none l nil
      else (setC a d nil (Nat.sub (Nat.div n 2) 1)).seq fun r ↦ node none nil r
  | d + 1, node v l r, n => bif Nat.beq n 0 then node (some a) l r
      else bif Nat.beq (Nat.mod n 2) 1 then (setC a d l (Nat.div n 2)).seq fun l ↦ node v l r
      else (setC a d r (Nat.sub (Nat.div n 2) 1)).seq fun r ↦ node v l r

@[csimp] theorem set_eq_setC : @set = @setC := by
  funext α a d t n
  induction d generalizing t n with
  | zero => rfl
  | succ d ih =>
    cases t <;> simp only [set, setC] at ih ⊢ <;> simp only [ih] <;>
      cases Nat.beq n 0 <;> cases Nat.beq (Nat.mod n 2) 1 <;> rfl

end Trie

/-- The levels of a segment index: offsets below `2^19`. -/
def indexDepth : ℕ := 20

/-! ## The powers' search tree -/

/-- Pairs `(k, e)`, `K.ofBits k = g^e`, as a search tree by `k`. -/
inductive PowTree where
  | leaf
  | node (k e : ℕ) (l r : PowTree)

/-- The exponent the tree gives the bits `k`, on the kernel's own tests, branching by `Bool.rec`
(`PowTree.find_node`). -/
noncomputable def PowTree.find (t : PowTree) (k : ℕ) : Option ℕ :=
  PowTree.rec (motive := fun _ ↦ Option ℕ) none
    (fun k' e _ _ fl fr ↦ Bool.rec (motive := fun _ ↦ Option ℕ)
      (Bool.rec (motive := fun _ ↦ Option ℕ) fr fl (Nat.blt k k')) (some e) (Nat.beq k k')) t

/-- `PowTree.find` at a node: the node's exponent at its key, else the search in the subtree on
`k`'s side. -/
theorem PowTree.find_node (k' e : ℕ) (l r : PowTree) (k : ℕ) :
    (PowTree.node k' e l r).find k = bif k == k' then some e else bif Nat.blt k k' then l.find k else r.find k := by
  show Bool.rec (motive := fun _ ↦ Option ℕ) (Bool.rec (motive := fun _ ↦ Option ℕ) (r.find k) (l.find k)
    (Nat.blt k k')) (some e) (Nat.beq k k') = _
  rw [show Nat.beq k k' = (k == k') from Bool.eq_iff_iff.mpr (by simp)]
  cases k == k' <;> cases Nat.blt k k' <;> rfl

/-- `PowTree.find` by structural recursion, for compiled code. -/
def PowTree.findC : PowTree → ℕ → Option ℕ
  | .leaf, _ => none
  | .node k' e l r, k => bif k == k' then some e else bif Nat.blt k k' then findC l k else findC r k

@[csimp] theorem PowTree.find_eq_findC : @PowTree.find = @PowTree.findC := by
  funext t k
  induction t with
  | leaf => rfl
  | node k' e l r ihl ihr => rw [PowTree.find_node, ihl, ihr, PowTree.findC]

/-- Every pair of the tree is a power of `g` (decided by the kernel). -/
def PowTree.Ok : PowTree → Prop
  | .leaf => True
  | .node k e l r => K.ofBits k = addressOfIndex e ∧ l.Ok ∧ r.Ok

instance PowTree.decOk : (t : PowTree) → Decidable t.Ok
  | .leaf => isTrue trivial
  | .node k e l r =>
    haveI := PowTree.decOk l
    haveI := PowTree.decOk r
    inferInstanceAs (Decidable (K.ofBits k = addressOfIndex e ∧ l.Ok ∧ r.Ok))

/-! ## Tries: lemmas -/

namespace Trie

variable {α : Type}

/-- A branch by the recursor is one by `cond`. -/
theorem rec_eq_cond {β : Type} (c : Bool) (t e : β) : Bool.rec (motive := fun _ ↦ β) e t c = cond c t e := by
  cases c <;> rfl

theorem get_node (v : Option α) (l r : Trie α) (n : ℕ) :
    (node v l r).get n =
      if n = 0 then v else if n % 2 = 1 then l.get (n / 2) else r.get (n / 2 - 1) := by
  have : (node v l r).get n = Bool.rec (motive := fun _ ↦ Option α)
      (Bool.rec (motive := fun _ ↦ Option α) (r.get (n / 2 - 1)) (l.get (n / 2)) (n % 2 == 1)) v (n == 0) := rfl
  rw [this]
  simp only [rec_eq_cond, Bool.cond_eq_ite, beq_iff_eq]

@[simp] theorem get_nil (n : ℕ) : (nil : Trie α).get n = none := rfl

/-- Every trie reads as a node. -/
theorem get_eq_node (t : Trie α) (n : ℕ) : t.get n = (node t.val t.left t.right).get n := by
  cases t with
  | nil => simp [get_node, val, left, right]
  | node v l r => rfl

theorem set_succ (a : α) (d : ℕ) (t : Trie α) (n : ℕ) :
    t.set a (d + 1) n =
      if n = 0 then node (some a) t.left t.right
      else if n % 2 = 1 then node t.val (t.left.set a d (n / 2)) t.right
      else node t.val t.left (t.right.set a d (n / 2 - 1)) := by
  cases t with
  | nil =>
    have : (nil : Trie α).set a (d + 1) n = Bool.rec (motive := fun _ ↦ Trie α)
        (Bool.rec (motive := fun _ ↦ Trie α) ((nil.set a d (n / 2 - 1)).seq fun r ↦ node none nil r)
          ((nil.set a d (n / 2)).seq fun l ↦ node none l nil) (n % 2 == 1))
        (node (some a) nil nil) (n == 0) := rfl
    rw [this]
    simp only [rec_eq_cond, Bool.cond_eq_ite, beq_iff_eq, seq_eq]
    rfl
  | node v l r =>
    have : (node v l r).set a (d + 1) n = Bool.rec (motive := fun _ ↦ Trie α)
        (Bool.rec (motive := fun _ ↦ Trie α) ((r.set a d (n / 2 - 1)).seq fun r ↦ node v l r)
          ((l.set a d (n / 2)).seq fun l ↦ node v l r) (n % 2 == 1))
        (node (some a) l r) (n == 0) := rfl
    rw [this]
    simp only [rec_eq_cond, Bool.cond_eq_ite, beq_iff_eq, seq_eq]
    rfl

/-- A read after a store reads the stored value or what was there. -/
theorem get_set {a b : α} : ∀ {d : ℕ} {t : Trie α} {n m : ℕ},
    (t.set a d n).get m = some b → (m = n ∧ b = a) ∨ t.get m = some b
  | 0, _, _, _, h => Or.inr h
  | d + 1, t, n, m, h => by
    rw [set_succ] at h
    rw [get_eq_node t m, get_node]
    by_cases h0 : n = 0
    · rw [ite_eq_left h0, get_node] at h
      by_cases hm : m = 0
      · rw [ite_eq_left hm] at h
        exact Or.inl ⟨by omega, (Option.some.inj h).symm⟩
      · rw [ite_eq_right hm] at h ⊢
        exact Or.inr h
    · rw [ite_eq_right h0] at h
      by_cases h1 : n % 2 = 1
      · rw [ite_eq_left h1, get_node] at h
        by_cases hm : m = 0
        · rw [ite_eq_left hm] at h ⊢
          exact Or.inr h
        · rw [ite_eq_right hm] at h ⊢
          by_cases hm1 : m % 2 = 1
          · rw [ite_eq_left hm1] at h ⊢
            rcases get_set h with ⟨he, rfl⟩ | h'
            · exact Or.inl ⟨by omega, rfl⟩
            · exact Or.inr h'
          · rw [ite_eq_right hm1] at h ⊢
            exact Or.inr h
      · rw [ite_eq_right h1, get_node] at h
        by_cases hm : m = 0
        · rw [ite_eq_left hm] at h ⊢
          exact Or.inr h
        · rw [ite_eq_right hm] at h ⊢
          by_cases hm1 : m % 2 = 1
          · rw [ite_eq_left hm1] at h ⊢
            exact Or.inr h
          · rw [ite_eq_right hm1] at h ⊢
            rcases get_set h with ⟨he, rfl⟩ | h'
            · exact Or.inl ⟨by omega, rfl⟩
            · exact Or.inr h'

end Trie

end
end LeanVM.Guest.Exec
