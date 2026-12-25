/-
  LeanVM.Guest.ExecCore

  Data the kernel evaluates: the search tree of the powers of `g`, and the walks' evaluation order.
-/

module

public import LeanVM.Core.Code
public import LeanVM.Core.Trie
import Mathlib.Tactic.SplitIfs

/-!
# The powers' search tree

`PowTree`: the pairs of a word's bits and its exponent (`PowTree.Ok`, decided by the kernel), written for the kernel: the hot functions use the recursors directly (hence `noncomputable`; compiled code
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

/-- The levels of the tries a check builds: keys up to `2^20 - 2`. -/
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

end
end LeanVM.Guest.Exec
