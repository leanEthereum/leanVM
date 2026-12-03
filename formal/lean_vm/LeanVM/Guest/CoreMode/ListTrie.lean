/-
  LeanVM.Guest.CoreMode.ListTrie

  The trie `trieFrom` builds of a list from key `0`, built level by level instead: the root the
  list's head, each child the trie of the entries of its tail at even or at odd positions.
-/

module

public import LeanVM.Guest.CoreMode.Heap

/-!
# A list's trie, level by level

`trieFrom l 0 .nil` stores `l`'s entries one by one, each by a walk from the root. `listTrie d l`
builds the same trie top down (`trieFrom_eq_listTrie`): key `0` at the root, key `j + 1` at key
`j / 2` of the left child for `j` even and of the right child for `j` odd, so each child is the
trie of the tail's entries at even or at odd positions (`alts`), `d` levels deep as `setF` drops
the keys below them. The kernel evaluates it in fewer steps, so a generated equation between a
list's trie and its literal (`resT_eq`, `fasT_eq`) is checked on `listTrie` (`trieFrom_of_listTrie`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Guest.Exec (Trie natSeq natSeq_eq)
open LeanVM.Guest.Check (setF)

@[expose] public section

variable {α : Type}

/-- The entries of `l` at even positions (`b`) or at odd ones (`!b`). -/
noncomputable def alts (l : List α) : Bool → List α :=
  List.rec (motive := fun _ ↦ Bool → List α) (fun _ ↦ []) (fun a _ ih b ↦ Bool.rec (ih true) (a :: ih false) b) l

/-- `l`'s trie from key `0`, `d` levels deep, built level by level. -/
noncomputable def listTrie (d : ℕ) : List α → Trie α :=
  Nat.rec (motive := fun _ ↦ List α → Trie α) (fun _ ↦ .nil)
    (fun _ go l ↦ List.casesOn (motive := fun _ ↦ Trie α) l .nil
      (fun a t ↦ .node (some a) (go (alts t true)) (go (alts t false)))) d

/-- `trieFrom` with the depth `d` given. -/
noncomputable def trieFromD (d : ℕ) : List α → ℕ → Trie α → Trie α
  | [], _, t => t
  | a :: l, i, t => (setF a d t i).seq fun t ↦ natSeq (i + 1) fun i ↦ trieFromD d l i t

theorem trieFromD_cons (d : ℕ) (a : α) (l : List α) (i : ℕ) (t : Trie α) :
    trieFromD d (a :: l) i t = trieFromD d l (i + 1) (setF a d t i) := by
  rw [trieFromD, Trie.seq_eq, natSeq_eq]

theorem trieFrom_eq_D (l : List α) (i : ℕ) (t : Trie α) :
    trieFrom l i t = trieFromD Exec.indexDepth l i t := by
  induction l generalizing i t with
  | nil => rfl
  | cons a l ih => rw [trieFrom, Trie.seq_eq, natSeq_eq, ih, trieFromD_cons]

theorem trieFromD_zero (l : List α) (i : ℕ) (t : Trie α) : trieFromD 0 l i t = t := by
  induction l generalizing i t with
  | nil => rfl
  | cons a l ih => rw [trieFromD_cons, ih]; rfl

/-- `setF` at key `i + 1` of a node: into the left child at `i / 2` for `i` even, else into the right one. -/
theorem setF_node_succ (a : α) (d : ℕ) (v : Option α) (L R : Trie α) (i : ℕ) :
    setF a (d + 1) (.node v L R) (i + 1) = Bool.rec (motive := fun _ ↦ Trie α) (.node v L (setF a d R (i / 2)))
      (.node v (setF a d L (i / 2)) R) (Nat.beq (i % 2) 0) := by
  show Bool.rec (motive := fun _ ↦ Trie α) ((setF a d R (Nat.div i 2)).seq fun r ↦ .node v L r)
    ((setF a d L (Nat.div i 2)).seq fun l ↦ .node v l R) (Nat.beq (Nat.mod i 2) 0) = _
  rw [Trie.seq_eq, Trie.seq_eq]
  rfl

/-- Storing keys `i + 1, i + 2, …` into a node: the left child takes the entries of odd keys, the
right one those of even keys. -/
theorem trieFromD_node (d : ℕ) (v : Option α) :
    ∀ (l : List α) (i : ℕ) (L R : Trie α), trieFromD (d + 1) l (i + 1) (.node v L R) =
      .node v (trieFromD d (alts l (decide (i % 2 = 0))) ((i + 1) / 2) L)
        (trieFromD d (alts l (!decide (i % 2 = 0))) (i / 2) R)
  | [], _, _, _ => rfl
  | a :: l, i, L, R => by
    rw [trieFromD_cons, setF_node_succ]
    by_cases h : i % 2 = 0
    · have hb : Nat.beq (i % 2) 0 = true := by rw [h]; rfl
      rw [hb, trieFromD_node d v l (i + 1), decide_eq_false (by omega : ¬ (i + 1) % 2 = 0), decide_eq_true h]
      show _ = Trie.node v (trieFromD d (a :: alts l false) _ L) (trieFromD d (alts l true) _ R)
      rw [trieFromD_cons, show (i + 1 + 1) / 2 = (i + 1) / 2 + 1 by omega,
        show i / 2 = (i + 1) / 2 by omega]
      rfl
    · have hb : Nat.beq (i % 2) 0 = false := by
        cases hc : Nat.beq (i % 2) 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hc) h
      rw [hb, trieFromD_node d v l (i + 1), decide_eq_true (by omega : (i + 1) % 2 = 0), decide_eq_false h]
      show _ = Trie.node v (trieFromD d (alts l true) _ L) (trieFromD d (a :: alts l false) _ R)
      rw [trieFromD_cons, show (i + 1 + 1) / 2 = (i + 1) / 2 by omega,
        show (i + 1) / 2 = i / 2 + 1 by omega]
      rfl

theorem trieFromD_eq_listTrie : ∀ (d : ℕ) (l : List α), trieFromD d l 0 .nil = listTrie d l
  | 0, l => trieFromD_zero l 0 .nil
  | _ + 1, [] => rfl
  | d + 1, a :: l => by
    rw [trieFromD_cons]
    show trieFromD (d + 1) l (0 + 1) (.node (some a) .nil .nil) = _
    rw [trieFromD_node, trieFromD_eq_listTrie d, trieFromD_eq_listTrie d]
    rfl

/-- **`trieFrom`'s trie, level by level.** -/
theorem trieFrom_eq_listTrie (l : List α) : trieFrom l 0 .nil = listTrie Exec.indexDepth l := by
  rw [trieFrom_eq_D, trieFromD_eq_listTrie]

/-- A list's trie from key `0` is `t` if `listTrie` builds `t`. -/
theorem trieFrom_of_listTrie {l : List α} {t : Trie α} (h : listTrie Exec.indexDepth l = t) :
    trieFrom l 0 .nil = t := (trieFrom_eq_listTrie l).trans h

end

end LeanVM.Guest.CoreMode
