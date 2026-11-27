/-
  LeanVM.Guest.Packed.RTree

  Long lane vectors as complete binary trees of chunks in order: a lane read in a few steps per
  level, the whole vector walked chunk by chunk.
-/

module

public import LeanVM.Guest.Packed.Lanes

/-!
# Range trees

A vector of lanes read at random (a function's code by offset, its frame cells by value) is cut
into chunks of `c` lanes of `w` bits, a few kilobits each, held by the leaves of a complete binary
tree in order: leaf `i` (from the left) holds lanes `[c·i, c·(i+1))`. `chunk t h i` reads leaf `i`
of a tree whose left subtree holds `h` leaves, halving `h` at each level, so a read costs one
comparison per level and one lane extraction (`get`). Unlike `PTree` (keys spread over the leaves by
their low bits), the leaves in order are the vector's chunks in order (`leaves`), so a test of the
whole vector against a list walks the leaves once (`chunk_leaves`: a read is the leaves' entry).
-/

namespace LeanVM.Guest.Packed

@[expose] public section

/-- A complete binary tree of chunks. -/
inductive RTree where
  | leaf (v : ℕ)
  | node (l r : RTree)

namespace RTree

/-- Leaf `i` of a tree whose left subtree holds `h` leaves (`h` halved at each level). -/
noncomputable def chunk (t : RTree) : ℕ → ℕ → ℕ :=
  RTree.rec (motive := fun _ ↦ ℕ → ℕ → ℕ) (fun v _ _ ↦ v)
    (fun _ _ rl rr h i ↦ Bool.rec (rr (Nat.div h 2) (Nat.sub i h)) (rl (Nat.div h 2) i) (Nat.blt i h)) t

/-- Lane `i` of the vector of chunks of `c` lanes of `w` bits. -/
noncomputable def get (w c h : ℕ) (t : RTree) (i : ℕ) : ℕ := lane (chunk t h (Nat.div i c)) w (Nat.mod i c)

/-- The leaves in order. -/
def leaves : RTree → List ℕ
  | leaf v => [v]
  | node l r => leaves l ++ leaves r

/-- A complete tree of depth `d`. -/
def Complete : ℕ → RTree → Prop
  | 0, leaf _ => True
  | d + 1, node l r => Complete d l ∧ Complete d r
  | _, _ => False

theorem leaves_length : ∀ (d : ℕ) (t : RTree), Complete d t → (leaves t).length = 2 ^ d
  | 0, leaf _, _ => rfl
  | d + 1, node l r, ⟨hl, hr⟩ => by
    simp only [leaves, List.length_append, leaves_length d l hl, leaves_length d r hr, Nat.pow_succ]
    omega

theorem chunk_node (l r : RTree) (h i : ℕ) :
    chunk (node l r) h i = if i < h then chunk l (h / 2) i else chunk r (h / 2) (i - h) := by
  show Bool.rec (motive := fun _ ↦ ℕ) (chunk r (Nat.div h 2) (Nat.sub i h)) (chunk l (Nat.div h 2) i)
    (Nat.blt i h) = _
  by_cases hi : i < h
  · rw [ite_eq_left hi, show Nat.blt i h = true from Nat.blt_eq.mpr hi]; rfl
  · have : Nat.blt i h = false := by rw [Bool.eq_false_iff]; intro hb; exact hi (Nat.blt_eq.mp hb)
    rw [ite_eq_right hi, this]; rfl

/-- **A read is the leaves' entry.** -/
theorem chunk_leaves : ∀ (d : ℕ) (t : RTree), Complete d t → ∀ i < 2 ^ d,
    chunk t (2 ^ d / 2) i = (leaves t).getD i 0
  | 0, leaf v, _, i, hi => by
    have : i = 0 := by omega
    subst this; rfl
  | d + 1, node l r, ⟨hl, hr⟩, i, hi => by
    have hh : 2 ^ (d + 1) / 2 = 2 ^ d := by rw [Nat.pow_succ]; omega
    rw [chunk_node, hh]
    have hll := leaves_length d l hl
    by_cases hi' : i < 2 ^ d
    · rw [ite_eq_left hi', chunk_leaves d l hl i hi', leaves, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    · rw [ite_eq_right hi']
      have hlt : i - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hi; omega
      rw [chunk_leaves d r hr _ hlt, leaves, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hll]

end RTree

end

end LeanVM.Guest.Packed
