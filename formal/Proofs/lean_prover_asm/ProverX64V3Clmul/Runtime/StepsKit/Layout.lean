module

/-!
# The segments of a trampoline that calls the sink once a block

A claim of a trampoline runs blocks `a, …, a + n - 1`: each block's own code up to the sink's call,
then the call's segments `g i`; at the end its own code to the claim's return. `segsFrom g a n` lists
these segments, the own code's with no model step (`withOwn`); `pos g a i` is the index of block `i`'s
own segment. Run one after the other they are the blocks' (`flatten_segsFrom`); at `pos g a i` is no
model step (`getD_pos`), at `pos g a i + 1 + b` the call's segment `b` (`getD_call`).
-/

namespace ProverX64V3Clmul.Runtime.StepsKit

@[expose] public section

section
variable {α : Type} (g : Nat → List (List α))

/-- Block `i`'s segments behind its own code's: first the trampoline's own code up to the block's call
(no model step), then the call's segments `g i`. -/
def withOwn (i : Nat) : List (List α) := [] :: g i

/-- The segments of the blocks `i, …, i + n - 1`, each behind its own code's (`withOwn`), then the own
code from the last call's return to the claim's return (no model step). -/
def segsFrom (i n : Nat) : List (List α) := (List.range' i n).flatMap (withOwn g) ++ [[]]

/-- The index of block `i`'s own segment among the segments from block `a` (`segsFrom g a`). -/
def pos (a i : Nat) : Nat := ((List.range' a (i - a)).flatMap (withOwn g)).length

theorem segsFrom_zero (i : Nat) : segsFrom g i 0 = [[]] := rfl

theorem segsFrom_succ (i n : Nat) : segsFrom g i (n + 1) = [] :: (g i ++ segsFrom g (i + 1) n) := by
  simp [segsFrom, List.range'_succ, withOwn]

/-- The segments from block `a`, cut at block `a + k`. -/
theorem segsFrom_split (a n : Nat) : ∀ k ≤ n,
    segsFrom g a n = (List.range' a k).flatMap (withOwn g) ++ segsFrom g (a + k) (n - k)
  | 0, _ => by simp
  | k + 1, hk => by
    rw [segsFrom_split a n k (by omega), List.range'_concat, List.flatMap_append,
      show n - k = (n - (k + 1)) + 1 by omega, segsFrom_succ]
    simp [withOwn, Nat.add_assoc]

theorem pos_add (a k : Nat) : pos g a (a + k) = ((List.range' a k).flatMap (withOwn g)).length := by
  simp [pos]

theorem pos_self (a : Nat) : pos g a a = 0 := by simp [pos]

theorem pos_succ {a i : Nat} (h : a ≤ i) : pos g a (i + 1) = pos g a i + 1 + (g i).length := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show a + k + 1 = a + (k + 1) by omega, pos_add, pos_add, List.range'_concat]
  simp [withOwn]
  omega

theorem pos_mono {a i : Nat} (h : a ≤ i) : ∀ d, pos g a i + d ≤ pos g a (i + d)
  | 0 => Nat.le_refl _
  | d + 1 => by
    have := pos_mono h d
    rw [show i + (d + 1) = i + d + 1 by omega, pos_succ g (by omega)]
    omega

theorem length_segsFrom (a n : Nat) : (segsFrom g a n).length = pos g a (a + n) + 1 := by
  simp [segsFrom, pos_add]

theorem flatten_segsFrom (a n : Nat) :
    (segsFrom g a n).flatten = (List.range' a n).flatMap fun i ↦ (g i).flatten := by
  simp only [segsFrom, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
  induction List.range' a n with
  | nil => rfl
  | cons i l ih => simp [withOwn, ih]

/-- Block `i`'s own segment has no model step. -/
theorem getD_pos {a n i : Nat} (h : a ≤ i) (h' : i ≤ a + n) :
    (segsFrom g a n).getD (pos g a i) [] = [] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [segsFrom_split g a n k (by omega), pos_add, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  cases hn : n - k with
  | zero => rfl
  | succ m => rw [segsFrom_succ]; rfl

/-- Segment `b` of block `i`'s call. -/
theorem getD_call {a n i b : Nat} (h : a ≤ i) (h' : i < a + n) (hb : b < (g i).length) :
    (segsFrom g a n).getD (pos g a i + 1 + b) [] = (g i).getD b [] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [segsFrom_split g a n k (by omega), pos_add, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), show n - k = (n - k - 1) + 1 by omega, segsFrom_succ,
    show ((List.range' a k).flatMap (withOwn g)).length + 1 + b -
      ((List.range' a k).flatMap (withOwn g)).length = b + 1 by omega,
    List.getElem?_cons_succ, List.getElem?_append_left hb, List.getD_eq_getElem?_getD]

end

end

end ProverX64V3Clmul.Runtime.StepsKit
