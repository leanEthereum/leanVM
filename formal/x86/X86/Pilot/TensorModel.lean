module

public import X86.Pilot.XmulXAt
public import X86.Spec.Frame

/-!
# `whir_induce::tensor`'s model

`tensor(s)` (`crates/stable_prover/pcs/src/whir_induce.rs`): from `[1]`, each `x` of `s` appends a copy of the vector,
then multiplies the copy by `x` (`tens`). Words of memory as a list (`vals`), and the steps the binary takes: the copy
(`vals_copy`), one product stored (`vals_set`), a half multiplied `j` elements in (`half`).
-/

namespace X86.Pilot.TensorModel

open X86 X86.Pilot.XmulXAt

@[expose] public section

/-- One step of the Rust: the vector, then its copy times `x`. -/
def step (t : List (BitVec 64)) (x : BitVec 64) : List (BitVec 64) := t ++ t.map fun v => mulF64 v x

/-- `tensor(s)`. -/
def tens (xs : List (BitVec 64)) : List (BitVec 64) := xs.foldl step [1]

/-- The vector during the multiply loop, `j` elements of the copy multiplied. -/
def half (t : List (BitVec 64)) (x : BitVec 64) (j : Nat) : List (BitVec 64) :=
  t ++ ((t.take j).map fun v => mulF64 v x) ++ t.drop j

/-- `n` words from `p`. -/
def vals (d : DataMem) (p : BitVec 64) (n : Nat) : List (BitVec 64) :=
  (List.range n).map fun j => word d (p + BitVec.ofNat 64 (8 * j))

theorem length_tens_aux : ∀ (xs : List (BitVec 64)) (t : List (BitVec 64)),
    (xs.foldl step t).length = t.length * 2 ^ xs.length
  | [], t => by simp
  | x :: xs, t => by
    rw [List.foldl_cons, length_tens_aux xs (step t x)]
    simp only [step, List.length_append, List.length_map, List.length_cons, Nat.pow_succ]
    rw [← Nat.two_mul, Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm 2]

theorem length_tens (xs : List (BitVec 64)) : (tens xs).length = 2 ^ xs.length := by
  rw [tens, length_tens_aux]
  simp

theorem tens_take_succ {xs : List (BitVec 64)} {i : Nat} (hi : i < xs.length) :
    tens (xs.take (i + 1)) = step (tens (xs.take i)) xs[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, tens, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem half_zero (t : List (BitVec 64)) (x : BitVec 64) : half t x 0 = t ++ t := by
  simp [half]

theorem half_full (t : List (BitVec 64)) (x : BitVec 64) : half t x t.length = step t x := by
  simp [half, step]

theorem length_half (t : List (BitVec 64)) (x : BitVec 64) {j : Nat} (hj : j ≤ t.length) :
    (half t x j).length = 2 * t.length := by
  simp only [half, List.length_append, List.length_map, List.length_take, List.length_drop]
  omega

/-- **One product stored**: element `t.length + j` of `half t x j` is `t[j]`; it becomes `t[j] * x`. -/
theorem half_succ (t : List (BitVec 64)) (x : BitVec 64) {j : Nat} (hj : j < t.length) :
    (half t x j).set (t.length + j) (mulF64 t[j] x) = half t x (j + 1) := by
  apply List.ext_getElem
  · rw [List.length_set, length_half _ _ (by omega), length_half _ _ (by omega)]
  · intro q h1 h2
    rw [List.getElem_set]
    simp only [half, List.getElem_append, List.length_append, List.length_map, List.length_take,
      List.getElem_map, List.getElem_take, List.getElem_drop]
    grind

theorem half_get (t : List (BitVec 64)) (x : BitVec 64) {j : Nat} (hj : j < t.length) :
    (half t x j)[t.length + j]'(by rw [length_half _ _ (by omega)]; omega) = t[j] := by
  simp only [half, List.getElem_append, List.length_append, List.length_map, List.length_take, List.getElem_drop]
  grind

theorem length_vals (d : DataMem) (p : BitVec 64) (n : Nat) : (vals d p n).length = n := by simp [vals]

theorem vals_get (d : DataMem) (p : BitVec 64) {n j : Nat} (hj : j < n) :
    (vals d p n)[j]'(by rw [length_vals]; exact hj) = word d (p + BitVec.ofNat 64 (8 * j)) := by
  simp [vals]

/-- Lists of words agree when each word does. -/
theorem vals_eq {d : DataMem} {p : BitVec 64} {n : Nat} {l : List (BitVec 64)} (hl : l.length = n)
    (h : ∀ j (hj : j < n), word d (p + BitVec.ofNat 64 (8 * j)) = l[j]'(by omega)) : vals d p n = l := by
  apply List.ext_getElem (by rw [length_vals, hl])
  intro j h1 h2
  have hj : j < n := by rwa [length_vals] at h1
  rw [vals_get _ _ hj]
  exact h j hj

theorem word_of_vals {d : DataMem} {p : BitVec 64} {n : Nat} {l : List (BitVec 64)} (h : vals d p n = l) {j : Nat}
    (hj : j < n) : word d (p + BitVec.ofNat 64 (8 * j)) = l[j]'(by rw [← h, length_vals]; exact hj) := by
  subst h
  rw [vals_get _ _ hj]

end

end X86.Pilot.TensorModel
