/-
  Rv64mc.Proof.Whir.SubspaceAtW.Model

  `Model.SubspaceRust.at` as `Subspace::at`'s loop computes it: the basis after `j` steps (`bas`), the element pushed
  at step `j` (`elt_eq`, `take_succ`), the result's length the shorter list's (`length_at`), and one step's words as
  the code forms them (`step_bits`: `base_mul(root, basis) ^ reduce(spread(basis))`).

  ## Main definitions

  * `step`, `bas`

  ## Main results

  * `bas_succ`, `length_at`, `elt_eq`, `take_succ`, `step_bits`, `push_bits`
-/

import Rv64mc.Model.Whir
import Rv64mc.Spec.Whir.Basic

namespace Rv64mc.Proof.Whir.SubspaceAtW

open LeanVM.Parameters

/-- One step of the basis: `basis.square() + root * basis`. -/
def step (r b : K) : K := Model.kSquareK b + r * b

/-- The basis after `j` steps over the roots `rs`, from `x`. -/
def bas : List K → K → Nat → K
  | _, x, 0 => x
  | r :: rs, x, j + 1 => bas rs (step r x) j
  | [], x, _ + 1 => x

theorem bas_succ (rs : List K) (x : K) (j : Nat) (h : j < rs.length) :
    bas rs x (j + 1) = step rs[j] (bas rs x j) := by
  induction rs generalizing x j with
  | nil => exact absurd h (by simp)
  | cons r rs ih =>
    cases j with
    | zero => simp only [bas, List.getElem_cons_zero]
    | succ j => exact ih (step r x) j (by simpa using h)

theorem length_at (rs is : List K) (x : K) :
    (Model.subspaceAtLoop rs is x).length = min rs.length is.length := by
  induction rs generalizing is x with
  | nil => simp [Model.subspaceAtLoop]
  | cons r rs ih =>
    cases is with
    | nil => simp [Model.subspaceAtLoop]
    | cons i is => simp [Model.subspaceAtLoop, ih, Nat.succ_min_succ]

theorem elt_eq (rs is : List K) (x : K) (j : Nat) (h : j < (Model.subspaceAtLoop rs is x).length) :
    (Model.subspaceAtLoop rs is x)[j] =
      bas rs x j * is[j]'(by rw [length_at] at h; omega) := by
  induction rs generalizing is x j with
  | nil => simp [Model.subspaceAtLoop] at h
  | cons r rs ih =>
    cases is with
    | nil => simp [Model.subspaceAtLoop] at h
    | cons i is =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [Model.subspaceAtLoop, List.getElem_cons_succ]
        exact ih is (step r x) j (by simpa [Model.subspaceAtLoop, step] using h)

/-- The words of the first `j + 1` elements: those of the first `j`, then `bas j * inverses[j]`. -/
theorem take_succ (rs is : List K) (x : K) (j : Nat) (hr : j < rs.length) (hi : j < is.length) :
    Spec.Whir.kWords ((Model.subspaceAtLoop rs is x).take (j + 1)) =
      Spec.Whir.kWords ((Model.subspaceAtLoop rs is x).take j) ++ [(bas rs x j * is[j]).toBitVec] := by
  have hl : j < (Model.subspaceAtLoop rs is x).length := by rw [length_at]; omega
  rw [List.take_add_one, List.getElem?_eq_getElem hl, elt_eq rs is x j hl]
  simp [Spec.Whir.kWords]

theorem toBitVec_add (a b : K) : (a + b).toBitVec = a.toBitVec ^^^ b.toBitVec := rfl

/-- **One step in words**: `base_mul(root, basis) ^ reduce(spread(basis))`. -/
theorem step_bits (r b : K) :
    Model.baseMul r.toBitVec b.toBitVec ^^^ Model.reduce (Model.spread b.toBitVec) = (step r b).toBitVec := by
  rw [Model.baseMul_eq, step, toBitVec_add, Model.kSquareK, BF64.toBitVec_ofBitVec, BitVec.xor_comm]
  rfl

/-- **The element pushed, in words**: `base_mul(basis, inverse)`. -/
theorem push_bits (b i : K) : Model.baseMul b.toBitVec i.toBitVec = (b * i).toBitVec := Model.baseMul_eq b i

end Rv64mc.Proof.Whir.SubspaceAtW
