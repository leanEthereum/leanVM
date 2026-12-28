/-
  LeanVM.Protocol.EndToEnd.Front.BusShare

  The bus phase's bytecode share: at the slot weights `eq(a, ·)` the program's share of a
  bytecode leaf is one value of the stacked bytecode, which the deployed verifier evaluates.

  The verifier program's equality kernel `eq_kernel(point)` is CompPoly's `lagrangeBasis`, the
  first coordinate the lowest bit.
-/

module

import LeanVM.Protocol.EndToEnd.Front.BusGkr
import LeanVM.Protocol.EndToEnd.Front.LayoutArith
public import LeanVM.Protocol.EndToEnd.Front.BusSpec
import LeanVM.Protocol.Whir.Complete.Tables
import LeanVM.Protocol.Verifier.EqKernel
public import Spec.Verifier.Multilinear
public import CompPoly.Multilinear.Basic
import LeanVM.Parameters.Field
public import Common.FieldLaws
import Mathlib.Algebra.CharP.Two

/-!
# The equality kernel

The verifier program (`LeanVM.Protocol.Verifier`; `crates/verifier/src/multilinear.rs`) weighs
the bus's tuple slots by `eq_kernel(slot_point)` (`eqKernel`), built one coordinate at a time, the
first coordinate the lowest bit; the oracle protocol weighs them by CompPoly's `lagrangeBasis`
(`eqWeights`).

* `eqKernel_getElem_prod`: the kernel's weight at `x` is `Π_j (r_j if bit j of x else 1 + r_j)`;
* `lagrangeBasis_ofFn_getD`: the kernel of a list is `lagrangeBasis` of its coordinates, in
  characteristic two.
-/

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters LeanVM.Protocol.Verifier CompPoly CMlPolynomialEval

@[expose] public section

/-- **The kernel's weight at `x`**: `Π_j (r_j if bit j of x else 1 + r_j)`, the first coordinate
the lowest bit. -/
theorem eqKernel_getElem_prod (l : List E) (x : ℕ) (hx : x < (eqKernel l).length) :
    (eqKernel l)[x] =
      ∏ j ∈ Finset.range l.length, (if x.testBit j then l.getD j 0 else 1 + l.getD j 0) := by
  induction l using List.reverseRecOn generalizing x with
  | nil =>
    have : x = 0 := by simpa [eqKernel] using hx
    subst this
    rfl
  | append_singleton l r ih =>
    have hlen := eqKernel_length l
    have hgetD : ∀ j < l.length, (l ++ [r]).getD j 0 = l.getD j 0 := fun j hj ↦ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
    have hlast : (l ++ [r]).getD l.length 0 = r := by simp [List.getD_eq_getElem?_getD]
    simp only [eqKernel_snoc]
    rw [List.length_append, List.length_singleton, Finset.prod_range_succ]
    by_cases hlo : x < 2 ^ l.length
    · rw [List.getElem_append_left (by simp [hlen, hlo]), List.getElem_map,
        ih x (by rw [hlen]; exact hlo), Nat.testBit_lt_two_pow hlo, hlast]
      simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      exact Finset.prod_congr rfl fun j hj ↦ by rw [hgetD j (Finset.mem_range.mp hj)]
    · have hx' : x < 2 ^ l.length + 2 ^ l.length := by
        simp [eqKernel_snoc, hlen] at hx
        omega
      obtain ⟨y, rfl⟩ : ∃ y, x = 2 ^ l.length + y := ⟨x - 2 ^ l.length, by omega⟩
      have hy : y < 2 ^ l.length := by omega
      rw [List.getElem_append_right (by simp [hlen]), List.getElem_map]
      simp only [List.length_map, hlen, Nat.add_sub_cancel_left]
      rw [ih y (by rw [hlen]; exact hy), Nat.testBit_two_pow_add_eq,
        Nat.testBit_lt_two_pow hy, hlast]
      simp only [Bool.not_false, ↓reduceIte]
      congr 1
      exact Finset.prod_congr rfl fun j hj ↦ by
        rw [hgetD j (Finset.mem_range.mp hj),
          Nat.testBit_two_pow_add_gt (Finset.mem_range.mp hj)]

/-- **The program's kernel is CompPoly's `lagrangeBasis`**, the first coordinate the lowest bit,
in characteristic two. -/
theorem lagrangeBasis_ofFn_getD {n : ℕ} {l : List E} (hl : l.length = n) (x : Fin (2 ^ n)) :
    (lagrangeBasis (Vector.ofFn fun i : Fin n ↦ l.getD i 0))[x] =
      (eqKernel l)[x.val]'(by rw [eqKernel_length, hl]; exact x.isLt) := by
  rw [lagrangeBasis_getElem, eqKernel_getElem_prod, hl,
    ← Fin.prod_univ_eq_prod_range (fun j ↦ if x.val.testBit j then l.getD j 0 else 1 + l.getD j 0)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [BitVec.getLsb_eq_getElem, BitVec.getElem_ofFin, Fin.getElem_fin,
    Vector.getElem_ofFn, CharTwo.sub_eq_add]

end
end LeanVM.Protocol.EndToEnd.Front

/-!
# The bytecode share

The program's share of a bytecode leaf is `Σ_x w_x · P(low, x)` over the stacked bytecode's
sixteen tuple slots `x` (`shareTotal` of the weights and `slotValues`). At the weights
`w = eq(a, ·)` it is `P(low, a)` (`multilinearEval_eq_shareTotal`): the verifier reads that one
value and evaluates `P` there itself (`computedBytecodeValue`), so a value that passes is the true
share, with no error.
-/

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open CompPoly CMlPolynomialEval

@[expose] public section

/-- The program's share of a bytecode leaf at the slot weights `W`: `Σ_x W_x · B_x`, `B` the
bytecode's values at the slots. -/
def shareTotal (W B : CMlPolynomialEval E 4) : E := ∑ x : Fin (2 ^ 4), W[x] * B[x]

/-- The share is the sum over the slots. -/
theorem shareTotal_eq (W B : CMlPolynomialEval E 4) :
    shareTotal W B = ∑ x : Fin (2 ^ 4), W[x] * B[x] := rfl

/-- The bytecode's values at the sixteen slots of the tuple at `low`. -/
def slotValues (words : List K) (low : List E) : CMlPolynomialEval E 4 :=
  Vector.ofFn fun j : Fin (2 ^ 4) ↦ multilinearEval (words.map ofK) (low ++ boolPoint 4 j)

/-- **The bytecode at `(low, slot)`** is the extension of its values at the slots, at `slot`. -/
theorem multilinearEval_eq_slotValues {words : List K} {low slot : List E}
    (hw : words.length = 2 ^ (low.length + 4)) (hs : slot.length = 4) :
    multilinearEval (words.map ofK) (low ++ slot) =
      evalMle (slotValues words low) (vecOf 4 slot) := by
  let t : CMlPolynomialEval E (low.length + 4) := ⟨(words.map ofK).toArray, by simp [hw]⟩
  have ht : (words.map ofK) = t.toList := by simp [t]
  have hlow : (vecOf low.length low).toList = low := toList_vecOf low rfl
  have hslot : (vecOf 4 slot).toList = slot := toList_vecOf slot hs
  have hv : ∀ v : Vector E 4, multilinearEval (words.map ofK) (low ++ v.toList) =
      evalMle t (vecOf low.length low ++ v) := fun v ↦ by
    rw [ht, ← multilinearEval_eq_evalMle, Vector.toList_append, hlow]
  rw [← hslot, hv, evalMle_split, evalMle_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]
  refine congrArg₂ (· * ·) ?_ (by rw [hslot])
  simp only [slotValues, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [boolPoint_eq_toList_boolVec, hv, evalMle_append_boolVec]

/-- **The bytecode at `(low, slot)` is the program's share** of a bytecode leaf at the slot
weights `eq(slot, ·)`. -/
theorem multilinearEval_eq_shareTotal {words : List K} {low slot : List E}
    (hw : words.length = 2 ^ (low.length + 4)) (hs : slot.length = 4) :
    multilinearEval (words.map ofK) (low ++ slot) =
      shareTotal (vecOf (2 ^ 4) (eqKernel slot)) (slotValues words low) := by
  rw [multilinearEval_eq_slotValues hw hs, shareTotal_eq, evalMle_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm]
  refine congrArg (· * _) ?_
  rw [show (vecOf 4 slot : Vector E 4) = Vector.ofFn fun j : Fin 4 ↦ slot.getD j 0 from rfl,
    lagrangeBasis_ofFn_getD hs]
  simp only [vecOf, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ (by rw [eqKernel_length, hs]; exact i.isLt)]

end
end LeanVM.Protocol.EndToEnd.Front
