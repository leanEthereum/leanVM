/-
  Zkvm.EndToEnd.Front.RingMultilinear

  The weight of the program's ring-switching claim is the multilinear extension of its values on
  the cube: what WHIR's terminal check needs of a weight it evaluates at a random point.
-/

module

public import Pcs.Ring.Multilinear
public import Zkvm.EndToEnd.Claims
public import ArkLib.Data.CodingTheory.ReedSolomon
public import Pcs.Whir.NovelBasis

/-!
# The ring claim's weight is multilinear

The program's ring claim (`ringSwitchClaim`, `crates/verifier/src/lib.rs`) has the weight
`W(u) = eqAbove(u) · Σ_k c_k Π_n (1 + r_n^(2^k) + u_n)`, `eqAbove` the equality kernel of the
coordinates above the placement's window. On points of `μ` coordinates every summand is a product
of one affine function per coordinate (`eq_eval` reads the window's coordinates, `eqAbove` the
coordinates above it, disjoint), so multilinear (`Pcs/Ring/Multilinear.lean`), and so is the
weight (`isMultilinearFn_ringWeight`), whatever the point, the coefficients and the placement.
-/

namespace LeanVM.Protocol.EndToEnd.Front

open Pcs.Ring

open LeanVM.Parameters LeanVM.Protocol.Verifier Iop Pcs.Verifier Pcs Common.Parameters
open scoped ENNReal NNReal

@[expose] public section

/-! ## The ring claim's weight -/

/-- **A window's equality kernel times the kernel above it is a product of affine functions**: the
two read disjoint coordinates. -/
theorem affineProd_eqAbove_mul (μ : ℕ) (pl : Placement) (a : List E) :
    AffineProd μ fun y ↦ pl.eqAbove y * eqEval a (y.take pl.variableCount) := by
  let o := pl.variableCount
  let bits := selectorPoint (pl.index >>> o) (μ - pl.variableCount)
  let m := min a.length (min pl.variableCount μ)
  refine ⟨fun i ↦ if i < m then 1 + a.getD i 0 else if o ≤ i then 1 + bits.getD (i - o) 0 else 1,
    fun i ↦ if i < m then 1 else if o ≤ i then 1 else 0, fun y hy ↦ ?_⟩
  have hbits : bits.length = μ - o := by simp [bits, selectorPoint, o]
  have h1 : pl.eqAbove y = ∏ i ∈ Finset.range μ,
      (if o ≤ i then 1 + bits.getD (i - o) 0 + y.getD i 0 else 1) := by
    unfold Placement.eqAbove
    rw [Pcs.Ring.eqEval_eq_prod_min]
    simp only [hy, List.length_drop]
    rw [show (selectorPoint (pl.index >>> pl.variableCount) (μ - pl.variableCount)) = bits from
      rfl, hbits, min_self]
    rw [← prod_range_shift (fun i ↦ 1 + bits.getD (i - o) 0 + y.getD i 0) o μ]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, add_tsub_cancel_left, add_right_inj]
    rfl
  have h2 : eqEval a (y.take pl.variableCount) = ∏ i ∈ Finset.range μ,
      (if i < m then 1 + a.getD i 0 + y.getD i 0 else 1) := by
    rw [Pcs.Ring.eqEval_eq_prod_min, List.length_take, hy]
    rw [prod_range_lt _ (show min a.length (min pl.variableCount μ) ≤ μ by omega)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
      simp [show i < pl.variableCount by omega]
    · rfl
  show pl.eqAbove y * eqEval a (y.take pl.variableCount) = _
  rw [h1, h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hm : i < m
  · have : ¬ o ≤ i := by simp only [o, m] at hm ⊢; omega
    simp [hm, this]
  · by_cases ho : o ≤ i
    · simp [hm, ho]
    · simp [hm, ho]

/-- **The ring claim's weight is multilinear**: `u ↦ eqAbove(u) · Σ_k c_k eq(r^(2^k), u_window)`,
for any placement, point and coefficients. -/
theorem isMultilinearFn_ringWeight (μ : ℕ) (pl : Placement) (r cs : List E) :
    IsMultilinearFn μ fun y ↦ pl.eqAbove y * ringWeight r (y.take pl.variableCount) cs := by
  have h : (fun y ↦ pl.eqAbove y * ringWeight r (y.take pl.variableCount) cs) = fun y ↦
      ∑ k ∈ Finset.range cs.length, cs.getD k 0 *
        (pl.eqAbove y * eqEval (r.map (· ^ 2 ^ k)) (y.take pl.variableCount)) := by
    funext y
    rw [ringWeight, Ring.ringWeight_fold, zero_add, Ring.idxSum_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h]
  exact isMultilinearFn_sum _ _ _ fun k _ ↦
    isMultilinearFn_affineProd (affineProd_eqAbove_mul μ pl _)

/-- **The program's ring claim has a multilinear weight** (WHIR evaluates it at its terminal
point). -/
theorem isMultilinearFn_ringSwitchClaim (layout : LeanVM.Protocol.Verifier.Layout) (target : E)
    (point cs : List E) :
    IsMultilinearFn layout.stackLog
      (ringSwitchClaim layout target fun rPrime ↦ ringWeight point rPrime cs).1 :=
  isMultilinearFn_ringWeight _ _ _ _

end
end LeanVM.Protocol.EndToEnd.Front
