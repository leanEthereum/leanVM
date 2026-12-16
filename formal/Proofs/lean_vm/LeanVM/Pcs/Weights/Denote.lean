module

public import LeanVM.Pcs.Weights.Basis
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.ToMathlib.Finset
import LeanVM.ToMathlib.List
import Mathlib.Algebra.CharP.Two

/-!
# What the verifier's weight functions compute

The verifier of leanPCS never holds a weight table. This file gives each of its weight functions
as the written-out sum it stands for, with `(eqKernel point).getD j 0` for `eq(point, j)` and
`basisAt what j` for `X_j` at the leaf whose values `What_b` are `what`:

* `getD_carriedOodWeight`: entry `k` of `carriedOodWeight` is `λ eq(oodPoint, 2^d + k)`;
* `eqEval_boolPoint_append_replicate`: the out-of-domain weight of main cell `e` is
  `eq(oodPoint, e)`;
* `inducedWeight_eq_sum`: `inducedWeight start whats w point` is
  `Σ_q w_q Σ_e eq(point, e) X_(start + e)(x_q)`, and `inducedWeight_boolPoint` its value at a
  cube point;
* `getD_inducedAuxWeight`: entry `h` of `inducedAuxWeight` at `α` is
  `Σ_q w_q Σ_u eq(α, u) B(2^d + h 2^|α| + u)`, with `B = Level.cellBasis` the basis element of a
  cell of the next message, and `Level.cellBasis_two_pow_add` its form `φ_k X_k`;
* `getD_maskWeight`, `sum_eqKernel_mul_maskWeight`: the mask weight and its multilinearity in the
  lane bits.
-/

set_option warningAsError false -- TODO(WP-W): remove with the last `sorry`

@[expose] public section

namespace LeanPcs

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir Finset

/-! ## The equality kernel -/

/-- Entry `j` of the equality kernel is the product of the factors of the bits of `j`. -/
theorem getD_eqKernel_eq_prod (point : List E) {j : ℕ} (hj : j < 2 ^ point.length) :
    (eqKernel point).getD j 0 =
      ∏ b ∈ range point.length, if j.testBit b then point.getD b 0 else 1 + point.getD b 0 := by
  sorry

/-- The equality kernel of a cube point is the indicator of its index. -/
theorem getD_eqKernel_boolPoint {m u j : ℕ} (hu : u < 2 ^ m) (hj : j < 2 ^ m) :
    (eqKernel (boolPoint m u)).getD j 0 = if j = u then 1 else 0 := by
  sorry

/-- A sum against the equality kernel of a cube point selects one term. -/
theorem sum_eqKernel_boolPoint_mul {m u : ℕ} (hu : u < 2 ^ m) (f : ℕ → E) :
    ∑ j ∈ range (2 ^ m), (eqKernel (boolPoint m u)).getD j 0 * f j = f u := by
  sorry

/-- The entries of the equality kernel sum to one. -/
theorem sum_getD_eqKernel (point : List E) :
    ∑ j ∈ range (2 ^ point.length), (eqKernel point).getD j 0 = 1 := by
  sorry

/-! ## The out-of-domain weights -/

/-- **The out-of-domain weight of main cell `e`** is `eq(oodPoint, e)`: the bits of `e` above
the `d` main coordinates are zero. -/
theorem eqEval_boolPoint_append_replicate (oodPoint : List E) {d e : ℕ} (he : e < 2 ^ d)
    (hd : d ≤ oodPoint.length) :
    eqEval oodPoint (boolPoint d e ++ List.replicate (oodPoint.length - d) 0) =
      (eqKernel oodPoint).getD e 0 := by
  sorry

theorem length_carriedOodWeight (level : Level) (oodPoint : List E) (lam : E)
    (hood : oodPoint.length = level.logLaneLen)
    (hfit : level.seedMaskAuxLen ≤ 2 ^ level.mainVars) :
    (carriedOodWeight level oodPoint lam).length = level.seedMaskAuxLen := by
  sorry

/-- **The out-of-domain weight of carried cell `k`** before the pad is
`λ eq(oodPoint, 2^(d_i) + k)`, the weight of cell `2^(d_i) + k` of `F`. -/
theorem getD_carriedOodWeight (level : Level) (oodPoint : List E) (lam : E) {k : ℕ}
    (hk : k < level.seedMaskAuxLen) (hood : oodPoint.length = level.logLaneLen)
    (hfit : level.seedMaskAuxLen ≤ 2 ^ level.mainVars) :
    (carriedOodWeight level oodPoint lam).getD k 0 =
      lam * (eqKernel oodPoint).getD (2 ^ level.mainVars + k) 0 := by
  sorry

/-! ## The weight of the queries on the main cells -/

/-- **`inducedWeight` is the sum written out**:
`Σ_q w_q Σ_e eq(point, e) X_(start + e)(x_q)` over `e < 2^|point|`, for `start < 2^|point|` and
leaves with a value `What_b` for each `b ≤ |point|`. -/
theorem inducedWeight_eq_sum (start : ℕ) (whats : List (List K)) (queryWeights point : List E)
    (hstart : start < 2 ^ point.length) (hwhats : ∀ what ∈ whats, point.length < what.length) :
    inducedWeight start whats queryWeights point = weightedSum queryWeights whats fun what ↦
      ∑ e ∈ range (2 ^ point.length), (eqKernel point).getD e 0 * ofK (basisAt what (start + e)) := by
  sorry

/-- **`inducedWeight` at the cube point of main cell `e`** is `Σ_q w_q X_(start + e)(x_q)`. -/
theorem inducedWeight_boolPoint (start : ℕ) (whats : List (List K)) (queryWeights : List E)
    {d e : ℕ} (he : e < 2 ^ d) (hstart : start < 2 ^ d) (hwhats : ∀ what ∈ whats, d < what.length) :
    inducedWeight start whats queryWeights (boolPoint d e) =
      weightedSum queryWeights whats fun what ↦ ofK (basisAt what (start + e)) := by
  sorry

/-! ## The weight of the queries on the carried cells -/

/-- **The basis element of cell `t` of the next message** `F ++ r_ood`, in the code of `level`:
`X_j` for cell `t` of `F`, with `j` its coefficient index, and zero for a pad cell, which is in no
lane polynomial of `level`. -/
def Level.cellBasis (level : Level) (what : List K) (t : ℕ) : K :=
  if t < level.laneLen then basisAt what (level.coefficientIndex t) else 0

/-- The basis element of a main cell `e`: `X_(seedMaskLen + e)`. -/
theorem Level.cellBasis_main (level : Level) (what : List K) {e : ℕ}
    (he : e < 2 ^ level.mainVars) :
    level.cellBasis what e = basisAt what (level.seedMaskLen + e) := by
  sorry

/-- **The basis element of carried cell `k`** is `φ_k X_k`, with `φ_k = 1` for a seed or mask
cell, `What_(d_i)` for an aux cell and `0` for a pad cell. -/
theorem Level.cellBasis_two_pow_add (level : Level) (what : List K) {k : ℕ}
    (hk : k < 2 ^ level.mainVars) (hd : level.mainVars < what.length) :
    level.cellBasis what (2 ^ level.mainVars + k) =
      (if k < level.seedMaskLen then 1
        else if k < level.seedMaskAuxLen then what.getD level.mainVars 0 else 0) *
        basisAt what k := by
  sorry

theorem length_inducedAuxWeight (level : Level) (whats : List (List K))
    (queryWeights alphas eqs : List E) :
    (inducedAuxWeight level whats queryWeights alphas eqs).length =
      (level.seedMaskAuxLen + level.padLen) / 2 ^ alphas.length := by
  sorry

/-- **`inducedAuxWeight` is the sum written out**: entry `h` at the next level's `α` is
`Σ_q w_q Σ_u eq(α, u) B_k(x_q)`, with `k = h 2^|α| + u` the carried cell that is aux cell `h` of
lane `u`, and `B_k` the basis element of cell `2^(d_i) + k` of the next message. -/
theorem getD_inducedAuxWeight (level : Level) (whats : List (List K))
    (queryWeights alphas : List E) {h : ℕ}
    (hh : h < (level.seedMaskAuxLen + level.padLen) / 2 ^ alphas.length)
    (hfit : level.seedMaskAuxLen + level.padLen ≤ 2 ^ level.mainVars)
    (halphas : alphas.length ≤ level.mainVars)
    (hwhats : ∀ what ∈ whats, level.mainVars < what.length) :
    (inducedAuxWeight level whats queryWeights alphas (eqKernel alphas)).getD h 0 =
      weightedSum queryWeights whats fun what ↦ ∑ u ∈ range (2 ^ alphas.length),
        (eqKernel alphas).getD u 0 *
          ofK (level.cellBasis what (2 ^ level.mainVars + (h * 2 ^ alphas.length + u))) := by
  sorry

/-! ## The mask weight -/

theorem length_maskWeight (maskLen : ℕ) (sum : E) (h : maskLen ≤ 6) :
    (maskWeight maskLen sum).length = 2 * (maskLen / 2) := by
  sorry

/-- **The mask weight**: `m` on the first half of the mask cells, `m` times `sum` on the second
half, with `m = (1, y, y²)` cut to half the mask. -/
theorem getD_maskWeight (maskLen : ℕ) (sum : E) (j : ℕ) (h : maskLen ≤ 6) :
    (maskWeight maskLen sum).getD j 0 =
      if j < maskLen / 2 then generators.getD j 0
      else if j < 2 * (maskLen / 2) then generators.getD (j - maskLen / 2) 0 * sum else 0 := by
  sorry

/-- The coordinates of a cube point sum to the parity of its index, as do the fold challenges
against the equality kernel: `Σ_u eq(α, u) Σ_b u_b = Σ_b α_b`. -/
theorem sum_eqKernel_mul_sumE_boolPoint (alphas : List E) :
    ∑ u ∈ range (2 ^ alphas.length),
      (eqKernel alphas).getD u 0 * sumE (boolPoint alphas.length u) = sumE alphas := by
  sorry

/-- **The mask weight is multilinear in the lane bits**: `sl_U(α, m)` is the combination of the
`sl_U(u, m)` of the lanes `u` with the coefficients `eq(α, u)`. -/
theorem sum_eqKernel_mul_maskWeight (maskLen : ℕ) (alphas : List E) (j : ℕ) (h : maskLen ≤ 6) :
    ∑ u ∈ range (2 ^ alphas.length), (eqKernel alphas).getD u 0 *
        (maskWeight maskLen (sumE (selectorPoint u alphas.length))).getD j 0 =
      (maskWeight maskLen (sumE alphas)).getD j 0 := by
  sorry

end LeanPcs

end
