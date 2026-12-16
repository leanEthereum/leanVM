module

public import Spec.Schemes.LeanPcsVerifier
public import LeanVM.Protocol.Whir.Complete.Tables
public import LeanVM.Protocol.Whir.NovelBasis
import LeanVM.Protocol.Whir.SubspaceAt
import Common.Log2Ceil

/-!
# The novel basis on a list of values, and the two orders of a lane

The weights of leanPCS are sums of novel-basis elements at the opened leaves. The verifier holds
a leaf `x` as the list `what` of the values `What_b(K(x))` (`subspaceAtLeaf`), and every weight
function reads only that list. So the weight algebra is stated for any list `what`:

* `basisAt what j` is `X_j = Π_{b : j_b = 1} what[b]`, which `novelBasis what count` lists
  (`getD_novelBasis`) and `novelEval` sums (`novelEval_eq_sum`). At `what = subspaceAt mu x` it is
  the novel basis polynomial `X_j` at `x` (`basisAt_subspaceAt`).
* A lane has its cells in the weight order `[f | r | s | v]` and its polynomial has them in the
  coefficient order `[r | s | f | v]`. `Level.coefficientIndex c` is the coefficient index of cell
  `c` and `Level.weightIndex j` the cell of coefficient `j`, two inverse permutations of the
  cells (`getD_toCoefficientOrder`, `novelEval_toCoefficientOrder`).
* `weightedSum weights items f` is `Σ_q w_q f(item_q)`, the sum over the queries of a level.
-/

set_option warningAsError false -- TODO(WP-W): remove with the last `sorry`

@[expose] public section

namespace LeanPcs

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir Finset

/-! ## Sums over the queries -/

/-- `Σ_q w_q f(item_q)`: the sum over the queries of a level, query `q` with the weight
`weights[q]` and the item `items[q]`, up to the shorter list. -/
def weightedSum {α : Type} (weights : List E) (items : List α) (f : α → E) : E :=
  ((List.zip weights items).map fun pair ↦ pair.1 * f pair.2).sum

theorem weightedSum_congr {α : Type} (weights : List E) (items : List α) {f g : α → E}
    (h : ∀ item ∈ items, f item = g item) :
    weightedSum weights items f = weightedSum weights items g := by
  sorry

theorem weightedSum_zero {α : Type} (weights : List E) (items : List α) :
    weightedSum weights items (fun _ ↦ 0) = 0 := by
  sorry

theorem weightedSum_add {α : Type} (weights : List E) (items : List α) (f g : α → E) :
    weightedSum weights items (fun item ↦ f item + g item) =
      weightedSum weights items f + weightedSum weights items g := by
  sorry

theorem weightedSum_mul_right {α : Type} (weights : List E) (items : List α) (f : α → E)
    (c : E) :
    weightedSum weights items (fun item ↦ f item * c) = weightedSum weights items f * c := by
  sorry

theorem weightedSum_sum {α ι : Type} (weights : List E) (items : List α) (s : Finset ι)
    (f : ι → α → E) :
    weightedSum weights items (fun item ↦ ∑ i ∈ s, f i item) =
      ∑ i ∈ s, weightedSum weights items (f i) := by
  sorry

theorem weightedSum_map {α β : Type} (weights : List E) (items : List α) (g : α → β)
    (f : β → E) :
    weightedSum weights (items.map g) f = weightedSum weights items (f ∘ g) := by
  sorry

/-- The verifier's batched sum `sumE (zipWith (fun item w ↦ w * f item) items weights)` is the
weighted sum. -/
theorem sumE_zipWith_eq_weightedSum {α : Type} (weights : List E) (items : List α) (f : α → E) :
    sumE (List.zipWith (fun item weight ↦ weight * f item) items weights) =
      weightedSum weights items f := by
  sorry

/-! ## The novel basis on a list of values -/

/-- `X_j` on the values `what[b] = What_b`: the product of `what[b]` over the bits `b` of `j`. -/
def basisAt (what : List K) (j : ℕ) : K :=
  ∏ b ∈ range what.length, if j.testBit b then what.getD b 0 else 1

/-- `X_j` reads only the values below the bit length of `j`. -/
theorem basisAt_eq_prod {what : List K} {j m : ℕ} (hj : j < 2 ^ m) (hm : m ≤ what.length) :
    basisAt what j = ∏ b ∈ range m, if j.testBit b then what.getD b 0 else 1 := by
  sorry

/-- `X_(2^d + j) = What_d X_j` for `j < 2^d`. -/
theorem basisAt_two_pow_add {what : List K} {d j : ℕ} (hj : j < 2 ^ d) (hd : d < what.length) :
    basisAt what (2 ^ d + j) = what.getD d 0 * basisAt what j := by
  sorry

/-- `X_(h 2^ℓ + u) = X_h(What_(ℓ + ·)) X_u` for `u < 2^ℓ`. -/
theorem basisAt_mul_two_pow_add {what : List K} {ℓ : ℕ} (h : ℕ) {u : ℕ} (hu : u < 2 ^ ℓ)
    (hℓ : ℓ ≤ what.length) :
    basisAt what (h * 2 ^ ℓ + u) = basisAt (what.drop ℓ) h * basisAt what u := by
  sorry

/-- `novelBasis what count` has `count` elements, or all `2^|what|`. -/
theorem length_novelBasis (what : List K) (count : ℕ) :
    (novelBasis what count).length = min count (2 ^ what.length) := by
  sorry

/-- Element `j` of `novelBasis what count` is `X_j`. -/
theorem getD_novelBasis {what : List K} {count j : ℕ} (hj : j < count)
    (hw : j < 2 ^ what.length) : (novelBasis what count).getD j 0 = basisAt what j := by
  sorry

/-- `novelEval` is the sum of the coefficients times the basis. -/
theorem novelEval_eq_sum (coefficients : List E) (what : List K)
    (h : coefficients.length ≤ 2 ^ what.length) :
    novelEval coefficients what =
      ∑ j ∈ range coefficients.length, coefficients.getD j 0 * ofK (basisAt what j) := by
  sorry

/-- `subspaceAt mu x` has the values `What_0(x), ..., What_mu(x)`. -/
theorem length_subspaceAt (mu : ℕ) (x : K) : (subspaceAt mu x).length = mu + 1 := by
  sorry

/-- On the values `What_b(x)` of a point, `basisAt` is the novel basis polynomial at the point. -/
theorem basisAt_subspaceAt {mu j : ℕ} (hmu : mu < 64) (hj : j < 2 ^ (mu + 1)) (x : K) :
    basisAt (subspaceAt mu x) j = novelAt j x := by
  sorry

/-! ## The lane lengths -/

namespace Level

variable (level : Level)

/-- A lane is longer than its main cells. -/
theorem two_pow_mainVars_lt_laneLen : 2 ^ level.mainVars < level.laneLen := by
  unfold laneLen seedMaskAuxLen seedMaskLen seedLen
  omega

/-- A lane has at most `2^logLaneLen` cells. -/
theorem laneLen_le : level.laneLen ≤ 2 ^ level.logLaneLen := by
  sorry

/-- The main cells take fewer than `logLaneLen` coordinates. -/
theorem mainVars_lt_logLaneLen : level.mainVars < level.logLaneLen := by
  sorry

/-- A leaf has `logLaneLen` values `What_b`. -/
theorem length_subspaceAtLeaf (x : ℕ) : (subspaceAtLeaf level x).length = level.logLaneLen := by
  sorry

/-! ## The weight order and the coefficient order -/

/-- **The coefficient index of cell `c`** of a lane in the weight order `[f | r | s | v]`: its
index in the coefficient order `[r | s | f | v]`. -/
def coefficientIndex (c : ℕ) : ℕ :=
  if c < 2 ^ level.mainVars then level.seedMaskLen + c
  else if c < 2 ^ level.mainVars + level.seedMaskLen then c - 2 ^ level.mainVars
  else c

/-- **The cell of coefficient `j`**: the index in the weight order of entry `j` of the coefficient
order. -/
def weightIndex (j : ℕ) : ℕ :=
  if j < level.seedMaskLen then 2 ^ level.mainVars + j
  else if j < level.seedMaskLen + 2 ^ level.mainVars then j - level.seedMaskLen
  else j

theorem coefficientIndex_lt {c : ℕ} (hc : c < level.laneLen) :
    level.coefficientIndex c < level.laneLen := by
  unfold coefficientIndex
  unfold laneLen seedMaskAuxLen at hc ⊢
  generalize 2 ^ level.mainVars = main at hc ⊢
  split_ifs <;> omega

theorem weightIndex_lt {j : ℕ} (hj : j < level.laneLen) : level.weightIndex j < level.laneLen := by
  unfold weightIndex
  unfold laneLen seedMaskAuxLen at hj ⊢
  generalize 2 ^ level.mainVars = main at hj ⊢
  split_ifs <;> omega

@[simp] theorem weightIndex_coefficientIndex (c : ℕ) :
    level.weightIndex (level.coefficientIndex c) = c := by
  unfold weightIndex coefficientIndex
  generalize 2 ^ level.mainVars = main
  split_ifs <;> omega

@[simp] theorem coefficientIndex_weightIndex (j : ℕ) :
    level.coefficientIndex (level.weightIndex j) = j := by
  unfold weightIndex coefficientIndex
  generalize 2 ^ level.mainVars = main
  split_ifs <;> omega

end Level

/-- Entry `j` of the coefficient order is cell `weightIndex j` of the lane. -/
theorem getD_toCoefficientOrder {A : Type} (level : Level) (lane : List A) (a : A) {j : ℕ}
    (hl : lane.length = level.laneLen) (hj : j < level.laneLen) :
    (toCoefficientOrder level lane).getD j a = lane.getD (level.weightIndex j) a := by
  sorry

theorem length_toCoefficientOrder {A : Type} (level : Level) (lane : List A)
    (hl : lane.length = level.laneLen) : (toCoefficientOrder level lane).length = level.laneLen := by
  sorry

/-- **The lane polynomial at a leaf, over the cells in the weight order**:
`P_lane = Σ_c lane[c] X_(coefficientIndex c)`. -/
theorem novelEval_toCoefficientOrder (level : Level) (lane : List E) (what : List K)
    (hl : lane.length = level.laneLen) (hw : level.laneLen ≤ 2 ^ what.length) :
    novelEval (toCoefficientOrder level lane) what =
      ∑ c ∈ range level.laneLen, lane.getD c 0 * ofK (basisAt what (level.coefficientIndex c)) := by
  sorry

/-- **Folding commutes with the encoding**: if `F` is the combination of the lanes with the
coefficients `eqs`, then `P_F` at a leaf is the same combination of the `P_lane`. With
`eqs = eqKernel α`, this is `P_F(x) = Σ_u eq(α, u) P_(lane_u)(x)`. -/
theorem novelEval_toCoefficientOrder_fold (level : Level) (eqs : List E) (lanes : List (List E))
    (F : List E) (what : List K) (hlanes : ∀ lane ∈ lanes, lane.length = level.laneLen)
    (hF : F.length = level.laneLen)
    (hfold : ∀ c < level.laneLen,
      F.getD c 0 = ∑ u ∈ range lanes.length, eqs.getD u 0 * (lanes.getD u []).getD c 0) :
    novelEval (toCoefficientOrder level F) what =
      ∑ u ∈ range lanes.length,
        eqs.getD u 0 * novelEval (toCoefficientOrder level (lanes.getD u [])) what := by
  sorry

/-- `novelEval_toCoefficientOrder_fold` as the verifier computes it from an opened leaf: the dot
product of `eqs` with the values `P_(lane_u)(x)`. -/
theorem dot_novelEval_toCoefficientOrder (level : Level) (eqs : List E) (lanes : List (List E))
    (F : List E) (what : List K) (hlanes : ∀ lane ∈ lanes, lane.length = level.laneLen)
    (hF : F.length = level.laneLen) (heqs : eqs.length = lanes.length)
    (hfold : ∀ c < level.laneLen,
      F.getD c 0 = ∑ u ∈ range lanes.length, eqs.getD u 0 * (lanes.getD u []).getD c 0) :
    dot eqs (lanes.map fun lane ↦ novelEval (toCoefficientOrder level lane) what) =
      novelEval (toCoefficientOrder level F) what := by
  sorry

end LeanPcs

end
