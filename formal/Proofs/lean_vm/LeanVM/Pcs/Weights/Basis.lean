module

public import Spec.Schemes.LeanPcsVerifier
public import LeanVM.Protocol.Whir.Complete.Tables
public import LeanVM.Protocol.Whir.NovelBasis
import LeanVM.Protocol.Whir.SubspaceAt
import LeanVM.ToMathlib.Finset
import LeanVM.ToMathlib.List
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

@[expose] public section

namespace LeanPcs

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir Finset

/-! ## Sums over the queries -/

/-- `Σ_q w_q f(item_q)`: the sum over the queries of a level, query `q` with the weight
`weights[q]` and the item `items[q]`, up to the shorter list. -/
def weightedSum {α : Type} (weights : List E) (items : List α) (f : α → E) : E :=
  ((List.zip weights items).map fun pair ↦ pair.1 * f pair.2).sum

/-- A weighted sum reads `f` at the items only. -/
theorem weightedSum_congr {α : Type} (weights : List E) (items : List α) {f g : α → E}
    (h : ∀ item ∈ items, f item = g item) :
    weightedSum weights items f = weightedSum weights items g := by
  unfold weightedSum
  refine congrArg List.sum (List.map_congr_left fun pair hp ↦ ?_)
  obtain ⟨weight, item⟩ := pair
  rw [h item (List.of_mem_zip hp).2]

/-- The weighted sum of zeros is zero. -/
theorem weightedSum_zero {α : Type} (weights : List E) (items : List α) :
    weightedSum weights items (fun _ ↦ 0) = 0 := by
  unfold weightedSum
  induction List.zip weights items with
  | nil => rfl
  | cons pair l ih => rw [List.map_cons, List.sum_cons, ih, mul_zero, add_zero]

/-- A weighted sum is additive in `f`. -/
theorem weightedSum_add {α : Type} (weights : List E) (items : List α) (f g : α → E) :
    weightedSum weights items (fun item ↦ f item + g item) =
      weightedSum weights items f + weightedSum weights items g := by
  unfold weightedSum
  rw [← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left fun pair _ ↦ mul_add _ _ _)

/-- A weighted sum commutes with a product on the right. -/
theorem weightedSum_mul_right {α : Type} (weights : List E) (items : List α) (f : α → E)
    (c : E) :
    weightedSum weights items (fun item ↦ f item * c) = weightedSum weights items f * c := by
  unfold weightedSum
  rw [← List.sum_map_mul_right]
  exact congrArg List.sum (List.map_congr_left fun pair _ ↦ (mul_assoc _ _ _).symm)

/-- A weighted sum commutes with a product on the left. -/
theorem weightedSum_mul_left {α : Type} (weights : List E) (items : List α) (f : α → E)
    (c : E) :
    weightedSum weights items (fun item ↦ c * f item) = c * weightedSum weights items f := by
  unfold weightedSum
  rw [← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun pair _ ↦ mul_left_comm _ _ _)

/-- Scaling every weight scales the weighted sum. -/
theorem weightedSum_map_weights {α : Type} (c : E) (weights : List E) (items : List α)
    (f : α → E) :
    weightedSum (weights.map (c * ·)) items f = c * weightedSum weights items f := by
  unfold weightedSum
  rw [List.zip_map_left, List.map_map, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun pair _ ↦ mul_assoc _ _ _)

/-- A weighted sum commutes with a finite sum. -/
theorem weightedSum_sum {α ι : Type} (weights : List E) (items : List α) (s : Finset ι)
    (f : ι → α → E) :
    weightedSum weights items (fun item ↦ ∑ i ∈ s, f i item) =
      ∑ i ∈ s, weightedSum weights items (f i) := by
  unfold weightedSum
  induction List.zip weights items with
  | nil => simp
  | cons pair l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.map_cons, List.sum_cons, Finset.mul_sum, Finset.sum_add_distrib]

/-- A weighted sum over mapped items. -/
theorem weightedSum_map {α β : Type} (weights : List E) (items : List α) (g : α → β)
    (f : β → E) :
    weightedSum weights (items.map g) f = weightedSum weights items (f ∘ g) := by
  unfold weightedSum
  rw [List.zip_map_right, List.map_map]
  rfl

/-- The verifier's batched sum `sumE (zipWith (fun item w ↦ w * f item) items weights)` is the
weighted sum. -/
theorem sumE_zipWith_eq_weightedSum {α : Type} (weights : List E) (items : List α) (f : α → E) :
    sumE (List.zipWith (fun item weight ↦ weight * f item) items weights) =
      weightedSum weights items f := by
  rw [Complete.sumE_eq]
  unfold weightedSum
  induction items generalizing weights with
  | nil => cases weights <;> rfl
  | cons item items ih =>
    cases weights with
    | nil => rfl
    | cons weight weights =>
      rw [List.zipWith_cons_cons, List.sum_cons, ih, List.zip_cons_cons, List.map_cons,
        List.sum_cons]

/-! ## Lists as sums over their indices -/

/-- Entry `j` of a list built from a range. -/
theorem getD_map_range {α : Type} (f : ℕ → α) {n j : ℕ} (hj : j < n) (a : α) :
    ((List.range n).map f).getD j a = f j := by
  simp [hj]

/-- A list's sum is the sum of its entries over the indices. -/
theorem sum_range_getD (l : List E) : ∑ j ∈ range l.length, l.getD j 0 = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih]

/-- The sum of a `zipWith` is the sum over the indices of the shorter list. -/
theorem sum_zipWith {α β : Type} (f : α → β → E) (a : α) (b : β) (l₁ : List α) (l₂ : List β) :
    (List.zipWith f l₁ l₂).sum =
      ∑ j ∈ range (min l₁.length l₂.length), f (l₁.getD j a) (l₂.getD j b) := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons x l₁ ih =>
    cases l₂ with
    | nil => simp
    | cons y l₂ =>
      rw [List.zipWith_cons_cons, List.sum_cons, ih, List.length_cons, List.length_cons,
        Nat.succ_min_succ, Finset.sum_range_succ', add_comm]
      simp only [List.getD_cons_succ, List.getD_cons_zero]

/-- `dot` as a sum over the indices of the shorter list. -/
theorem dot_eq_sum_min (left right : List E) :
    dot left right =
      ∑ j ∈ range (min left.length right.length), left.getD j 0 * right.getD j 0 := by
  rw [dot, List.foldl_add_eq_add_sum, zero_add, sum_zipWith _ 0 0]

/-- `dot` of the weights with the values of the items is the weighted sum. -/
theorem dot_map_eq_weightedSum {α : Type} (weights : List E) (items : List α) (f : α → E) :
    dot weights (items.map f) = weightedSum weights items f := by
  unfold weightedSum
  rw [dot, List.foldl_add_eq_add_sum, zero_add]
  induction items generalizing weights with
  | nil => cases weights <;> rfl
  | cons item items ih =>
    cases weights with
    | nil => rfl
    | cons weight weights =>
      rw [List.map_cons, List.zipWith_cons_cons, List.sum_cons, ih, List.zip_cons_cons,
        List.map_cons, List.sum_cons]

/-- Entry `j` of a list scaled on the left. -/
theorem getD_map_mul_left (l : List E) (c : E) (j : ℕ) :
    (l.map (c * ·)).getD j 0 = c * l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> simp

/-- Entry `j` of a list scaled on the right. -/
theorem getD_map_mul_right (l : List E) (c : E) (j : ℕ) :
    (l.map (· * c)).getD j 0 = l.getD j 0 * c := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> simp

/-- Entry `j` of a pointwise sum of two lists, below both lengths. -/
theorem getD_zipWith_add (l₁ l₂ : List E) {j : ℕ} (h₁ : j < l₁.length) (h₂ : j < l₂.length) :
    (List.zipWith (· + ·) l₁ l₂).getD j 0 = l₁.getD j 0 + l₂.getD j 0 := by
  rw [List.getD_eq_getElem _ _ (by simp [h₁, h₂]), List.getElem_zipWith,
    List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂]

/-! ## The novel basis on a list of values -/

/-- `X_j` on the values `what[b] = What_b`: the product of `what[b]` over the bits `b` of `j`. -/
def basisAt (what : List K) (j : ℕ) : K :=
  ∏ b ∈ range what.length, if j.testBit b then what.getD b 0 else 1

/-- `X_j` reads only the values below the bit length of `j`. -/
theorem basisAt_eq_prod {what : List K} {j m : ℕ} (hj : j < 2 ^ m) (hm : m ≤ what.length) :
    basisAt what j = ∏ b ∈ range m, if j.testBit b then what.getD b 0 else 1 := by
  refine (Finset.prod_subset (Finset.range_subset_range.mpr hm) fun b _ hb ↦ ?_).symm
  have hb' : m ≤ b := not_lt.mp (Finset.mem_range.not.mp hb)
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) hb'))]
  rfl

/-- The bits of `h 2^ℓ + u`, for `u < 2^ℓ`: those of `u`, then those of `h`. -/
theorem testBit_mul_two_pow_add (h : ℕ) {ℓ u : ℕ} (hu : u < 2 ^ ℓ) (b : ℕ) :
    (h * 2 ^ ℓ + u).testBit b = if b < ℓ then u.testBit b else h.testBit (b - ℓ) := by
  rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hu]

/-- `X_(h 2^ℓ + u) = X_h(What_(ℓ + ·)) X_u` for `u < 2^ℓ`. -/
theorem basisAt_mul_two_pow_add {what : List K} {ℓ : ℕ} (h : ℕ) {u : ℕ} (hu : u < 2 ^ ℓ)
    (hℓ : ℓ ≤ what.length) :
    basisAt what (h * 2 ^ ℓ + u) = basisAt (what.drop ℓ) h * basisAt what u := by
  have hlen : what.length = ℓ + (what.drop ℓ).length := by
    rw [List.length_drop]
    omega
  rw [basisAt_eq_prod hu hℓ, mul_comm (basisAt _ h), basisAt, hlen, Finset.prod_range_add]
  congr 1
  · refine Finset.prod_congr rfl fun b hb ↦ ?_
    rw [testBit_mul_two_pow_add h hu, ite_eq_left (Finset.mem_range.mp hb)]
  · unfold basisAt
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    have hbit : (h * 2 ^ ℓ + u).testBit (ℓ + b) = h.testBit b := by
      rw [testBit_mul_two_pow_add h hu, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right ℓ b)),
        Nat.add_sub_cancel_left]
    rw [hbit, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- `X_(2^d + j) = What_d X_j` for `j < 2^d`. -/
theorem basisAt_two_pow_add {what : List K} {d j : ℕ} (hj : j < 2 ^ d) (hd : d < what.length) :
    basisAt what (2 ^ d + j) = what.getD d 0 * basisAt what j := by
  have h1 : basisAt (what.drop d) 1 = what.getD d 0 := by
    rw [basisAt_eq_prod (m := 1) (by norm_num) (by rw [List.length_drop]; omega)]
    simp [List.getD_eq_getElem?_getD]
  rw [← h1, ← basisAt_mul_two_pow_add 1 hj hd.le, one_mul]

/-- `X_j` on a longer list of values, for `j` below `2^|what|`. -/
theorem basisAt_append {what : List K} (more : List K) {j : ℕ} (hj : j < 2 ^ what.length) :
    basisAt (what ++ more) j = basisAt what j := by
  rw [basisAt_eq_prod hj (by simp), basisAt_eq_prod hj le_rfl]
  refine Finset.prod_congr rfl fun b hb ↦ ?_
  rw [List.getD_append _ _ _ _ (Finset.mem_range.mp hb)]

/-- `X_j` reads only the bits of `j` below `|what|`. -/
theorem basisAt_congr {what : List K} {j j' : ℕ}
    (h : ∀ b < what.length, j.testBit b = j'.testBit b) : basisAt what j = basisAt what j' :=
  Finset.prod_congr rfl fun b hb ↦ by rw [h b (Finset.mem_range.mp hb)]

/-- One more value multiplies `X_j` by it if `j` has its bit. -/
theorem basisAt_snoc (what : List K) (value : K) (j : ℕ) :
    basisAt (what ++ [value]) j =
      basisAt what j * if j.testBit what.length then value else 1 := by
  unfold basisAt
  rw [List.length_append, List.length_singleton, Finset.prod_range_succ]
  congr 1
  · refine Finset.prod_congr rfl fun b hb ↦ ?_
    rw [List.getD_append _ _ _ _ (Finset.mem_range.mp hb)]
  · rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    rfl

/-- `X_(2u)` and `X_(2u + 1)` with a first value: `X_u` of the other values, times the first
value for the odd index. -/
theorem basisAt_cons (value : K) (what : List K) (u : ℕ) :
    basisAt (value :: what) (2 * u) = basisAt what u ∧
      basisAt (value :: what) (2 * u + 1) = value * basisAt what u := by
  unfold basisAt
  rw [List.length_cons, Finset.prod_range_succ', Finset.prod_range_succ']
  have h0 : (2 * u).testBit 0 = false := by simp
  have h1 : (2 * u + 1).testBit 0 = true := by simp
  have hs0 : ∀ b, (2 * u).testBit (b + 1) = u.testBit b := fun b ↦ by
    rw [Nat.testBit_succ, Nat.mul_div_cancel_left u (by norm_num)]
  have hs1 : ∀ b, (2 * u + 1).testBit (b + 1) = u.testBit b := fun b ↦ by
    rw [Nat.testBit_succ, show (2 * u + 1) / 2 = u by omega]
  simp only [h0, h1, hs0, hs1, List.getD_cons_succ, List.getD_cons_zero, ite_true, mul_one,
    Bool.false_eq_true, ite_false]
  exact ⟨trivial, mul_comm _ _⟩

/-- The loop of `novelBasis`: the basis doubled by each value until it has `count` elements. -/
private def basisLoop (count : ℕ) (what : List K) : List K :=
  what.foldl (fun basis value ↦
    if count ≤ basis.length then basis else basis ++ basis.map (· * value)) [1]

private theorem basisLoop_snoc (count : ℕ) (what : List K) (value : K) :
    basisLoop count (what ++ [value]) =
      if count ≤ (basisLoop count what).length then basisLoop count what
      else basisLoop count what ++ (basisLoop count what).map (· * value) := by
  unfold basisLoop
  rw [List.foldl_append]
  rfl

/-- The loop of `novelBasis` holds the first elements of the basis: all `2^|what|`, or at least
`count`. -/
private theorem basisLoop_spec (count : ℕ) (what : List K) :
    ((basisLoop count what).length = 2 ^ what.length ∨ count ≤ (basisLoop count what).length) ∧
      (basisLoop count what).length ≤ 2 ^ what.length ∧
      ∀ j < (basisLoop count what).length, (basisLoop count what).getD j 0 = basisAt what j := by
  induction what using List.reverseRecOn with
  | nil =>
    refine ⟨Or.inl rfl, le_rfl, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := by simpa [basisLoop] using hj
    rfl
  | append_singleton what value ih =>
    obtain ⟨hlen, hle, hget⟩ := ih
    rw [basisLoop_snoc, List.length_append, List.length_singleton, pow_succ]
    by_cases hc : count ≤ (basisLoop count what).length
    · rw [ite_eq_left hc]
      refine ⟨Or.inr hc, by omega, fun j hj ↦ ?_⟩
      rw [hget j hj, basisAt_append _ (lt_of_lt_of_le hj hle)]
    · rw [ite_eq_right hc]
      have hlen' : (basisLoop count what).length = 2 ^ what.length := hlen.resolve_right hc
      rw [List.length_append, List.length_map, hlen']
      refine ⟨Or.inl (by omega), by omega, fun j hj ↦ ?_⟩
      by_cases hlt : j < 2 ^ what.length
      · rw [List.getD_append _ _ _ _ (by omega), hget j (by omega), basisAt_append _ hlt]
      · rw [List.getD_append_right _ _ _ _ (by omega), hlen',
          List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by omega), Option.map_some, Option.getD_some,
          ← List.getD_eq_getElem _ 0, hget _ (by omega),
          show j = 2 ^ what.length + (j - 2 ^ what.length) by omega,
          basisAt_two_pow_add (by omega) (by simp), Nat.add_sub_cancel_left,
          basisAt_append _ (by omega), mul_comm]
        simp

/-- `novelBasis what count` has `count` elements, or all `2^|what|`. -/
theorem length_novelBasis (what : List K) (count : ℕ) :
    (novelBasis what count).length = min count (2 ^ what.length) := by
  obtain ⟨hlen, hle, -⟩ := basisLoop_spec count what
  change ((basisLoop count what).take count).length = _
  rw [List.length_take]
  omega

/-- Element `j` of `novelBasis what count` is `X_j`. -/
theorem getD_novelBasis {what : List K} {count j : ℕ} (hj : j < count)
    (hw : j < 2 ^ what.length) : (novelBasis what count).getD j 0 = basisAt what j := by
  obtain ⟨hlen, -, hget⟩ := basisLoop_spec count what
  change ((basisLoop count what).take count).getD j 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, ← List.getD_eq_getElem?_getD]
  exact hget j (by omega)

/-- `novelEval` over the indices of the basis it reads. -/
theorem novelEval_eq_sum_min (coefficients : List E) (what : List K) :
    novelEval coefficients what =
      ∑ j ∈ range (min coefficients.length (novelBasis what coefficients.length).length),
        coefficients.getD j 0 * ofK ((novelBasis what coefficients.length).getD j 0) := by
  rw [novelEval, Complete.sumE_eq, sum_zipWith _ 0 0]

/-- `novelEval` is the sum of the coefficients times the basis. -/
theorem novelEval_eq_sum (coefficients : List E) (what : List K)
    (h : coefficients.length ≤ 2 ^ what.length) :
    novelEval coefficients what =
      ∑ j ∈ range coefficients.length, coefficients.getD j 0 * ofK (basisAt what j) := by
  rw [novelEval_eq_sum_min, length_novelBasis, min_eq_left h, min_self]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.mp hj
  rw [getD_novelBasis hj' (lt_of_lt_of_le hj' h)]

/-- `subspaceAt mu x` has the values `What_0(x), ..., What_mu(x)`. -/
theorem length_subspaceAt (mu : ℕ) (x : K) : (subspaceAt mu x).length = mu + 1 := by
  rw [subspaceAt_eq, List.length_map, List.length_range]

/-- On the values `What_b(x)` of a point, `basisAt` is the novel basis polynomial at the point. -/
theorem basisAt_subspaceAt {mu j : ℕ} (hmu : mu < 64) (hj : j < 2 ^ (mu + 1)) (x : K) :
    basisAt (subspaceAt mu x) j = novelAt j x := by
  rw [basisAt, length_subspaceAt, novelAt,
    ← Finset.prod_subset (Finset.range_subset_range.mpr (by omega : mu + 1 ≤ 64))]
  · refine Finset.prod_congr rfl fun b hb ↦ ?_
    rw [subspaceAt_eq, getD_map_range _ (Finset.mem_range.mp hb)]
  · intro b _ hb
    have hb' : mu + 1 ≤ b := not_lt.mp (Finset.mem_range.not.mp hb)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) hb'))]
    rfl

/-! ## The lane lengths -/

namespace Level

variable (level : Level)

/-- A lane is longer than its main cells. -/
theorem two_pow_mainVars_lt_laneLen : 2 ^ level.mainVars < level.laneLen := by
  unfold laneLen seedMaskAuxLen seedMaskLen seedLen
  omega

/-- A lane has at most `2^logLaneLen` cells. -/
theorem laneLen_le : level.laneLen ≤ 2 ^ level.logLaneLen := by
  rw [logLaneLen, LeanVM.log2Ceil_eq_clog]
  exact Nat.le_pow_clog (by norm_num) _

/-- The main cells take fewer than `logLaneLen` coordinates. -/
theorem mainVars_lt_logLaneLen : level.mainVars < level.logLaneLen := by
  by_contra hle
  have h := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle)
  have := level.laneLen_le
  have := level.two_pow_mainVars_lt_laneLen
  omega

/-- A leaf has `logLaneLen` values `What_b`. -/
theorem length_subspaceAtLeaf (x : ℕ) : (subspaceAtLeaf level x).length = level.logLaneLen := by
  rw [subspaceAtLeaf, length_subspaceAt]
  have := level.mainVars_lt_logLaneLen
  omega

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

/-- The coefficient index of a cell of a lane is below the lane's length. -/
theorem coefficientIndex_lt {c : ℕ} (hc : c < level.laneLen) :
    level.coefficientIndex c < level.laneLen := by
  unfold coefficientIndex
  unfold laneLen seedMaskAuxLen at hc ⊢
  generalize 2 ^ level.mainVars = main at hc ⊢
  split_ifs <;> omega

/-- The cell of a coefficient of a lane is below the lane's length. -/
theorem weightIndex_lt {j : ℕ} (hj : j < level.laneLen) : level.weightIndex j < level.laneLen := by
  unfold weightIndex
  unfold laneLen seedMaskAuxLen at hj ⊢
  generalize 2 ^ level.mainVars = main at hj ⊢
  split_ifs <;> omega

/-- The cell of the coefficient index of a cell is the cell. -/
@[simp] theorem weightIndex_coefficientIndex (c : ℕ) :
    level.weightIndex (level.coefficientIndex c) = c := by
  unfold weightIndex coefficientIndex
  generalize 2 ^ level.mainVars = main
  split_ifs <;> omega

/-- The coefficient index of the cell of a coefficient is the coefficient. -/
@[simp] theorem coefficientIndex_weightIndex (j : ℕ) :
    level.coefficientIndex (level.weightIndex j) = j := by
  unfold weightIndex coefficientIndex
  generalize 2 ^ level.mainVars = main
  split_ifs <;> omega

end Level

/-- Entry `j` of the coefficient order is cell `weightIndex j` of the lane. -/
theorem getD_toCoefficientOrder {A : Type} (level : Level) (lane : List A) (a : A) (j : ℕ)
    (hl : lane.length = level.laneLen) :
    (toCoefficientOrder level lane).getD j a = lane.getD (level.weightIndex j) a := by
  unfold Level.laneLen Level.seedMaskAuxLen at hl
  unfold toCoefficientOrder Level.weightIndex
  generalize 2 ^ level.mainVars = main at hl ⊢
  have h1 : ((lane.drop main).take level.seedMaskLen).length = level.seedMaskLen := by
    rw [List.length_take, List.length_drop]
    omega
  have h2 : (lane.take main).length = main := by
    rw [List.length_take]
    omega
  simp only [List.getD_eq_getElem?_getD]
  congr 1
  split_ifs with hj1 hj2
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hj1,
      List.getElem?_drop]
  · rw [List.append_assoc, List.getElem?_append_right (by omega),
      List.getElem?_append_left (by omega), h1, List.getElem?_take_of_lt (by omega)]
  · rw [List.getElem?_append_right (by rw [List.length_append]; omega), List.length_append, h1, h2,
      List.getElem?_drop]
    congr 1
    omega

/-- The coefficient order keeps the length of a lane. -/
theorem length_toCoefficientOrder {A : Type} (level : Level) (lane : List A)
    (hl : lane.length = level.laneLen) :
    (toCoefficientOrder level lane).length = level.laneLen := by
  unfold Level.laneLen Level.seedMaskAuxLen at hl ⊢
  unfold toCoefficientOrder
  generalize 2 ^ level.mainVars = main at hl ⊢
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

/-- **The lane polynomial at a leaf, over the cells in the weight order**:
`P_lane = Σ_c lane[c] X_(coefficientIndex c)`. -/
theorem novelEval_toCoefficientOrder (level : Level) (lane : List E) (what : List K)
    (hl : lane.length = level.laneLen) (hw : level.laneLen ≤ 2 ^ what.length) :
    novelEval (toCoefficientOrder level lane) what =
      ∑ c ∈ range level.laneLen, lane.getD c 0 * ofK (basisAt what (level.coefficientIndex c)) := by
  rw [novelEval_eq_sum _ _ (by rw [length_toCoefficientOrder level lane hl]; exact hw),
    length_toCoefficientOrder level lane hl]
  refine Finset.sum_nbij' level.weightIndex level.coefficientIndex
    (fun j hj ↦ Finset.mem_range.mpr (level.weightIndex_lt (Finset.mem_range.mp hj)))
    (fun c hc ↦ Finset.mem_range.mpr (level.coefficientIndex_lt (Finset.mem_range.mp hc)))
    (fun j _ ↦ level.coefficientIndex_weightIndex j)
    (fun c _ ↦ level.weightIndex_coefficientIndex c) fun j _ ↦ ?_
  rw [getD_toCoefficientOrder level lane 0 j hl, level.coefficientIndex_weightIndex]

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
  have hlane : ∀ u ∈ range lanes.length, (lanes.getD u []).length = level.laneLen := fun u hu ↦ by
    rw [List.getD_eq_getElem _ _ (Finset.mem_range.mp hu)]
    exact hlanes _ (List.getElem_mem _)
  have hterm : ∀ (lane : List E), lane.length = level.laneLen →
      novelEval (toCoefficientOrder level lane) what =
        ∑ j ∈ range (min level.laneLen (novelBasis what level.laneLen).length),
          lane.getD (level.weightIndex j) 0 * ofK ((novelBasis what level.laneLen).getD j 0) := by
    intro lane hl
    rw [novelEval_eq_sum_min, length_toCoefficientOrder level lane hl]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [getD_toCoefficientOrder level lane 0 j hl]
  have hright : ∑ u ∈ range lanes.length,
      eqs.getD u 0 * novelEval (toCoefficientOrder level (lanes.getD u [])) what =
      ∑ u ∈ range lanes.length,
        ∑ j ∈ range (min level.laneLen (novelBasis what level.laneLen).length),
          eqs.getD u 0 * ((lanes.getD u []).getD (level.weightIndex j) 0 *
            ofK ((novelBasis what level.laneLen).getD j 0)) :=
    Finset.sum_congr rfl fun u hu ↦ by rw [hterm _ (hlane u hu), Finset.mul_sum]
  rw [hterm F hF, hright, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hfold _ (level.weightIndex_lt (by have := Finset.mem_range.mp hj; omega)), Finset.sum_mul]
  exact Finset.sum_congr rfl fun u _ ↦ mul_assoc _ _ _

/-- `novelEval_toCoefficientOrder_fold` as the verifier computes it from an opened leaf: the dot
product of `eqs` with the values `P_(lane_u)(x)`. -/
theorem dot_novelEval_toCoefficientOrder (level : Level) (eqs : List E) (lanes : List (List E))
    (F : List E) (what : List K) (hlanes : ∀ lane ∈ lanes, lane.length = level.laneLen)
    (hF : F.length = level.laneLen) (heqs : eqs.length = lanes.length)
    (hfold : ∀ c < level.laneLen,
      F.getD c 0 = ∑ u ∈ range lanes.length, eqs.getD u 0 * (lanes.getD u []).getD c 0) :
    dot eqs (lanes.map fun lane ↦ novelEval (toCoefficientOrder level lane) what) =
      novelEval (toCoefficientOrder level F) what := by
  rw [novelEval_toCoefficientOrder_fold level eqs lanes F what hlanes hF hfold,
    Complete.dot_eq_sum _ _ (by rw [List.length_map, heqs]), heqs]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := Finset.mem_range.mp hu
  congr 1
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hu'), List.getElem_map,
    List.getD_eq_getElem _ _ hu']

end LeanPcs

end
