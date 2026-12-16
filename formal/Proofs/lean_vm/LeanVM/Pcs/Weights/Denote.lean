module

public import LeanVM.Pcs.Weights.Basis
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.Protocol.EndToEnd.Front.LayoutArith
import Common.Log2Ceil
import LeanVM.ToMathlib.Finset
import LeanVM.ToMathlib.List
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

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

@[expose] public section

namespace LeanPcs

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir Finset
open LeanVM (log2Ceil)

/-! ## The equality kernel -/

private theorem eqEval_boolPoint_eq_prod : ∀ (point : List E) (j : ℕ),
    eqEval (boolPoint point.length j) point =
      ∏ b ∈ range point.length, if j.testBit b then point.getD b 0 else 1 + point.getD b 0
  | [], j => by simp
  | r :: point, j => by
    rw [List.length_cons, Complete.boolPoint_succ, Complete.eqEval_cons,
      eqEval_boolPoint_eq_prod point (j / 2), Finset.prod_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.testBit_div_two]
    rw [mul_comm]
    congr 1
    rcases Bool.eq_false_or_eq_true (j.testBit 0) with h | h
    · simp [h, CharTwo.add_self_eq_zero]
    · simp [h]

/-- Entry `j` of the equality kernel is the product of the factors of the bits of `j`. -/
theorem getD_eqKernel_eq_prod (point : List E) {j : ℕ} (hj : j < 2 ^ point.length) :
    (eqKernel point).getD j 0 =
      ∏ b ∈ range point.length, if j.testBit b then point.getD b 0 else 1 + point.getD b 0 := by
  rw [Complete.getD_eqKernel point j hj, eqEval_boolPoint_eq_prod]

/-- The even entries of the equality kernel with a first coordinate `r`. -/
theorem getD_eqKernel_cons_two_mul (r : E) (point : List E) {j : ℕ} (hj : j < 2 ^ point.length) :
    (eqKernel (r :: point)).getD (2 * j) 0 = (1 + r) * (eqKernel point).getD j 0 := by
  rw [Complete.getD_eqKernel _ _ (by rw [List.length_cons, pow_succ]; omega), List.length_cons,
    Complete.boolPoint_two_mul, Complete.eqEval_cons, Complete.getD_eqKernel _ _ hj, add_zero]

/-- The odd entries of the equality kernel with a first coordinate `r`. -/
theorem getD_eqKernel_cons_two_mul_add_one (r : E) (point : List E) {j : ℕ}
    (hj : j < 2 ^ point.length) :
    (eqKernel (r :: point)).getD (2 * j + 1) 0 = r * (eqKernel point).getD j 0 := by
  rw [Complete.getD_eqKernel _ _ (by rw [List.length_cons, pow_succ]; omega), List.length_cons,
    Complete.boolPoint_two_mul_add_one, Complete.eqEval_cons, Complete.getD_eqKernel _ _ hj,
    CharTwo.add_self_eq_zero, zero_add]

/-- The entries of the equality kernel with a last coordinate `r`, first half. -/
theorem getD_eqKernel_snoc_left (point : List E) (r : E) {e : ℕ} (he : e < 2 ^ point.length) :
    (eqKernel (point ++ [r])).getD e 0 = (eqKernel point).getD e 0 * (1 + r) := by
  rw [eqKernel_snoc, List.getD_append _ _ _ _ (by rw [List.length_map, eqKernel_length]; exact he),
    getD_map_mul_right]

/-- The entries of the equality kernel with a last coordinate `r`, second half. -/
theorem getD_eqKernel_snoc_right (point : List E) (r : E) (e : ℕ) :
    (eqKernel (point ++ [r])).getD (2 ^ point.length + e) 0 = (eqKernel point).getD e 0 * r := by
  rw [eqKernel_snoc,
    List.getD_append_right _ _ _ _ (by rw [List.length_map, eqKernel_length]; omega),
    List.length_map, eqKernel_length, Nat.add_sub_cancel_left, getD_map_mul_right]

/-- The equality kernel of a cube point is the indicator of its index. -/
theorem getD_eqKernel_boolPoint {m u j : ℕ} (hu : u < 2 ^ m) (hj : j < 2 ^ m) :
    (eqKernel (boolPoint m u)).getD j 0 = if j = u then 1 else 0 := by
  have hlen : (boolPoint m u).length = m := Complete.length_boolPoint m u
  rw [getD_eqKernel_eq_prod _ (by rw [hlen]; exact hj), hlen]
  have hfactor : ∀ b ∈ range m,
      (if j.testBit b then (boolPoint m u).getD b 0 else 1 + (boolPoint m u).getD b 0) =
        if j.testBit b = u.testBit b then (1 : E) else 0 := by
    intro b hb
    rw [boolPoint, getD_map_range _ (Finset.mem_range.mp hb)]
    rcases Bool.eq_false_or_eq_true (j.testBit b) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (u.testBit b) with h2 | h2
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2, CharTwo.add_self_eq_zero]
    · simp [h1, h2]
  rw [Finset.prod_congr rfl hfactor, Finset.prod_ite_zero, Finset.prod_const_one]
  refine if_congr ⟨fun h ↦ Nat.eq_of_testBit_eq fun b ↦ ?_, fun h b _ ↦ by rw [h]⟩ rfl rfl
  by_cases hb : b < m
  · exact h b (Finset.mem_range.mpr hb)
  · have hpow := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hb)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hj hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hu hpow)]

/-- A sum against the equality kernel of a cube point selects one term. -/
theorem sum_eqKernel_boolPoint_mul {m u : ℕ} (hu : u < 2 ^ m) (f : ℕ → E) :
    ∑ j ∈ range (2 ^ m), (eqKernel (boolPoint m u)).getD j 0 * f j = f u := by
  have hterm : ∀ j ∈ range (2 ^ m),
      (eqKernel (boolPoint m u)).getD j 0 * f j = if j = u then f j else 0 := fun j hj ↦ by
    rw [getD_eqKernel_boolPoint hu (Finset.mem_range.mp hj), ite_mul, one_mul, zero_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hu)]

/-- The entries of the equality kernel sum to one. -/
theorem sum_getD_eqKernel (point : List E) :
    ∑ j ∈ range (2 ^ point.length), (eqKernel point).getD j 0 = 1 := by
  rw [← eqKernel_length, sum_range_getD]
  induction point using List.reverseRecOn with
  | nil => simp [eqKernel]
  | append_singleton point r ih =>
    rw [eqKernel_snoc, List.sum_append, List.sum_map_mul_right, List.sum_map_mul_right,
      List.map_id', ih, one_mul, one_mul, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-! ## The out-of-domain weights -/

/-- **The out-of-domain weight of main cell `e`** is `eq(oodPoint, e)`: the bits of `e` above
the `d` main coordinates are zero. -/
theorem eqEval_boolPoint_append_replicate (oodPoint : List E) {d e : ℕ} (he : e < 2 ^ d)
    (hd : d ≤ oodPoint.length) :
    eqEval oodPoint (boolPoint d e ++ List.replicate (oodPoint.length - d) 0) =
      (eqKernel oodPoint).getD e 0 := by
  have hzero : List.replicate (oodPoint.length - d) (0 : E) =
      boolPoint (oodPoint.length - d) 0 := by
    simp [boolPoint]
  rw [Complete.getD_eqKernel _ _ (lt_of_lt_of_le he (Nat.pow_le_pow_right (by norm_num) hd)),
    Complete.eqEval_comm, hzero, ← Complete.boolPoint_add d _ e 0 he, Nat.mul_zero, Nat.add_zero,
    Nat.add_sub_cancel' hd]

private theorem le_two_pow_log2Ceil (count : ℕ) : count ≤ 2 ^ log2Ceil count := by
  rw [LeanVM.log2Ceil_eq_clog]
  exact Nat.le_pow_clog (by norm_num) _

private theorem log2Ceil_seedMaskAuxLen_le (level : Level)
    (hfit : level.seedMaskAuxLen ≤ 2 ^ level.mainVars) :
    log2Ceil level.seedMaskAuxLen ≤ level.mainVars := by
  rw [LeanVM.log2Ceil_eq_clog]
  exact Nat.clog_le_of_le_pow hfit

/-- `carriedOodWeight` covers the carried cells before the pad. -/
theorem length_carriedOodWeight (level : Level) (oodPoint : List E) (lam : E)
    (hood : oodPoint.length = level.logLaneLen)
    (hfit : level.seedMaskAuxLen ≤ 2 ^ level.mainVars) :
    (carriedOodWeight level oodPoint lam).length = level.seedMaskAuxLen := by
  have hlow := log2Ceil_seedMaskAuxLen_le level hfit
  have hmain := level.mainVars_lt_logLaneLen
  have htake : (oodPoint.take (log2Ceil level.seedMaskAuxLen)).length =
      log2Ceil level.seedMaskAuxLen := by
    rw [List.length_take]
    omega
  change (((eqKernel (oodPoint.take (log2Ceil level.seedMaskAuxLen))).take
    level.seedMaskAuxLen).map _).length = _
  rw [List.length_map, List.length_take, eqKernel_length, htake]
  exact min_eq_left (le_two_pow_log2Ceil _)

/-- **The out-of-domain weight of carried cell `k`** before the pad is
`λ eq(oodPoint, 2^(d_i) + k)`, the weight of cell `2^(d_i) + k` of `F`. -/
theorem getD_carriedOodWeight (level : Level) (oodPoint : List E) (lam : E) {k : ℕ}
    (hk : k < level.seedMaskAuxLen) (hood : oodPoint.length = level.logLaneLen)
    (hfit : level.seedMaskAuxLen ≤ 2 ^ level.mainVars) :
    (carriedOodWeight level oodPoint lam).getD k 0 =
      lam * (eqKernel oodPoint).getD (2 ^ level.mainVars + k) 0 := by
  have hlow := log2Ceil_seedMaskAuxLen_le level hfit
  have hmain := level.mainVars_lt_logLaneLen
  have hk' : k < 2 ^ log2Ceil level.seedMaskAuxLen := lt_of_lt_of_le hk (le_two_pow_log2Ceil _)
  have htake : (oodPoint.take (log2Ceil level.seedMaskAuxLen)).length =
      log2Ceil level.seedMaskAuxLen := by
    rw [List.length_take]
    omega
  have hcell : 2 ^ level.mainVars + k < 2 ^ oodPoint.length := by
    rw [hood]
    refine lt_of_lt_of_le ?_ level.laneLen_le
    unfold Level.laneLen
    omega
  have hsplit : boolPoint level.logLaneLen (2 ^ level.mainVars + k) =
      boolPoint (log2Ceil level.seedMaskAuxLen) k ++
        boolPoint (level.logLaneLen - log2Ceil level.seedMaskAuxLen)
          (2 ^ (level.mainVars - log2Ceil level.seedMaskAuxLen)) := by
    rw [← Complete.boolPoint_add _ _ k _ hk', ← pow_add, Nat.add_sub_cancel' hlow,
      Nat.add_sub_cancel' (by omega), Nat.add_comm]
  have happend := Complete.eqEval_append (boolPoint (log2Ceil level.seedMaskAuxLen) k)
    (boolPoint (level.logLaneLen - log2Ceil level.seedMaskAuxLen)
      (2 ^ (level.mainVars - log2Ceil level.seedMaskAuxLen)))
    (oodPoint.take (log2Ceil level.seedMaskAuxLen)) (oodPoint.drop (log2Ceil level.seedMaskAuxLen))
    (by rw [Complete.length_boolPoint, htake])
  rw [List.take_append_drop] at happend
  change (((eqKernel (oodPoint.take (log2Ceil level.seedMaskAuxLen))).take
    level.seedMaskAuxLen).map (lam * eqEval (oodPoint.drop (log2Ceil level.seedMaskAuxLen))
      (selectorPoint (2 ^ (level.mainVars - log2Ceil level.seedMaskAuxLen))
        (level.logLaneLen - log2Ceil level.seedMaskAuxLen)) * ·)).getD k 0 = _
  rw [getD_map_mul_left, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk,
    ← List.getD_eq_getElem?_getD, Complete.getD_eqKernel _ _ (by rw [htake]; exact hk'), htake,
    Complete.getD_eqKernel _ _ hcell, hood, Front.selectorPoint_eq_boolPoint, hsplit, happend,
    Complete.eqEval_comm (oodPoint.drop _)]
  ring

/-! ## The weight of the queries on the main cells -/

/-- A left fold that adds `w_q f(item_q)` for each query is the weighted sum. -/
private theorem foldl_add_eq_weightedSum {α : Type} (weights : List E) (items : List α)
    (f : α → E) (F : E → E × α → E) (hF : ∀ total pair, F total pair = total + pair.1 * f pair.2) :
    (List.zip weights items).foldl F 0 = weightedSum weights items f := by
  unfold weightedSum
  rw [show F = fun total pair ↦ total + pair.1 * f pair.2 from
    funext fun total ↦ funext fun pair ↦ hF total pair, List.foldl_add_eq_add_sum_map, zero_add]

/-- One step of the loop of `inducedWeight`, at bit `b` of the start, with the coordinate and the
value `What_b`: the sums with no carry and with a carry into the next bit. -/
private def carryStep (start : ℕ) (acc : E × E) (coordinate : E) (value : K) (b : ℕ) : E × E :=
  let pNoCarry := coordinate * acc.1
  let pCarry := coordinate * acc.2
  if start.testBit b then
    ((acc.1 + pNoCarry) * ofK value, pNoCarry + acc.2 + pCarry + pCarry * ofK value)
  else
    (acc.1 + pNoCarry + (pNoCarry + acc.2 + pCarry) * ofK value, pCarry)

/-- The loop of `inducedWeight` from bit `b`. -/
private def carryFrom (start : ℕ) : List E → List K → ℕ → E × E → E × E
  | coordinate :: point, value :: what, b, acc =>
    carryFrom start point what (b + 1) (carryStep start acc coordinate value b)
  | [], _, _, acc => acc
  | _ :: _, [], _, acc => acc

private theorem foldl_zipIdx_eq_carryFrom (start : ℕ) :
    ∀ (point : List E) (what : List K) (b : ℕ) (acc : E × E),
      ((List.zip point what).zipIdx b).foldl
        (fun ((noCarry, carry) : E × E) ((coordinate, value), b) ↦
          let pNoCarry := coordinate * noCarry
          let pCarry := coordinate * carry
          if start.testBit b then
            ((noCarry + pNoCarry) * ofK value, pNoCarry + carry + pCarry + pCarry * ofK value)
          else
            (noCarry + pNoCarry + (pNoCarry + carry + pCarry) * ofK value, pCarry)) acc =
        carryFrom start point what b acc
  | [], _, _, _ => by simp [carryFrom]
  | _ :: _, [], _, _ => by simp [carryFrom]
  | coordinate :: point, value :: what, b, acc => by
    rw [List.zip_cons_cons, List.zipIdx_cons, List.foldl_cons, carryFrom,
      foldl_zipIdx_eq_carryFrom start point what (b + 1)]
    rfl

/-- **The two sums of the carry recursion** after the coordinates `ps` with the values `vs`:
over `e < 2^|ps|`, the terms `eq(ps, e) X_(s + e)` with `s` the start below `2^|ps|`, split by
whether `s + e` carries into bit `|ps|`. -/
private def carrySums (start : ℕ) (ps : List E) (vs : List K) : E × E :=
  (∑ e ∈ range (2 ^ ps.length),
      if (start % 2 ^ ps.length + e).testBit ps.length then 0
      else (eqKernel ps).getD e 0 * ofK (basisAt vs (start % 2 ^ ps.length + e)),
    ∑ e ∈ range (2 ^ ps.length),
      if (start % 2 ^ ps.length + e).testBit ps.length then
        (eqKernel ps).getD e 0 * ofK (basisAt vs (start % 2 ^ ps.length + e))
      else 0)

private theorem carrySums_nil (start : ℕ) : carrySums start [] [] = (1, 0) := by
  simp [carrySums, eqKernel, basisAt, Nat.mod_one]

/-- A step of the loop is linear in the two sums. -/
private theorem carryStep_sum (start : ℕ) (m : ℕ) (f g : ℕ → E) (coordinate : E) (value : K)
    (b : ℕ) :
    carryStep start (∑ e ∈ range m, f e, ∑ e ∈ range m, g e) coordinate value b =
      (∑ e ∈ range m, (carryStep start (f e, g e) coordinate value b).1,
        ∑ e ∈ range m, (carryStep start (f e, g e) coordinate value b).2) := by
  unfold carryStep
  rcases Bool.eq_false_or_eq_true (start.testBit b) with h | h
  · simp only [h, ite_true, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  · simp only [h, Bool.false_eq_true, ite_false, ← Finset.sum_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]

/-- Adding `m 2^j` to `x < 2^(j+1)`, for `m ≤ 2`: the bits below `j` stay, bit `j` flips for
`m = 1`, and bit `j + 1` is the carry. -/
private theorem testBit_add_mul_two_pow {j x : ℕ} (hx : x < 2 ^ (j + 1)) {m : ℕ} (hm : m ≤ 2) :
    (∀ b < j, (x + m * 2 ^ j).testBit b = x.testBit b) ∧
      (x + m * 2 ^ j).testBit j = (x.testBit j != decide (m = 1)) ∧
      (x + m * 2 ^ j).testBit (j + 1) = (decide (m = 2) || (decide (m = 1) && x.testBit j)) := by
  have hlow : x % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
  have hhigh : x / 2 ^ j < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    rw [pow_succ, mul_comm] at hx
    exact hx
  have hx' : x = 2 ^ j * (x / 2 ^ j) + x % 2 ^ j := (Nat.div_add_mod x (2 ^ j)).symm
  generalize x / 2 ^ j = high at hhigh hx'
  generalize x % 2 ^ j = low at hlow hx'
  subst hx'
  have hy : 2 ^ j * high + low + m * 2 ^ j = 2 ^ j * (high + m) + low := by ring
  rw [hy]
  refine ⟨fun b hb ↦ ?_, ?_, ?_⟩
  · rw [Nat.testBit_two_pow_mul_add _ hlow, Nat.testBit_two_pow_mul_add _ hlow, ite_eq_left hb,
      ite_eq_left hb]
  · rw [Nat.testBit_two_pow_mul_add _ hlow, Nat.testBit_two_pow_mul_add _ hlow,
      ite_eq_right (lt_irrefl j), ite_eq_right (lt_irrefl j), Nat.sub_self]
    interval_cases high <;> interval_cases m <;> decide
  · rw [Nat.testBit_two_pow_mul_add _ hlow, Nat.testBit_two_pow_mul_add _ hlow,
      ite_eq_right (Nat.not_lt.mpr (Nat.le_succ j)), ite_eq_right (lt_irrefl j), Nat.sub_self,
      Nat.add_sub_cancel_left]
    interval_cases high <;> interval_cases m <;> decide

/-- The start below `2^(j+1)` is the start below `2^j`, plus `2^j` if the start has bit `j`. -/
private theorem mod_two_pow_succ_eq (start j : ℕ) :
    start % 2 ^ (j + 1) = start % 2 ^ j + (if start.testBit j then 1 else 0) * 2 ^ j := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq, mul_comm]
  rcases Nat.mod_two_eq_zero_or_one (start / 2 ^ j) with h | h <;> simp [h]

/-- **One more coordinate is one step of the loop** on the two sums. -/
private theorem carrySums_snoc (start : ℕ) (ps : List E) (vs : List K) (h : vs.length = ps.length)
    (r : E) (v : K) :
    carrySums start (ps ++ [r]) (vs ++ [v]) =
      carryStep start (carrySums start ps vs) r v ps.length := by
  have hpow : 2 ^ (ps.length + 1) = 2 ^ ps.length + 2 ^ ps.length := by rw [pow_succ, mul_two]
  have key : ∀ e ∈ range (2 ^ ps.length),
      ((if (start % 2 ^ (ps.length + 1) + e).testBit (ps.length + 1) then 0
          else (eqKernel (ps ++ [r])).getD e 0 *
            ofK (basisAt (vs ++ [v]) (start % 2 ^ (ps.length + 1) + e))) +
        (if (start % 2 ^ (ps.length + 1) + (2 ^ ps.length + e)).testBit (ps.length + 1) then 0
          else (eqKernel (ps ++ [r])).getD (2 ^ ps.length + e) 0 *
            ofK (basisAt (vs ++ [v]) (start % 2 ^ (ps.length + 1) + (2 ^ ps.length + e)))),
        (if (start % 2 ^ (ps.length + 1) + e).testBit (ps.length + 1) then
            (eqKernel (ps ++ [r])).getD e 0 *
              ofK (basisAt (vs ++ [v]) (start % 2 ^ (ps.length + 1) + e))
          else 0) +
        (if (start % 2 ^ (ps.length + 1) + (2 ^ ps.length + e)).testBit (ps.length + 1) then
            (eqKernel (ps ++ [r])).getD (2 ^ ps.length + e) 0 *
              ofK (basisAt (vs ++ [v]) (start % 2 ^ (ps.length + 1) + (2 ^ ps.length + e)))
          else 0)) =
      carryStep start
        (if (start % 2 ^ ps.length + e).testBit ps.length then 0
          else (eqKernel ps).getD e 0 * ofK (basisAt vs (start % 2 ^ ps.length + e)),
          if (start % 2 ^ ps.length + e).testBit ps.length then
            (eqKernel ps).getD e 0 * ofK (basisAt vs (start % 2 ^ ps.length + e))
          else 0) r v ps.length := by
    intro e he
    have he' := Finset.mem_range.mp he
    have hs : start % 2 ^ ps.length < 2 ^ ps.length := Nat.mod_lt _ (by positivity)
    have hx : start % 2 ^ ps.length + e < 2 ^ (ps.length + 1) := by omega
    have hm : (if start.testBit ps.length then 1 else 0) ≤ 1 := by split <;> omega
    have h0 : start % 2 ^ (ps.length + 1) + e =
        start % 2 ^ ps.length + e + (if start.testBit ps.length then 1 else 0) * 2 ^ ps.length := by
      rw [mod_two_pow_succ_eq]
      ring
    have h1 : start % 2 ^ (ps.length + 1) + (2 ^ ps.length + e) =
        start % 2 ^ ps.length + e +
          ((if start.testBit ps.length then 1 else 0) + 1) * 2 ^ ps.length := by
      rw [mod_two_pow_succ_eq]
      ring
    obtain ⟨hlow0, hbit0, hcarry0⟩ := testBit_add_mul_two_pow hx (m := if start.testBit ps.length
      then 1 else 0) (by omega)
    obtain ⟨hlow1, hbit1, hcarry1⟩ := testBit_add_mul_two_pow hx (m := (if start.testBit ps.length
      then 1 else 0) + 1) (by omega)
    rw [← h0] at hlow0 hbit0 hcarry0
    rw [← h1] at hlow1 hbit1 hcarry1
    have hb0 : basisAt (vs ++ [v]) (start % 2 ^ (ps.length + 1) + e) =
        basisAt vs (start % 2 ^ ps.length + e) *
          if (start % 2 ^ (ps.length + 1) + e).testBit ps.length then v else 1 := by
      rw [basisAt_snoc, h, basisAt_congr fun b hb ↦ hlow0 b (h ▸ hb)]
    have hb1 : basisAt (vs ++ [v]) (start % 2 ^ (ps.length + 1) + (2 ^ ps.length + e)) =
        basisAt vs (start % 2 ^ ps.length + e) *
          if (start % 2 ^ (ps.length + 1) + (2 ^ ps.length + e)).testBit ps.length then v
          else 1 := by
      rw [basisAt_snoc, h, basisAt_congr fun b hb ↦ hlow1 b (h ▸ hb)]
    rw [hb0, hb1, getD_eqKernel_snoc_left ps r he', getD_eqKernel_snoc_right ps r e, hbit0, hbit1,
      hcarry0, hcarry1]
    generalize (eqKernel ps).getD e 0 = weight
    generalize basisAt vs (start % 2 ^ ps.length + e) = basis
    unfold carryStep
    rcases Bool.eq_false_or_eq_true (start.testBit ps.length) with hstart | hstart <;>
      rcases Bool.eq_false_or_eq_true ((start % 2 ^ ps.length + e).testBit ps.length) with
        hcarry | hcarry <;>
      refine Prod.ext ?_ ?_ <;> simp [hstart, hcarry, ofK_mul] <;> ring
  have hfst := Finset.sum_congr rfl fun e he ↦ congrArg Prod.fst (key e he)
  have hsnd := Finset.sum_congr rfl fun e he ↦ congrArg Prod.snd (key e he)
  simp only [Finset.sum_add_distrib] at hfst hsnd
  unfold carrySums
  rw [carryStep_sum, ← hfst, ← hsnd]
  simp only [List.length_append, List.length_singleton]
  rw [hpow, Finset.sum_range_add, Finset.sum_range_add]

/-- The loop of `inducedWeight` computes the two sums. -/
private theorem carryFrom_eq (start : ℕ) : ∀ (point : List E) (what : List K) (ps : List E)
    (vs : List K), vs.length = ps.length → point.length ≤ what.length →
    carryFrom start point what ps.length (carrySums start ps vs) =
      carrySums start (ps ++ point) (vs ++ what.take point.length)
  | [], what, ps, vs, _, _ => by simp [carryFrom]
  | _ :: _, [], _, _, _, hle => by simp at hle
  | r :: point, v :: what, ps, vs, h, hle => by
    have ih := carryFrom_eq start point what (ps ++ [r]) (vs ++ [v]) (by simp [h])
      (by simpa using hle)
    rw [List.length_append, List.length_singleton, carrySums_snoc start ps vs h] at ih
    rw [carryFrom, ih, List.append_assoc, List.append_assoc]
    rfl

/-- The term of one query of `inducedWeight`, from the two sums. -/
private theorem carrySums_eq_sum (start : ℕ) (point : List E) (what : List K)
    (hstart : start < 2 ^ point.length) (hwhat : point.length < what.length) :
    (carrySums start point (what.take point.length)).1 +
        (carrySums start point (what.take point.length)).2 * ofK (what.getD point.length 0) =
      ∑ e ∈ range (2 ^ point.length),
        (eqKernel point).getD e 0 * ofK (basisAt what (start + e)) := by
  unfold carrySums
  rw [Nat.mod_eq_of_lt hstart, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have he' := Finset.mem_range.mp he
  have hx : start + e < 2 ^ (point.length + 1) := by
    rw [pow_succ]
    omega
  have hbasis : basisAt what (start + e) = basisAt (what.take point.length) (start + e) *
      if (start + e).testBit point.length then what.getD point.length 0 else 1 := by
    rw [basisAt_eq_prod hx hwhat, Finset.prod_range_succ, basisAt, List.length_take,
      min_eq_left hwhat.le]
    congr 1
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (Finset.mem_range.mp hb)]
  rw [hbasis, ofK_mul]
  rcases Bool.eq_false_or_eq_true ((start + e).testBit point.length) with hbit | hbit
  · simp only [hbit, ite_true, zero_add, mul_assoc]
  · simp only [hbit, Bool.false_eq_true, ite_false, ofK_one, mul_one, zero_mul, add_zero]

/-- **`inducedWeight` is the sum written out**:
`Σ_q w_q Σ_e eq(point, e) X_(start + e)(x_q)` over `e < 2^|point|`, for `start < 2^|point|` and
leaves with a value `What_b` for each `b ≤ |point|`. -/
theorem inducedWeight_eq_sum (start : ℕ) (whats : List (List K)) (queryWeights point : List E)
    (hstart : start < 2 ^ point.length) (hwhats : ∀ what ∈ whats, point.length < what.length) :
    inducedWeight start whats queryWeights point = weightedSum queryWeights whats fun what ↦
      ∑ e ∈ range (2 ^ point.length),
        (eqKernel point).getD e 0 * ofK (basisAt what (start + e)) := by
  unfold inducedWeight
  refine (foldl_add_eq_weightedSum queryWeights whats (fun what ↦
    (carryFrom start point what 0 (1, 0)).1 +
      (carryFrom start point what 0 (1, 0)).2 * ofK (what.getD point.length 0)) _
    fun total pair ↦ ?_).trans (weightedSum_congr _ _ fun what hwhat ↦ ?_)
  · obtain ⟨weight, what⟩ := pair
    rw [← foldl_zipIdx_eq_carryFrom start point what 0 (1, 0)]
  · have h := carryFrom_eq start point what [] [] rfl (hwhats what hwhat).le
    rw [carrySums_nil, List.nil_append, List.nil_append] at h
    rw [show ([] : List E).length = 0 from rfl] at h
    rw [h, carrySums_eq_sum start point what hstart (hwhats what hwhat)]

/-- **`inducedWeight` at the cube point of main cell `e`** is `Σ_q w_q X_(start + e)(x_q)`. -/
theorem inducedWeight_boolPoint (start : ℕ) (whats : List (List K)) (queryWeights : List E)
    {d e : ℕ} (he : e < 2 ^ d) (hstart : start < 2 ^ d) (hwhats : ∀ what ∈ whats, d < what.length) :
    inducedWeight start whats queryWeights (boolPoint d e) =
      weightedSum queryWeights whats fun what ↦ ofK (basisAt what (start + e)) := by
  have hlen : (boolPoint d e).length = d := Complete.length_boolPoint d e
  rw [inducedWeight_eq_sum start whats queryWeights (boolPoint d e) (by rw [hlen]; exact hstart)
    (by rw [hlen]; exact hwhats)]
  refine weightedSum_congr _ _ fun what _ ↦ ?_
  rw [hlen]
  exact sum_eqKernel_boolPoint_mul he fun e ↦ ofK (basisAt what (start + e))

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
  have := level.two_pow_mainVars_lt_laneLen
  rw [Level.cellBasis, ite_eq_left (by omega), Level.coefficientIndex, ite_eq_left he]

/-- **The basis element of carried cell `k`** is `φ_k X_k`, with `φ_k = 1` for a seed or mask
cell, `What_(d_i)` for an aux cell and `0` for a pad cell. -/
theorem Level.cellBasis_two_pow_add (level : Level) (what : List K) {k : ℕ}
    (hk : k < 2 ^ level.mainVars) (hd : level.mainVars < what.length) :
    level.cellBasis what (2 ^ level.mainVars + k) =
      (if k < level.seedMaskLen then 1
        else if k < level.seedMaskAuxLen then what.getD level.mainVars 0 else 0) *
        basisAt what k := by
  have hlen : level.laneLen = 2 ^ level.mainVars + level.seedMaskAuxLen := rfl
  have hle : level.seedMaskLen ≤ level.seedMaskAuxLen := Nat.le_add_right _ _
  unfold Level.cellBasis Level.coefficientIndex
  rw [hlen]
  by_cases h1 : k < level.seedMaskLen
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h1,
      Nat.add_sub_cancel_left, one_mul]
  · by_cases h2 : k < level.seedMaskAuxLen
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right h1, ite_eq_left h2, basisAt_two_pow_add hk hd]
    · rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2, zero_mul]

/-- A left fold that adds a row of `n` entries for each item: entry `h` is the sum over the
items. -/
private theorem foldl_zipWith_add {α : Type} (n : ℕ) (g : α → ℕ → E) :
    ∀ (l : List α) (init : List E), init.length = n →
      (l.foldl (fun total item ↦
        List.zipWith (· + ·) total ((List.range n).map (g item))) init).length = n ∧
      ∀ h < n, (l.foldl (fun total item ↦
        List.zipWith (· + ·) total ((List.range n).map (g item))) init).getD h 0 =
          init.getD h 0 + (l.map fun item ↦ g item h).sum
  | [], init, hinit => ⟨hinit, fun h _ ↦ by simp⟩
  | item :: l, init, hinit => by
    have hlen : (List.zipWith (· + ·) init ((List.range n).map (g item))).length = n := by
      rw [List.length_zipWith, List.length_map, List.length_range, hinit, min_self]
    obtain ⟨h1, h2⟩ := foldl_zipWith_add n g l _ hlen
    refine ⟨h1, fun h hh ↦ ?_⟩
    rw [List.foldl_cons, h2 h hh, getD_zipWith_add _ _ (by omega) (by simpa using hh),
      getD_map_range _ hh, List.map_cons, List.sum_cons, add_assoc]

/-- The term of one query of `inducedAuxWeight` on aux cell `h`. -/
private def auxTerm (level : Level) (alphas eqs : List E) (query : E × List K) (h : ℕ) : E :=
  let weight := query.1
  let what := query.2
  let lanes := 2 ^ alphas.length
  let auxLen := (level.seedMaskAuxLen + level.padLen) / lanes
  let sameKind := fun k middle ↦
    (decide (k < level.seedMaskLen) == decide (middle < level.seedMaskLen)) &&
      (decide (k < level.seedMaskAuxLen) == decide (middle < level.seedMaskAuxLen))
  let top := what.getD level.mainVars 0
  let factor := fun k ↦
    if k < level.seedMaskLen then (1 : K) else if k < level.seedMaskAuxLen then top else 0
  let laneSum := (List.zip alphas what).foldl
    (fun product (alpha, value) ↦ product * (1 + alpha * ofK (1 + value))) weight
  let cellBasis := novelBasis (what.drop alphas.length) auxLen
  let laneBasis := novelBasis what lanes
  let middle := h * lanes + lanes / 2
  let corrections := (List.range lanes).filter fun u ↦ !sameKind (h * lanes + u) middle
  ofK (cellBasis.getD h 0) * (ofK (factor middle) * laneSum + sumE (corrections.map fun u ↦
    weight * eqs.getD u 0 * ofK ((factor (h * lanes + u) + factor middle) * laneBasis.getD u 0)))

private theorem inducedAuxWeight_eq_foldl (level : Level) (whats : List (List K))
    (queryWeights alphas eqs : List E) :
    inducedAuxWeight level whats queryWeights alphas eqs =
      (List.zip queryWeights whats).foldl (fun total pair ↦ List.zipWith (· + ·) total
        ((List.range ((level.seedMaskAuxLen + level.padLen) / 2 ^ alphas.length)).map
          (auxTerm level alphas eqs pair)))
        (List.replicate ((level.seedMaskAuxLen + level.padLen) / 2 ^ alphas.length) 0) := rfl

/-- `inducedAuxWeight` covers the aux cells of the next level. -/
theorem length_inducedAuxWeight (level : Level) (whats : List (List K))
    (queryWeights alphas eqs : List E) :
    (inducedAuxWeight level whats queryWeights alphas eqs).length =
      (level.seedMaskAuxLen + level.padLen) / 2 ^ alphas.length := by
  rw [inducedAuxWeight_eq_foldl]
  exact (foldl_zipWith_add _ (auxTerm level alphas eqs) _ _ (List.length_replicate ..)).1

/-- The product over the lane bits of a query is the sum over the lanes:
`w Π_b (1 + α_b (1 + What_b)) = w Σ_u eq(α, u) X_u`. -/
private theorem foldl_zip_laneSum : ∀ (alphas : List E) (what : List K) (weight : E),
    alphas.length ≤ what.length →
    (List.zip alphas what).foldl
        (fun product (alpha, value) ↦ product * (1 + alpha * ofK (1 + value))) weight =
      weight * ∑ u ∈ range (2 ^ alphas.length), (eqKernel alphas).getD u 0 * ofK (basisAt what u)
  | [], what, weight, _ => by simp [eqKernel, basisAt_eq_prod (what := what) (j := 0) (m := 0)]
  | _ :: _, [], _, h => by simp at h
  | alpha :: alphas, value :: what, weight, h => by
    rw [List.zip_cons_cons, List.foldl_cons,
      foldl_zip_laneSum alphas what _ (by simpa using h), List.length_cons, pow_succ,
      mul_comm (2 ^ alphas.length) 2, Finset.sum_range_two_mul, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu' := Finset.mem_range.mp hu
    rw [getD_eqKernel_cons_two_mul alpha alphas hu',
      getD_eqKernel_cons_two_mul_add_one alpha alphas hu', (basisAt_cons value what u).1,
      (basisAt_cons value what u).2, ofK_mul, ofK_add, ofK_one]
    ring

/-- The sum of a list filtered from a range is the sum over the range of the kept terms. -/
private theorem sum_map_filter_range (n : ℕ) (p : ℕ → Bool) (g : ℕ → E) :
    (((List.range n).filter p).map g).sum = ∑ u ∈ range n, if p u then g u else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    rcases Bool.eq_false_or_eq_true (p n) with h | h <;> simp [h]

/-- In characteristic two, the factor of the middle cell plus the correction of a cell of another
kind is the cell's own factor. -/
private theorem factor_correction (cell weight eq lane own middle : E) (same : Bool)
    (hsame : same = true → own = middle) :
    cell * (middle * (weight * (eq * lane))) +
        cell * (if !same then weight * eq * ((own + middle) * lane) else 0) =
      weight * (eq * (own * (cell * lane))) := by
  cases same
  · simp only [Bool.not_false, ite_true]
    linear_combination (cell * weight * eq * lane * middle) * Complete.two_eq_zero_E
  · rw [hsame rfl]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, mul_zero, add_zero]
    ring

/-- **The term of one query of `inducedAuxWeight`** is the sum written out. -/
private theorem auxTerm_eq (level : Level) (alphas : List E) (weight : E) (what : List K)
    {h : ℕ} (hh : h < (level.seedMaskAuxLen + level.padLen) / 2 ^ alphas.length)
    (hfit : level.seedMaskAuxLen + level.padLen ≤ 2 ^ level.mainVars)
    (halphas : alphas.length ≤ level.mainVars) (hwhat : level.mainVars < what.length) :
    auxTerm level alphas (eqKernel alphas) (weight, what) h =
      weight * ∑ u ∈ range (2 ^ alphas.length), (eqKernel alphas).getD u 0 *
        ofK (level.cellBasis what (2 ^ level.mainVars + (h * 2 ^ alphas.length + u))) := by
  have hpos : 0 < 2 ^ alphas.length := by positivity
  have hrow : (h + 1) * 2 ^ alphas.length ≤ 2 ^ level.mainVars :=
    le_trans (le_trans (Nat.mul_le_mul_right _ hh) (Nat.div_mul_le_self _ _)) hfit
  have hpow : 2 ^ level.mainVars = 2 ^ (level.mainVars - alphas.length) * 2 ^ alphas.length := by
    rw [← pow_add, Nat.sub_add_cancel halphas]
  have hcell : h < 2 ^ (what.drop alphas.length).length := by
    rw [List.length_drop]
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by norm_num)
      (Nat.sub_le_sub_right hwhat.le alphas.length))
    rw [hpow] at hrow
    exact Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_right hrow hpos)
  have hlane : ∀ u ∈ range (2 ^ alphas.length), u < 2 ^ what.length := fun u hu ↦
    lt_of_lt_of_le (Finset.mem_range.mp hu)
      (Nat.pow_le_pow_right (by norm_num) (le_trans halphas hwhat.le))
  have hk : ∀ u ∈ range (2 ^ alphas.length), h * 2 ^ alphas.length + u < 2 ^ level.mainVars :=
    fun u hu ↦ by
      have := Finset.mem_range.mp hu
      rw [Nat.add_mul, one_mul] at hrow
      omega
  unfold auxTerm
  simp only []
  rw [getD_novelBasis hh hcell, foldl_zip_laneSum alphas what weight (le_trans halphas hwhat.le),
    Complete.sumE_eq, sum_map_filter_range, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := Finset.mem_range.mp hu
  rw [getD_novelBasis hu' (hlane u hu), level.cellBasis_two_pow_add what (hk u hu) hwhat,
    basisAt_mul_two_pow_add h hu' (le_trans halphas hwhat.le)]
  simp only [ofK_mul, ofK_add]
  refine factor_correction _ _ _ _ _ _ _ fun hsame ↦ ?_
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, decide_eq_decide, decide_eq_decide] at hsame
  simp only [hsame.1, hsame.2]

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
  rw [inducedAuxWeight_eq_foldl,
    (foldl_zipWith_add _ (auxTerm level alphas (eqKernel alphas)) _ _
      (List.length_replicate ..)).2 h hh,
    show (List.replicate ((level.seedMaskAuxLen + level.padLen) / 2 ^ alphas.length) (0 : E)).getD
      h 0 = 0 by simp, zero_add]
  unfold weightedSum
  refine congrArg List.sum (List.map_congr_left fun pair hpair ↦ ?_)
  obtain ⟨weight, what⟩ := pair
  exact auxTerm_eq level alphas weight what hh hfit halphas (hwhats what (List.of_mem_zip hpair).2)

/-- **`inducedAuxWeight` at the cube point of lane `u`**: entry `h` is `Σ_q w_q B_k(x_q)` for the
carried cell `k = h 2^ℓ + u`. -/
theorem getD_inducedAuxWeight_boolPoint (level : Level) (whats : List (List K))
    (queryWeights : List E) {ℓ u h : ℕ} (hu : u < 2 ^ ℓ)
    (hh : h < (level.seedMaskAuxLen + level.padLen) / 2 ^ ℓ)
    (hfit : level.seedMaskAuxLen + level.padLen ≤ 2 ^ level.mainVars) (hℓ : ℓ ≤ level.mainVars)
    (hwhats : ∀ what ∈ whats, level.mainVars < what.length) :
    (inducedAuxWeight level whats queryWeights (boolPoint ℓ u)
        (eqKernel (boolPoint ℓ u))).getD h 0 =
      weightedSum queryWeights whats fun what ↦
        ofK (level.cellBasis what (2 ^ level.mainVars + (h * 2 ^ ℓ + u))) := by
  have hlen : (boolPoint ℓ u).length = ℓ := Complete.length_boolPoint ℓ u
  rw [getD_inducedAuxWeight level whats queryWeights (boolPoint ℓ u) (by rw [hlen]; exact hh) hfit
    (by rw [hlen]; exact hℓ) hwhats]
  refine weightedSum_congr _ _ fun what _ ↦ ?_
  rw [hlen]
  exact sum_eqKernel_boolPoint_mul hu fun u ↦
    ofK (level.cellBasis what (2 ^ level.mainVars + (h * 2 ^ ℓ + u)))

/-! ## The mask weight -/

/-- The mask weight covers an even number of mask cells. -/
theorem length_maskWeight (maskLen : ℕ) (sum : E) (h : maskLen ≤ 6) :
    (maskWeight maskLen sum).length = 2 * (maskLen / 2) := by
  have hlen : (generators.take (maskLen / 2)).length = maskLen / 2 := by
    rw [List.length_take]
    exact min_eq_left (show maskLen / 2 ≤ 3 by omega)
  rw [maskWeight, List.length_append, List.length_map, hlen]
  omega

/-- **The mask weight**: `m` on the first half of the mask cells, `m` times `sum` on the second
half, with `m = (1, y, y²)` cut to half the mask. -/
theorem getD_maskWeight (maskLen : ℕ) (sum : E) (j : ℕ) (h : maskLen ≤ 6) :
    (maskWeight maskLen sum).getD j 0 =
      if j < maskLen / 2 then generators.getD j 0
      else if j < 2 * (maskLen / 2) then generators.getD (j - maskLen / 2) 0 * sum else 0 := by
  have hlen : (generators.take (maskLen / 2)).length = maskLen / 2 := by
    rw [List.length_take]
    exact min_eq_left (show maskLen / 2 ≤ 3 by omega)
  have htake : ∀ i, (generators.take (maskLen / 2)).getD i 0 =
      if i < maskLen / 2 then generators.getD i 0 else 0 := fun i ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_take]
    split <;> simp [List.getD_eq_getElem?_getD]
  rw [maskWeight]
  by_cases h1 : j < maskLen / 2
  · rw [List.getD_append _ _ _ _ (by rw [hlen]; exact h1), htake, ite_eq_left h1, ite_eq_left h1]
  · rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, getD_map_mul_right, htake,
      ite_eq_right h1]
    by_cases h2 : j < 2 * (maskLen / 2)
    · rw [ite_eq_left (by omega), ite_eq_left h2]
    · rw [ite_eq_right (by omega), ite_eq_right h2, zero_mul]

/-- The coordinates of a cube point sum to the parity of its index, as do the fold challenges
against the equality kernel: `Σ_u eq(α, u) Σ_b u_b = Σ_b α_b`. -/
theorem sum_eqKernel_mul_sumE_boolPoint (alphas : List E) :
    ∑ u ∈ range (2 ^ alphas.length),
      (eqKernel alphas).getD u 0 * sumE (boolPoint alphas.length u) = sumE alphas := by
  induction alphas with
  | nil => simp [eqKernel, sumE]
  | cons alpha alphas ih =>
    have hsum : sumE (alpha :: alphas) = ∑ u ∈ range (2 ^ alphas.length),
        (alpha * (eqKernel alphas).getD u 0 +
          (eqKernel alphas).getD u 0 * sumE (boolPoint alphas.length u)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_getD_eqKernel, mul_one, ih,
        Complete.sumE_eq, Complete.sumE_eq, List.sum_cons]
    rw [List.length_cons, pow_succ, mul_comm (2 ^ alphas.length) 2, Finset.sum_range_two_mul, hsum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu' := Finset.mem_range.mp hu
    rw [getD_eqKernel_cons_two_mul alpha alphas hu',
      getD_eqKernel_cons_two_mul_add_one alpha alphas hu', Complete.boolPoint_two_mul,
      Complete.boolPoint_two_mul_add_one, Complete.sumE_eq, Complete.sumE_eq, Complete.sumE_eq,
      List.sum_cons, List.sum_cons]
    linear_combination (alpha * (eqKernel alphas).getD u 0 * (boolPoint alphas.length u).sum) *
      Complete.two_eq_zero_E

/-- **The mask weight is multilinear in the lane bits**: `sl_U(α, m)` is the combination of the
`sl_U(u, m)` of the lanes `u` with the coefficients `eq(α, u)`. -/
theorem sum_eqKernel_mul_maskWeight (maskLen : ℕ) (alphas : List E) (j : ℕ) (h : maskLen ≤ 6) :
    ∑ u ∈ range (2 ^ alphas.length), (eqKernel alphas).getD u 0 *
        (maskWeight maskLen (sumE (selectorPoint u alphas.length))).getD j 0 =
      (maskWeight maskLen (sumE alphas)).getD j 0 := by
  simp only [getD_maskWeight _ _ _ h, Front.selectorPoint_eq_boolPoint]
  by_cases h1 : j < maskLen / 2
  · simp only [h1, ite_true]
    rw [← Finset.sum_mul, sum_getD_eqKernel, one_mul]
  · by_cases h2 : j < 2 * (maskLen / 2)
    · simp only [h1, h2, ite_true, ite_false]
      rw [← sum_eqKernel_mul_sumE_boolPoint alphas, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    · simp only [h1, h2, ite_false, mul_zero, Finset.sum_const_zero]

end LeanPcs

end
