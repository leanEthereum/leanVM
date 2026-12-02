module

public import LeanCircuitFormal.Spec.Decode
public import LeanCircuitFormal.Field
public import LeanVM.Protocol.Keccak.Multilinear
public import LeanVM.Protocol.EndToEnd.Front.LayoutArith

/-!
# Algebraic bridge for the circuit verifier

Relates `LeanCircuitFormal.Verifier`'s arithmetic (`Expr.eval`, `Structure.mleWithKernel`,
`Structure.suffixSum`, `paddingPoly`, `paddingCorrection`, `leaf`) to hypercube sums over `E` and
to the circuit relation (`Spec/Circuit.lean`).
-/

@[expose] public section

namespace LeanCircuitFormal.Protocol

open LeanCircuitFormal LeanCircuitFormal.Verifier
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Finset

/-! ## Basic list sums, `ofK`, and `ew` -/

theorem ofK_zero : ofK 0 = 0 := map_zero (algebraMap K E)
theorem ofK_one : ofK 1 = 1 := map_one (algebraMap K E)
theorem ofK_add (a b : K) : ofK (a + b) = ofK a + ofK b := map_add (algebraMap K E) a b
theorem ofK_mul (a b : K) : ofK (a * b) = ofK a * ofK b := map_mul (algebraMap K E) a b
theorem ofK_list_sum (l : List K) : ofK l.sum = (l.map ofK).sum := map_list_sum (algebraMap K E) l
theorem ofK_list_prod (l : List K) : ofK l.prod = (l.map ofK).prod := map_list_prod (algebraMap K E) l
theorem ofK_inj {a b : K} (h : ofK a = ofK b) : a = b :=
  (algebraMap K E).injective h

theorem word_lane (a : K) : word (K.lane a) = a := by
  exact BF64.toBitVec_injective rfl

theorem sumE_eq_sum (l : List E) : sumE l = l.sum := by
  suffices ∀ (acc : E) (xs : List E), xs.foldl (· + ·) acc = acc + xs.sum by
    simpa [sumE] using this 0 l
  intro acc xs
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih => simp [ih, add_assoc]

@[simp] theorem sumE_nil : sumE [] = 0 := rfl

theorem sumE_cons (a : E) (l : List E) : sumE (a :: l) = a + sumE l := by
  simp [sumE_eq_sum]

theorem sumE_append (a b : List E) : sumE (a ++ b) = sumE a + sumE b := by
  simp [sumE_eq_sum]

theorem dot_eq_sum (a b : List E) : dot a b = (List.zipWith (· * ·) a b).sum :=
  sumE_eq_sum (List.zipWith (· * ·) a b)

theorem ew_zero : ew 0 = 0 := by
  rw [ew, word_zero, ofK_zero]

theorem ew_one : ew 1 = 1 := by
  rw [ew, word_one, ofK_one]

theorem ew_xor (a b : UInt64) : ew (a ^^^ b) = ew a + ew b := by
  rw [ew, word_xor, ofK_add]; rfl

theorem ew_mul (a b : UInt64) : ew (K.lane (word a * word b)) = ew a * ew b := by
  rw [ew, word_lane, ofK_mul]; rfl

theorem list_prod_range_eq_finset {α : Type} [CommMonoid α] (f : ℕ → α) (n : ℕ) :
    ((List.range n).map f).prod = ∏ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      ih, Finset.prod_range_succ]

private theorem list_sum_range_eq_finset {α : Type} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih, Finset.sum_range_succ]

private theorem list_mul_sum {α : Type} [Semiring α] (a : α) (l : List α) :
    a * l.sum = (l.map (a * ·)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

private theorem list_prod_eq_one {α : Type} [Monoid α] : ∀ (l : List α), (∀ x ∈ l, x = 1) → l.prod = 1
  | [], _ => rfl
  | x :: xs, h => by rw [List.prod_cons, h x List.mem_cons_self, one_mul]; exact list_prod_eq_one xs fun y hy ↦ h y (List.mem_cons_of_mem _ hy)

/-! ## `Verifier.Expr` and `exprOfIr` -/

private theorem mergeTerms_cons (m : Verifier.Monomial) (c : UInt64)
    (rest : List (Verifier.Monomial × UInt64)) :
    mergeTerms ((m, c) :: rest) = match mergeTerms rest with
      | (m', c') :: xs => if m = m' then (m, c ^^^ c') :: xs else (m, c) :: (m', c') :: xs
      | [] => [(m, c)] := by
  unfold mergeTerms
  simp only [List.foldr_cons]
  cases List.foldr _ [] rest <;> rfl

private theorem mergeTerms_sum (col : ℕ → E) (ts : List (Verifier.Monomial × UInt64)) :
    ((mergeTerms ts).map fun (p : Verifier.Monomial × UInt64) ↦ p.1.eval col * ew p.2).sum =
      (ts.map fun (p : Verifier.Monomial × UInt64) ↦ p.1.eval col * ew p.2).sum := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨m, c⟩
    rw [mergeTerms_cons]
    cases hm : mergeTerms rest with
    | nil =>
      rw [hm] at ih
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ih ⊢
      rw [← ih]
    | cons hd tl =>
      rcases hd with ⟨m', c'⟩
      rw [hm] at ih
      dsimp only
      split_ifs with heq
      · subst heq
        simp only [List.map_cons, List.sum_cons, ew_xor, mul_add] at ih ⊢
        rw [← ih, add_assoc]
      · simp only [List.map_cons, List.sum_cons] at ih ⊢
        rw [← ih]

private theorem filter_nonzero_sum (col : ℕ → E) (ts : List (Verifier.Monomial × UInt64)) :
    ((ts.filter fun (t : Verifier.Monomial × UInt64) ↦ decide (t.2 ≠ 0)).map
      fun (p : Verifier.Monomial × UInt64) ↦ p.1.eval col * ew p.2).sum =
      (ts.map fun (p : Verifier.Monomial × UInt64) ↦ p.1.eval col * ew p.2).sum := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨m, c⟩
    by_cases hc : c = 0
    · subst hc
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, List.sum_cons, ew_zero, mul_zero, zero_add]
      exact ih
    · simp only [List.filter_cons, ne_eq, hc, not_false_eq_true, decide_true, ↓reduceIte,
        List.map_cons, List.sum_cons]
      rw [ih]

theorem expr_fromTerms_eval (ts : List (Verifier.Monomial × UInt64)) (col : ℕ → E) :
    (Verifier.Expr.fromTerms ts).eval col =
      (ts.map fun (p : Verifier.Monomial × UInt64) ↦ p.1.eval col * ew p.2).sum := by
  unfold Verifier.Expr.eval Verifier.Expr.fromTerms
  rw [sumE_eq_sum]
  change ((List.filter (fun (t : Verifier.Monomial × UInt64) ↦ decide (t.2 ≠ 0)) _).map
    fun (p : Verifier.Monomial × UInt64) ↦ p.1.eval col * ew p.2).sum = _
  rw [filter_nonzero_sum, mergeTerms_sum]
  exact ((List.mergeSort_perm ts _).map _).sum_eq

theorem expr_const_eval (v : UInt64) (col : ℕ → E) :
    (Verifier.Expr.const v).eval col = ew v := by
  simp [Verifier.Expr.const, expr_fromTerms_eval, Verifier.Monomial.eval]

theorem expr_col_eval (i : ℕ) (col : ℕ → E) :
    (Verifier.Expr.col i).eval col = col i := by
  simp [Verifier.Expr.col, expr_fromTerms_eval, Verifier.Monomial.eval, ew_one]

theorem expr_product_eval (a b : ℕ) (col : ℕ → E) :
    (Verifier.Expr.product a b).eval col = col a * col b := by
  simp only [Verifier.Expr.product, expr_fromTerms_eval, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, Verifier.Monomial.eval, ew_one, mul_one]
  rcases le_total a b with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h, mul_comm]

theorem expr_boolean_eval (g : ℕ) (col : ℕ → E) :
    (Verifier.Expr.boolean g).eval col = col g * col g + col g := by
  simp [Verifier.Expr.boolean, expr_fromTerms_eval, Verifier.Monomial.eval, ew_one]

theorem exprOfIr_eval (e : LeanCircuit.Ir.Expr) (row : ℕ → K) :
    (exprOfIr e).eval (fun j ↦ ofK (row j)) = ofK (exprEval e row) := by
  unfold exprOfIr exprEval
  rw [expr_fromTerms_eval, List.map_map, ofK_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ ↦ ?_
  rcases t with ⟨m, c⟩
  cases m with
  | one =>
    simp only [Function.comp_apply, Verifier.Monomial.eval, monomialEval, ew, one_mul, mul_one]
  | linear a =>
    simp only [Function.comp_apply, Verifier.Monomial.eval, monomialEval, ew, ofK_mul, mul_comm]
  | quadratic a b =>
    simp only [Function.comp_apply, Verifier.Monomial.eval, monomialEval, ew, ofK_mul]
    rcases le_total a b with h | h
    · simp only [min_eq_left h, max_eq_right h]; ring
    · simp only [min_eq_right h, max_eq_left h]; ring

/-! ## `Verifier.Structure` evaluation and multilinear extensions -/

/-- Value of a verifier separable term on row `z`, in `K`. -/
def vSeparableEval (s : Verifier.Separable) (z : ℕ) : K :=
  word s.coeff *
    (s.factors.zipIdx.map fun f ↦ if z.testBit f.2 then word f.1.2 else word f.1.1).prod

/-- Value of a verifier structure column on row `z`, in `K`. -/
def vStructureEval (s : Verifier.Structure) (z : ℕ) : K :=
  (s.terms.map fun t ↦ vSeparableEval t z).sum +
    ((s.registered.map fun vals ↦ word (vals.getD z 0)).getD 0)

theorem vStructureEval_ofIr_separable (terms : Array LeanCircuit.Ir.Separable) (z : ℕ) :
    vStructureEval ⟨terms.toList.map fun t ↦ ⟨t.coeff, t.factors.toList⟩, none⟩ z =
      structureEval (.separable terms) z := by
  simp [vStructureEval, vSeparableEval, structureEval, separableEval, List.map_map,
    Function.comp_def]

theorem vStructureEval_ofIr_registered (values : Array UInt64) (z : ℕ) :
    vStructureEval ⟨[], some values.toList⟩ z = structureEval (.registered values) z := by
  simp only [vStructureEval, List.map_nil, List.sum_nil, zero_add, Option.map_some,
    Option.getD_some, structureEval]
  congr 1
  by_cases h : z < values.size
  · simp [Array.getD, List.getD_eq_getElem?_getD, h]
  · simp [Array.getD, List.getD_eq_getElem?_getD, h]

theorem vStructureEval_constant (c : UInt64) (z : ℕ) :
    vStructureEval (Verifier.Structure.constant c) z = word c := by
  simp [Verifier.Structure.constant, vStructureEval, vSeparableEval]

theorem vStructureEval_add (s t : Verifier.Structure) (hs : s.registered = none)
    (ht : t.registered = none) (z : ℕ) :
    vStructureEval (s.add t) z = vStructureEval s z + vStructureEval t z := by
  simp [Verifier.Structure.add, vStructureEval, hs, ht]

theorem vStructureEval_vanishesFrom {s : Verifier.Structure} {n z : ℕ}
    (hv : s.vanishesFrom n = true) (hz : n ≤ z) :
    vStructureEval s z = 0 := by
  simp only [Verifier.Structure.vanishesFrom, Bool.and_eq_true, List.isEmpty_iff,
    decide_eq_true_eq] at hv
  rcases hv with ⟨ht, hlen⟩
  simp only [vStructureEval, ht, List.map_nil, List.sum_nil, zero_add]
  cases hr : s.registered with
  | none => rfl
  | some vals =>
    simp only [hr, Option.getD_some] at hlen
    have hnone : vals[z]? = none := List.getElem?_eq_none (by omega)
    simp [List.getD_eq_getElem?_getD, hnone, word_zero]

private theorem testBit_eq_of_eq_above {t z k bits : ℕ} (ht : t < 2 ^ bits) (hz : z < 2 ^ bits)
    (hzk : z.testBit k = false) (htk : t.testBit k = true)
    (habove : ∀ i, k < i → i < bits → z.testBit i = t.testBit i) : z < t := by
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with rfl | hlt
  · rw [hzk] at htk; cases htk
  · have hdiv : z / 2 ^ (k + 1) = t / 2 ^ (k + 1) := by
      apply Nat.eq_of_testBit_eq
      intro m
      rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
      by_cases hm : m + (k + 1) < bits
      · exact habove (m + (k + 1)) (by omega) hm
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) (by omega))),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide) (by omega)))]
    have hz_mod : z % 2 ^ (k + 1) < 2 ^ k := by
      have h1 : (z % 2 ^ (k + 1)).testBit k = false := by
        rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and, hzk]
      have h2 := Nat.mod_lt z (Nat.two_pow_pos (k + 1))
      have hdivk : (z % 2 ^ (k + 1)) / 2 ^ k < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← pow_succ']; exact h2
      have hbit : ((z % 2 ^ (k + 1)) / 2 ^ k) % 2 = 0 := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod] at h1
        simpa using h1
      have hq0 : (z % 2 ^ (k + 1)) / 2 ^ k = 0 := by
        generalize (z % 2 ^ (k + 1)) / 2 ^ k = q at hdivk hbit ⊢; omega
      exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos k)).mp hq0
    have ht_mod : 2 ^ k ≤ t % 2 ^ (k + 1) := by
      have h1 : (t % 2 ^ (k + 1)).testBit k = true := by
        rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and, htk]
      have hbit : ((t % 2 ^ (k + 1)) / 2 ^ k) % 2 = 1 := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod] at h1
        simpa using h1
      have hpos : 0 < (t % 2 ^ (k + 1)) / 2 ^ k := by
        generalize (t % 2 ^ (k + 1)) / 2 ^ k = q at hbit ⊢; omega
      exact (Nat.div_pos_iff.mp hpos).2
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    have hz_eq := (Nat.div_add_mod z (2 ^ (k + 1))).symm
    have ht_eq := (Nat.div_add_mod t (2 ^ (k + 1))).symm
    rw [hdiv] at hz_eq
    omega

open Classical in
theorem vStructureEval_lessThan {t bits z : ℕ} (ht : t ≤ 2 ^ bits) (hz : z < 2 ^ bits) :
    vStructureEval (Verifier.Structure.lessThan t bits) z = if z < t then 1 else 0 := by
  unfold Verifier.Structure.lessThan
  by_cases heq : t = 2 ^ bits
  · rw [ite_eq_left heq, vStructureEval_constant, word_one, ite_eq_left (heq ▸ hz)]
  · rw [ite_eq_right heq]
    have htlt : t < 2 ^ bits := lt_of_le_of_ne ht heq
    simp only [vStructureEval, Option.map_none, Option.getD_none, add_zero]
    let termVal (k : ℕ) : K :=
      if z.testBit k = false ∧ ∀ i, k < i → i < bits → z.testBit i = t.testBit i then 1 else 0
    have hterm : ∀ k ∈ (List.range bits).filter t.testBit,
        vSeparableEval ⟨1, (List.range bits).map fun i ↦
          if i < k then (1, 1) else if i = k then (1, 0) else if t.testBit i then (0, 1) else (1, 0)⟩ z =
        termVal k := by
      intro k hk
      simp only [List.mem_filter, List.mem_range] at hk
      simp only [vSeparableEval, word_one, one_mul]
      have hprod : ∀ l : List ℕ,
          (l.map fun i ↦
            if z.testBit i then
              word (if i < k then (1, 1) else if i = k then (1, 0) else if t.testBit i then (0, 1) else (1, 0)).2
            else
              word (if i < k then (1, 1) else if i = k then (1, 0) else if t.testBit i then (0, 1) else (1, 0)).1).prod =
          if ∀ i ∈ l, (i = k → z.testBit i = false) ∧ (k < i → z.testBit i = t.testBit i) then 1 else 0 := by
        intro l
        induction l with
        | nil => simp
        | cons i rest ih =>
          rw [List.map_cons, List.prod_cons, ih]
          by_cases hlti : i < k
          · simp only [hlti, ↓reduceIte, word_one, ite_self, one_mul, List.mem_cons, forall_eq_or_imp,
              show ¬ i = k by omega, show ¬ k < i by omega, IsEmpty.forall_iff, and_self, true_and]
          · by_cases heqi : i = k
            · subst heqi
              cases hzi : z.testBit i <;>
                simp [hzi, word_zero, word_one]
            · have hgti : k < i := by omega
              simp only [hlti, heqi, ↓reduceIte]
              cases hti : t.testBit i <;> cases hzi : z.testBit i <;>
                simp [hti, hzi, hgti, show ¬ i = k by omega, word_zero, word_one]
      have hzip : ((List.range bits).map fun i ↦
            if i < k then (1, 1) else if i = k then (1, 0) else if t.testBit i then (0, 1) else (1, 0)).zipIdx.map
            (fun f ↦ if z.testBit f.2 then word f.1.2 else word f.1.1) =
          (List.range bits).map fun i ↦
            if z.testBit i then
              word (if i < k then (1, 1) else if i = k then (1, 0) else if t.testBit i then (0, 1) else (1, 0)).2
            else
              word (if i < k then (1, 1) else if i = k then (1, 0) else if t.testBit i then (0, 1) else (1, 0)).1 := by
        apply List.ext_getElem (by simp)
        intro i h1 h2
        simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, zero_add]
        split_ifs <;> rfl
      rw [hzip, hprod]
      simp only [termVal]
      congr 1
      apply propext
      constructor
      · intro h
        exact ⟨(h k (List.mem_range.mpr hk.1)).1 rfl, fun i hi hib ↦ (h i (List.mem_range.mpr hib)).2 hi⟩
      · rintro ⟨h1, h2⟩ i hi
        exact ⟨fun h ↦ h ▸ h1, fun h ↦ h2 i h (List.mem_range.mp hi)⟩
    rw [List.map_map]
    have hmap : ((List.range bits).filter t.testBit).map
          ((fun x ↦ vSeparableEval x z) ∘ fun k ↦
            ({ coeff := 1, factors := (List.range bits).map fun i ↦
              if i < k then (1, 1) else if i = k then (1, 0) else if t.testBit i then (0, 1) else (1, 0) } : Verifier.Separable)) =
        ((List.range bits).filter t.testBit).map termVal :=
      List.map_congr_left fun k hk ↦ hterm k hk
    rw [hmap]
    by_cases hlt : z < t
    · rw [ite_eq_left hlt]
      let S := (Finset.range bits).filter fun j ↦ z.testBit j ≠ t.testBit j
      have hneS : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hzt : z = t := Nat.eq_of_testBit_eq fun j ↦ by
          by_cases hj : j < bits
          · by_contra hne
            have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hne⟩
            rw [hempty] at this; exact Finset.notMem_empty _ this
          · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) (by omega))),
                Nat.testBit_lt_two_pow (lt_of_lt_of_le htlt (Nat.pow_le_pow_right (by decide) (by omega)))]
        omega
      let k := S.max' hneS
      have hkS : k ∈ S := Finset.max'_mem S hneS
      have hk_lt : k < bits := Finset.mem_range.mp (Finset.mem_filter.mp hkS).1
      have hk_ne : z.testBit k ≠ t.testBit k := (Finset.mem_filter.mp hkS).2
      have hk_above : ∀ i, k < i → i < bits → z.testBit i = t.testBit i := fun i hi hib ↦ by
        by_contra hni
        exact absurd (Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hib, hni⟩)) (not_le_of_gt hi)
      have hk_bits : z.testBit k = false ∧ t.testBit k = true := by
        cases hzk : z.testBit k <;> cases htk : t.testBit k
        · exact absurd (hzk.trans htk.symm) hk_ne
        · exact ⟨rfl, rfl⟩
        · exfalso
          exact absurd (testBit_eq_of_eq_above hz htlt htk hzk fun i hi hib ↦ (hk_above i hi hib).symm)
            (not_lt_of_gt hlt)
        · exact absurd (hzk.trans htk.symm) hk_ne
      have huniq : ∀ j ∈ (List.range bits).filter t.testBit, termVal j = if j = k then 1 else 0 := by
        intro j hj
        simp only [List.mem_filter, List.mem_range] at hj
        split_ifs with heq'
        · subst heq'
          exact ite_eq_left ⟨hk_bits.1, hk_above⟩
        · simp only [termVal, ite_eq_right_iff, one_ne_zero, imp_false, not_and, not_forall]
          intro hzj
          rcases lt_or_gt_of_ne heq' with hjk | hkj
          · exact ⟨k, hjk, hk_lt, hk_ne⟩
          · exfalso
            have := hk_above j hkj hj.1
            rw [hzj, hj.2] at this
            cases this
      rw [List.map_congr_left huniq]
      have hnodup : ((List.range bits).filter t.testBit).Nodup :=
        (List.nodup_range).filter _
      have hmem : k ∈ (List.range bits).filter t.testBit :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hk_lt, hk_bits.2⟩
      clear hterm hmap huniq
      generalize ((List.range bits).filter t.testBit) = xs at hnodup hmem ⊢
      induction xs with
      | nil => cases hmem
      | cons a rest ih =>
        rw [List.nodup_cons] at hnodup
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with hka | hmr
        · subst hka
          rw [ite_eq_left rfl]
          have hzero : (rest.map fun j ↦ if j = k then (1 : K) else 0).sum = 0 := by
            have : rest.map (fun j ↦ if j = k then (1 : K) else 0) = rest.map (fun _ ↦ 0) :=
              List.map_congr_left fun j hj ↦ ite_eq_right (show j ≠ k from fun h ↦ hnodup.1 (h ▸ hj))
            rw [this]; simp
          rw [hzero, add_zero]
        · rw [ite_eq_right (show a ≠ k from fun h ↦ hnodup.1 (h ▸ hmr)), zero_add]
          exact ih hnodup.2 hmr
    · rw [ite_eq_right hlt]
      have hzero : ∀ j ∈ (List.range bits).filter t.testBit, termVal j = 0 := by
        intro j hj
        simp only [List.mem_filter, List.mem_range] at hj
        simp only [termVal, ite_eq_right_iff, one_ne_zero, imp_false]
        rintro ⟨hzj, habove⟩
        exact hlt (testBit_eq_of_eq_above htlt hz hzj hj.2 habove)
      rw [List.map_congr_left hzero]
      simp

theorem vStructureEval_paddingIndicator {rows logHeight z : ℕ}
    (hr : rows ≤ 2 ^ logHeight) (hz : z < 2 ^ logHeight) :
    vStructureEval (paddingIndicator rows logHeight) z = if rows ≤ z then 1 else 0 := by
  have hr_none : (Verifier.Structure.lessThan rows logHeight).registered = none := by
    unfold Verifier.Structure.lessThan; split_ifs <;> rfl
  rw [paddingIndicator, vStructureEval_add _ _ rfl hr_none, vStructureEval_constant, word_one,
    vStructureEval_lessThan hr hz]
  by_cases h : rows ≤ z
  · rw [ite_eq_left h, ite_eq_right (by omega), add_zero]
  · rw [ite_eq_right h, ite_eq_left (by omega), CharTwo.add_self_eq_zero]

/-! ## Pointwise products of separable terms -/

theorem vSeparableEval_times (s t : Verifier.Separable) (z : ℕ) :
    vSeparableEval (s.times t) z = vSeparableEval s z * vSeparableEval t z := by
  unfold Verifier.Separable.times vSeparableEval
  rw [word_lane]
  have hprod : ∀ (u : Verifier.Separable) (N : ℕ), u.factors.length ≤ N →
      (u.factors.zipIdx.map fun f ↦ if z.testBit f.2 then word f.1.2 else word f.1.1).prod =
        ∏ k ∈ Finset.range N,
          if z.testBit k then word (u.factors.getD k (1, 1)).2 else word (u.factors.getD k (1, 1)).1 := by
    intro u N hN
    rw [← list_prod_range_eq_finset]
    have h1 : (u.factors.zipIdx.map fun f ↦ if z.testBit f.2 then word f.1.2 else word f.1.1) =
        (List.range u.factors.length).map fun k ↦
          if z.testBit k then word (u.factors.getD k (1, 1)).2 else word (u.factors.getD k (1, 1)).1 := by
      apply List.ext_getElem (by simp)
      intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, zero_add,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk2), Option.getD_some]
    rw [h1]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [List.range_add, List.map_append, List.prod_append, List.map_map]
    have htail : ((List.range d).map fun x ↦
        if z.testBit (u.factors.length + x) then word (u.factors.getD (u.factors.length + x) (1, 1)).2
        else word (u.factors.getD (u.factors.length + x) (1, 1)).1).prod = 1 := by
      refine list_prod_eq_one _ fun y hy ↦ ?_
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
      have hnone : u.factors[u.factors.length + x]? = none := List.getElem?_eq_none (by omega)
      simp only [List.getD_eq_getElem?_getD, hnone, Option.getD_none, word_one, ite_self]
    simp only [Function.comp_def]
    rw [htail, mul_one]
  set N := max s.factors.length t.factors.length
  rw [hprod s N (le_max_left _ _), hprod t N (le_max_right _ _)]
  have hlhs : ((((List.range N).map fun k ↦
        (K.lane (word (s.factors.getD k (1, 1)).1 * word (t.factors.getD k (1, 1)).1),
         K.lane (word (s.factors.getD k (1, 1)).2 * word (t.factors.getD k (1, 1)).2))).zipIdx).map
        fun f ↦ if z.testBit f.2 then word f.1.2 else word f.1.1).prod =
      ∏ k ∈ Finset.range N,
        ((if z.testBit k then word (s.factors.getD k (1, 1)).2 else word (s.factors.getD k (1, 1)).1) *
         (if z.testBit k then word (t.factors.getD k (1, 1)).2 else word (t.factors.getD k (1, 1)).1)) := by
    rw [← list_prod_range_eq_finset]
    congr 1
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, zero_add]
    split_ifs <;> exact word_lane _
  rw [hlhs, Finset.prod_mul_distrib]
  ring

theorem vStructureEval_times (s t : Verifier.Structure) (hs : s.registered = none)
    (ht : t.registered = none) (z : ℕ) :
    vStructureEval (s.times t) z = vStructureEval s z * vStructureEval t z := by
  rcases s with ⟨sterms, sreg⟩
  simp only at hs; subst hs
  simp only [Verifier.Structure.times, vStructureEval, ht, Option.map_none, Option.getD_none,
    add_zero]
  induction sterms with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      add_mul, ih]
    congr 1
    rw [List.map_map, list_mul_sum, List.map_map]
    apply congrArg List.sum
    refine List.map_congr_left fun b _ ↦ ?_
    exact vSeparableEval_times a b z

/-! ## `eqAt` and `Separable.mle` / `Structure.mleWithKernel` -/

theorem eqAt_prod (point : List E) (z : ℕ) :
    eqAt point z = ∏ k ∈ Finset.range point.length,
      if z.testBit k then point.getD k 0 else 1 + point.getD k 0 := by
  induction point generalizing z with
  | nil => simp
  | cons r rs ih =>
    rw [eqAt_cons, ih (z / 2), List.length_cons, Finset.prod_range_succ']
    have hbit0 : (z % 2 = 1) ↔ z.testBit 0 = true := by
      simp [Nat.testBit_zero]
    rw [mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp [Nat.testBit_succ]
    · simp only [List.getD_cons_zero]
      by_cases h : z % 2 = 1
      · rw [ite_eq_left h, ite_eq_left (hbit0.mp h)]
      · rw [ite_eq_right h, ite_eq_right (by intro h'; exact h (hbit0.mpr h'))]

theorem foldl_prod_eq_prod {α : Type} (f : α → E) (acc : E) (l : List α) :
    l.foldl (fun a x ↦ a * f x) acc = acc * (l.map f).prod := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => simp [ih, mul_assoc]

theorem prod_range_add_eq_sum_cube : ∀ (n : ℕ) (w0 w1 : ℕ → E),
    ∏ k ∈ Finset.range n, (w0 k + w1 k) =
      ∑ z ∈ Finset.range (2 ^ n), ∏ k ∈ Finset.range n, if z.testBit k then w1 k else w0 k
  | 0, _, _ => by simp
  | n + 1, w0, w1 => by
    rw [Finset.prod_range_succ, prod_range_add_eq_sum_cube n w0 w1,
      pow_succ, mul_comm (2 ^ n) 2, two_mul, Finset.sum_range_add, mul_add, Finset.sum_mul,
      Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hz' := Finset.mem_range.mp hz
      rw [Finset.prod_range_succ, Nat.testBit_lt_two_pow hz', ite_eq_right (by decide)]
    · refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hz' := Finset.mem_range.mp hz
      rw [Finset.prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hz',
        Bool.not_false, ite_eq_left rfl]
      congr 1
      exact Finset.prod_congr rfl fun k hk ↦ by
        rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.mp hk)]

private theorem ofK_separable_factors (s : Verifier.Separable) (n z : ℕ)
    (hbits : s.factors.length ≤ n) :
    ofK (s.factors.zipIdx.map fun f ↦ if z.testBit f.2 then word f.1.2 else word f.1.1).prod =
      ∏ k ∈ Finset.range n,
        if z.testBit k then ew (s.factors.getD k (1, 1)).2 else ew (s.factors.getD k (1, 1)).1 := by
  rw [ofK_list_prod, List.map_map, ← list_prod_range_eq_finset]
  have h1 : (s.factors.zipIdx.map (ofK ∘ fun f ↦ if z.testBit f.2 then word f.1.2 else word f.1.1)) =
      (List.range s.factors.length).map fun k ↦
        if z.testBit k then ew (s.factors.getD k (1, 1)).2 else ew (s.factors.getD k (1, 1)).1 := by
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    simp only [List.getElem_map, Function.comp_apply, List.getElem_zipIdx, List.getElem_range,
      zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk2),
      Option.getD_some]
    split_ifs <;> rfl
  rw [h1]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hbits
  rw [List.range_add, List.map_append, List.prod_append, List.map_map]
  have htail : ((List.range d).map fun x ↦
      if z.testBit (s.factors.length + x) then ew (s.factors.getD (s.factors.length + x) (1, 1)).2
      else ew (s.factors.getD (s.factors.length + x) (1, 1)).1).prod = 1 := by
    refine list_prod_eq_one _ fun y hy ↦ ?_
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
    have hnone : s.factors[s.factors.length + x]? = none := List.getElem?_eq_none (by omega)
    simp only [List.getD_eq_getElem?_getD, hnone, Option.getD_none, ew_one, ite_self]
  simp only [Function.comp_def]
  rw [htail, mul_one]

theorem separable_mle_eq (s : Verifier.Separable) (point : List E)
    (hbits : s.factors.length ≤ point.length) :
    s.mle point = ∑ z ∈ Finset.range (2 ^ point.length), eqAt point z * ofK (vSeparableEval s z) := by
  unfold Verifier.Separable.mle Verifier.Separable.eqWeighted
  rw [foldl_prod_eq_prod (f := fun p : E × E ↦ p.1 + p.2)]
  have hmap : ((point.zipIdx.map fun (r, k) ↦
        ((1 + r) * ew (s.factors.getD k (1, 1)).1, r * ew (s.factors.getD k (1, 1)).2)).map
        fun p ↦ p.1 + p.2).prod =
      ∏ k ∈ Finset.range point.length,
        ((1 + point.getD k 0) * ew (s.factors.getD k (1, 1)).1 +
         point.getD k 0 * ew (s.factors.getD k (1, 1)).2) := by
    rw [← list_prod_range_eq_finset]
    congr 1
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, zero_add,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk2), Option.getD_some]
  rw [hmap, prod_range_add_eq_sum_cube, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [eqAt_prod]
  unfold vSeparableEval
  rw [ofK_mul, ← ew, ← mul_assoc, mul_comm (∏ k ∈ Finset.range point.length, _), mul_assoc,
    ofK_separable_factors s point.length z hbits, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  split_ifs <;> rfl

theorem registeredMle_eq (values : List UInt64) (point : List E)
    (hlen : values.length ≤ 2 ^ point.length) :
    registeredMle values (eqKernel point) =
      ∑ z ∈ Finset.range (2 ^ point.length), eqAt point z * ew (values.getD z 0) := by
  unfold registeredMle
  rw [sumE_eq_sum]
  have hklen : (eqKernel point).length = 2 ^ point.length := eqKernel_length point
  have hzip : List.zipWith (fun v e ↦ e * ew v) values (eqKernel point) =
      (List.range values.length).map fun z ↦ eqAt point z * ew (values.getD z 0) := by
    apply List.ext_getElem
    · rw [List.length_zipWith, hklen, min_eq_left hlen, List.length_map, List.length_range]
    intro z hz1 hz2
    simp only [List.length_map, List.length_range] at hz2
    rw [List.getElem_zipWith, List.getElem_map, List.getElem_range]
    have hk : (eqKernel point)[z]'(by omega) = eqAt point z := by
      have := eqKernel_getD point z
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        ite_eq_left (by omega)] at this
      exact this
    rw [hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz2, Option.getD_some]
  rw [hzip, list_sum_range_eq_finset]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlen
  rw [hd, Finset.sum_range_add]
  have htail : ∑ x ∈ Finset.range d, eqAt point (values.length + x) * ew (values.getD (values.length + x) 0) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hnone : values[values.length + x]? = none := List.getElem?_eq_none (by omega)
    simp only [List.getD_eq_getElem?_getD, hnone, Option.getD_none, ew_zero, mul_zero]
  rw [htail, add_zero]

theorem structure_mleWithKernel_eq {t : Verifier.Table} {c : ℕ} {s : Verifier.Structure}
    (hok : t.structureOk c s = true) (hrows : t.rows ≤ 2 ^ t.logHeight)
    (hcol : t.columns[c]? = some (.structure s))
    (point : List E) (hp : point.length = t.logHeight) :
    s.mleWithKernel point (if t.hasRegistered then eqKernel point else []) =
      ∑ z ∈ Finset.range (2 ^ t.logHeight), eqAt point z * ofK (vStructureEval s z) := by
  simp only [Verifier.Table.structureOk, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, Verifier.Structure.bits, max_le_iff] at hok
  obtain ⟨⟨⟨⟨hterms_le, _⟩, _⟩, hreg_rows⟩, _⟩ := hok
  have hfold_le : ∀ (ls : List ℕ) (init : ℕ), init ≤ ls.foldl max init := by
    intro ls
    induction ls with
    | nil => intro init; exact le_rfl
    | cons a xs ih => intro init; exact le_trans (le_max_left _ _) (ih _)
  have hmem_le : ∀ (ls : List ℕ) (init a : ℕ), a ∈ ls → a ≤ ls.foldl max init := by
    intro ls
    induction ls with
    | nil => intro _ _ h; cases h
    | cons x xs ih =>
      intro init a ha
      rcases List.mem_cons.mp ha with rfl | hxs
      · exact le_trans (le_max_right _ _) (hfold_le xs _)
      · exact ih _ _ hxs
  unfold Verifier.Structure.mleWithKernel
  rw [sumE_eq_sum]
  have hts : (s.terms.map (·.mle point)).sum =
      ∑ z ∈ Finset.range (2 ^ t.logHeight),
        eqAt point z * ofK (s.terms.map fun u ↦ vSeparableEval u z).sum := by
    have hmap : s.terms.map (·.mle point) =
        s.terms.map fun u ↦ ∑ z ∈ Finset.range (2 ^ t.logHeight), eqAt point z * ofK (vSeparableEval u z) := by
      refine List.map_congr_left fun u hu ↦ ?_
      have hule : u.factors.length ≤ point.length := by
        rw [hp]
        exact le_trans (hmem_le _ 0 _ (List.mem_map_of_mem (f := fun x : Verifier.Separable ↦ x.factors.length) hu))
          hterms_le
      rw [separable_mle_eq u point hule, hp]
    rw [hmap]
    clear hmap hterms_le hreg_rows
    induction s.terms with
    | nil => simp
    | cons u rest ih =>
      simp only [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [ofK_add, mul_add]
  rw [hts]
  cases hr : s.registered with
  | none =>
    simp [vStructureEval, hr]
  | some vals =>
    have hhas : t.hasRegistered = true := by
      unfold Verifier.Table.hasRegistered
      rw [List.any_eq_true]
      exact ⟨.structure s, List.mem_of_getElem? hcol, by simp [hr]⟩
    simp only [hhas, ↓reduceIte, Option.map_some, Option.getD_some]
    rw [hr, Option.getD_some] at hreg_rows
    rw [registeredMle_eq vals point (by rw [hp]; omega), hp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [vStructureEval, hr, Option.map_some, Option.getD_some, ofK_add, ew, mul_add]

/-! ## `productSuffixSum`, `Structure.suffixSum`, and `paddingCorrection` -/

private theorem mod_two_pow_succ_eq (n m : ℕ) :
    n % 2 ^ (m + 1) = (if n.testBit m then 2 ^ m else 0) + n % 2 ^ m := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases hbit : n.testBit m = true
  · rw [ite_eq_left hbit]
    by_cases hjm : j < m
    · rw [Nat.testBit_two_pow_add_gt hjm, Nat.testBit_mod_two_pow,
        decide_eq_true (by omega), decide_eq_true hjm, Bool.true_and]
    · by_cases hjeq : j = m
      · subst hjeq
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (Nat.mod_lt n (Nat.two_pow_pos _)),
          decide_eq_true (by omega), Bool.true_and, hbit]
        rfl
      · have hjgt : m + 1 ≤ j := by omega
        rw [decide_eq_false (by omega), Bool.false_and]
        have hlt : 2 ^ m + n % 2 ^ m < 2 ^ (m + 1) := by
          have := Nat.mod_lt n (Nat.two_pow_pos m); rw [pow_succ, mul_comm]; omega
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hjgt))]
  · rw [ite_eq_right hbit, zero_add, Nat.testBit_mod_two_pow]
    by_cases hjm : j < m
    · rw [decide_eq_true (by omega), decide_eq_true hjm]
    · by_cases hjeq : j = m
      · subst hjeq
        rw [decide_eq_true (by omega), decide_eq_false (by omega), Bool.true_and, Bool.false_and]
        cases h : n.testBit j
        · rfl
        · exact absurd h hbit
      · rw [decide_eq_false (by omega), decide_eq_false (by omega)]

theorem productSuffixSum_eq (w : List (E × E)) (hw : w.length < 64) (n : ℕ) :
    productSuffixSum w n =
      ∑ z ∈ (Finset.range (2 ^ w.length)).filter (n ≤ ·),
        ∏ k ∈ Finset.range w.length,
          if z.testBit k then (w.getD k default).2 else (w.getD k default).1 := by
  unfold productSuffixSum
  split_ifs with hge
  · symm
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hz
    omega
  · have hn : n < 2 ^ w.length := by omega
    suffices hinv : ∀ (m : ℕ), m ≤ w.length →
        ((w.take m).zipIdx.foldl (fun (suffix, all) ((w0, w1), k) ↦
          (if n.testBit k then w1 * suffix else w1 * all + w0 * suffix, all * (w0 + w1)))
          ((1 : E), (1 : E))) =
        (∑ z ∈ (Finset.range (2 ^ m)).filter (n % 2 ^ m ≤ ·),
            ∏ k ∈ Finset.range m, if z.testBit k then (w.getD k default).2 else (w.getD k default).1,
         ∑ z ∈ Finset.range (2 ^ m),
            ∏ k ∈ Finset.range m, if z.testBit k then (w.getD k default).2 else (w.getD k default).1) by
      have h := congrArg Prod.fst (hinv w.length le_rfl)
      rw [List.take_length, Nat.mod_eq_of_lt hn] at h
      exact h
    intro m hm
    induction m with
    | zero =>
      simp only [List.take_zero, List.zipIdx_nil, List.foldl_nil, pow_zero, Nat.mod_one,
        Nat.zero_le, Finset.filter_true, Finset.range_one, Finset.sum_singleton,
        Finset.range_zero, Finset.prod_empty]
    | succ m ih =>
      have htake : (w.take (m + 1)).zipIdx = (w.take m).zipIdx ++ [(w.getD m default, m)] := by
        have hlt : m < w.length := by omega
        rw [List.take_succ_eq_append_getElem hlt, List.zipIdx_append, List.length_take_of_le (by omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      rw [htake, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
      set p := w.getD m default
      set suf := ∑ z ∈ (Finset.range (2 ^ m)).filter (n % 2 ^ m ≤ ·),
        ∏ k ∈ Finset.range m, if z.testBit k then (w.getD k default).2 else (w.getD k default).1
      set all := ∑ z ∈ Finset.range (2 ^ m),
        ∏ k ∈ Finset.range m, if z.testBit k then (w.getD k default).2 else (w.getD k default).1
      have hall' : all * (p.1 + p.2) =
          ∑ z ∈ Finset.range (2 ^ (m + 1)),
            ∏ k ∈ Finset.range (m + 1), if z.testBit k then (w.getD k default).2 else (w.getD k default).1 := by
        rw [pow_succ, mul_comm (2 ^ m) 2, two_mul, Finset.sum_range_add, mul_add, Finset.sum_mul,
          Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun z hz ↦ ?_
          have hz' := Finset.mem_range.mp hz
          rw [Finset.prod_range_succ, Nat.testBit_lt_two_pow hz', ite_eq_right (by decide)]
        · refine Finset.sum_congr rfl fun z hz ↦ ?_
          have hz' := Finset.mem_range.mp hz
          rw [Finset.prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hz',
            Bool.not_false, ite_eq_left rfl]
          congr 1
          exact Finset.prod_congr rfl fun k hk ↦ by
            rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.mp hk)]
      have hsplit_filter : ∀ (t : ℕ) (f : ℕ → E),
          ∑ z ∈ (Finset.range (2 ^ (m + 1))).filter (t ≤ ·), f z =
            (∑ z ∈ (Finset.range (2 ^ m)).filter (t ≤ ·), f z) +
            (∑ z ∈ (Finset.range (2 ^ m)).filter (fun z ↦ t ≤ 2 ^ m + z), f (2 ^ m + z)) := by
        intro t f
        rw [Finset.sum_filter, pow_succ, mul_comm (2 ^ m) 2, two_mul, Finset.sum_range_add,
          Finset.sum_filter, Finset.sum_filter]
      refine Prod.ext ?_ hall'
      dsimp only
      rw [hsplit_filter, mod_two_pow_succ_eq]
      cases hbit : n.testBit m
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        have hhi_all : (Finset.range (2 ^ m)).filter (fun z ↦ n % 2 ^ m ≤ 2 ^ m + z) = Finset.range (2 ^ m) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
          intro _; have := Nat.mod_lt n (Nat.two_pow_pos m); omega
        rw [hhi_all, add_comm (p.2 * all)]
        apply congrArg₂ (· + ·)
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          have hz' := Finset.mem_range.mp (Finset.mem_filter.mp hz).1
          rw [Finset.prod_range_succ, Nat.testBit_lt_two_pow hz', ite_eq_right (by decide), mul_comm]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          have hz' := Finset.mem_range.mp hz
          rw [Finset.prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hz',
            Bool.not_false, ite_eq_left rfl, mul_comm]
          congr 1
          exact Finset.prod_congr rfl fun k hk ↦ by
            rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.mp hk)]
      · simp only [↓reduceIte]
        have hlo_empty : (Finset.range (2 ^ m)).filter (fun z ↦ 2 ^ m + n % 2 ^ m ≤ z) = ∅ := by
          ext z; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
          omega
        have hhi_eq : (Finset.range (2 ^ m)).filter (fun z ↦ 2 ^ m + n % 2 ^ m ≤ 2 ^ m + z) =
            (Finset.range (2 ^ m)).filter (n % 2 ^ m ≤ ·) := by
          ext z; simp only [Finset.mem_filter, Nat.add_le_add_iff_left]
        rw [hlo_empty, Finset.sum_empty, zero_add, hhi_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hz' := Finset.mem_range.mp (Finset.mem_filter.mp hz).1
        rw [Finset.prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hz',
          Bool.not_false, ite_eq_left rfl, mul_comm]
        congr 1
        exact Finset.prod_congr rfl fun k hk ↦ by
          rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.mp hk)]

theorem separable_suffixSum_eq (s : Verifier.Separable) (point : List E)
    (hp64 : point.length < 64) (hbits : s.factors.length ≤ point.length) (n : ℕ) :
    ew s.coeff * productSuffixSum (s.eqWeighted point) n =
      ∑ z ∈ (Finset.range (2 ^ point.length)).filter (n ≤ ·), eqAt point z * ofK (vSeparableEval s z) := by
  have hlen : (s.eqWeighted point).length = point.length := by simp [Verifier.Separable.eqWeighted]
  rw [productSuffixSum_eq _ (by omega), hlen, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [eqAt_prod]
  unfold vSeparableEval
  rw [ofK_mul, ← ew, ← mul_assoc, mul_comm (∏ k ∈ Finset.range point.length, _), mul_assoc,
    ofK_separable_factors s point.length z hbits, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_range.mp hk
  have hget : (s.eqWeighted point).getD k default =
      ((1 + point.getD k 0) * ew (s.factors.getD k (1, 1)).1,
       point.getD k 0 * ew (s.factors.getD k (1, 1)).2) := by
    simp [Verifier.Separable.eqWeighted, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
  rw [hget]
  split_ifs <;> rfl

theorem structure_suffixSum_eq (s : Verifier.Structure) (point : List E) (n : ℕ)
    (hp64 : point.length < 64)
    (hbits : ∀ u ∈ s.terms, u.factors.length ≤ point.length)
    (hreg : s.registered = none) :
    s.suffixSum point n =
      ∑ z ∈ (Finset.range (2 ^ point.length)).filter (n ≤ ·), eqAt point z * ofK (vStructureEval s z) := by
  unfold Verifier.Structure.suffixSum
  simp only [hreg, zero_add, sumE_eq_sum]
  have hmap : (s.terms.map fun u ↦ ew u.coeff * productSuffixSum (u.eqWeighted point) n) =
      s.terms.map fun u ↦
        ∑ z ∈ (Finset.range (2 ^ point.length)).filter (n ≤ ·), eqAt point z * ofK (vSeparableEval u z) :=
    List.map_congr_left fun u hu ↦ separable_suffixSum_eq u point hp64 (hbits u hu) n
  rw [hmap]
  simp only [vStructureEval, hreg, Option.map_none, Option.getD_none, add_zero]
  clear hmap hbits hreg
  induction s.terms with
  | nil => simp
  | cons u rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [ofK_add, mul_add]

/-! ## `paddingPoly` and `paddingCorrection` -/

/-- The public padding row of a verifier table on row `z`: structure columns hold their public
value, every other column holds its padding value. -/
def vPadRow (t : Verifier.Table) (z : ℕ) (j : ℕ) : E :=
  match t.column? j with
  | some (.structure s) => ofK (vStructureEval s z)
  | _ => ew (t.padding.getD j 0)

/-- Evaluate a polynomial in structure-column monomials on row `z`. -/
def evalStructPoly (t : Verifier.Table) (poly : List (List ℕ × E)) (z : ℕ) : E :=
  (poly.map fun (m, c) ↦ c * (m.map fun i ↦ ofK (vStructureEval (t.structureAt i) z)).prod).sum

theorem evalStructPoly_addTerm (t : Verifier.Table) (poly : List (List ℕ × E))
    (m : List ℕ) (c : E) (z : ℕ) :
    evalStructPoly t (addTerm poly m c) z =
      evalStructPoly t poly z + c * (m.map fun i ↦ ofK (vStructureEval (t.structureAt i) z)).prod := by
  induction poly with
  | nil => simp [addTerm, evalStructPoly]
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    simp only [addTerm]
    split_ifs with heq
    · subst heq
      simp only [evalStructPoly, List.map_cons, List.sum_cons]
      ring
    · simp only [evalStructPoly, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]; ring

theorem evalStructPoly_mergeSort (t : Verifier.Table) (m : List ℕ) (z : ℕ) :
    ((m.mergeSort).map fun i ↦ ofK (vStructureEval (t.structureAt i) z)).prod =
      (m.map fun i ↦ ofK (vStructureEval (t.structureAt i) z)).prod :=
  ((List.mergeSort_perm m _).map _).prod_eq

private theorem paddingPoly_step_foldl (t : Verifier.Table) (cols accC : List ℕ) (accE : E) (z : ℕ) :
    let r := cols.foldl (fun (columns, coeff) i ↦
      match t.column? i with
      | some (.structure _) => (columns ++ [i], coeff)
      | _ => (columns, coeff * ew (t.padding.getD i 0))) (accC, accE)
    r.2 * (r.1.map fun i ↦ ofK (vStructureEval (t.structureAt i) z)).prod =
      accE * (accC.map fun i ↦ ofK (vStructureEval (t.structureAt i) z)).prod *
        (cols.map (vPadRow t z)).prod := by
  induction cols generalizing accC accE with
  | nil => simp
  | cons i rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    cases hci : t.column? i with
    | none =>
      rw [ih]; simp [vPadRow, hci]; ring
    | some col =>
      cases col with
      | «structure» s =>
        rw [ih]; simp [vPadRow, Verifier.Table.structureAt, hci]; ring
      | committed => rw [ih]; simp [vPadRow, hci]; ring
      | keccakIn l => rw [ih]; simp [vPadRow, hci]; ring
      | keccakOut l => rw [ih]; simp [vPadRow, hci]; ring

private theorem paddingPoly_step_eval (t : Verifier.Table) (m : Verifier.Monomial) (c : UInt64) (z : ℕ) :
    let r := m.columns.foldl (fun (columns, coeff) i ↦
      match t.column? i with
      | some (.structure _) => (columns ++ [i], coeff)
      | _ => (columns, coeff * ew (t.padding.getD i 0))) ([], ew c)
    r.2 * (r.1.map fun i ↦ ofK (vStructureEval (t.structureAt i) z)).prod =
      m.eval (vPadRow t z) * ew c := by
  have h := paddingPoly_step_foldl t m.columns [] (ew c) z
  dsimp only at h ⊢
  rw [List.map_nil, List.prod_nil, mul_one] at h
  rw [h]
  cases m <;> simp [Verifier.Monomial.columns, Verifier.Monomial.eval] <;> ring

theorem evalStructPoly_paddingPoly (t : Verifier.Table) (e : Verifier.Expr) (z : ℕ) :
    evalStructPoly t (paddingPoly t e) z = e.eval (vPadRow t z) := by
  unfold paddingPoly Verifier.Expr.eval
  rw [sumE_eq_sum]
  let step : List (List ℕ × E) → Verifier.Monomial × UInt64 → List (List ℕ × E) :=
    fun poly (m, c) ↦
      let (sc, coeff) := m.columns.foldl (fun (columns, coeff) i ↦
        match t.column? i with
        | some (.structure _) => (columns ++ [i], coeff)
        | _ => (columns, coeff * ew (t.padding.getD i 0))) ([], ew c)
      addTerm poly sc.mergeSort coeff
  suffices ∀ (ts : List (Verifier.Monomial × UInt64)) (acc : List (List ℕ × E)),
      evalStructPoly t (ts.foldl step acc) z =
        evalStructPoly t acc z + (ts.map fun (p : Verifier.Monomial × UInt64) ↦ p.1.eval (vPadRow t z) * ew p.2).sum by
    have h := this e.terms []
    simp only [evalStructPoly, List.map_nil, List.sum_nil, zero_add] at h
    exact h
  intro ts
  induction ts with
  | nil => intro acc; simp
  | cons hd tl ih =>
    intro acc
    rcases hd with ⟨m, c⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    dsimp only [step]
    rw [evalStructPoly_addTerm, evalStructPoly_mergeSort, paddingPoly_step_eval, add_assoc]

private theorem paddingPoly_mem_struct (t : Verifier.Table) (e : Verifier.Expr) :
    ∀ p ∈ paddingPoly t e, ∀ i ∈ p.1, ∃ s, t.column? i = some (.structure s) := by
  have hadd : ∀ (poly : List (List ℕ × E)) (m : List ℕ) (c : E),
      (∀ p ∈ poly, ∀ i ∈ p.1, ∃ s, t.column? i = some (.structure s)) →
      (∀ i ∈ m, ∃ s, t.column? i = some (.structure s)) →
      ∀ p ∈ addTerm poly m c, ∀ i ∈ p.1, ∃ s, t.column? i = some (.structure s) := by
    intro poly m c hpoly hm
    induction poly with
    | nil =>
      intro p hp i hi
      simp only [addTerm, List.mem_singleton] at hp; subst hp; exact hm i hi
    | cons hd tl ih =>
      intro p hp i hi
      rcases hd with ⟨m', c'⟩
      simp only [addTerm] at hp
      split_ifs at hp with heq
      · rcases List.mem_cons.mp hp with rfl | htl
        · exact hpoly _ List.mem_cons_self i hi
        · exact hpoly _ (List.mem_cons_of_mem _ htl) i hi
      · rcases List.mem_cons.mp hp with rfl | htl
        · exact hpoly _ List.mem_cons_self i hi
        · exact ih (fun q hq ↦ hpoly q (List.mem_cons_of_mem _ hq)) p htl i hi
  have hcols : ∀ (cols : List ℕ) (accC : List ℕ) (accE : E),
      (∀ i ∈ accC, ∃ s, t.column? i = some (.structure s)) →
      ∀ i ∈ (cols.foldl (fun (columns, coeff) i ↦
        match t.column? i with
        | some (.structure _) => (columns ++ [i], coeff)
        | _ => (columns, coeff * ew (t.padding.getD i 0))) (accC, accE)).1,
        ∃ s, t.column? i = some (.structure s) := by
    intro cols
    induction cols with
    | nil => intro _ _ h; exact h
    | cons c rest ih =>
      intro accC accE hacc
      simp only [List.foldl_cons]
      cases hc : t.column? c with
      | none => exact ih _ _ hacc
      | some col =>
        cases col with
        | «structure» s =>
          exact ih _ _ fun i hi ↦ by
            rcases List.mem_append.mp hi with h1 | h2
            · exact hacc i h1
            · simp only [List.mem_singleton] at h2; subst h2; exact ⟨s, hc⟩
        | committed => exact ih _ _ hacc
        | keccakIn _ => exact ih _ _ hacc
        | keccakOut _ => exact ih _ _ hacc
  let step : List (List ℕ × E) → Verifier.Monomial × UInt64 → List (List ℕ × E) :=
    fun poly (m, c) ↦
      let (sc, coeff) := m.columns.foldl (fun (columns, coeff) i ↦
        match t.column? i with
        | some (.structure _) => (columns ++ [i], coeff)
        | _ => (columns, coeff * ew (t.padding.getD i 0))) ([], ew c)
      addTerm poly sc.mergeSort coeff
  suffices ∀ (ts : List (Verifier.Monomial × UInt64)) (acc : List (List ℕ × E)),
      (∀ p ∈ acc, ∀ i ∈ p.1, ∃ s, t.column? i = some (.structure s)) →
      ∀ p ∈ ts.foldl step acc, ∀ i ∈ p.1, ∃ s, t.column? i = some (.structure s) from
    this e.terms [] (fun _ h ↦ nomatch h)
  intro ts
  induction ts with
  | nil => intro _ h; exact h
  | cons hd tl ih =>
    intro acc hacc
    rcases hd with ⟨m, c⟩
    refine ih _ (hadd acc _ _ hacc fun i hi ↦ ?_)
    have hi' := (List.mergeSort_perm _ _).mem_iff.mp hi
    exact hcols m.columns [] (ew c) (fun _ h ↦ nomatch h) i hi'

theorem paddingCorrection_eq {t : Verifier.Table} {isK : Bool} (hwf : t.wellFormed isK = true)
    {f : Verifier.Flush} (hf : t.flushOk f = true)
    (weights : List E) (beta : E) (point : List E) (hp : point.length = t.logHeight) :
    paddingCorrection t f weights beta point =
      ∑ z ∈ (Finset.range (2 ^ t.logHeight)).filter (t.rows ≤ ·),
        eqAt point z * (leaf f weights beta (vPadRow t z) + 1) := by
  simp only [Verifier.Table.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hlog30⟩, hrows_le⟩, hstruct_all⟩, _⟩, _⟩, _⟩ := hwf
  have hp64 : point.length < 64 := by rw [hp]; unfold maxTableLog at hlog30; omega
  have hstruct_ok : ∀ i s, t.column? i = some (.structure s) →
      (∀ u ∈ s.terms, u.factors.length ≤ point.length) ∧
      (s.registered.isSome → s.terms = []) ∧
      (s.registered.getD []).length ≤ t.rows := by
    intro i s hi
    have hmem : (Verifier.Column.structure s, i) ∈ t.columns.zipIdx := by
      have hilt : i < t.columns.length := by
        cases h : t.columns[i]? with
        | none => rw [Verifier.Table.column?, h] at hi; cases hi
        | some _ => exact (List.getElem?_eq_some_iff.mp h).1
      have heq : t.columns[i] = .structure s := by
        rw [Verifier.Table.column?, List.getElem?_eq_getElem hilt] at hi
        exact Option.some.inj hi
      exact List.mem_iff_getElem.mpr ⟨i, by simp [hilt], by simp [heq]⟩
    have hok := List.all_eq_true.mp hstruct_all _ hmem
    simp only [Verifier.Table.structureOk, Bool.and_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_true_eq, Verifier.Structure.bits, max_le_iff] at hok
    obtain ⟨⟨⟨⟨htle, _⟩, _⟩, hrlen⟩, hdisj⟩ := hok
    have hfold_le : ∀ (ls : List ℕ) (init : ℕ), init ≤ ls.foldl max init := by
      intro ls; induction ls with
      | nil => intro init; exact le_rfl
      | cons a xs ih => intro init; exact le_trans (le_max_left _ _) (ih _)
    have hmem_le : ∀ (ls : List ℕ) (init a : ℕ), a ∈ ls → a ≤ ls.foldl max init := by
      intro ls; induction ls with
      | nil => intro _ _ h; cases h
      | cons x xs ih =>
        intro init a ha
        rcases List.mem_cons.mp ha with rfl | hxs
        · exact le_trans (le_max_right _ _) (hfold_le xs _)
        · exact ih _ _ hxs
    refine ⟨fun u hu ↦ by
        rw [hp]
        exact le_trans (hmem_le _ 0 _ (List.mem_map_of_mem (f := fun x : Verifier.Separable ↦ x.factors.length) hu))
          htle,
      fun hreg ↦ ?_, hrlen⟩
    rcases hdisj with h1 | h2
    · rw [hreg] at h1; cases h1
    · simpa [List.isEmpty_iff] using h2
  let poly := (f.coords.zip weights).foldl (fun poly (coord, w) ↦
    (paddingPoly t coord).foldl (fun poly (monomial, c) ↦ addTerm poly monomial (w * c)) poly)
    [([], beta + 1)]
  have hpoly_eval : ∀ z, evalStructPoly t poly z =
      beta + dot weights (f.coords.map (·.eval (vPadRow t z))) + 1 := by
    intro z
    have hinner : ∀ (ps : List (List ℕ × E)) (acc : List (List ℕ × E)) (w : E),
        evalStructPoly t (ps.foldl (fun p (m, c) ↦ addTerm p m (w * c)) acc) z =
          evalStructPoly t acc z + w * evalStructPoly t ps z := by
      intro ps
      induction ps with
      | nil => intro acc w; simp [evalStructPoly]
      | cons hd tl ih =>
        intro acc w
        rcases hd with ⟨m, c⟩
        simp only [List.foldl_cons]
        rw [ih, evalStructPoly_addTerm]
        simp only [evalStructPoly, List.map_cons, List.sum_cons]
        ring
    have houter : ∀ (cs : List Verifier.Expr) (ws : List E) (acc : List (List ℕ × E)),
        evalStructPoly t ((cs.zip ws).foldl (fun p (coord, w) ↦
          (paddingPoly t coord).foldl (fun p (m, c) ↦ addTerm p m (w * c)) p) acc) z =
        evalStructPoly t acc z + dot ws (cs.map (·.eval (vPadRow t z))) := by
      intro cs
      induction cs with
      | nil => intro ws acc; simp [dot_eq_sum]
      | cons c rest ih =>
        intro ws acc
        cases ws with
        | nil => simp [dot_eq_sum]
        | cons w ws' =>
          simp only [List.zip_cons_cons, List.foldl_cons, List.map_cons, dot_eq_sum,
            List.zipWith_cons_cons, List.sum_cons]
          rw [ih, hinner, evalStructPoly_paddingPoly, dot_eq_sum]; ring
    have := houter f.coords weights [([], beta + 1)]
    simpa [poly, evalStructPoly, add_assoc, add_comm, add_left_comm] using this
  have hpoly_struct : ∀ p ∈ poly, ∀ i ∈ p.1, ∃ s, t.column? i = some (.structure s) := by
    have hadd : ∀ (ps : List (List ℕ × E)) (m : List ℕ) (c : E),
        (∀ p ∈ ps, ∀ i ∈ p.1, ∃ s, t.column? i = some (.structure s)) →
        (∀ i ∈ m, ∃ s, t.column? i = some (.structure s)) →
        ∀ p ∈ addTerm ps m c, ∀ i ∈ p.1, ∃ s, t.column? i = some (.structure s) := by
      intro ps m c hps hm
      induction ps with
      | nil =>
        intro p hp i hi; simp only [addTerm, List.mem_singleton] at hp; subst hp; exact hm i hi
      | cons hd tl ih =>
        intro p hp i hi; rcases hd with ⟨m', c'⟩; simp only [addTerm] at hp
        split_ifs at hp with heq
        · rcases List.mem_cons.mp hp with rfl | htl
          · exact hps _ List.mem_cons_self i hi
          · exact hps _ (List.mem_cons_of_mem _ htl) i hi
        · rcases List.mem_cons.mp hp with rfl | htl
          · exact hps _ List.mem_cons_self i hi
          · exact ih (fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)) p htl i hi
    have hinner : ∀ (ps : List (List ℕ × E)) (acc : List (List ℕ × E)) (w : E),
        (∀ p ∈ acc, ∀ i ∈ p.1, ∃ s, t.column? i = some (.structure s)) →
        (∀ p ∈ ps, ∀ i ∈ p.1, ∃ s, t.column? i = some (.structure s)) →
        ∀ p ∈ ps.foldl (fun p (m, c) ↦ addTerm p m (w * c)) acc,
          ∀ i ∈ p.1, ∃ s, t.column? i = some (.structure s) := by
      intro ps
      induction ps with
      | nil => intro acc _ hacc _; exact hacc
      | cons hd tl ih =>
        intro acc w hacc hps
        exact ih _ w (hadd acc hd.1 _ hacc (hps hd List.mem_cons_self))
          (fun q hq ↦ hps q (List.mem_cons_of_mem _ hq))
    have houter : ∀ (pairs : List (Verifier.Expr × E)) (acc : List (List ℕ × E)),
        (∀ p ∈ acc, ∀ i ∈ p.1, ∃ s, t.column? i = some (.structure s)) →
        ∀ p ∈ pairs.foldl (fun p (coord, w) ↦
          (paddingPoly t coord).foldl (fun p (m, c) ↦ addTerm p m (w * c)) p) acc,
          ∀ i ∈ p.1, ∃ s, t.column? i = some (.structure s) := by
      intro pairs
      induction pairs with
      | nil => intro _ h; exact h
      | cons hd tl ih =>
        intro acc hacc
        exact ih _ (hinner _ acc hd.2 hacc (paddingPoly_mem_struct t hd.1))
    exact houter (f.coords.zip weights) [([], beta + 1)] (fun p hp i hi ↦ by
      simp only [List.mem_singleton] at hp; subst hp; cases hi)
  have hsum_poly : ∀ (sp : List (List ℕ × E)),
      (∀ p ∈ sp, ∀ i ∈ p.1, ∃ s, t.column? i = some (.structure s)) →
      sumE ((sp.filter fun (m, _) ↦ !m.any fun c ↦ (t.structureAt c).vanishesFrom t.rows).map
        fun (m, coeff) ↦
          coeff * (m.foldl (fun acc c ↦ acc.times (t.structureAt c)) (Verifier.Structure.constant 1)).suffixSum point t.rows) =
      ∑ z ∈ (Finset.range (2 ^ t.logHeight)).filter (t.rows ≤ ·),
        eqAt point z * evalStructPoly t sp z := by
    intro sp hsp
    have hprod_struct : ∀ (m : List ℕ),
        (∀ i ∈ m, ∃ s, t.column? i = some (.structure s)) →
        (∀ i ∈ m, (t.structureAt i).vanishesFrom t.rows = false) →
        let prodS := m.foldl (fun acc c ↦ acc.times (t.structureAt c)) (Verifier.Structure.constant 1)
        prodS.registered = none ∧
        (∀ u ∈ prodS.terms, u.factors.length ≤ point.length) ∧
        (∀ z, ofK (vStructureEval prodS z) = (m.map fun i ↦ ofK (vStructureEval (t.structureAt i) z)).prod) := by
      intro m hm hnv
      have hstep : ∀ (ms : List ℕ) (acc : Verifier.Structure),
          (∀ i ∈ ms, ∃ s, t.column? i = some (.structure s)) →
          (∀ i ∈ ms, (t.structureAt i).vanishesFrom t.rows = false) →
          acc.registered = none →
          (∀ u ∈ acc.terms, u.factors.length ≤ point.length) →
          let res := ms.foldl (fun a c ↦ a.times (t.structureAt c)) acc
          res.registered = none ∧
          (∀ u ∈ res.terms, u.factors.length ≤ point.length) ∧
          (∀ z, ofK (vStructureEval res z) =
            ofK (vStructureEval acc z) * (ms.map fun i ↦ ofK (vStructureEval (t.structureAt i) z)).prod) := by
        intro ms
        induction ms with
        | nil =>
          intro acc _ _ hr hb
          exact ⟨hr, hb, fun z ↦ by simp⟩
        | cons i rest ih =>
          intro acc hms hnv' hr hb
          obtain ⟨s, hs⟩ := hms i List.mem_cons_self
          have hst : t.structureAt i = s := by simp [Verifier.Table.structureAt, hs]
          obtain ⟨hsb, hsdisj, hsrl⟩ := hstruct_ok i s hs
          have hnv_i : s.vanishesFrom t.rows = false := by
            have := hnv' i List.mem_cons_self; rwa [hst] at this
          have hsreg : s.registered = none := by
            cases hsr : s.registered with
            | none => rfl
            | some vals =>
              rw [hsr, Option.getD_some] at hsrl
              have hte : s.terms = [] := hsdisj (by simp [hsr])
              have hv : s.vanishesFrom t.rows = true := by
                simp [Verifier.Structure.vanishesFrom, hte, hsr, hsrl]
              rw [hv] at hnv_i; cases hnv_i
          have htimes_reg : (acc.times s).registered = none := rfl
          have htimes_bits : ∀ u ∈ (acc.times s).terms, u.factors.length ≤ point.length := by
            intro u hu
            simp only [Verifier.Structure.times, List.mem_flatMap, List.mem_map] at hu
            obtain ⟨a, ha, b, hb', rfl⟩ := hu
            simp only [Verifier.Separable.times, List.length_map, List.length_range, max_le_iff]
            exact ⟨hb a ha, hsb b hb'⟩
          simp only [List.foldl_cons, hst]
          obtain ⟨r1, r2, r3⟩ := ih (acc.times s)
            (fun j hj ↦ hms j (List.mem_cons_of_mem _ hj))
            (fun j hj ↦ hnv' j (List.mem_cons_of_mem _ hj))
            htimes_reg htimes_bits
          refine ⟨r1, r2, fun z ↦ ?_⟩
          rw [r3 z, vStructureEval_times acc s hr hsreg z, ofK_mul, List.map_cons, List.prod_cons,
            hst, mul_assoc]
      have := hstep m (Verifier.Structure.constant 1) hm hnv rfl (fun u hu ↦ by
        simp only [Verifier.Structure.constant, List.mem_singleton] at hu; subst hu; simp)
      refine ⟨this.1, this.2.1, fun z ↦ ?_⟩
      simpa [vStructureEval_constant, word_one, ofK_one] using this.2.2 z
    rw [sumE_eq_sum]
    clear hpoly_eval hpoly_struct poly
    induction sp with
    | nil => simp [evalStructPoly]
    | cons hd tl ih =>
      rcases hd with ⟨m, coeff⟩
      have hm := hsp (m, coeff) List.mem_cons_self
      have htl := ih (fun q hq ↦ hsp q (List.mem_cons_of_mem _ hq))
      by_cases hany : m.any (fun c ↦ (t.structureAt c).vanishesFrom t.rows) = true
      · simp only [List.filter_cons, hany, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [htl]
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hzr : t.rows ≤ z := (Finset.mem_filter.mp hz).2
        obtain ⟨c, hc, hvc⟩ := List.any_eq_true.mp hany
        have hzero : (m.map fun i ↦ ofK (vStructureEval (t.structureAt i) z)).prod = 0 := by
          refine List.prod_eq_zero (List.mem_map.mpr ⟨c, hc, ?_⟩)
          rw [vStructureEval_vanishesFrom hvc hzr, ofK_zero]
        simp [evalStructPoly, hzero]
      · have hnv : ∀ i ∈ m, (t.structureAt i).vanishesFrom t.rows = false := by
          intro i hi
          cases hv : (t.structureAt i).vanishesFrom t.rows with
          | false => rfl
          | true => exact absurd (List.any_eq_true.mpr ⟨i, hi, hv⟩) hany
        have hftrue : (!m.any fun c ↦ (t.structureAt c).vanishesFrom t.rows) = true := by
          cases h : m.any fun c ↦ (t.structureAt c).vanishesFrom t.rows
          · rfl
          · exact absurd h hany
        simp only [List.filter_cons, hftrue, ↓reduceIte, List.map_cons, List.sum_cons]
        rw [htl]
        obtain ⟨hreg, hbits, hev⟩ := hprod_struct m hm hnv
        rw [structure_suffixSum_eq _ point t.rows hp64 hbits hreg, hp, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [hev z]
        simp only [evalStructPoly, List.map_cons, List.sum_cons]
        ring
  unfold paddingCorrection
  dsimp only
  change (match (match f.gate with
    | none => some poly
    | some gate =>
      if t.column? gate = some Verifier.Column.committed then none
      else some (poly.map fun (m, c) ↦ ((m ++ [gate]).mergeSort, c))) with
    | none => (0 : E)
    | some sp => _) = _
  cases hg : f.gate with
  | none =>
    simp only [leaf, hg]
    rw [hsum_poly poly hpoly_struct]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hpoly_eval z]
  | some gate =>
    simp only [Verifier.Table.flushOk, hg, Option.all_some, Bool.and_eq_true] at hf
    have hgb := hf.2.1
    by_cases hcomm : t.column? gate = some Verifier.Column.committed
    · simp only [hcomm, ↓reduceIte]
      simp only [Verifier.Table.gateBoolean, hcomm, Bool.and_eq_true, beq_iff_eq] at hgb
      have hpad0 : t.padding.getD gate 0 = 0 := hgb.1.1
      symm
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have hv0 : vPadRow t z gate = 0 := by simp only [vPadRow, hcomm, hpad0, ew_zero]
      simp [leaf, hg, hv0, CharTwo.add_self_eq_zero]
    · simp only [hcomm, ↓reduceIte]
      have hgs : ∃ s, t.column? gate = some (.structure s) := by
        unfold Verifier.Table.gateBoolean at hgb
        cases hcg : t.column? gate with
        | none => simp [hcg] at hgb
        | some col =>
          cases col with
          | committed => exact absurd hcg hcomm
          | «structure» s => exact ⟨s, rfl⟩
          | keccakIn _ => simp [hcg] at hgb
          | keccakOut _ => simp [hcg] at hgb
      obtain ⟨sg, hsg⟩ := hgs
      have hsp_struct : ∀ p ∈ poly.map (fun (m, c) ↦ ((m ++ [gate]).mergeSort, c)),
          ∀ i ∈ p.1, ∃ s, t.column? i = some (.structure s) := by
        intro p hp i hi
        obtain ⟨⟨m, c⟩, hmc, rfl⟩ := List.mem_map.mp hp
        have hi' := (List.mergeSort_perm _ _).mem_iff.mp hi
        rcases List.mem_append.mp hi' with h1 | h2
        · exact hpoly_struct (m, c) hmc i h1
        · simp only [List.mem_singleton] at h2; subst h2; exact ⟨sg, hsg⟩
      rw [hsum_poly _ hsp_struct]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have heval_gated : evalStructPoly t (poly.map fun (m, c) ↦ ((m ++ [gate]).mergeSort, c)) z =
          ofK (vStructureEval sg z) * evalStructPoly t poly z := by
        clear hsp_struct hpoly_struct hpoly_eval hsum_poly
        induction poly with
        | nil => simp [evalStructPoly]
        | cons hd tl ih =>
          rcases hd with ⟨m, c⟩
          simp only [List.map_cons, evalStructPoly, List.sum_cons] at ih ⊢
          rw [evalStructPoly_mergeSort, List.map_append, List.prod_append, List.map_singleton,
            List.prod_singleton, ih]
          simp only [Verifier.Table.structureAt, hsg]
          ring
      rw [heval_gated, hpoly_eval z]
      have hvg : vPadRow t z gate = ofK (vStructureEval sg z) := by simp [vPadRow, hsg]
      simp only [leaf, hg, hvg]
      have h11 : (1 : E) + 1 = 0 := CharTwo.add_self_eq_zero 1
      have hsimp : 1 + ofK (vStructureEval sg z) * (1 + (beta + dot weights (f.coords.map (·.eval (vPadRow t z))))) + 1 =
          ofK (vStructureEval sg z) * (beta + dot weights (f.coords.map (·.eval (vPadRow t z))) + 1) := by
        calc 1 + ofK (vStructureEval sg z) * (1 + (beta + dot weights (f.coords.map (·.eval (vPadRow t z))))) + 1
            = (1 + 1) + ofK (vStructureEval sg z) * (beta + dot weights (f.coords.map (·.eval (vPadRow t z))) + 1) := by ring
          _ = ofK (vStructureEval sg z) * (beta + dot weights (f.coords.map (·.eval (vPadRow t z))) + 1) := by
            rw [h11, zero_add]
      rw [hsimp]

/-! ## Gate booleanity and padding pinning -/

private theorem k_eq_zero_or_one_of_sq_add {x : K} (h : x * x + x = 0) : x = 0 ∨ x = 1 := by
  have h1 : x * (x + 1) = 0 := by rw [mul_add, mul_one]; exact h
  rcases mul_eq_zero.mp h1 with h0 | h1'
  · exact Or.inl h0
  · right
    have h2 : x + 1 + 1 = 0 + 1 := congrArg (· + 1) h1'
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at h2
    exact h2

/-- A gate passing `Table.gateBoolean` evaluates to `0` or `1` on every row where constraints
vanish and structure columns hold, and a committed gate evaluates to `0` on every padding row. -/
theorem gateBoolean_spec {t : Verifier.Table} {isK : Bool} (hwf : t.wellFormed isK = true)
    {gate z : ℕ} (hz : z < 2 ^ t.logHeight) (hgb : t.gateBoolean gate = true)
    {row : ℕ → K}
    (hstruct : ∀ c s, t.column? c = some (.structure s) → row c = vStructureEval s z)
    (hcons : ∀ e ∈ t.constraints, e.eval (fun j ↦ ofK (row j)) = 0) :
    (row gate = 0 ∨ row gate = 1) ∧
    (t.column? gate = some Verifier.Column.committed → t.rows ≤ z → row gate = 0) := by
  simp only [Verifier.Table.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
  have hrows_le : t.rows ≤ 2 ^ t.logHeight := hwf.1.1.1.1.2
  unfold Verifier.Table.gateBoolean at hgb
  cases hcg : t.column? gate with
  | none => simp [hcg] at hgb
  | some col =>
    cases col with
    | committed =>
      simp only [hcg, Bool.and_eq_true, beq_iff_eq] at hgb
      obtain ⟨⟨_, hbool⟩, hpin⟩ := hgb
      have hbool' : Verifier.Expr.boolean gate ∈ t.constraints := List.contains_iff_mem.mp hbool
      have hev := hcons _ hbool'
      rw [expr_boolean_eval, ← ofK_mul, ← ofK_add] at hev
      have hsq : row gate * row gate + row gate = 0 := ofK_inj (hev.trans ofK_zero.symm)
      refine ⟨k_eq_zero_or_one_of_sq_add hsq, fun _ hzr ↦ ?_⟩
      simp only [Verifier.Table.gatePinned, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
        List.mem_range, Bool.and_eq_true] at hpin
      rcases hpin with hfull | ⟨c, _, hc_col, hc_prod⟩
      · omega
      · have hc_eq := hstruct c (paddingIndicator t.rows t.logHeight) hc_col
        rw [vStructureEval_paddingIndicator hrows_le hz, ite_eq_left hzr] at hc_eq
        have hpe := hcons _ (List.contains_iff_mem.mp hc_prod)
        rw [expr_product_eval, hc_eq, ofK_one, one_mul] at hpe
        exact ofK_inj (hpe.trans ofK_zero.symm)
    | «structure» s =>
      simp only [hcg, Bool.and_eq_true] at hgb
      refine ⟨?_, fun h _ ↦ by cases h⟩
      rw [hstruct gate s hcg]
      have hisBit : ∀ w : UInt64, isBit w = true → word w = 0 ∨ word w = 1 := by
        intro w hw
        simp only [isBit, Bool.or_eq_true, beq_iff_eq] at hw
        rcases hw with rfl | rfl
        · exact Or.inl word_zero
        · exact Or.inr word_one
      have hadd01 : ∀ a b : K, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → a + b = 0 ∨ a + b = 1 := by
        rintro a b (rfl | rfl) (rfl | rfl)
        · exact Or.inl (add_zero 0)
        · exact Or.inr (zero_add 1)
        · exact Or.inr (add_zero 1)
        · exact Or.inl (CharTwo.add_self_eq_zero 1)
      have hmul01 : ∀ a b : K, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → a * b = 0 ∨ a * b = 1 := by
        rintro a b (rfl | rfl) (rfl | rfl) <;> simp
      have hterms01 : (s.terms.map fun u ↦ vSeparableEval u z).sum = 0 ∨
          (s.terms.map fun u ↦ vSeparableEval u z).sum = 1 := by
        have hall := List.all_eq_true.mp hgb.1
        generalize s.terms = ts at hall
        induction ts with
        | nil => exact Or.inl rfl
        | cons u rest ih =>
          rw [List.map_cons, List.sum_cons]
          refine hadd01 _ _ ?_ (ih fun v hv ↦ hall v (List.mem_cons_of_mem _ hv))
          have hu := hall u List.mem_cons_self
          simp only [Bool.and_eq_true] at hu
          refine hmul01 _ _ (hisBit u.coeff hu.1) ?_
          have hfac := List.all_eq_true.mp hu.2
          suffices ∀ (fs : List (UInt64 × UInt64)) (k : ℕ),
              (∀ p ∈ fs, isBit p.1 = true ∧ isBit p.2 = true) →
              ((fs.zipIdx k).map fun f ↦ if z.testBit f.2 then word f.1.2 else word f.1.1).prod = 0 ∨
              ((fs.zipIdx k).map fun f ↦ if z.testBit f.2 then word f.1.2 else word f.1.1).prod = 1 from
            this u.factors 0 (fun p hp ↦ (Bool.and_eq_true _ _).mp (hfac p hp))
          intro fs
          induction fs with
          | nil => intro _ _; exact Or.inr rfl
          | cons p ps ihf =>
            intro k hp
            simp only [List.zipIdx_cons, List.map_cons, List.prod_cons]
            refine hmul01 _ _ ?_ (ihf (k + 1) fun q hq ↦ hp q (List.mem_cons_of_mem _ hq))
            have hp0 := hp p List.mem_cons_self
            split_ifs
            · exact hisBit p.2 hp0.2
            · exact hisBit p.1 hp0.1
      have hreg01 : ((s.registered.map fun vals ↦ word (vals.getD z 0)).getD 0) = 0 ∨
          ((s.registered.map fun vals ↦ word (vals.getD z 0)).getD 0) = 1 := by
        cases hr : s.registered with
        | none => exact Or.inl rfl
        | some vals =>
          simp only [hr, Option.getD_some, Option.map_some] at hgb ⊢
          by_cases hzl : z < vals.length
          · have hmem : vals[z] ∈ vals := List.getElem_mem hzl
            have hle := decide_eq_true_eq.mp (List.all_eq_true.mp hgb.2 _ hmem)
            have hget : vals.getD z 0 = vals[z] := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hzl, Option.getD_some]
            rw [hget]
            have hcases : vals[z] = 0 ∨ vals[z] = 1 := by
              have : vals[z].toNat ≤ 1 := hle
              rcases (show vals[z].toNat = 0 ∨ vals[z].toNat = 1 by omega) with h0 | h1
              · left; exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)
              · right; exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)
            rcases hcases with h0 | h1
            · rw [h0]; exact Or.inl word_zero
            · rw [h1]; exact Or.inr word_one
          · have hnone : vals[z]? = none := List.getElem?_eq_none (by omega)
            simp [List.getD_eq_getElem?_getD, hnone, word_zero]
      exact hadd01 _ _ hterms01 hreg01
    | keccakIn _ => simp [hcg] at hgb
    | keccakOut _ => simp [hcg] at hgb

end LeanCircuitFormal.Protocol

end
