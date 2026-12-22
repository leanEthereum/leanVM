module

public import Common.LeanDa.Subspace
import Mathlib.LinearAlgebra.Lagrange

/-!
# The dual codeword is orthogonal to the code

`doc/leanvm/body/d-novel-basis.tex` §sec:ntt-duality. A codeword is the evaluations on the points
`0 … 2^14 - 1` of a polynomial of degree below `2^13`, limb by limb (`Spec/Schemes/LeanDa.lean`).

* **Summation on an additive domain** (`sum_eval_point_eq_zero`). A polynomial of degree below
  `2^n - 1` sums to zero over the points below `2^n`: by Lagrange interpolation the sum is its
  coefficient of `X^(2^n - 1)` times the product of the nonzero points.
* **The dual codeword as evaluations** (`eval_dualPolynomial`). Its polynomial has degree below
  `2^13` (`natDegree_dualPolynomial_lt`), because `Ŵ_j` has degree `2^j`.
* **Orthogonality** (`innerProduct_dualCodewordAt_eq_zero`, and limb by limb
  `innerProduct_dualCodewordAt_eval`). The product of the two polynomials has degree below
  `2^14 - 1`, so the dual codeword of every challenge is orthogonal to every codeword.
-/

open Polynomial

namespace LeanDa

open LeanVM.Parameters

@[expose] public section

/-! ## Summation on an additive domain -/

/-- The points below `2^n` are distinct in `E`, for `n ≤ 64`. -/
theorem ι_point_injOn {n : ℕ} (hn : n ≤ 64) :
    Set.InjOn (fun b ↦ ι (point b)) (Finset.range (2 ^ n) : Set ℕ) := fun a ha b hb h ↦ by
  have hlt : ∀ c ∈ (Finset.range (2 ^ n) : Set ℕ), c < 2 ^ 64 := fun c hc ↦
    (Finset.mem_range.mp hc).trans_le (Nat.pow_le_pow_right (by norm_num) hn)
  exact ofBits_inj (hlt a ha) (hlt b hb) (ι.injective h)

/-- The differences of a point with the others are the nonzero points, in some order. -/
private theorem prod_ι_point_sub {n a : ℕ} (ha : a ∈ Finset.range (2 ^ n)) :
    ∏ b ∈ (Finset.range (2 ^ n)).erase a, (ι (point a) - ι (point b)) =
      ∏ b ∈ (Finset.range (2 ^ n)).erase 0, ι (point b) := by
  have mem : ∀ {b c : ℕ}, b ∈ Finset.range (2 ^ n) → c ∈ Finset.range (2 ^ n) →
      b ^^^ c ∈ Finset.range (2 ^ n) := fun hb hc ↦
    Finset.mem_range.mpr (Nat.xor_lt_two_pow (Finset.mem_range.mp hb) (Finset.mem_range.mp hc))
  refine Finset.prod_nbij' (a ^^^ ·) (a ^^^ ·) (fun b hb ↦ ?_) (fun b hb ↦ ?_)
    (fun b _ ↦ ?_) (fun b _ ↦ ?_) (fun b _ ↦ ?_)
  · obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
    exact Finset.mem_erase.mpr ⟨fun h ↦ hne (Nat.xor_eq_zero_iff.mp h).symm, mem ha hb⟩
  · obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
    refine Finset.mem_erase.mpr ⟨fun h ↦ hne ?_, mem ha hb⟩
    rw [← Nat.xor_xor_cancel_left a b, h, Nat.xor_self]
  · exact Nat.xor_xor_cancel_left a b
  · exact Nat.xor_xor_cancel_left a b
  · rw [CharTwo.sub_eq_add, ← map_add, point_add]

/-- **Summation on an additive domain**: a polynomial of degree below `2^n - 1` sums to zero over
the points below `2^n`. -/
theorem sum_eval_point_eq_zero {n : ℕ} (hn : n ≤ 64) {p : E[X]} (hp : p.natDegree + 1 < 2 ^ n) :
    ∑ b ∈ Finset.range (2 ^ n), p.eval (ι (point b)) = 0 := by
  have hdeg : p.degree < (Finset.range (2 ^ n)).card := by
    rw [Finset.card_range]
    exact p.degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : p.natDegree < 2 ^ n))
  have h := Lagrange.coeff_eq_sum (ι_point_injOn hn) hdeg
  rw [Finset.card_range, coeff_eq_zero_of_natDegree_lt (by omega),
    Finset.sum_congr rfl fun a ha ↦ by rw [prod_ι_point_sub ha], ← Finset.sum_div] at h
  refine (div_eq_zero_iff.mp h.symm).resolve_right (Finset.prod_ne_zero_iff.mpr fun b hb h ↦ ?_)
  obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
  refine hne (ι_point_injOn hn hb (Finset.mem_range.mpr (by positivity)) ?_)
  simpa only [point_zero, map_zero] using h

/-! ## The dual codeword -/

/-- The polynomial whose evaluations on the domain are the dual codeword of `z`:
`∏_j (1 + z^(2^j) Ŵ_j)`. -/
noncomputable def dualPolynomial (z : E) : E[X] :=
  ∏ j : Fin 13, (1 + C (z ^ 2 ^ (j : ℕ)) *
    (AdditiveNTT.normalizedW (ZMod 2) basis (Fin.castLE (by omega) j)).map ι)

/-- The dual codeword is `dualPolynomial`'s evaluations on the domain. -/
theorem eval_dualPolynomial (z : E) (b : Fin (2 ^ logM)) :
    (dualPolynomial z).eval (ι (point b)) = dualCodewordAt z b := by
  rw [dualPolynomial, dualCodewordAt_eq_prod, eval_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [normalizedSubspacePolynomial_eq_normalizedW, eval_add, eval_one, eval_mul, eval_C,
    eval_map, eval₂_at_apply]

/-- `dualPolynomial` has degree below `2^13`, the sum of the degrees `2^j` of the `Ŵ_j`. -/
theorem natDegree_dualPolynomial_lt (z : E) : (dualPolynomial z).natDegree < 2 ^ 13 := by
  have h : ∀ j ∈ (Finset.univ : Finset (Fin 13)), (1 + C (z ^ 2 ^ (j : ℕ)) *
      (AdditiveNTT.normalizedW (ZMod 2) basis (Fin.castLE (by omega) j)).map ι).natDegree ≤
        2 ^ (j : ℕ) := fun j _ ↦ by
    refine (natDegree_add_le _ _).trans (max_le (by rw [natDegree_one]; positivity) ?_)
    refine (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans ?_)
    refine (natDegree_eq_of_degree_eq_some ?_).le
    rw [AdditiveNTT.degree_normalizedW, ZMod.card]
    norm_cast
  exact ((natDegree_prod_le _ _).trans (Finset.sum_le_sum h)).trans_lt (by decide)

/-- **The dual codeword of every challenge is orthogonal to every codeword**: a row whose symbols,
as words of `E`, are the evaluations on the domain of a polynomial of degree below `2^13`. -/
theorem innerProduct_dualCodewordAt_eq_zero {row : Row} {p : E[X]} (hp : p.degree < 2 ^ 13)
    (hrow : ∀ b, (row b).toE = p.eval (ι (point b))) (z : E) :
    innerProduct (dualCodewordAt z) row = 0 := by
  have hdeg : (dualPolynomial z * p).natDegree + 1 < 2 ^ logM := by
    have h := natDegree_dualPolynomial_lt z
    have hp : p.natDegree < 2 ^ 13 := by
      by_cases h0 : p = 0
      · rw [h0, natDegree_zero]; positivity
      · exact (natDegree_lt_iff_degree_lt h0).mpr hp
    have := natDegree_mul_le (p := dualPolynomial z) (q := p)
    rw [logM]
    omega
  rw [innerProduct_eq_sum, ← sum_eval_point_eq_zero (by rw [logM]; norm_num) hdeg,
    ← Fin.sum_univ_eq_sum_range fun b ↦ (dualPolynomial z * p).eval (ι (point b))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [eval_mul, eval_dualPolynomial, rowE, hrow]

/-! ## The code, limb by limb -/

/-- The symbol whose limbs are the evaluations at `x` of two polynomials over `K`, as a word of
`E`: the evaluation of one polynomial over `E`. -/
theorem toE_mk_eval (lo hi : K[X]) (x : K) :
    (⟨lo.eval x, hi.eval x⟩ : Symbol).toE =
      (lo.map ι + C (E.ofLimbs 0 1 0) * hi.map ι).eval (ι x) := by
  rw [eval_add, eval_mul, eval_C, eval_map, eval_map, eval₂_at_apply, eval₂_at_apply,
    algebraMap_apply_eq_ofK, algebraMap_apply_eq_ofK, Symbol.toE]
  apply E.ext_c <;> simp [E.mul_def]

/-- **The dual codeword of every challenge is orthogonal to the evaluations on the domain of two
polynomials over `K` of degree below `2^13`**, one for each limb of a symbol. -/
theorem innerProduct_dualCodewordAt_eval {lo hi : K[X]} (hlo : lo.degree < 2 ^ 13)
    (hhi : hi.degree < 2 ^ 13) (z : E) :
    innerProduct (dualCodewordAt z) (fun b ↦ ⟨lo.eval (point b), hi.eval (point b)⟩) = 0 := by
  refine innerProduct_dualCodewordAt_eq_zero ((degree_add_le _ _).trans_lt (max_lt ?_ ?_))
    (fun b ↦ toE_mk_eval lo hi (point b)) z
  · exact degree_map_le.trans_lt hlo
  · rw [← smul_eq_C_mul]
    exact (degree_smul_le _ _).trans_lt (degree_map_le.trans_lt hhi)

end

end LeanDa
