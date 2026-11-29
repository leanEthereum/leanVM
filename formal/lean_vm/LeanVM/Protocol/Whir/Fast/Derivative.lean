/-
  LeanVM.Protocol.Whir.Fast.Derivative

  The formal derivative in the novel basis: `X_j' = Σ_{b ∈ bits j} c_b·X_{j−2^b}`, and its
  transcription on coefficient arrays.
-/

module

public import LeanVM.Protocol.Whir.Fast.NovelPoly
import LeanVM.Protocol.Extraction.Novel
import LeanVM.ToMathlib.Array

/-!
# The derivative in the novel basis

In characteristic two, `W_{i+1} = W_i·(W_i + W_i(e_i)) = W_i^2 + W_i(e_i)·W_i`, so
`W_{i+1}' = W_i(e_i)·W_i'` and `W_i' = ∏_{l<i} W_l(e_l)`, a constant (`derivative_vanishing`):
each `Ŵ_b` has the constant derivative `c_b = ∏_{l<b} W_l(e_l) / W_b(e_b)`
(`derivative_normVanishing`, the table `derivConsts`). By the product rule on
`X_j = ∏_{b ∈ bits j} Ŵ_b`, `X_j' = Σ_{b ∈ bits j} c_b·X_{j−2^b}` (`derivative_novel`). On
coefficients, `h'_k = Σ_{b<m, bit b of k clear} c_b·h_{k+2^b}` (`novelDeriv`, `m·2^m` products;
`novelPoly_novelDeriv`), the constants `dc` an argument built once by the caller.
-/

namespace LeanVM.Protocol.Whir.Fast

open LeanVM.Parameters Polynomial Finset

@[expose] public section

/-! ## Bits -/

/-- Adding `2^b` to a number with bit `b` clear sets bit `b` and keeps the others. -/
theorem testBit_add_two_pow {k b : ℕ} (h : k.testBit b = false) (a : ℕ) :
    (k + 2 ^ b).testBit a = (k.testBit a || decide (a = b)) := by
  have hr : k % 2 ^ (b + 1) < 2 ^ b := by
    have := LeanVM.Extraction.NovelProofs.testBit_eq_not_lt k b
    rw [h] at this
    simpa using this
  have hk : k = 2 ^ (b + 1) * (k / 2 ^ (b + 1)) + k % 2 ^ (b + 1) := (Nat.div_add_mod _ _).symm
  have hk2 : k + 2 ^ b = 2 ^ (b + 1) * (k / 2 ^ (b + 1)) + (2 ^ b + k % 2 ^ (b + 1)) := by
    nth_rw 1 [hk]
    ring
  have hlt : 2 ^ b + k % 2 ^ (b + 1) < 2 ^ (b + 1) := by
    have : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
    omega
  rw [hk2, Nat.testBit_two_pow_mul_add _ hlt]
  conv_rhs => rw [hk, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  rcases lt_trichotomy a b with hab | rfl | hab
  · simp [Nat.lt_succ_of_lt hab, Nat.testBit_two_pow_add_gt hab, hab.ne]
  · have hb : (k % 2 ^ (a + 1)).testBit a = false := by rw [Nat.testBit_mod_two_pow]; simpa
    simp [Nat.testBit_two_pow_add_eq, hb]
  · simp [show ¬a < b + 1 by omega, hab.ne']

/-- Clearing a set bit `b`: `j − 2^b` has bit `b` clear and the other bits of `j`. -/
theorem testBit_sub_two_pow {j b : ℕ} (h : j.testBit b = true) (a : ℕ) :
    (j - 2 ^ b).testBit a = (j.testBit a && decide (a ≠ b)) := by
  have hj : 2 ^ b ≤ j := Nat.ge_two_pow_of_testBit h
  have hb : (j - 2 ^ b).testBit b = false := by
    have := Nat.testBit_two_pow_add_eq (j - 2 ^ b) b
    rw [Nat.add_sub_cancel' hj, h] at this
    simpa using this.symm
  have := testBit_add_two_pow hb a
  rw [Nat.sub_add_cancel hj] at this
  rw [this]
  by_cases hab : a = b
  · subst hab; simp [hb]
  · simp [hab]

/-! ## The derivatives of the subspace polynomials -/

/-- `W_i' = ∏_{l<i} W_l(e_l)`, a constant. -/
theorem derivative_vanishing (i : ℕ) :
    derivative (vanishing i) = C (∏ l ∈ range i, vanishingAt l (basisVec l)) := by
  induction i with
  | zero => simp [vanishing_zero]
  | succ i ih =>
    rw [vanishing_succ, derivative_mul, derivative_add, derivative_C, add_zero, ih,
      prod_range_succ, C_mul]
    linear_combination (C (∏ l ∈ range i, vanishingAt l (basisVec l)) * vanishing i) *
      (CharTwo.two_eq_zero : (2 : K[X]) = 0)

/-- `W_l(e_l)` for `l < 64`, from the table of `W_c(e_m)` (`Prover.vanRow`). -/
def vanRoots : Array K := Array.ofFn (n := 64) fun l ↦ (LeanVM.Prover.vanRow l.val).getD l.val 0

/-- `∏_{l<b} r[l]`. -/
def prefixProd (r : Array K) : ℕ → K
  | 0 => 1
  | l + 1 => prefixProd r l * r.getD l 0

/-- The derivatives `c_b = ∏_{l<b} W_l(e_l) / W_b(e_b)` of the `Ŵ_b`, `b < 64`. -/
def derivConsts : Array K :=
  let r := vanRoots
  Array.ofFn (n := 64) fun b ↦ prefixProd r b.val * (r.getD b.val 0)⁻¹

theorem vanRoots_getD {l : ℕ} (hl : l < 64) : vanRoots.getD l 0 = vanishingAt l (basisVec l) := by
  rw [vanRoots, Array.getD_ofFn _ hl]
  exact LeanVM.Prover.Enc.vanRow_getD l hl l hl

theorem prefixProd_vanRoots : ∀ {b : ℕ}, b ≤ 64 →
    prefixProd vanRoots b = ∏ l ∈ range b, vanishingAt l (basisVec l)
  | 0, _ => rfl
  | b + 1, hb => by
    rw [prefixProd, prefixProd_vanRoots (by omega), vanRoots_getD (by omega), prod_range_succ]

theorem derivConsts_getD {b : ℕ} (hb : b < 64) :
    derivConsts.getD b 0 =
      (∏ l ∈ range b, vanishingAt l (basisVec l)) * (vanishingAt b (basisVec b))⁻¹ := by
  rw [derivConsts, Array.getD_ofFn _ hb]
  simp only
  rw [prefixProd_vanRoots hb.le, vanRoots_getD hb]

/-- **`Ŵ_b' = c_b`**, a constant. -/
theorem derivative_normVanishing {b : ℕ} (hb : b < 64) :
    derivative (normVanishing b) = C (derivConsts.getD b 0) := by
  rw [normVanishing, derivative_C_mul, derivative_vanishing, ← C_mul, derivConsts_getD hb,
    mul_comm]

/-! ## The novel basis -/

/-- **`X_j' = Σ_{b ∈ bits j} c_b·X_{j−2^b}`.** -/
theorem derivative_novel (j : ℕ) :
    derivative (novel j) = ∑ b ∈ range 64,
      if j.testBit b then C (derivConsts.getD b 0) * novel (j - 2 ^ b) else 0 := by
  rw [novel, derivative_prod_finset]
  refine sum_congr rfl fun b hb ↦ ?_
  split_ifs with hbit
  · have hnov : novel (j - 2 ^ b) =
        ∏ a ∈ (range 64).erase b, if j.testBit a then normVanishing a else 1 := by
      rw [novel, ← mul_prod_erase _ _ hb, testBit_sub_two_pow hbit b]
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, one_mul]
      refine prod_congr rfl fun a ha ↦ ?_
      rw [testBit_sub_two_pow hbit, decide_eq_true (ne_of_mem_erase ha), Bool.and_true]
    rw [derivative_normVanishing (mem_range.mp hb), hnov]
    exact mul_comm _ _
  · rw [derivative_one, mul_zero]

/-! ## On coefficients -/

/-- **The derivative on novel coefficients**, `2^m` of them, with the constants `dc` (the table
`derivConsts`): `h'_k = Σ_{b<m, bit b of k clear} c_b·h_{k+2^b}`. -/
def novelDeriv (dc : Array K) (m : ℕ) (h : Array K) : Array K :=
  Array.ofFn (n := 2 ^ m) fun k ↦
    (List.range m).foldl (fun acc b ↦
      if !k.val.testBit b then acc + dc.getD b 0 * h.getD (k.val + 2 ^ b) 0 else acc) 0

theorem size_novelDeriv (dc : Array K) (m : ℕ) (h : Array K) : (novelDeriv dc m h).size = 2 ^ m :=
  Array.size_ofFn

theorem novelDeriv_getD (dc : Array K) (m : ℕ) (h : Array K) {k : ℕ} (hk : k < 2 ^ m) :
    (novelDeriv dc m h).getD k 0 = ∑ b ∈ range m,
      if !k.testBit b then dc.getD b 0 * h.getD (k + 2 ^ b) 0 else 0 := by
  rw [novelDeriv, Array.getD_ofFn _ hk]
  simp only
  rw [LeanVM.Prover.Enc.foldl_range_ite, zero_add]

/-- The bijection of the derivative's reindexing: `k ↦ k + 2^b` from the numbers below `2^m`
with bit `b < m` clear onto those with bit `b` set. -/
theorem sum_bit_clear_eq {M : Type*} [AddCommMonoid M] {m b : ℕ} (hb : b < m) (g : ℕ → M) :
    ∑ k ∈ (range (2 ^ m)).filter (fun k ↦ k.testBit b = false), g (k + 2 ^ b) =
      ∑ j ∈ (range (2 ^ m)).filter (fun j ↦ j.testBit b = true), g j := by
  refine sum_nbij' (· + 2 ^ b) (· - 2 ^ b) (fun k hk ↦ ?_) (fun j hj ↦ ?_) (fun k _ ↦ ?_)
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [mem_filter, mem_range] at hk ⊢
    refine ⟨Nat.lt_pow_two_of_testBit _ fun i hi ↦ ?_, by simp [testBit_add_two_pow hk.2]⟩
    rw [testBit_add_two_pow hk.2, Nat.testBit_lt_two_pow (hk.1.trans_le
      (Nat.pow_le_pow_right (by norm_num) hi))]
    simp
    omega
  · simp only [mem_filter, mem_range] at hj ⊢
    exact ⟨(Nat.sub_le _ _).trans_lt hj.1, by simp [testBit_sub_two_pow hj.2]⟩
  · simp
  · simp only [mem_filter, mem_range] at hj
    exact Nat.sub_add_cancel (Nat.ge_two_pow_of_testBit hj.2)

/-- **The array derivative is the derivative**: for `h` of size `≤ 2^m`, `m ≤ 64`. -/
theorem novelPoly_novelDeriv {m : ℕ} (hm : m ≤ 64) {h : Array K} (hh : h.size ≤ 2 ^ m) :
    novelPoly (novelDeriv derivConsts m h) = derivative (novelPoly h) := by
  rw [novelPoly_eq_sum (size_novelDeriv _ m h).le, novelPoly_eq_sum hh, derivative_sum]
  calc ∑ k ∈ range (2 ^ m), C ((novelDeriv derivConsts m h).getD k 0) * novel k
      = ∑ k ∈ range (2 ^ m), ∑ b ∈ range m, if k.testBit b = false then
          C (h.getD (k + 2 ^ b) 0) * (C (derivConsts.getD b 0) * novel k) else 0 := by
        refine sum_congr rfl fun k hk ↦ ?_
        rw [novelDeriv_getD _ m h (mem_range.mp hk), map_sum, sum_mul]
        refine sum_congr rfl fun b _ ↦ ?_
        cases k.testBit b <;> simp [C_mul, mul_comm, mul_left_comm]
    _ = ∑ b ∈ range m, ∑ k ∈ (range (2 ^ m)).filter (fun k ↦ k.testBit b = false),
          C (h.getD (k + 2 ^ b) 0) * (C (derivConsts.getD b 0) * novel (k + 2 ^ b - 2 ^ b)) := by
        rw [sum_comm]
        refine sum_congr rfl fun b _ ↦ ?_
        rw [sum_filter]
        simp only [Nat.add_sub_cancel]
    _ = ∑ b ∈ range m, ∑ j ∈ (range (2 ^ m)).filter (fun j ↦ j.testBit b = true),
          C (h.getD j 0) * (C (derivConsts.getD b 0) * novel (j - 2 ^ b)) :=
        sum_congr rfl fun b hb ↦ sum_bit_clear_eq (mem_range.mp hb)
          (fun j ↦ C (h.getD j 0) * (C (derivConsts.getD b 0) * novel (j - 2 ^ b)))
    _ = ∑ j ∈ range (2 ^ m), derivative (C (h.getD j 0) * novel j) := by
        simp_rw [sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun j hj ↦ ?_
        rw [derivative_C_mul, derivative_novel, mul_sum]
        simp_rw [mul_ite, mul_zero]
        refine sum_subset (range_subset_range.mpr hm) fun b _ hb ↦ ?_
        rw [Nat.testBit_lt_two_pow ((mem_range.mp hj).trans_le
          (Nat.pow_le_pow_right (by norm_num) (not_lt.mp (mem_range.not.mp hb))))]
        simp

end
end LeanVM.Protocol.Whir.Fast
