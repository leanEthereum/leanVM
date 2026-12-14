module

public import LeanDa.ReedSolomon

/-!
# The normalized subspace polynomials

The facts about `Ŵ_j`, the normalized subspace polynomial of the span of `e_0 … e_(j-1)`, that
`lean_vm`'s proof of the guest program's dual codeword rests on (`vhat` in `aggregation`'s
`placeholders.rs`):

* **The statement's forms.** The statement's `W_j`, a product over the points below `2^j`, is
  CompPoly's `W`, a product over the span `U j` (`subspacePolynomial_eq_wSub`): the points below
  `2^j` lie in the span and are as many. So its `Ŵ_j` is CompPoly's `normalizedW`
  (`normalizedSubspacePolynomial_eq_normalizedW`, `normW_eval`). The dual codeword and the inner
  product are `Finset` products and sums (`dualCodewordAt_eq_prod`, `innerProduct_eq_sum`).

* **`Ŵ_j` at the basis.** `Ŵ_j(e_c) = 0` for `c < j` (`wHat_two_pow_of_lt`), and at a point `Ŵ_j`
  is the sum of its values at the basis elements its bits pick (`wHat_point_eq_sum`,
  `map_point_mul`).
* **The table.** `subspaceRow i` tabulates `W_i`, the subspace polynomial of the span of
  `e_0 … e_(i-1)`, on `e_i … e_13` by `W_(i+1)(x) = W_i(x) (W_i(x) + W_i(e_i))`
  (`subspaceRow_eq`).

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

open Polynomial

namespace LeanDa

@[expose] public section

/-! ## The normalized subspace polynomials -/

/-- `Ŵ_s` as a function on `K`, indexed by a natural number: CompPoly's `normalizedW`, the
statement's `normalizedSubspacePolynomial s` for `s < 13` (`normW_eval`). -/
noncomputable def wHat (s : ℕ) (x : K) : K :=
  (AdditiveNTT.normalizedW (ZMod 2) basis (Fin.ofNat 16 s)).eval x

/-- `W_s` as a function on `K`: CompPoly's `W`, the statement's `subspacePolynomial s` for
`s < 13` (`subspacePolynomial_eq_wSub`). -/
noncomputable def wSub (s : ℕ) (x : K) : K :=
  (AdditiveNTT.W (ZMod 2) basis (Fin.ofNat 16 s)).eval x

/-- `e_c = point (2^c)`. -/
theorem basis_ofNat {c : ℕ} (hc : c < 16) : basis (Fin.ofNat 16 c) = point (2 ^ c) := by
  simp [basis, point, Nat.mod_eq_of_lt hc]

/-- `Ŵ_s` as an additive map. -/
noncomputable def wHatHom (s : ℕ) : K →+ K :=
  ((AdditiveNTT.normalizedW_is_additive (ZMod 2) basis (Fin.ofNat 16 s)).mk' _).toAddMonoidHom

/-- `wHatHom s` is `Ŵ_s`. -/
theorem wHatHom_apply (s : ℕ) (x : K) : wHatHom s x = wHat s x := rfl

/-- The point of index `0` is `0`. -/
theorem point_zero : point 0 = 0 := ofBits_zero

/-- `Ŵ_s(x) = W_s(x) / W_s(e_s)`. -/
theorem wHat_eq (s : ℕ) (hs : s < 16) (x : K) :
    wHat s x = wSub s x * (wSub s (point (2 ^ s)))⁻¹ := by
  rw [wHat, AdditiveNTT.normalizedW, eval_mul, eval_C, wSub, wSub, basis_ofNat hs, one_div,
    mul_comm]

/-- `Ŵ_s` vanishes at `e_k` for `k < s`. -/
theorem wHat_two_pow_of_lt {s k : ℕ} (hs : s < 16) (hk : k < s) : wHat s (point (2 ^ k)) = 0 :=
  AdditiveNTT.normalizedWᵢ_vanishing (ZMod 2) basis _ _
    (AdditiveNTT.β_lt_mem_U (ZMod 2) basis (Fin.ofNat 16 s)
      ⟨k, by simp [Nat.mod_eq_of_lt hs, hk]⟩)

/-! ## Points as sums of basis elements -/

/-- A point whose index has disjoint high and low bits is the sum of the two points. -/
theorem point_mul_add {q n r : ℕ} (hr : r < 2 ^ n) :
    point (q * 2 ^ n + r) = point (q * 2 ^ n) + point r := by
  rw [point_add]
  congr 1
  refine Nat.eq_of_testBit_eq fun j ↦ ?_
  rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hr, Nat.testBit_xor, Nat.testBit_two_pow_mul]
  by_cases hj : j < n
  · simp [hj, Nat.not_le.mpr hj]
  · have hle : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp [hj, Nat.le_of_not_lt hj, Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hr hle)]

/-- An additive map at `point (a · 2^o)` is its sum at the `e_(o+k)` over the bits `k` of `a`. -/
theorem map_point_mul {M : Type*} [AddCommMonoid M] (f : K →+ M) (o : ℕ) :
    ∀ n a, a < 2 ^ n → f (point (a * 2 ^ o)) =
      (((List.range n).filter a.testBit).map fun k ↦ f (point (2 ^ (o + k)))).sum
  | 0, a, ha => by simp [show a = 0 by omega, point_zero]
  | n + 1, a, ha => by
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 2 ^ n ∧ a = q * 2 ^ n + r :=
      ⟨a / 2 ^ n, a % 2 ^ n, Nat.mod_lt _ (by positivity), (Nat.div_add_mod' a (2 ^ n)).symm⟩
    have hq : q < 2 := by
      by_contra h
      have : 2 * 2 ^ n ≤ q * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
      rw [pow_succ] at ha
      omega
    have hro : r * 2 ^ o < 2 ^ (o + n) := by
      rw [pow_add, mul_comm (2 ^ o)]
      exact Nat.mul_lt_mul_of_pos_right hr (by positivity)
    have hbit : ∀ k, (q * 2 ^ n + r).testBit k = if k < n then r.testBit k else q.testBit (k - n) :=
      fun k ↦ by rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hr]
    have hfilt : (List.range n).filter (q * 2 ^ n + r).testBit = (List.range n).filter r.testBit :=
      List.filter_congr fun k hk ↦ by simp [hbit, List.mem_range.mp hk]
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, hfilt,
      ← map_point_mul f o n r hr,
      show (q * 2 ^ n + r) * 2 ^ o = q * 2 ^ (o + n) + r * 2 ^ o by ring, point_mul_add hro,
      map_add, add_comm]
    congr 1
    interval_cases q
    · simp [point_zero, Nat.testBit_eq_false_of_lt hr]
    · simp [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hr]

/-! ## The twiddles -/

/-- `W_0 = X`. -/
theorem wSub_zero (x : K) : wSub 0 x = x := by
  rw [wSub, show Fin.ofNat 16 0 = 0 from rfl, AdditiveNTT.W₀_eq_X, eval_X]

/-- `W_(i+1)(x) = W_i(x) (W_i(x) + W_i(e_i))`. -/
theorem wSub_succ {i : ℕ} (hi : i < 15) (x : K) :
    wSub (i + 1) x = wSub i x * (wSub i x + wSub i (point (2 ^ i))) := by
  have h := AdditiveNTT.W_linear_comp_decomposition (ZMod 2) basis (Fin.ofNat 16 i)
    (by simp [Nat.mod_eq_of_lt (by omega : i < 16)]; omega) X
  have hi1 : Fin.ofNat 16 i + 1 = Fin.ofNat 16 (i + 1) :=
    Fin.ext (by simp [Fin.val_add])
  rw [comp_X, comp_X, ZMod.card, hi1] at h
  rw [← basis_ofNat (by omega)]
  simp only [wSub, h, eval_add, eval_pow, eval_mul, eval_C, CharTwo.sub_eq_add]
  ring

/-- `subspaceRow i` is `W_i` at `e_i … e_13`. -/
theorem subspaceRow_eq : ∀ {i : ℕ}, i ≤ 13 →
    subspaceRow i = (List.range (14 - i)).map fun k ↦ wSub i (point (2 ^ (i + k)))
  | 0, _ => by simp [subspaceRow, logM, wSub_zero, point]
  | i + 1, hi => by
    rw [subspaceRow, subspaceRow_eq (by omega), show 14 - i = 13 - i + 1 by omega,
      List.range_succ_eq_map, show 14 - (i + 1) = 13 - i by omega]
    simp only [List.map_cons, List.map_map, List.headD_cons, List.drop_succ_cons, List.drop_zero,
      add_zero]
    refine List.map_congr_left fun k _ ↦ ?_
    simp only [Function.comp, Nat.succ_eq_add_one]
    rw [wSub_succ (by omega), show i + (k + 1) = i + 1 + k by ring]

/-- `Ŵ_s` at a point of index below `2^n`: the sum of its values at the basis elements `e_c`
over the bits `c` of the index. -/
theorem wHat_point_eq_sum (s : ℕ) {n b : ℕ} (hb : b < 2 ^ n) :
    wHat s (point b) = (((List.range n).filter b.testBit).map fun c ↦ wHat s (point (2 ^ c))).sum := by
  have h := map_point_mul (wHatHom s) 0 n b hb
  simpa only [pow_zero, mul_one, zero_add, wHatHom_apply] using h

/-! ## The statement's forms -/

/-- The points below `2^s` lie in CompPoly's `U s`, the span of `e_0 … e_(s-1)`. -/
theorem point_mem_U {s : ℕ} (hs : s < 16) {v : ℕ} (hv : v < 2 ^ s) :
    point v ∈ AdditiveNTT.U (ZMod 2) basis (Fin.ofNat 16 s) := by
  have h := map_point_mul (AddMonoidHom.id K) 0 s v hv
  simp only [pow_zero, mul_one, zero_add, AddMonoidHom.id_apply] at h
  rw [h]
  refine list_sum_mem fun y hy ↦ ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
  have hks : k < s := List.mem_range.mp (List.mem_filter.mp hk).1
  exact AdditiveNTT.β_lt_mem_U (ZMod 2) basis (Fin.ofNat 16 s)
    ⟨k, by simp [Nat.mod_eq_of_lt hs, hks]⟩

/-- **The statement's `W_s` is CompPoly's**: both are `∏_u (x + u)` over the span of
`e_0 … e_(s-1)`, whose elements are the points below `2^s`. -/
theorem subspacePolynomial_eq_wSub (j : Fin 13) (x : K) : subspacePolynomial j x = wSub j x := by
  obtain ⟨s, hj⟩ := j
  have hs : s < 16 := by omega
  let f : Fin (2 ^ s) → AdditiveNTT.U (ZMod 2) basis (Fin.ofNat 16 s) :=
    fun v ↦ ⟨point v, point_mem_U hs v.isLt⟩
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨fun a b h ↦ ?_, ?_⟩
    · have hlt : ∀ v : Fin (2 ^ s), (v : ℕ) < 2 ^ 64 :=
        fun v ↦ v.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact Fin.ext (ofBits_inj (hlt a) (hlt b) (congrArg Subtype.val h))
    · rw [Fintype.card_fin, AdditiveNTT.U_card, ZMod.card, Fin.val_ofNat, Nat.mod_eq_of_lt hs]
  rw [subspacePolynomial, List.prod_ofFn, wSub, AdditiveNTT.W, eval_prod]
  refine Fintype.prod_bijective f hf _ _ fun v ↦ ?_
  rw [eval_sub, eval_X, eval_C, CharTwo.sub_eq_add]

/-- The statement's `Ŵ_j` is `wHat j`. -/
theorem normW_eval (j : Fin 13) (x : K) : normalizedSubspacePolynomial j x = wHat j x := by
  rw [normalizedSubspacePolynomial, wHat_eq j (by omega), subspacePolynomial_eq_wSub,
    subspacePolynomial_eq_wSub]

/-- **The statement's `Ŵ_j` is CompPoly's `normalizedW`**, evaluated. -/
theorem normalizedSubspacePolynomial_eq_normalizedW (j : Fin 13) (x : K) :
    normalizedSubspacePolynomial j x =
      (AdditiveNTT.normalizedW (ZMod 2) basis (Fin.castLE (by omega) j)).eval x := by
  rw [normW_eval, show Fin.castLE (by omega) j = Fin.ofNat 16 j from
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : (j : ℕ) < 16)])]
  rfl

/-- The dual codeword as a `Finset` product. -/
theorem dualCodewordAt_eq_prod (z : E) (b : Fin (2 ^ logM)) :
    dualCodewordAt z b =
      ∏ j : Fin 13, (1 + z ^ 2 ^ (j : ℕ) * ι (normalizedSubspacePolynomial j (point b))) := by
  rw [dualCodewordAt, List.prod_ofFn]
  rfl

/-- The inner product as a `Finset` sum, the row's symbols as words of `E`. -/
theorem innerProduct_eq_sum (L : Fin (2 ^ logM) → E) (row : Row) :
    innerProduct L row = ∑ b, L b * rowE row b := by
  rw [innerProduct, List.sum_ofFn]
  rfl

/-- A product over `List.range` is one over `Finset.range`. -/
theorem prod_map_range {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∀ n, ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, prod_map_range f n,
      Finset.prod_range_succ]
    simp

end

end LeanDa
