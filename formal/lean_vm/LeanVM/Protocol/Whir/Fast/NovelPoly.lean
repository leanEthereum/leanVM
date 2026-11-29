/-
  LeanVM.Protocol.Whir.Fast.NovelPoly

  Polynomials over `K` by their novel-basis coefficients: evaluation on a subspace by the
  additive NTT, interpolation by its inverse, and products through the transforms.
-/

module

public import LeanVM.Prover.Ntt
public import LeanVM.Protocol.Extraction.Extractor
import LeanVM.Protocol.Extraction.Novel
import LeanVM.ToMathlib.Array

/-!
# Novel-basis polynomials and the transforms

An array `c` of `K` stands for the polynomial `novelPoly c = Σ_j c[j]·X_j` in the novel basis
`X_j = novel j` (Annex D); an array is read with `getD _ 0`, so a short array is a zero-padded one
(`novelPoly_congr`). The basis is triangular, `deg X_j = j` below `2^64`, so the polynomials of
degree `< n` are exactly the arrays of size `n` (`exists_novelPoly`), with zero coefficients past
the degree (`getD_eq_zero_of_degree_lt`).

* `evalOn ht m R c`: the values on `U_{m+R}` (the forward NTT `Prover.ntt`,
  `O((m+R)·2^(m+R))`), `evalOn_getD`;
* `interp m y`: the coefficients from the values on `U_m` (the inverse NTT `Extraction.novelInv`,
  `O(m·2^m)`), `novelPoly_interp`;
* `mulOn ht k a b`: the product by three transforms on `U_k`, `novelPoly_mulOn`, when the
  product's degree is below `2^k`.

The forward transform's twiddles come from the table `ht` of `Ŵ_c(e_m)`, an argument built once
by the caller (`Prover.hatAt` rebuilds `hatTable` on every compiled call): `Ŵ_c` is additive and
`x_p = Σ_{b ∈ bits p} e_b`, so its values come from its row by doubling, one addition a point
(`spanArr`, `nttTwiddlesF`, `nttTwiddlesF_eq`). The theorems are stated at `ht = hatTable`.
-/

namespace LeanVM.Protocol.Whir.Fast

open LeanVM.Parameters LeanVM.Prover Polynomial Finset

@[expose] public section

/-! ## Coefficient arrays -/

/-- The polynomial with novel-basis coefficients `c`: `Σ_j c[j]·X_j`. -/
noncomputable def novelPoly (c : Array K) : K[X] :=
  ∑ j ∈ range c.size, C (c.getD j 0) * novel j

theorem getD_eq_zero_of_size_le {c : Array K} {j : ℕ} (h : c.size ≤ j) : c.getD j 0 = 0 := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]

/-- The sum may run past the array's end. -/
theorem novelPoly_eq_sum {c : Array K} {n : ℕ} (h : c.size ≤ n) :
    novelPoly c = ∑ j ∈ range n, C (c.getD j 0) * novel j := by
  refine sum_subset (range_subset_range.mpr h) fun j _ hj ↦ ?_
  rw [getD_eq_zero_of_size_le (not_lt.mp (mem_range.not.mp hj)), C_0, zero_mul]

/-- Arrays equal up to zero padding give the same polynomial. -/
theorem novelPoly_congr {c d : Array K} (h : ∀ j, c.getD j 0 = d.getD j 0) :
    novelPoly c = novelPoly d := by
  rw [novelPoly_eq_sum (le_max_left c.size d.size), novelPoly_eq_sum (le_max_right c.size d.size)]
  simp only [h]

theorem eval_novelPoly (c : Array K) (a : K) :
    (novelPoly c).eval a = ∑ j ∈ range c.size, c.getD j 0 * novelAt j a := by
  simp [novelPoly, eval_finsetSum]

/-! ## The basis is triangular -/

theorem degree_novel {j : ℕ} (hj : j < 2 ^ 64) : (novel j).degree = j := by
  rw [degree_eq_natDegree (novel_ne_zero j), natDegree_novel hj]

/-- `Σ_{j<n} f_j·X_j` has degree below `n`. -/
theorem degree_sum_novel_lt (f : ℕ → K) {n : ℕ} (hn : n ≤ 2 ^ 64) :
    (∑ j ∈ range n, C (f j) * novel j).degree < n := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  have hj' := mem_range.mp hj
  rw [mem_degreeLT, ← smul_eq_C_mul]
  exact (degree_smul_le _ _).trans_lt (by rw [degree_novel (by omega)]; exact_mod_cast hj')

/-- `Σ_{j≤n} f_j·X_j` has degree `n` when `f_n ≠ 0`. -/
theorem degree_sum_novel_succ (f : ℕ → K) {n : ℕ} (hn : n < 2 ^ 64) (hf : f n ≠ 0) :
    (∑ j ∈ range (n + 1), C (f j) * novel j).degree = n := by
  have htop : (C (f n) * novel n).degree = n := by rw [degree_C_mul hf, degree_novel hn]
  have hlt : (∑ j ∈ range n, C (f j) * novel j).degree < (C (f n) * novel n).degree := by
    rw [htop]
    exact degree_sum_novel_lt f hn.le
  rw [sum_range_succ, degree_add_eq_right_of_degree_lt hlt, htop]

/-- The coefficients of `Σ_{j<N} f_j·X_j` past its degree vanish. -/
theorem eq_zero_of_degree_sum_novel_lt (f : ℕ → K) {m : ℕ} :
    ∀ N ≤ 2 ^ 64, (∑ j ∈ range N, C (f j) * novel j).degree < m →
      ∀ j, m ≤ j → j < N → f j = 0
  | 0, _, _, j, _, hj => absurd hj (Nat.not_lt_zero j)
  | N + 1, hN, h, j, hmj, hj => by
    have hfN : m ≤ N → f N = 0 := fun hmN ↦ by
      by_contra hf
      rw [degree_sum_novel_succ f (by omega) hf] at h
      exact absurd (by exact_mod_cast h : N < m) (by omega)
    have hrest : (∑ j ∈ range N, C (f j) * novel j).degree < m := by
      by_cases hmN : m ≤ N
      · rwa [sum_range_succ, hfN hmN, C_0, zero_mul, add_zero] at h
      · exact (degree_sum_novel_lt f (by omega)).trans_le (by exact_mod_cast (by omega : N ≤ m))
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact eq_zero_of_degree_sum_novel_lt f N (by omega) hrest j hmj hj
    · exact hfN hmj

theorem degree_novelPoly_lt {c : Array K} (hc : c.size ≤ 2 ^ 64) :
    (novelPoly c).degree < c.size :=
  degree_sum_novel_lt _ hc

theorem natDegree_novelPoly_lt {c : Array K} (hc : c.size ≤ 2 ^ 64) (h0 : novelPoly c ≠ 0) :
    (novelPoly c).natDegree < c.size :=
  (natDegree_lt_iff_degree_lt h0).mpr (degree_novelPoly_lt hc)

/-- Coefficients past the degree vanish. -/
theorem getD_eq_zero_of_degree_lt {c : Array K} (hc : c.size ≤ 2 ^ 64) {n : ℕ}
    (h : (novelPoly c).degree < n) {j : ℕ} (hj : n ≤ j) : c.getD j 0 = 0 := by
  by_cases hjc : j < c.size
  · exact eq_zero_of_degree_sum_novel_lt (c.getD · 0) c.size hc h j hj hjc
  · exact getD_eq_zero_of_size_le (not_lt.mp hjc)

theorem getD_push_lt {c : Array K} (a : K) {j : ℕ} (hj : j < c.size) :
    (c.push a).getD j 0 = c.getD j 0 := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, hj.ne]

theorem getD_push_size (c : Array K) (a : K) : (c.push a).getD c.size 0 = a := by
  simp [Array.getD_eq_getD_getElem?]

/-- Every polynomial of degree `< n ≤ 2^64` has `n` novel coefficients. -/
theorem exists_novelPoly_of_le :
    ∀ {n : ℕ}, n ≤ 2 ^ 64 → ∀ {P : K[X]}, P.degree < n →
      ∃ c : Array K, c.size = n ∧ novelPoly c = P
  | 0, _, P, hP => by
    refine ⟨#[], rfl, ?_⟩
    rw [show novelPoly #[] = 0 from sum_range_zero _]
    by_contra hne
    exact absurd hP (not_lt.mpr (by exact_mod_cast zero_le_degree_iff.mpr (Ne.symm hne)))
  | n + 1, hn, P, hP => by
    have hn' : n < 2 ^ 64 := by omega
    have hdeg := natDegree_novel hn'
    set a := P.coeff n / (novel n).leadingCoeff
    have hQ : (P - C a * novel n).degree < n := by
      rw [degree_lt_iff_coeff_zero]
      intro i hi
      rw [coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le hi with rfl | hi
      · rw [show (novel n).coeff n = (novel n).leadingCoeff by rw [leadingCoeff, hdeg],
          div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr (novel_ne_zero _)), sub_self]
      · rw [(degree_lt_iff_coeff_zero P (n + 1)).mp hP i hi,
          coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
    obtain ⟨c, hc, hcQ⟩ := exists_novelPoly_of_le hn'.le hQ
    have hpush : novelPoly (c.push a) = novelPoly c + C a * novel n := by
      rw [novelPoly_eq_sum (n := n + 1) (by rw [Array.size_push, hc]), sum_range_succ,
        novelPoly_eq_sum hc.le, ← hc, getD_push_size]
      congr 1
      exact sum_congr rfl fun j hj ↦ by rw [getD_push_lt a (mem_range.mp hj)]
    exact ⟨c.push a, by rw [Array.size_push, hc], by rw [hpush, hcQ, sub_add_cancel]⟩

/-- Every polynomial of degree `< 2^m` has `2^m` novel coefficients (`m ≤ 64`). -/
theorem exists_novelPoly {m : ℕ} (hm : m ≤ 64) {P : K[X]} (hP : P.degree < 2 ^ m) :
    ∃ c : Array K, c.size = 2 ^ m ∧ novelPoly c = P :=
  exists_novelPoly_of_le (Nat.pow_le_pow_right (by norm_num) hm) hP

/-! ## Small polynomials -/

/-- `X_0 = 1`. -/
theorem novel_zero : novel 0 = 1 := by
  simp [novel]

/-- `X_1 = Ŵ_0 = X`. -/
theorem novel_one : novel 1 = X := by
  rw [novel, prod_eq_single 0
    (fun i _ hi ↦ by simp [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow hi)]) (by simp)]
  simp [normVanishing, vanishing_zero, vanishingAt, basisVec_zero]

/-- `#[a, 1]` is `X − a` (characteristic two). -/
theorem novelPoly_pair (a : K) : novelPoly #[a, 1] = X - C a := by
  simp [novelPoly, sum_range_succ, novel_zero, novel_one, sub_eq_add_neg, CharTwo.neg_eq,
    add_comm]

theorem novelPoly_one : novelPoly #[1] = 1 := by
  simp [novelPoly, novel_zero]

/-! ## The twiddles from the table -/

/-- `Σ_{b < N, bit b of p} row[o + b]` for every `p < 2^N`: the values below `2^N`, then again
plus `row[o + N]`. -/
def spanArr (row : Array K) (o : ℕ) : ℕ → Array K
  | 0 => #[0]
  | N + 1 =>
    let a := spanArr row o N
    let r := row.getD (o + N) 0
    Array.ofFn (n := 2 ^ (N + 1)) fun p ↦
      if p.val < 2 ^ N then a.getD p 0 else a.getD (p - 2 ^ N) 0 + r

theorem spanArr_getD (row : Array K) (o : ℕ) : ∀ N {p : ℕ}, p < 2 ^ N →
    (spanArr row o N).getD p 0 = ∑ b ∈ range N, if p.testBit b then row.getD (o + b) 0 else 0
  | 0, p, hp => by
    obtain rfl : p = 0 := by simpa using hp
    rfl
  | N + 1, p, hp => by
    rw [spanArr, Array.getD_ofFn _ hp, sum_range_succ]
    dsimp only
    by_cases h : p < 2 ^ N
    · rw [ite_eq_left h, spanArr_getD row o N h, Nat.testBit_lt_two_pow h,
        ite_eq_right Bool.false_ne_true, add_zero]
    · have hq : p - 2 ^ N < 2 ^ N := by rw [pow_succ] at hp; omega
      have hp' : p = 2 ^ N + (p - 2 ^ N) := by omega
      rw [ite_eq_right h, spanArr_getD row o N hq, hp', Nat.testBit_two_pow_add_eq,
        Nat.testBit_lt_two_pow hq, Nat.add_sub_cancel_left, Bool.not_false, ite_eq_left rfl]
      congr 1
      refine sum_congr rfl fun b hb ↦ ?_
      rw [Nat.testBit_two_pow_add_gt (mem_range.mp hb)]

theorem size_spanArr (row : Array K) (o : ℕ) : ∀ N, (spanArr row o N).size = 2 ^ N
  | 0 => rfl
  | N + 1 => by rw [spanArr, Array.size_ofFn]

theorem spanArr_eq_ofFn (row : Array K) (o N : ℕ) : spanArr row o N =
    Array.ofFn (n := 2 ^ N) fun p ↦
      ∑ b ∈ range N, if p.val.testBit b then row.getD (o + b) 0 else 0 := by
  refine Array.ext (by rw [size_spanArr, Array.size_ofFn]) fun p h1 h2 ↦ ?_
  rw [Array.getElem_ofFn, ← spanArr_getD row o N (by rwa [size_spanArr] at h1),
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Option.getD_some]

/-- Bits of `p < 2^N` past `N` add nothing. -/
theorem sum_bits_of_lt {p N M : ℕ} (hp : p < 2 ^ N) (hNM : N ≤ M) (f : ℕ → K) :
    ∑ b ∈ range M, (if p.testBit b then f b else 0) =
      ∑ b ∈ range N, if p.testBit b then f b else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNM
  rw [sum_range_add, add_eq_left]
  refine sum_eq_zero fun j _ ↦ ?_
  rw [Nat.testBit_lt_two_pow (hp.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
    ite_eq_right Bool.false_ne_true]

theorem hatAt_eq_sum (c p : ℕ) :
    hatAt c p = ∑ m ∈ range 64, if p.testBit m then (hatTable.getD c #[]).getD m 0 else 0 := by
  rw [hatAt, Enc.foldl_range_ite, zero_add]

/-- The twiddles of the stages `i < κ` of a transform on `2^N` positions (`nttTwiddles`):
block `b` of stage `i` is `Ŵ_i(x_{b·2^(i+1)}) = Σ_{j ∈ bits b} Ŵ_i(e_{i+1+j})`. -/
def nttTwiddlesF (ht : Array (Array K)) (N κ : ℕ) : Array (Array K) :=
  Array.ofFn (n := κ) fun i ↦ spanArr (ht.getD i #[]) (i + 1) (N - (i + 1))

theorem hatAt_mul_two_pow {s N b : ℕ} (c : ℕ) (hsN : s ≤ N) (hN : N ≤ 64) (hb : b < 2 ^ (N - s)) :
    hatAt c (b * 2 ^ s) = ∑ j ∈ range (N - s),
      if b.testBit j then (hatTable.getD c #[]).getD (s + j) 0 else 0 := by
  rw [hatAt_eq_sum, show 64 = s + (64 - s) by omega, sum_range_add]
  rw [sum_eq_zero fun m hm ↦ by
    rw [Nat.testBit_mul_two_pow, decide_eq_false (by simpa using hm), Bool.false_and,
      ite_eq_right Bool.false_ne_true], zero_add, ← sum_bits_of_lt (M := 64 - s) hb (by omega)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Nat.testBit_mul_two_pow, decide_eq_true (by omega), Bool.true_and, Nat.add_sub_cancel_left]

theorem nttTwiddlesF_eq {N κ : ℕ} (hN : N ≤ 64) (hκ : κ ≤ N) :
    nttTwiddlesF hatTable N κ = nttTwiddles N κ := by
  unfold nttTwiddlesF nttTwiddles stageTwiddles
  congr 1
  funext i
  rw [spanArr_eq_ofFn]
  congr 1
  funext b
  rw [hatAt_mul_two_pow i (by omega) hN b.isLt]

/-! ## Evaluation on a subspace -/

/-- The values on `U_{m+R}` of the polynomial with `2^m` coefficients `c` (the forward NTT), the
twiddles from the table `ht`. -/
def evalOn (ht : Array (Array K)) (m R : ℕ) (c : Array K) : Array K :=
  ntt (nttTwiddlesF ht (m + R) m) m R c

theorem size_evalOn (ht : Array (Array K)) (m R : ℕ) (c : Array K) :
    (evalOn ht m R c).size = 2 ^ (m + R) :=
  Enc.size_ntt_go _ _ _ _ _ Array.size_ofFn

/-- A sum over the cube is the sum over the integers below `2^κ`. -/
theorem sum_cube_eq_range {κ : ℕ} (f : ℕ → K) :
    ∑ u : Fin κ → Bool, f (bitsToNat u) = ∑ j ∈ range (2 ^ κ), f j := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv (bitsEquiv κ) _ _ fun u ↦ by rw [bitsEquiv_val]

/-- **The forward transform evaluates**: entry `p` of `evalOn m R c` is `P_c(x_p)`. -/
theorem evalOn_getD {m R : ℕ} (hm : m + R ≤ 64) {c : Array K} (hc : c.size ≤ 2 ^ m) {p : ℕ}
    (hp : p < 2 ^ (m + R)) :
    (evalOn hatTable m R c).getD p 0 = (novelPoly c).eval (K.ofBits p) := by
  rw [evalOn, nttTwiddlesF_eq hm (by omega), Enc.ntt_getD (by omega) c hp, Complete.encKAt,
    sum_cube_eq_range (fun j ↦ c.getD j 0 * novelAt j (K.ofBits p)), novelPoly_eq_sum hc]
  simp [eval_finsetSum]

/-! ## Interpolation -/

/-- The coefficients of the polynomial with values `y` on `U_m` (the inverse NTT). -/
def interp (m : ℕ) (y : Array K) : Array K := LeanVM.Extraction.novelInv m y

theorem size_interp {m : ℕ} {y : Array K} (hy : y.size = 2 ^ m) : (interp m y).size = 2 ^ m :=
  LeanVM.Extraction.NovelProofs.size_novelInv y hy

/-- **The inverse transform interpolates**: from the values on `U_m` of a polynomial of degree
`< 2^m`, its coefficients. -/
theorem novelPoly_interp {m : ℕ} (hm : m ≤ 64) {y : Array K} (hy : y.size = 2 ^ m) {P : K[X]}
    (hP : P.degree < 2 ^ m) (hv : ∀ v < 2 ^ m, y.getD v 0 = P.eval (K.ofBits v)) :
    novelPoly (interp m y) = P := by
  obtain ⟨c, hc, rfl⟩ := exists_novelPoly hm hP
  have h := LeanVM.Extraction.NovelProofs.novelInv_eval hm (fun j ↦ c.getD j 0) y hy
    fun v hv' ↦ by
      rw [hv v hv', eval_novelPoly, hc]
      rfl
  rw [interp, h]
  refine novelPoly_congr fun j ↦ ?_
  by_cases hj : j < 2 ^ m
  · rw [Array.getD_ofFn _ hj]
  · rw [getD_eq_zero_of_size_le (by rw [Array.size_ofFn]; omega),
      getD_eq_zero_of_size_le (by omega)]

/-! ## Products -/

/-- **The product by the transform** on `U_k`: both factors evaluated, multiplied pointwise,
interpolated; three transforms of `2^k` points. -/
def mulOn (ht : Array (Array K)) (k : ℕ) (a b : Array K) : Array K :=
  let tws := nttTwiddlesF ht k k
  let fa := ntt tws k 0 a
  let fb := ntt tws k 0 b
  interp k (Array.ofFn (n := 2 ^ k) fun v ↦ fa.getD v 0 * fb.getD v 0)

theorem mulOn_eq (ht : Array (Array K)) (k : ℕ) (a b : Array K) :
    mulOn ht k a b = interp k (Array.ofFn (n := 2 ^ k) fun v ↦
      (evalOn ht k 0 a).getD v 0 * (evalOn ht k 0 b).getD v 0) := rfl

theorem size_mulOn (ht : Array (Array K)) (k : ℕ) (a b : Array K) :
    (mulOn ht k a b).size = 2 ^ k :=
  size_interp Array.size_ofFn

/-- The product of two arrays' polynomials has degree below `2^k` when their sizes sum to at
most `2^k + 1`. -/
theorem degree_mul_novelPoly_lt {k : ℕ} (hk : k ≤ 64) {a b : Array K} (ha : a.size ≤ 2 ^ k)
    (hb : b.size ≤ 2 ^ k) (hab : a.size + b.size ≤ 2 ^ k + 1) :
    (novelPoly a * novelPoly b).degree < 2 ^ k := by
  have h64 : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hk
  by_cases h1 : novelPoly a = 0
  · rw [h1, zero_mul, degree_zero]
    exact WithBot.bot_lt_coe _
  by_cases h2 : novelPoly b = 0
  · rw [h2, mul_zero, degree_zero]
    exact WithBot.bot_lt_coe _
  have := natDegree_novelPoly_lt (ha.trans h64) h1
  have := natDegree_novelPoly_lt (hb.trans h64) h2
  rw [degree_mul, degree_eq_natDegree h1, degree_eq_natDegree h2]
  exact_mod_cast (by omega : (novelPoly a).natDegree + (novelPoly b).natDegree < 2 ^ k)

/-- **Products through the transform**: `mulOn k a b` holds the coefficients of `P_a·P_b`. -/
theorem novelPoly_mulOn {k : ℕ} (hk : k ≤ 64) {a b : Array K} (ha : a.size ≤ 2 ^ k)
    (hb : b.size ≤ 2 ^ k) (hab : a.size + b.size ≤ 2 ^ k + 1) :
    novelPoly (mulOn hatTable k a b) = novelPoly a * novelPoly b := by
  rw [mulOn_eq]
  refine novelPoly_interp hk Array.size_ofFn (degree_mul_novelPoly_lt hk ha hb hab)
    fun v hv ↦ ?_
  rw [Array.getD_ofFn _ hv, evalOn_getD (by omega) ha hv, evalOn_getD (by omega) hb hv, eval_mul]

end
end LeanVM.Protocol.Whir.Fast
