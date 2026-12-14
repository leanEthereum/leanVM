/-
  LeanVM.Protocol.Whir.NovelBasis

  The novel polynomial basis `X_j = ∏_i Ŵ_i^{j_i}`, the evaluation domain `D_{κ,R}`, and the
  encoder `Enc_{κ,R}` of leanVM's binary Reed-Solomon code.
-/

module

public import LeanVM.Protocol.Whir.Subspace
import LeanVM.Parameters.Field

/-!
# The novel basis and the encoder

The leanVM specification at leanVM pin `127510d14c98ade4e8a97646c44fa7f1ff5e752d`: Annex B §B.2
"Reed-Solomon codes over binary fields" (`sec:binary-rs`,
`doc/leanvm/body/b-polynomial-commitment-scheme.tex`) and Annex D Definition `def:enc`
(`doc/leanvm/body/d-novel-basis.tex`; in Annex B until `127510d1`). The
definitions are the Annex's; the claims of `def:enc` are proved in `NovelSpan` and `NovelCode`.

* Cube points `u : Fin κ → Bool` are read bit `0` first: `bitsToNat u = ⟨u⟩ = Σ_i u_i 2^i`, and
  `bitsEquiv κ : (Fin κ → Bool) ≃ Fin (2^κ)` is the bijection, with inverse
  `j ↦ (i ↦ j.testBit i)`, CompPoly's table indexing.
* `novel j` is `X_j = ∏_i Ŵ_i^{j_i}`, with `deg X_j = j` for `j < 2^64` (`natDegree_novel`), and
  `novelAt j a` its computable evaluation.
* `domain κ R h` is `D_{κ,R} = ⟨e_0, …, e_{κ+R-1}⟩_{F₂} = {x_v = K.ofBits v | v < 2^(κ+R)}`, as an
  embedding `Fin (2^(κ+R)) ↪ E` through `ofK`; it needs `h : κ + R ≤ 64`.
* `enc κ R` is `Enc_{κ,R}`, `g ↦ (Σ_u g(u)·X_⟨u⟩(x_v))_v`, an `E`-linear map; the message is read
  directly as novel-basis coefficients. `encK κ R` is the same sum for a `K`-valued message.

The claims of `def:enc` and §B.2, for `κ + R ≤ 64`:

* `enc_eq_evalOnPoints` (`NovelCode`): `Enc_{κ,R}(g)` is the evaluation on `D_{κ,R}` of the
  message polynomial `msgPoly κ g = P_g = Σ_u g(u)·X_⟨u⟩`;
* `range_msgPoly` (`NovelSpan`): the `X_j`, `j < 2^κ`, span exactly the polynomials of degree
  `< 2^κ`;
* `range_enc` (`NovelCode`): the range of `Enc_{κ,R}` is ArkLib's
  `ReedSolomon.code (domain κ R h) (2^κ)`;
* `enc_injective` (`NovelCode`): `Enc_{κ,R}` is injective;
* `enc_ofK` (here): a `K`-valued message gives a `K`-valued word.

The rate `2^-R` is `2^κ / |D_{κ,R}|`; §B.2 assumes `R ≥ 1` (`def:enc` allows `R ≥ 0`), which none
of the statements here needs.

## Wrong readings excluded

* `⟨u⟩` reads `u 0` as the *low* bit. Reading it high bit first is a different encoder (the
  negative test in `LeanVMTests.Protocol.Whir.NovelBasis`).
* No change of basis is applied to the message: `g(u)` is the coefficient of `X_⟨u⟩`, not of the
  monomial `X^⟨u⟩`.
* The domain is the subspace `U_{κ+R}` itself, not a coset of it and not a multiplicative group.
-/

namespace LeanVM.Protocol.Whir

open LeanVM.Parameters Polynomial

@[expose] public section

/-! ## Cube points as integers -/

/-- `⟨u⟩ = Σ_i u_i 2^i`, the integer whose bits are `u`, bit `0` first. -/
def bitsToNat {κ : ℕ} (u : Fin κ → Bool) : ℕ := ∑ i, (u i).toNat * 2 ^ (i : ℕ)

/-- The bijection `u ↦ ⟨u⟩` between cube points and `Fin (2^κ)`. -/
def bitsEquiv (κ : ℕ) : (Fin κ → Bool) ≃ Fin (2 ^ κ) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

/-- `bitsEquiv` sends `u` to `⟨u⟩`. -/
theorem bitsEquiv_val {κ : ℕ} (u : Fin κ → Bool) : (bitsEquiv κ u : ℕ) = bitsToNat u := by
  rw [bitsEquiv, Equiv.trans_apply, finFunctionFinEquiv_apply, bitsToNat]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_symm, Equiv.refl_apply]
  cases u i <;> rfl

/-- A sum over the cube is a sum over `range (2^κ)`, through `⟨u⟩`. -/
theorem sum_cube_eq_range {M : Type*} [AddCommMonoid M] {κ : ℕ} (f : ℕ → M) :
    ∑ u : Fin κ → Bool, f (bitsToNat u) = ∑ j ∈ Finset.range (2 ^ κ), f j := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv (bitsEquiv κ) _ _ fun u ↦ by rw [bitsEquiv_val]

/-- The inverse of `bitsEquiv` reads the bits of an index. -/
theorem bitsEquiv_symm_apply {κ : ℕ} (j : Fin (2 ^ κ)) (i : Fin κ) :
    (bitsEquiv κ).symm j i = (j : ℕ).testBit i := by
  rw [bitsEquiv, Equiv.symm_trans_apply, Nat.testBit_eq_decide_div_mod_eq]
  simp only [Equiv.arrowCongr_symm, Equiv.symm_symm, Equiv.arrowCongr_apply, Equiv.coe_refl,
    Function.comp_apply, id_eq]
  have h := finFunctionFinEquiv_symm_apply_val j i
  rcases Nat.mod_two_eq_zero_or_one ((j : ℕ) / 2 ^ (i : ℕ)) with h2 | h2
  · have : finFunctionFinEquiv.symm j i = 0 := Fin.ext (by rw [h, h2]; rfl)
    rw [this, h2]
    rfl
  · have : finFunctionFinEquiv.symm j i = 1 := Fin.ext (by rw [h, h2]; rfl)
    rw [this, h2]
    rfl

/-- `⟨u⟩ < 2^κ`. -/
theorem bitsToNat_lt {κ : ℕ} (u : Fin κ → Bool) : bitsToNat u < 2 ^ κ := by
  rw [← bitsEquiv_val]
  exact (bitsEquiv κ u).isLt

/-- Bit `i` of `⟨u⟩` is `u i`. -/
theorem testBit_bitsToNat {κ : ℕ} (u : Fin κ → Bool) (i : Fin κ) :
    (bitsToNat u).testBit i = u i := by
  rw [← bitsEquiv_val, ← bitsEquiv_symm_apply, Equiv.symm_apply_apply]

/-- The bits of `j < 2^κ` read back to `j`. -/
theorem bitsToNat_testBit {κ j : ℕ} (hj : j < 2 ^ κ) :
    bitsToNat (fun i : Fin κ ↦ j.testBit i) = j := by
  have h := bitsEquiv_val ((bitsEquiv κ).symm ⟨j, hj⟩)
  rw [Equiv.apply_symm_apply, show (bitsEquiv κ).symm ⟨j, hj⟩ = fun i : Fin κ ↦ j.testBit i from
    funext fun i ↦ bitsEquiv_symm_apply _ i] at h
  exact h.symm

/-! ## The novel basis -/

/-- The novel basis polynomial `X_j = ∏_i Ŵ_i^{j_i}`, over the 64 bits a word can have. -/
noncomputable def novel (j : ℕ) : K[X] :=
  ∏ i ∈ Finset.range 64, if j.testBit i then normVanishing i else 1

/-- `X_j(a)`, computed from the products. -/
def novelAt (j : ℕ) (a : K) : K :=
  ∏ i ∈ Finset.range 64, if j.testBit i then normVanishingAt i a else 1

/-- `novelAt` evaluates `novel`. -/
@[simp] theorem eval_novel (j : ℕ) (a : K) : (novel j).eval a = novelAt j a := by
  rw [novel, novelAt, eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split <;> simp

/-- On a cube point of dimension `κ ≤ 64` only the first `κ` factors remain. -/
private theorem prod_range_testBit {M : Type*} [CommMonoid M] {κ : ℕ} (hκ : κ ≤ 64)
    (u : Fin κ → Bool) (f : ℕ → M) :
    ∏ i ∈ Finset.range 64, (if (bitsToNat u).testBit i then f i else 1) =
      ∏ i : Fin κ, if u i then f i else 1 := by
  rw [← Finset.prod_subset (Finset.range_subset_range.mpr hκ), Finset.prod_range]
  · exact Finset.prod_congr rfl fun i _ ↦ by rw [testBit_bitsToNat]
  · intro i _ hi
    have hi' : κ ≤ i := not_lt.mp (Finset.mem_range.not.mp hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsToNat_lt u)
      (Nat.pow_le_pow_right (by norm_num) hi'))]
    rfl

/-- `X_⟨u⟩(a) = ∏_{i<κ} Ŵ_i(a)^{u_i}` for a cube point of dimension `κ ≤ 64`. -/
theorem novelAt_bitsToNat {κ : ℕ} (hκ : κ ≤ 64) (u : Fin κ → Bool) (a : K) :
    novelAt (bitsToNat u) a = ∏ i : Fin κ, if u i then normVanishingAt i a else 1 :=
  prod_range_testBit hκ u _

/-- `X_j ≠ 0`. -/
theorem novel_ne_zero (j : ℕ) : novel j ≠ 0 := by
  rw [novel, Finset.prod_ne_zero_iff]
  intro i hi
  split
  · exact normVanishing_ne_zero (Finset.mem_range.mp hi)
  · exact one_ne_zero

/-- `deg X_j = j` for `j < 2^64`: the `X_j`, `j < 2^κ`, are a triangular basis. -/
theorem natDegree_novel {j : ℕ} (hj : j < 2 ^ 64) : (novel j).natDegree = j := by
  rw [novel, natDegree_prod _ _ fun i hi ↦ by
    split
    · exact normVanishing_ne_zero (Finset.mem_range.mp hi)
    · exact one_ne_zero]
  conv_rhs => rw [← bitsToNat_testBit hj]
  rw [bitsToNat, ← Finset.sum_range (fun i ↦ (j.testBit i).toNat * 2 ^ i)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  split
  · rename_i h
    rw [natDegree_normVanishing (Finset.mem_range.mp hi), h]
    simp
  · rename_i h
    simp [h]

/-! ## The domain and the encoder -/

/-- `D_{κ,R} = {x_v = K.ofBits v | v < 2^(κ+R)}` in `E`, for `κ + R ≤ 64`. -/
def domain (κ R : ℕ) (h : κ + R ≤ 64) : Fin (2 ^ (κ + R)) ↪ E where
  toFun v := ofK (K.ofBits v)
  inj' := by
    intro a b hab
    have hle : 2 ^ (κ + R) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) h
    exact Fin.ext (K.ofBits_injOn (show (a : ℕ) < 2 ^ 64 from lt_of_lt_of_le a.isLt hle)
      (show (b : ℕ) < 2 ^ 64 from lt_of_lt_of_le b.isLt hle) (ofK_injective hab))

/-- `Enc_{κ,R}(g) = (Σ_u g(u)·X_⟨u⟩(x_v))_{v < 2^(κ+R)}`. -/
def enc (κ R : ℕ) : ((Fin κ → Bool) → E) →ₗ[E] (Fin (2 ^ (κ + R)) → E) where
  toFun g v := ∑ u, g u * ofK (novelAt (bitsToNat u) (K.ofBits v))
  map_add' g h := by
    funext v
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c g := by
    funext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- The defining sum of `enc`. -/
theorem enc_apply (κ R : ℕ) (g : (Fin κ → Bool) → E) (v : Fin (2 ^ (κ + R))) :
    enc κ R g v = ∑ u, g u * ofK (novelAt (bitsToNat u) (K.ofBits v)) := rfl

/-- The encoder on a `K`-valued message. -/
def encK (κ R : ℕ) (g : (Fin κ → Bool) → K) (v : Fin (2 ^ (κ + R))) : K :=
  ∑ u, g u * novelAt (bitsToNat u) (K.ofBits v)

/-- A `K`-valued message gives a `K`-valued word: `encK` lifted. -/
theorem enc_ofK (κ R : ℕ) (g : (Fin κ → Bool) → K) :
    enc κ R (fun u ↦ ofK (g u)) = fun v ↦ ofK (encK κ R g v) := by
  funext v
  rw [enc_apply, encK]
  change _ = algebraMap K E _
  rw [map_sum]
  exact Finset.sum_congr rfl fun u _ ↦ (ofK_mul _ _).symm

/-! ## The message polynomial -/

/-- `X_j` over `E`. -/
noncomputable abbrev novelE (j : ℕ) : E[X] := (novel j).map (algebraMap K E)

/-- `P_g = Σ_u g(u)·X_⟨u⟩`, the polynomial whose evaluations are the codeword. -/
noncomputable def msgPoly (κ : ℕ) : ((Fin κ → Bool) → E) →ₗ[E] E[X] where
  toFun g := ∑ u, g u • novelE (bitsToNat u)
  map_add' g h := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c g := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
    mul_smul]

end
end LeanVM.Protocol.Whir
