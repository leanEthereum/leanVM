module

public import Common.FieldLaws
public import Common.FieldBridgeK
public import Common.FieldModulus
public import CompPoly.Fields.Extension

/-!
# The statement's fields are CompPoly's

`K` is CompPoly's `BF64` and `E` its extension `Ext eParams` by `y^2 + x·y + 1`, as fields:
`K.ringEquivBF` and `E.ringEquivExt` carry every operation of the statement to CompPoly's
(`K.toBF_mul`, `E.toExt_mul`). The fields' laws are `Common.FieldLaws`'; a module imports this one
only where its proof reads CompPoly.
-/

@[expose] public section

namespace LeanVM.Parameters

open CompPoly.Extension Polynomial

/-! ## `K` is `BF64` -/

/-- `K` and `BF64`, as sets. -/
def K.equivBF : K ≃ BF64 := ⟨K.toBF, K.ofBF, K.ofBF_toBF, K.toBF_ofBF⟩

/-- `K` and `BF64`, as fields. -/
def K.ringEquivBF : K ≃+* BF64 :=
  { K.equivBF with
    map_mul' := K.toBF_mul
    map_add' := K.toBF_add }

theorem K.nat_card : Nat.card K = 2 ^ 64 := by
  rw [Nat.card_congr K.equivBF, BF64.nat_card_bf64]

/-! ## `E`'s modulus -/

/-- The modulus `y^2 + x·y + 1` of `E` over `K`, over `BF64`. -/
noncomputable def ePoly : Polynomial BF64 := X ^ 2 + C g.toBF * X + 1

/-- Parameters of `BF64[y]/(y^2 + x·y + 1)`: degree two, the lower coefficients `(1, x)`. -/
def eParams : ExtensionParams BF64 where
  d := 2
  two_le := le_rfl
  lower := #v[1, g.toBF]
  q := 2 ^ 64

instance : Fact (Nat.card BF64 = eParams.q) := ⟨BF64.nat_card_bf64⟩

/-- The parameters' defining polynomial is `y^2 + x·y + 1`. -/
theorem eParams_poly : eParams.poly = ePoly := by
  have h0 : eParams.lowerCoeff ⟨0, by decide⟩ = 1 := rfl
  have h1 : eParams.lowerCoeff ⟨1, by decide⟩ = g.toBF := rfl
  rw [ExtensionParams.poly, ePoly]
  show X ^ 2 + (∑ i : Fin 2, C (eParams.lowerCoeff i) * X ^ (i : ℕ)) = X ^ 2 + C g.toBF * X + 1
  rw [Fin.sum_univ_two, show eParams.lowerCoeff (0 : Fin 2) = 1 from h0,
    show eParams.lowerCoeff (1 : Fin 2) = g.toBF from h1]
  simp only [map_one, pow_zero, Fin.val_zero, Fin.val_one, pow_one, one_mul]
  ring

/-- `y^2 + x·y + 1` is irreducible over `K`. -/
theorem ePoly_irreducible : Irreducible ePoly := FieldModulus.irreducible

instance : Fact (Irreducible eParams.poly) := ⟨eParams_poly ▸ ePoly_irreducible⟩

/-! ## Degree-two products -/

/-- `X^(k + 1) mod f` is `X · (X^k mod f)`, reduced. -/
private theorem monomialMod_succ' {F : Type} [Ring F] {P : ExtensionParams F} (k : ℕ) :
    (Ext.monomialMod (k + 1) : Ext P) = Ext.shiftReduce (Ext.monomialMod k) := by
  rw [Ext.monomialMod, Ext.monomialMod, Function.iterate_succ_apply']

/-- Below the degree, `X^k mod f` is `X^k`. -/
private theorem coeffNat_monomialMod_of_lt {F : Type} [Ring F] {P : ExtensionParams F}
    {k m : ℕ} (hk : k < P.d) (hm : m < P.d) :
    Ext.coeffNat (Ext.monomialMod k : Ext P) m = if k = m then 1 else 0 := by
  induction k generalizing m with
  | zero =>
    rw [Ext.coeffNat_of_lt _ hm, show (Ext.monomialMod 0 : Ext P) = 1 from rfl, Ext.coeff_one]
    simp [eq_comm]
  | succ k ih =>
    rw [monomialMod_succ', Ext.coeffNat_of_lt _ hm, Ext.coeff_shiftReduce,
      ih (by omega) (show P.d - 1 < P.d by omega), ite_eq_right (show k ≠ P.d - 1 by omega),
      zero_mul, sub_zero]
    by_cases h1 : m = 0
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      rw [ih (by omega) (by omega)]
      by_cases h2 : k + 1 = m
      · rw [ite_eq_left (show k = m - 1 by omega), ite_eq_left h2]
      · simp [h2, show k ≠ m - 1 by omega]

/-- The product at degree two: `x_0, x_1` times `y_0, y_1`, the coefficient of `X^2` reduced by
`monomialMod`. -/
private def extMulQuad {F : Type} [Ring F] {P : ExtensionParams F} (h : P.d = 2)
    (x y : Ext P) : Ext P :=
  let x0 := Ext.coeffNat x 0
  let x1 := Ext.coeffNat x 1
  let y0 := Ext.coeffNat y 0
  let y1 := Ext.coeffNat y 1
  let c2 := x1 * y1
  let t2 : Ext P := Ext.monomialMod 2
  Ext.ofVector ⟨#[x0 * y0 + c2 * Ext.coeffNat t2 0, x0 * y1 + x1 * y0 + c2 * Ext.coeffNat t2 1],
    by simp [h]⟩

/-- **At degree two, the product is `mulQuad`.** -/
private theorem ext_mul_eq_mulQuad {F : Type} [Ring F] {P : ExtensionParams F} (h : P.d = 2)
    (x y : Ext P) : Ext.mul x y = extMulQuad h x y := by
  apply Ext.ext
  rintro ⟨m, hm⟩
  have hm2 : m < 2 := h ▸ hm
  have he : ∀ k, k < 2 → Ext.coeffNat (Ext.monomialMod k : Ext P) m = if k = m then 1 else 0 :=
    fun k hk ↦ coeffNat_monomialMod_of_lt (by omega) hm
  have hsum : Ext.coeffNat (Ext.mul x y) m = ∑ i ∈ Finset.range P.d, ∑ j ∈ Finset.range P.d,
      Ext.coeffNat x i * Ext.coeffNat y j * Ext.coeffNat (Ext.monomialMod (i + j) : Ext P) m := by
    rw [Ext.coeffNat_of_lt _ hm, show Ext.mul x y = x * y from rfl, Ext.coeff_mul,
      ← Fin.sum_univ_eq_sum_range (fun i ↦ ∑ j ∈ Finset.range P.d,
        Ext.coeffNat x i * Ext.coeffNat y j * Ext.coeffNat (Ext.monomialMod (i + j) : Ext P) m)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦
        Ext.coeffNat x i * Ext.coeffNat y j * Ext.coeffNat (Ext.monomialMod (i + j) : Ext P) m)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Ext.coeffNat_coe, Ext.coeffNat_coe, Ext.coeffNat_of_lt _ hm]
  rw [← Ext.coeffNat_of_lt _ hm, ← Ext.coeffNat_of_lt _ hm, hsum, h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
  rw [he 0 (by omega), he 1 (by omega)]
  interval_cases m <;> simp [extMulQuad, Ext.coeffNat, h, Ext.coeff, Ext.ofVector, add_assoc]

/-! ## `E` is `Ext eParams` -/

/-- `Ext eParams`' coefficient indices. -/
abbrev eIdx0 : Fin eParams.d := ⟨0, by decide⟩
abbrev eIdx1 : Fin eParams.d := ⟨1, by decide⟩

/-- An `E` word as CompPoly's `Ext eParams`. -/
def E.toExt (x : E) : Ext eParams := Ext.ofVector #v[x.c0.toBF, x.c1.toBF]

/-- An `Ext eParams` word as an `E` word. -/
def E.ofExt (z : Ext eParams) : E := ⟨K.ofBF (Ext.coeff z eIdx0), K.ofBF (Ext.coeff z eIdx1)⟩

@[simp] theorem E.ofExt_toExt (x : E) : E.ofExt x.toExt = x := by
  cases x
  rfl

@[simp] theorem E.coeff_toExt_zero (x : E) : Ext.coeff x.toExt eIdx0 = x.c0.toBF := rfl
@[simp] theorem E.coeff_toExt_one (x : E) : Ext.coeff x.toExt eIdx1 = x.c1.toBF := rfl

@[simp] theorem E.toExt_ofExt (z : Ext eParams) : (E.ofExt z).toExt = z := by
  apply Ext.ext
  intro i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- `E` and `Ext eParams`, as sets. -/
def E.equivExt : E ≃ Ext eParams := ⟨E.toExt, E.ofExt, E.ofExt_toExt, E.toExt_ofExt⟩

theorem E.toExt_injective : Function.Injective E.toExt :=
  fun a b h ↦ by rw [← E.ofExt_toExt a, h, E.ofExt_toExt]

theorem E.toExt_eq_iff {x : E} {z : Ext eParams} :
    x.toExt = z ↔ x.c0.toBF = Ext.coeff z eIdx0 ∧ x.c1.toBF = Ext.coeff z eIdx1 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    apply Ext.ext
    intro i
    match i with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1

@[simp] theorem E.toExt_zero : (0 : E).toExt = 0 := by
  rw [E.zero_def]; exact E.toExt_eq_iff.mpr ⟨rfl, rfl⟩
@[simp] theorem E.toExt_one : (1 : E).toExt = 1 := by
  rw [E.one_def]; exact E.toExt_eq_iff.mpr ⟨rfl, rfl⟩
@[simp] theorem E.toExt_add (x y : E) : (x + y).toExt = x.toExt + y.toExt := by
  rw [E.add_def]; exact E.toExt_eq_iff.mpr ⟨rfl, rfl⟩
@[simp] theorem E.toExt_neg (x : E) : (-x).toExt = -x.toExt := E.toExt_eq_iff.mpr ⟨rfl, rfl⟩
@[simp] theorem E.toExt_sub (x y : E) : (x - y).toExt = x.toExt - y.toExt := by
  rw [show x - y = x + y from rfl, E.add_def]; exact E.toExt_eq_iff.mpr ⟨rfl, rfl⟩

@[simp] theorem eParams_d : eParams.d = 2 := rfl

/-- `y^2 = x·y + 1` in `Ext eParams`, as its reduced monomial. -/
theorem eParams_monomialMod_two :
    (Ext.monomialMod 2 : Ext eParams) = Ext.ofVector #v[1, g.toBF] := by
  decide +kernel

@[simp] theorem E.toExt_mul (x y : E) : (x * y).toExt = x.toExt * y.toExt := by
  rw [E.mul_def, show x.toExt * y.toExt = Ext.mul x.toExt y.toExt from rfl, ext_mul_eq_mulQuad rfl]
  apply E.toExt_eq_iff.mpr
  have hc : ∀ z : E, Ext.coeffNat z.toExt 0 = z.c0.toBF ∧ Ext.coeffNat z.toExt 1 = z.c1.toBF :=
    fun _ ↦ ⟨rfl, rfl⟩
  have ht : Ext.coeffNat (Ext.monomialMod 2 : Ext eParams) 0 = 1 ∧
      Ext.coeffNat (Ext.monomialMod 2 : Ext eParams) 1 = g.toBF := by
    rw [eParams_monomialMod_two]
    exact ⟨rfl, rfl⟩
  constructor
  · show (x.c0 * y.c0 + x.c1 * y.c1).toBF = Ext.coeffNat x.toExt 0 * Ext.coeffNat y.toExt 0 +
      Ext.coeffNat x.toExt 1 * Ext.coeffNat y.toExt 1 *
        Ext.coeffNat (Ext.monomialMod 2 : Ext eParams) 0
    rw [(hc x).1, (hc x).2, (hc y).1, (hc y).2, ht.1, mul_one, K.toBF_add, K.toBF_mul, K.toBF_mul]
  · show (x.c0 * y.c1 + x.c1 * y.c0 + x.c1 * y.c1 * g).toBF =
      Ext.coeffNat x.toExt 0 * Ext.coeffNat y.toExt 1 +
        Ext.coeffNat x.toExt 1 * Ext.coeffNat y.toExt 0 +
        Ext.coeffNat x.toExt 1 * Ext.coeffNat y.toExt 1 *
          Ext.coeffNat (Ext.monomialMod 2 : Ext eParams) 1
    rw [(hc x).1, (hc x).2, (hc y).1, (hc y).2, ht.2]
    simp only [K.toBF_add, K.toBF_mul]

/-- `E` and `Ext eParams`, as fields. -/
def E.ringEquivExt : E ≃+* Ext eParams :=
  { E.equivExt with
    map_mul' := E.toExt_mul
    map_add' := E.toExt_add }

@[simp] theorem E.toExt_pow (x : E) (n : ℕ) : (x ^ n).toExt = x.toExt ^ n :=
  map_pow E.ringEquivExt x n

@[simp] theorem E.toExt_inv (x : E) : x⁻¹.toExt = x.toExt⁻¹ := map_inv₀ E.ringEquivExt x

@[simp] theorem E.toExt_div (x y : E) : (x / y).toExt = x.toExt / y.toExt :=
  map_div₀ E.ringEquivExt x y

theorem nat_card_ext : Nat.card (Ext eParams) = 2 ^ 128 := by
  rw [Ext.nat_card_ext]
  show (2 ^ 64) ^ 2 = 2 ^ 128
  norm_num

/-! ## The statement's field primitives are CompPoly's

Each primitive of the statement's fields is, through the ring isomorphisms `K.toBF` and `E.toExt`,
the CompPoly definition it stands for (`K` as `BF64`, `E` as `Ext eParams`): the arithmetic above,
and the conversions below (`K.ofLane`, `K.lane` and `E.ofLimbs` by `K.toBF`'s and `E.toExt`'s
definitions). -/

theorem E.toBF_limb (x : E) (i : Fin 2) : (x.limb i).toBF = Ext.coeff x.toExt i := by
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

theorem E.toExt_ofK (a : K) : (ofK a).toExt = Ext.ofBase a.toBF := by
  rw [ofK_def]
  apply Ext.ext
  intro i
  rw [Ext.coeff_ofBase]
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

theorem E.nat_card : Nat.card E = 2 ^ 128 := by
  rw [Nat.card_congr E.equivExt, nat_card_ext]

end LeanVM.Parameters

end
