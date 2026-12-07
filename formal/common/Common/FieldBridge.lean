module

public import Statement.Field
public import CompPoly.Fields.Extension
public import FastFields.FieldWords
public import FastFields.QuadExt
public import Common.FieldModulus

/-!
# The statement's fields are CompPoly's

`K` is CompPoly's `BF64` and `E` its extension `Ext eParams` by `y^2 + x·y + 1`, through
bijections that carry every operation of the statement to CompPoly's (`K.toBF_mul`,
`E.toExt_mul`). The products agree by `fast_fields`' word-level forms of CompPoly's
(`BF64.mul_eq_mulShift`, `mul_eq_mulQuad`). The `Field` instances on `K` and `E` are pulled back
along them (`Function.Injective.field`), with the statement's own operations, so no diamond.
-/

@[expose] public section

namespace LeanVM.Parameters

open CompPoly.Extension Polynomial

/-! ## Powers by squaring -/

/-- `powBySquaring` maps to powers in any monoid, by a map of products, with enough fuel. -/
theorem powBySquaring_map {α β : Type} [Mul α] [Monoid β] (f : α → β)
    (hmul : ∀ a b, f (a * b) = f a * f b) :
    ∀ (fuel : ℕ) (b : α) (n : ℕ) (acc : α), n ≤ fuel →
      f (powBySquaring fuel b n acc) = f acc * f b ^ n
  | 0, b, n, acc, h => by
    rw [Nat.le_zero.mp h, powBySquaring, pow_zero, mul_one]
  | fuel + 1, b, n, acc, h => by
    rw [powBySquaring]
    by_cases h0 : n = 0
    · rw [ite_eq_left h0, h0, pow_zero, mul_one]
    rw [ite_eq_right h0, powBySquaring_map f hmul fuel _ _ _ (by omega), hmul, ← sq, ← pow_mul]
    have hn := Nat.div_add_mod n 2
    by_cases h1 : n % 2 = 1
    · rw [ite_eq_left h1, hmul, mul_assoc, ← pow_succ']
      congr 2
      omega
    · rw [ite_eq_right h1]
      congr 2
      omega

/-! ## The bits of `K` -/

/-- The bits of a `K` word: bit `i` is the coefficient of `x^i`. -/
def K.toBitVec (a : K) : BitVec 64 := a.lane.toBitVec

/-- The `K` word of 64 bits. -/
def K.ofBitVec (v : BitVec 64) : K := ⟨⟨v⟩⟩

@[simp] theorem K.toBitVec_ofBitVec (v : BitVec 64) : (K.ofBitVec v).toBitVec = v := rfl
@[simp] theorem K.ofBitVec_toBitVec (a : K) : K.ofBitVec a.toBitVec = a := rfl
@[simp] theorem K.ofLane_ofBitVec_toBitVec (a : K) : K.ofLane (UInt64.ofBitVec a.toBitVec) = a :=
  rfl
@[simp] theorem K.toBitVec_ofLane (w : UInt64) : (K.ofLane w).toBitVec = w.toBitVec := rfl
@[simp] theorem K.toBitVec_ofBits (n : ℕ) : (K.ofBits n).toBitVec = BitVec.ofNat 64 n := rfl
theorem K.testBit_lane_toNat (a : K) (i : Nat) : a.lane.toNat.testBit i = a.toBitVec.getLsbD i :=
  BitVec.testBit_toNat _

theorem K.toBitVec_injective : Function.Injective K.toBitVec := fun a b h ↦ by
  rw [← K.ofBitVec_toBitVec a, h, K.ofBitVec_toBitVec]

theorem K.ext {a b : K} (h : a.toBitVec = b.toBitVec) : a = b := K.toBitVec_injective h

theorem K.lane_injective : Function.Injective K.lane := fun a b h ↦ by
  cases a
  cases b
  cases h
  rfl

theorem K.add_def (a b : K) : a + b = K.ofBitVec (a.toBitVec ^^^ b.toBitVec) := rfl
@[simp] theorem K.toBitVec_add (a b : K) : (a + b).toBitVec = a.toBitVec ^^^ b.toBitVec := rfl
@[simp] theorem K.lane_add (a b : K) : (a + b).lane = a.lane ^^^ b.lane := rfl
@[simp] theorem K.toBitVec_zero : (0 : K).toBitVec = 0#64 := rfl
@[simp] theorem K.toBitVec_one : (1 : K).toBitVec = 1#64 := rfl
@[simp] theorem K.lane_zero : (0 : K).lane = 0 := rfl
@[simp] theorem K.lane_one : (1 : K).lane = 1 := rfl

/-! ## `K` is `BF64` -/

/-- A `K` word as CompPoly's `BF64`. -/
def K.toBF (a : K) : BF64 := BF64.ofBitVec a.lane.toBitVec

/-- A `BF64` word as a `K` word. -/
def K.ofBF (a : BF64) : K := ⟨UInt64.ofBitVec a.toBitVec⟩

@[simp] theorem K.ofBF_toBF (a : K) : K.ofBF a.toBF = a := rfl

@[simp] theorem K.toBF_ofBF (a : BF64) : (K.ofBF a).toBF = a := rfl

/-- `K` and `BF64`, as sets. -/
def K.equivBF : K ≃ BF64 := ⟨K.toBF, K.ofBF, K.ofBF_toBF, K.toBF_ofBF⟩

theorem K.toBF_injective : Function.Injective K.toBF :=
  fun a b h ↦ by rw [← K.ofBF_toBF a, h, K.ofBF_toBF]

@[simp] theorem K.toBF_inj {a b : K} : a.toBF = b.toBF ↔ a = b := K.toBF_injective.eq_iff

@[simp] theorem K.toBF_zero : (0 : K).toBF = 0 := rfl
@[simp] theorem K.toBF_one : (1 : K).toBF = 1 := rfl
@[simp] theorem K.toBF_add (a b : K) : (a + b).toBF = a.toBF + b.toBF := rfl
@[simp] theorem K.toBF_neg (a : K) : (-a).toBF = -a.toBF := rfl
@[simp] theorem K.toBF_sub (a b : K) : (a - b).toBF = a.toBF - b.toBF := rfl

theorem K.clmul_zero (n : ℕ) (bhi blo hi lo : UInt64) : K.clmul n 0 bhi blo hi lo = (hi, lo) := by
  induction n generalizing bhi blo hi lo with
  | zero => rfl
  | succ n ih =>
    rw [K.clmul, show (0 : UInt64) >>> 1 = 0 by decide, show (0 : UInt64) - (0 &&& 1) = 0 by decide,
      UInt64.and_zero, UInt64.and_zero, UInt64.xor_zero, UInt64.xor_zero, ih]

/-- `fast_fields`' product loop, which stops when the first factor is exhausted, is `K.clmul`
reduced, over as many steps as the first factor has bits. -/
theorem K.mulShift_eq_clmul (n : ℕ) (a bhi blo hi lo : UInt64) (ha : a.toNat < 2 ^ n) :
    BF64.mulShift a bhi blo hi lo =
      BF64.reduceWords (K.clmul n a bhi blo hi lo).1 (K.clmul n a bhi blo hi lo).2 := by
  induction n generalizing a bhi blo hi lo with
  | zero =>
    have h0 : a = 0 := UInt64.toNat_inj.mp (by simp at ha; simp [ha])
    subst h0
    rw [BF64.mulShift, ite_eq_left rfl]
    rfl
  | succ n ih =>
    rw [BF64.mulShift]
    by_cases h0 : a = 0
    · subst h0
      rw [ite_eq_left rfl, K.clmul_zero]
    · rw [ite_eq_right h0, K.clmul]
      apply ih
      rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      simp only [show (1 : UInt64).toNat % 64 = 1 by decide, pow_one]
      rw [pow_succ] at ha
      omega

@[simp] theorem K.toBF_mul (a b : K) : (a * b).toBF = a.toBF * b.toBF := by
  rw [BF64.mul_def, BF64.mul_eq_mulShift]
  have h := K.mulShift_eq_clmul 64 a.lane 0 b.lane 0 0 (UInt64.toNat_lt _)
  change BF64.ofBitVec (K.reduce (K.clmul 64 a.lane 0 b.lane 0 0).1
    (K.clmul 64 a.lane 0 b.lane 0 0).2).toBitVec =
      BF64.ofBitVec (BF64.mulShift a.lane 0 b.lane 0 0).toBitVec
  rw [h]
  rfl

@[simp] theorem K.toBF_pow (a : K) (n : ℕ) : (a ^ n).toBF = a.toBF ^ n := by
  rw [show a ^ n = powBySquaring n a n 1 from rfl,
    powBySquaring_map _ K.toBF_mul n a n 1 le_rfl, K.toBF_one, one_mul]

theorem K.toBF_powTwoPow (a : K) (k : ℕ) : (K.powTwoPow a k).toBF = BF64.powTwoPow a.toBF k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [K.powTwoPow, ih, K.toBF_mul]; rfl

/-- The statement's inverse is CompPoly's, Itoh and Tsujii's chain step for step. -/
@[simp] theorem K.toBF_inv (a : K) : a⁻¹.toBF = a.toBF⁻¹ := by
  show (K.inv a).toBF = BF64.invItohTsujii a.toBF
  unfold K.inv BF64.invItohTsujii
  by_cases h : a = 0
  · subst h
    rfl
  · rw [ite_eq_right h,
      ite_eq_right (show ¬a.toBF = 0 from
        fun h' ↦ h (K.toBF_injective (h'.trans K.toBF_zero.symm)))]
    simp only [K.toBF_mul, K.toBF_powTwoPow]

instance : Div K := ⟨fun a b ↦ a * b⁻¹⟩
instance : SMul ℕ K := ⟨fun n a ↦ K.ofBF (n • a.toBF)⟩
instance : SMul ℤ K := ⟨fun n a ↦ K.ofBF (n • a.toBF)⟩
instance : SMul ℚ≥0 K := ⟨fun q a ↦ K.ofBF (q • a.toBF)⟩
instance : SMul ℚ K := ⟨fun q a ↦ K.ofBF (q • a.toBF)⟩
instance : Pow K ℤ := ⟨fun a n ↦ K.ofBF (a.toBF ^ n)⟩
instance : NatCast K := ⟨fun n ↦ K.ofBF n⟩
instance : IntCast K := ⟨fun n ↦ K.ofBF n⟩
instance : NNRatCast K := ⟨fun q ↦ K.ofBF q⟩
instance : RatCast K := ⟨fun q ↦ K.ofBF q⟩

@[simp] theorem K.toBF_div (a b : K) : (a / b).toBF = a.toBF / b.toBF := by
  rw [div_eq_mul_inv, ← K.toBF_inv, ← K.toBF_mul]
  rfl

/-- `K` is a field, `BF64`'s pulled back. -/
instance instFieldK : Field K :=
  K.toBF_injective.field _ K.toBF_zero K.toBF_one K.toBF_add K.toBF_mul K.toBF_neg K.toBF_sub
    K.toBF_inv K.toBF_div (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    K.toBF_pow (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `K` and `BF64`, as fields. -/
def K.ringEquivBF : K ≃+* BF64 :=
  { K.equivBF with
    map_mul' := K.toBF_mul
    map_add' := K.toBF_add }

instance : Finite K := Finite.of_equiv BF64 K.equivBF.symm

/-- A proof-only enumeration of `K`: compiled, or evaluated by `decide`, it would list `2^64`
elements. -/
noncomputable instance instFintypeK : Fintype K := Fintype.ofFinite K

theorem K.nat_card : Nat.card K = 2 ^ 64 := by
  rw [Nat.card_congr K.equivBF, BF64.nat_card_bf64]

theorem K.card : Fintype.card K = 2 ^ 64 := by
  rw [← Nat.card_eq_fintype_card, K.nat_card]

/-- `K` enumerated through its bits. -/
def K.equivFin : K ≃ Fin (2 ^ 64) := K.equivBF.trans BF64.equivFin

instance : CharP K 2 := (RingHom.charP_iff K.ringEquivBF.symm.toRingHom
  K.ringEquivBF.symm.injective 2).mp inferInstance

/-! ## The limbs of `E` -/

/-! ### The defining equations of `E`'s arithmetic -/

theorem ofK_def (a : K) : ofK a = E.ofLimbs a 0 := by unfold ofK; rfl
theorem E.zero_def : (0 : E) = E.ofLimbs 0 0 := by show E.zero = _; unfold E.zero; rfl
theorem E.one_def : (1 : E) = E.ofLimbs 1 0 := by show E.one = _; unfold E.one; rfl
theorem E.add_def (x y : E) : x + y = E.ofLimbs (x.c0 + y.c0) (x.c1 + y.c1) := by
  show E.add x y = _; unfold E.add; rfl
theorem E.pow_eq_powBySquaring (x : E) (n : ℕ) : x ^ n = powBySquaring n x n 1 := by
  show E.pow x n = _; unfold E.pow; rfl
theorem E.inv_def (x : E) :
    x⁻¹ = E.ofLimbs ((x.c0 + g * x.c1) * (E.norm x)⁻¹) (x.c1 * (E.norm x)⁻¹) := by
  show E.inv x = _; unfold E.inv; rfl

@[simp] theorem E.c0_add (x y : E) : (x + y).c0 = x.c0 + y.c0 := by rw [E.add_def]
@[simp] theorem E.c1_add (x y : E) : (x + y).c1 = x.c1 + y.c1 := by rw [E.add_def]
@[simp] theorem E.c0_zero : (0 : E).c0 = 0 := by rw [E.zero_def]
@[simp] theorem E.c1_zero : (0 : E).c1 = 0 := by rw [E.zero_def]
@[simp] theorem E.c0_one : (1 : E).c0 = 1 := by rw [E.one_def]
@[simp] theorem E.c1_one : (1 : E).c1 = 0 := by rw [E.one_def]
@[simp] theorem E.c0_ofK (a : K) : (ofK a).c0 = a := by rw [ofK_def]
@[simp] theorem E.c1_ofK (a : K) : (ofK a).c1 = 0 := by rw [ofK_def]
@[simp] theorem E.c0_ofLimbs (c0 c1 : K) : (E.ofLimbs c0 c1).c0 = c0 := rfl
@[simp] theorem E.c1_ofLimbs (c0 c1 : K) : (E.ofLimbs c0 c1).c1 = c1 := rfl

theorem E.ext_c_iff {x y : E} : x = y ↔ x.c0 = y.c0 ∧ x.c1 = y.c1 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    cases x
    cases y
    cases h0
    cases h1
    rfl

/-- Two words with the same coefficients are equal. -/
theorem E.ext_c {x y : E} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) : x = y :=
  E.ext_c_iff.mpr ⟨h0, h1⟩

/-- Words with the same limbs are equal. -/
theorem E.ext {x y : E} (h : ∀ i, x.limb i = y.limb i) : x = y := E.ext_c (h 0) (h 1)

/-- The product, coefficient by coefficient. -/
theorem E.mul_def (x y : E) : x * y =
    E.ofLimbs (x.c0 * y.c0 + x.c1 * y.c1) (x.c0 * y.c1 + x.c1 * y.c0 + x.c1 * y.c1 * g) := by
  show E.mul x y = _; unfold E.mul; rfl

/-- `E` as its two limbs. -/
def E.equivFn : E ≃ (Fin 2 → K) where
  toFun x := x.limb
  invFun f := E.ofLimbs (f 0) (f 1)
  left_inv _ := rfl
  right_inv f := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

@[simp] theorem E.equivFn_apply (x : E) : E.equivFn x = x.limb := rfl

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
  rw [E.mul_def, show x.toExt * y.toExt = Ext.mul x.toExt y.toExt from rfl, Ext.mul_eq_mulQuad rfl]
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

@[simp] theorem E.toExt_pow (x : E) (n : ℕ) : (x ^ n).toExt = x.toExt ^ n := by
  rw [E.pow_eq_powBySquaring,
    powBySquaring_map _ E.toExt_mul n x n 1 le_rfl, E.toExt_one, one_mul]

theorem nat_card_ext : Nat.card (Ext eParams) = 2 ^ 128 := by
  rw [Ext.nat_card_ext]
  show (2 ^ 64) ^ 2 = 2 ^ 128
  norm_num

/-- `x` times its conjugate is its norm. -/
theorem E.mul_conj (x : E) : x * E.ofLimbs (x.c0 + g * x.c1) x.c1 = E.ofLimbs (E.norm x) 0 := by
  rw [E.mul_def, E.norm]
  congr 1
  · ring
  · rw [show x.c0 * x.c1 + x.c1 * (x.c0 + g * x.c1) + x.c1 * x.c1 * g =
      (x.c0 * x.c1 + g * x.c1 * x.c1) + (x.c0 * x.c1 + g * x.c1 * x.c1) by ring,
      CharTwo.add_self_eq_zero]

/-- The norm of a nonzero word is nonzero. -/
theorem E.norm_ne_zero {x : E} (hx : x ≠ 0) : E.norm x ≠ 0 := by
  intro h
  have h0 := congrArg E.toExt (E.mul_conj x)
  rw [h, E.toExt_mul, show E.ofLimbs 0 0 = 0 from E.zero_def.symm, E.toExt_zero,
    mul_eq_zero] at h0
  rcases h0 with h0 | h0
  · exact hx (E.toExt_injective (h0.trans E.toExt_zero.symm))
  · have h0 := E.toExt_injective (h0.trans E.toExt_zero.symm)
    have h1 : x.c1 = 0 := by simpa using congrArg E.c1 h0
    have h2 : x.c0 = 0 := by simpa [h1] using congrArg E.c0 h0
    exact hx (E.ext_c (by rw [h2, E.c0_zero]) (by rw [h1, E.c1_zero]))

@[simp] theorem E.toExt_inv (x : E) : x⁻¹.toExt = x.toExt⁻¹ := by
  by_cases hx : x = 0
  · subst hx
    have hn : E.norm 0 = 0 := by
      rw [E.norm, E.c0_zero, E.c1_zero, mul_zero, mul_zero, add_zero, add_zero]
    rw [E.inv_def, hn, inv_zero, mul_zero, mul_zero, ← E.zero_def, E.toExt_zero, inv_zero]
  · apply eq_inv_of_mul_eq_one_right
    rw [← E.toExt_mul, ← E.toExt_one]
    congr 1
    have hN := E.norm_ne_zero hx
    rw [E.inv_def, E.mul_def, E.one_def]
    congr 1
    · rw [← mul_inv_cancel₀ hN, E.norm]
      ring
    · rw [show x.c0 * (x.c1 * (E.norm x)⁻¹) + x.c1 * ((x.c0 + g * x.c1) * (E.norm x)⁻¹) +
          x.c1 * (x.c1 * (E.norm x)⁻¹) * g = (x.c0 * x.c1 * (E.norm x)⁻¹ +
          g * x.c1 * x.c1 * (E.norm x)⁻¹) + (x.c0 * x.c1 * (E.norm x)⁻¹ +
          g * x.c1 * x.c1 * (E.norm x)⁻¹) by ring, CharTwo.add_self_eq_zero]

instance : Div E := ⟨fun x y ↦ x * y⁻¹⟩
instance : SMul ℕ E := ⟨fun n x ↦ E.ofExt (n • x.toExt)⟩
instance : SMul ℤ E := ⟨fun n x ↦ E.ofExt (n • x.toExt)⟩
instance : SMul ℚ≥0 E := ⟨fun q x ↦ E.ofExt (q • x.toExt)⟩
instance : SMul ℚ E := ⟨fun q x ↦ E.ofExt (q • x.toExt)⟩
instance : Pow E ℤ := ⟨fun x n ↦ E.ofExt (x.toExt ^ n)⟩
instance : NatCast E := ⟨fun n ↦ E.ofExt n⟩
instance : IntCast E := ⟨fun n ↦ E.ofExt n⟩
instance : NNRatCast E := ⟨fun q ↦ E.ofExt q⟩
instance : RatCast E := ⟨fun q ↦ E.ofExt q⟩

@[simp] theorem E.toExt_div (x y : E) : (x / y).toExt = x.toExt / y.toExt := by
  rw [div_eq_mul_inv, ← E.toExt_inv, ← E.toExt_mul]
  rfl

/-- `E` is a field, `Ext eParams`' pulled back. -/
instance instFieldE : Field E :=
  E.toExt_injective.field _ E.toExt_zero E.toExt_one E.toExt_add E.toExt_mul E.toExt_neg
    E.toExt_sub E.toExt_inv E.toExt_div (fun _ _ ↦ E.toExt_ofExt _) (fun _ _ ↦ E.toExt_ofExt _)
    (fun _ _ ↦ E.toExt_ofExt _) (fun _ _ ↦ E.toExt_ofExt _) E.toExt_pow
    (fun _ _ ↦ E.toExt_ofExt _) (fun _ ↦ E.toExt_ofExt _) (fun _ ↦ E.toExt_ofExt _)
    (fun _ ↦ E.toExt_ofExt _) (fun _ ↦ E.toExt_ofExt _)

/-! ## The statement's field primitives are CompPoly's

Each primitive of the statement's fields is, through the ring isomorphisms `K.toBF` and `E.toExt`,
the CompPoly definition it stands for (`K` as `BF64`, `E` as `Ext eParams`): the arithmetic above,
and the conversions below (`K.ofLane`, `K.lane` and `E.ofLimbs` by `K.toBF`'s and `E.toExt`'s
definitions). -/

theorem K.toBF_ofBits (n : ℕ) : (K.ofBits n).toBF = BF64.ofBitVec (BitVec.ofNat 64 n) := rfl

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

/-- `E` and `Ext eParams`, as fields. -/
def E.ringEquivExt : E ≃+* Ext eParams :=
  { E.equivExt with
    map_mul' := E.toExt_mul
    map_add' := E.toExt_add }

instance : Finite E := Finite.of_equiv (Ext eParams) E.equivExt.symm

/-- A proof-only enumeration of `E`. -/
noncomputable instance instFintypeE : Fintype E := Fintype.ofFinite E

theorem E.nat_card : Nat.card E = 2 ^ 128 := by
  rw [Nat.card_congr E.equivExt, nat_card_ext]

theorem E.card : Fintype.card E = 2 ^ 128 := by
  rw [← Nat.card_eq_fintype_card, E.nat_card]

/-- The embedding `K ↪ E`, a ring map. -/
def ofKHom : K →+* E where
  toFun := ofK
  map_zero' := by rw [ofK_def, E.zero_def]
  map_one' := by rw [ofK_def, E.one_def]
  map_add' a b := by
    show ofK (a + b) = ofK a + ofK b
    rw [ofK_def, ofK_def, ofK_def, E.add_def]
    simp only [add_zero]
  map_mul' a b := by
    show ofK (a * b) = ofK a * ofK b
    rw [ofK_def, ofK_def, ofK_def, E.mul_def]
    simp only [mul_zero, zero_mul, add_zero]

/-- `E` is a `K`-algebra by `ofK`: `algebraMap K E` is `ofK` by `rfl`. -/
instance : Algebra K E := ofKHom.toAlgebra

theorem algebraMap_eq_ofK : algebraMap K E = ofKHom := rfl

@[simp] theorem algebraMap_apply_eq_ofK (a : K) : algebraMap K E a = ofK a := by
  rw [algebraMap_eq_ofK]; rfl

end LeanVM.Parameters

end
