module

public import Spec.Common.Field
public import Common.KBits
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.Pi
import Common.FieldBridgeK
import Common.FieldModulus
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

/-!
# The statement's fields are fields

`K` and `E` with the statement's own operations are Mathlib fields (`instFieldK`, `instFieldE`)
of characteristic two, `E` a `K`-algebra by `ofK`. Every operation of the instances is the
statement's, or Mathlib's default built from them, so no diamond.

`K`'s laws are `BF64`'s, read through the bijection `K.toBF` (`Common.FieldBridgeK`). `E`'s are
`K`'s, limb by limb, and its inverse is the conjugate over the norm, which vanishes only at `0`
because `y^2 + x·y + 1` has no root in `K` (`K.no_root`, from `Common.FieldModulus`). This module
imports CompPoly only privately: its importers see `K` and `E` alone. The bits of `K` are
`Common.KBits`'.
-/

namespace Common.Parameters

@[expose] public section

/-! ## `K` is a field -/

/-- Casts by parity, as in characteristic two. -/
instance : NatCast K := ⟨fun n ↦ if n % 2 = 0 then 0 else 1⟩
instance : IntCast K := ⟨Int.castDef⟩
instance : Div K := ⟨fun a b ↦ a * b⁻¹⟩

/-- `K` is a field: each law is `BF64`'s, through `K.toBF`. -/
instance instFieldK : Field K where
  add_assoc a b c := by apply K.toBF_injective; simp only [K.toBF_add, add_assoc]
  zero_add a := by apply K.toBF_injective; simp only [K.toBF_add, K.toBF_zero, zero_add]
  add_zero a := by apply K.toBF_injective; simp only [K.toBF_add, K.toBF_zero, add_zero]
  add_comm a b := by apply K.toBF_injective; simp only [K.toBF_add, add_comm]
  neg_add_cancel a := by
    apply K.toBF_injective; simp only [K.toBF_add, K.toBF_neg, K.toBF_zero, neg_add_cancel]
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib a b c := by apply K.toBF_injective; simp only [K.toBF_mul, K.toBF_add, mul_add]
  right_distrib a b c := by apply K.toBF_injective; simp only [K.toBF_mul, K.toBF_add, add_mul]
  zero_mul a := by apply K.toBF_injective; simp only [K.toBF_mul, K.toBF_zero, zero_mul]
  mul_zero a := by apply K.toBF_injective; simp only [K.toBF_mul, K.toBF_zero, mul_zero]
  mul_assoc a b c := by apply K.toBF_injective; simp only [K.toBF_mul, mul_assoc]
  one_mul a := by apply K.toBF_injective; simp only [K.toBF_mul, K.toBF_one, one_mul]
  mul_one a := by apply K.toBF_injective; simp only [K.toBF_mul, K.toBF_one, mul_one]
  mul_comm a b := by apply K.toBF_injective; simp only [K.toBF_mul, mul_comm]
  npow n a := a ^ n
  npow_zero a := by apply K.toBF_injective; simp only [K.toBF_pow, K.toBF_one, pow_zero]
  npow_succ n a := by apply K.toBF_injective; simp only [K.toBF_pow, K.toBF_mul, pow_succ]
  natCast_zero := rfl
  natCast_succ n := by
    show (if (n + 1) % 2 = 0 then (0 : K) else 1) = (if n % 2 = 0 then 0 else 1) + 1
    split_ifs <;> first | rfl | omega
  exists_pair_ne := ⟨0, 1, by decide⟩
  inv_zero := by apply K.toBF_injective; simp only [K.toBF_inv, K.toBF_zero, inv_zero]
  mul_inv_cancel a h := by
    apply K.toBF_injective
    rw [K.toBF_mul, K.toBF_inv, K.toBF_one]
    exact mul_inv_cancel₀ fun h' ↦ h (K.toBF_injective (h'.trans K.toBF_zero.symm))
  qsmul := (Rat.castRec · * ·)
  nnqsmul := (NNRat.castRec · * ·)

instance instCharPK : CharP K 2 := ⟨fun n ↦ by
  show (if n % 2 = 0 then (0 : K) else 1) = 0 ↔ 2 ∣ n
  rw [Nat.dvd_iff_mod_eq_zero]
  split <;> simp_all [show (1 : K) ≠ 0 by decide]⟩

/-- `K` enumerated through its bits. -/
def K.equivFin : K ≃ Fin (2 ^ 64) where
  toFun a := a.toBitVec.toFin
  invFun i := K.ofBitVec (BitVec.ofFin i)
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite K := Finite.of_equiv (Fin (2 ^ 64)) K.equivFin.symm

/-- A proof-only enumeration of `K`: compiled, or evaluated by `decide`, it would list `2^64`
elements. -/
noncomputable instance instFintypeK : Fintype K := Fintype.ofFinite K

theorem K.card : Fintype.card K = 2 ^ 64 := by
  rw [Fintype.card_congr K.equivFin, Fintype.card_fin]

/-- **`y^2 + x·y + 1` has no root in `K`.** -/
theorem K.no_root (t : K) : t ^ 2 + g * t + 1 ≠ 0 := fun h ↦ by
  apply FieldModulus.sq_add_mul_add_one_ne_zero t.toBF
  have h' := congrArg K.toBF h
  rw [K.toBF_add, K.toBF_add, K.toBF_mul, K.toBF_pow, K.toBF_one, K.toBF_zero] at h'
  exact h'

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

/-! ## `E` is a field -/

/-- The norm of a nonzero word is nonzero: `N(c0 + c1·y) = c1^2·(t^2 + x·t + 1)` at
`t = c0 / c1`, and `y^2 + x·y + 1` has no root in `K`. -/
theorem E.norm_ne_zero {x : E} (hx : x ≠ 0) : E.norm x ≠ 0 := by
  intro h
  by_cases h1 : x.c1 = 0
  · rw [E.norm, h1, mul_zero, mul_zero, add_zero, add_zero, mul_self_eq_zero] at h
    exact hx (E.ext_c (by rw [h, E.c0_zero]) (by rw [h1, E.c1_zero]))
  · apply K.no_root (x.c0 * x.c1⁻¹)
    have hu := mul_inv_cancel₀ h1
    have hN : x.c1 ^ 2 * ((x.c0 * x.c1⁻¹) ^ 2 + g * (x.c0 * x.c1⁻¹) + 1) = 0 := by
      rw [← h, E.norm]
      linear_combination (x.c0 ^ 2 * (x.c1 * x.c1⁻¹ + 1) + g * x.c0 * x.c1) * hu
    exact (mul_eq_zero.mp hN).resolve_left (pow_ne_zero 2 h1)

/-- `powBySquaring` on `E` is the power by repeated products, given associativity. -/
private theorem E.pow_succ_of_assoc (x : E) (n : ℕ)
    (hassoc : ∀ a b c : E, a * b * c = a * (b * c)) (hone : ∀ a : E, 1 * a = a)
    (hone' : ∀ a : E, a * 1 = a) : x ^ (n + 1) = x ^ n * x := by
  have h : ∀ m, x ^ m = npowRec m x := fun m ↦ by
    let _ : Monoid E :=
      { mul_assoc := hassoc, one_mul := hone, mul_one := hone', npow := npowRec }
    rw [E.pow_eq_powBySquaring]
    exact (powBySquaring_map id (fun _ _ ↦ rfl) m x m 1 le_rfl).trans (one_mul _)
  rw [h, h]
  rfl

/-- Casts by parity, as in characteristic two. -/
instance : NatCast E := ⟨fun n ↦ if n % 2 = 0 then 0 else 1⟩
instance : IntCast E := ⟨Int.castDef⟩
instance : Div E := ⟨fun x y ↦ x * y⁻¹⟩

/-- `E` is a field: its ring laws are `K`'s on the limbs. -/
instance instFieldE : Field E where
  add_assoc x y z := E.ext_c (by simp only [E.c0_add, add_assoc])
    (by simp only [E.c1_add, add_assoc])
  zero_add x := E.ext_c (by simp only [E.c0_add, E.c0_zero, zero_add])
    (by simp only [E.c1_add, E.c1_zero, zero_add])
  add_zero x := E.ext_c (by simp only [E.c0_add, E.c0_zero, add_zero])
    (by simp only [E.c1_add, E.c1_zero, add_zero])
  add_comm x y := E.ext_c (by simp only [E.c0_add, add_comm]) (by simp only [E.c1_add, add_comm])
  neg_add_cancel x := E.ext_c (by rw [E.c0_add, E.c0_zero]; exact neg_add_cancel x.c0)
    (by rw [E.c1_add, E.c1_zero]; exact neg_add_cancel x.c1)
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib x y z := by
    simp only [E.mul_def, E.add_def, E.ext_c_iff]
    constructor <;> ring
  right_distrib x y z := by
    simp only [E.mul_def, E.add_def, E.ext_c_iff]
    constructor <;> ring
  zero_mul x := by
    simp only [E.mul_def, E.zero_def, E.ext_c_iff]
    constructor <;> ring
  mul_zero x := by
    simp only [E.mul_def, E.zero_def, E.ext_c_iff]
    constructor <;> ring
  mul_assoc x y z := by
    simp only [E.mul_def, E.ext_c_iff]
    constructor <;> ring
  one_mul x := by
    simp only [E.mul_def, E.one_def, E.ext_c_iff]
    constructor <;> ring
  mul_one x := by
    simp only [E.mul_def, E.one_def, E.ext_c_iff]
    constructor <;> ring
  mul_comm x y := by
    simp only [E.mul_def, E.ext_c_iff]
    constructor <;> ring
  npow n x := x ^ n
  npow_zero _ := rfl
  npow_succ n x := by
    refine E.pow_succ_of_assoc x n ?_ ?_ ?_
    all_goals intros
    all_goals simp only [E.mul_def, E.one_def, E.ext_c_iff]
    all_goals constructor <;> ring
  natCast_zero := rfl
  natCast_succ n := by
    show (if (n + 1) % 2 = 0 then (0 : E) else 1) = (if n % 2 = 0 then 0 else 1) + 1
    split_ifs <;> first | rfl | omega
  exists_pair_ne := ⟨0, 1, by decide⟩
  inv_zero := by
    rw [E.inv_def, E.zero_def, E.norm]
    simp only [mul_zero, add_zero, inv_zero]
  mul_inv_cancel x hx := by
    have hN := E.norm_ne_zero hx
    rw [E.inv_def, E.mul_def, E.one_def]
    congr 1
    · rw [← mul_inv_cancel₀ hN, E.norm]
      ring
    · rw [show x.c0 * (x.c1 * (E.norm x)⁻¹) + x.c1 * ((x.c0 + g * x.c1) * (E.norm x)⁻¹) +
          x.c1 * (x.c1 * (E.norm x)⁻¹) * g = (x.c0 * x.c1 * (E.norm x)⁻¹ +
          g * x.c1 * x.c1 * (E.norm x)⁻¹) + (x.c0 * x.c1 * (E.norm x)⁻¹ +
          g * x.c1 * x.c1 * (E.norm x)⁻¹) by ring, CharTwo.add_self_eq_zero]
  qsmul := (Rat.castRec · * ·)
  nnqsmul := (NNRat.castRec · * ·)

instance instCharPE : CharP E 2 := ⟨fun n ↦ by
  show (if n % 2 = 0 then (0 : E) else 1) = 0 ↔ 2 ∣ n
  rw [Nat.dvd_iff_mod_eq_zero]
  split <;> simp_all [show (1 : E) ≠ 0 by decide]⟩

instance : Finite E := Finite.of_equiv (Fin 2 → K) E.equivFn.symm

/-- A proof-only enumeration of `E`. -/
noncomputable instance instFintypeE : Fintype E := Fintype.ofFinite E

theorem E.card : Fintype.card E = 2 ^ 128 := by
  rw [Fintype.card_congr E.equivFn, Fintype.card_fun, K.card, Fintype.card_fin]
  norm_num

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

end

end Common.Parameters
