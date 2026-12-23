module

public import Fast.FieldCopy
public import Spec.Field
public import Common.KBits
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.Pi
public meta import Spec.Field
import Common.FieldBridgeK
import Common.FieldModulus
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring

/-!
# The statement's fields are fields

`K` and `E` with the statement's own operations are Mathlib fields (`instFieldK`, `instFieldE`)
of characteristic two, `E` a `K`-algebra by `ofK`. Every operation of the instances is the
statement's, or Mathlib's default built from them, so no diamond.

`K`'s laws are `BF64`'s, read through the bijection `K.toBF` (`Common.FieldBridgeK`), and `E`'s
ring laws are CompPoly's `Ext3`'s, read through the injective map of sums and products `E.toExt`
(`Common.FieldModulus`). `E`'s inverse multiplies by its conjugates over the norm, which vanishes
only at `0` because `E` has no zero divisors, `y^3 + y + 1` being irreducible over `K`. This module
imports CompPoly only privately: its importers see `K` and `E` alone. The bits of `K` are
`Common.KBits`'.
-/

namespace LeanVM.Parameters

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
  split <;> simp_all [show (1 : K) ≠ 0 by native_decide]⟩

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

/-! ## The limbs of `E` -/

/-! ### The defining equations of `E`'s arithmetic -/

theorem ofK_def (a : K) : ofK a = E.ofLimbs a 0 0 := by unfold ofK; rfl
theorem E.zero_def : (0 : E) = E.ofLimbs 0 0 0 := by show E.zero = _; unfold E.zero; rfl
theorem E.one_def : (1 : E) = E.ofLimbs 1 0 0 := by show E.one = _; unfold E.one; rfl
theorem E.add_def (x y : E) : x + y = E.ofLimbs (x.c0 + y.c0) (x.c1 + y.c1) (x.c2 + y.c2) := by
  show E.add x y = _; unfold E.add; rfl
theorem E.pow_eq_powBySquaring (x : E) (n : ℕ) : x ^ n = powBySquaring n x n 1 := by
  show E.pow x n = _; unfold E.pow; rfl
theorem E.frobenius_def (x : E) : E.frobenius x = E.ofLimbs x.c0 x.c2 (x.c1 + x.c2) := by
  unfold E.frobenius; rfl

/-- The product, coefficient by coefficient: `y^3 = y + 1` and `y^4 = y^2 + y` fold the
coefficients `d3 = a1·b2 + a2·b1` and `d4 = a2·b2` of `y^3` and `y^4` back. -/
theorem E.mul_def (x y : E) : x * y =
    E.ofLimbs (x.c0 * y.c0 + (x.c1 * y.c2 + x.c2 * y.c1))
      (x.c0 * y.c1 + x.c1 * y.c0 + (x.c1 * y.c2 + x.c2 * y.c1) + x.c2 * y.c2)
      (x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 + x.c2 * y.c2) := by
  show E.mul x y = _; unfold E.mul; rfl

@[simp] theorem E.c0_add (x y : E) : (x + y).c0 = x.c0 + y.c0 := by rw [E.add_def]
@[simp] theorem E.c1_add (x y : E) : (x + y).c1 = x.c1 + y.c1 := by rw [E.add_def]
@[simp] theorem E.c2_add (x y : E) : (x + y).c2 = x.c2 + y.c2 := by rw [E.add_def]
@[simp] theorem E.c0_zero : (0 : E).c0 = 0 := by rw [E.zero_def]
@[simp] theorem E.c1_zero : (0 : E).c1 = 0 := by rw [E.zero_def]
@[simp] theorem E.c2_zero : (0 : E).c2 = 0 := by rw [E.zero_def]
@[simp] theorem E.c0_one : (1 : E).c0 = 1 := by rw [E.one_def]
@[simp] theorem E.c1_one : (1 : E).c1 = 0 := by rw [E.one_def]
@[simp] theorem E.c2_one : (1 : E).c2 = 0 := by rw [E.one_def]
@[simp] theorem E.c0_ofK (a : K) : (ofK a).c0 = a := by rw [ofK_def]
@[simp] theorem E.c1_ofK (a : K) : (ofK a).c1 = 0 := by rw [ofK_def]
@[simp] theorem E.c2_ofK (a : K) : (ofK a).c2 = 0 := by rw [ofK_def]
@[simp] theorem E.c0_ofLimbs (c0 c1 c2 : K) : (E.ofLimbs c0 c1 c2).c0 = c0 := rfl
@[simp] theorem E.c1_ofLimbs (c0 c1 c2 : K) : (E.ofLimbs c0 c1 c2).c1 = c1 := rfl
@[simp] theorem E.c2_ofLimbs (c0 c1 c2 : K) : (E.ofLimbs c0 c1 c2).c2 = c2 := rfl

theorem E.ext_c_iff {x y : E} : x = y ↔ x.c0 = y.c0 ∧ x.c1 = y.c1 ∧ x.c2 = y.c2 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    cases x
    cases y
    cases h0
    cases h1
    cases h2
    rfl

/-- Two words with the same coefficients are equal. -/
theorem E.ext_c {x y : E} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) : x = y :=
  E.ext_c_iff.mpr ⟨h0, h1, h2⟩

/-- Words with the same limbs are equal. -/
theorem E.ext {x y : E} (h : ∀ i, x.limb i = y.limb i) : x = y := E.ext_c (h 0) (h 1) (h 2)

/-- `E` as its three limbs. -/
def E.equivFn : E ≃ (Fin 3 → K) where
  toFun x := x.limb
  invFun f := E.ofLimbs (f 0) (f 1) (f 2)
  left_inv _ := rfl
  right_inv f := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl

@[simp] theorem E.equivFn_apply (x : E) : E.equivFn x = x.limb := rfl

/-! ## `E` is a field

The ring laws are `Ext3`'s, through the injective map of sums and products `E.toExt`
(`Common.FieldModulus`). The inverse multiplies by the product `m = σ(x)·σ²(x)` of `x`'s two
conjugates: `x·m` lies in `K`, and is nonzero for `x ≠ 0` since `E` has no zero divisors. -/

/-- The Frobenius sends only `0` to `0`. -/
private theorem E.eq_zero_of_frobenius_eq_zero {x : E} (h : E.frobenius x = 0) : x = 0 := by
  simp only [E.frobenius_def, E.ext_c_iff, E.c0_zero, E.c1_zero, E.c2_zero] at h ⊢
  obtain ⟨h0, h2, h1⟩ := h
  rw [h2, add_zero] at h1
  exact ⟨h0, h1, h2⟩

/-- **`x` times its two conjugates lies in `K`.** -/
private theorem E.mul_conj (x : E) :
    x * (E.frobenius x * E.frobenius (E.frobenius x)) =
      ofK (x * (E.frobenius x * E.frobenius (E.frobenius x))).c0 := by
  -- `reduce_mod_char!` reads the characteristic from a local instance.
  have := instCharPK
  refine E.ext_c rfl ?_ ?_ <;>
    simp only [E.c1_ofK, E.c2_ofK, E.mul_def, E.frobenius_def, E.c1_ofLimbs, E.c2_ofLimbs] <;>
    ring_nf <;> reduce_mod_char!

/-- The inverse as the conjugates' product over the norm. -/
theorem E.inv_def (x : E) : x⁻¹ = E.frobenius x * E.frobenius (E.frobenius x) *
    ofK (x * (E.frobenius x * E.frobenius (E.frobenius x))).c0⁻¹ := by
  show E.inv x = _
  unfold E.inv
  rw [E.mul_def (E.frobenius x * E.frobenius (E.frobenius x)), ofK_def]
  simp only [mul_zero, add_zero, zero_add]

/-- A nonzero word times its inverse is `1`. -/
theorem E.mul_inv_cancel {x : E} (hx : x ≠ 0) : x * x⁻¹ = 1 := by
  have hm : E.frobenius x * E.frobenius (E.frobenius x) ≠ 0 := fun h ↦ by
    rcases E.eq_zero_or_eq_zero_of_mul_eq_zero h with h | h
    · exact hx (E.eq_zero_of_frobenius_eq_zero h)
    · exact hx (E.eq_zero_of_frobenius_eq_zero (E.eq_zero_of_frobenius_eq_zero h))
  rw [E.inv_def]
  have hxm := E.mul_conj x
  generalize E.frobenius x * E.frobenius (E.frobenius x) = m at hm hxm ⊢
  generalize (x * m).c0 = N at hxm ⊢
  have hN : N ≠ 0 := by
    rintro rfl
    rcases E.eq_zero_or_eq_zero_of_mul_eq_zero (hxm.trans (by rw [ofK_def, E.zero_def])) with h | h
    exacts [hx h, hm h]
  have hK : ofK N * ofK N⁻¹ = 1 := by
    rw [ofK_def, ofK_def, E.mul_def, E.one_def, mul_inv_cancel₀ hN]
    simp only [mul_zero, zero_mul, add_zero]
  apply E.toExt_injective
  rw [E.toExt_mul, E.toExt_mul, ← mul_assoc, ← E.toExt_mul, hxm, ← E.toExt_mul, hK]

/-- Casts by parity, as in characteristic two. -/
instance : NatCast E := ⟨fun n ↦ if n % 2 = 0 then 0 else 1⟩
instance : IntCast E := ⟨Int.castDef⟩
instance : Div E := ⟨fun x y ↦ x * y⁻¹⟩

/-- `E` is a field: its ring laws are `Ext3`'s, through `E.toExt`. -/
instance instFieldE : Field E where
  add_assoc x y z := by apply E.toExt_injective; simp only [E.toExt_add, add_assoc]
  zero_add x := by apply E.toExt_injective; simp only [E.toExt_add, E.toExt_zero, zero_add]
  add_zero x := by apply E.toExt_injective; simp only [E.toExt_add, E.toExt_zero, add_zero]
  add_comm x y := by apply E.toExt_injective; simp only [E.toExt_add, add_comm]
  neg_add_cancel x := E.ext_c (by rw [E.c0_add, E.c0_zero]; exact neg_add_cancel x.c0)
    (by rw [E.c1_add, E.c1_zero]; exact neg_add_cancel x.c1)
    (by rw [E.c2_add, E.c2_zero]; exact neg_add_cancel x.c2)
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib x y z := by apply E.toExt_injective; simp only [E.toExt_mul, E.toExt_add, mul_add]
  right_distrib x y z := by apply E.toExt_injective; simp only [E.toExt_mul, E.toExt_add, add_mul]
  zero_mul x := by apply E.toExt_injective; simp only [E.toExt_mul, E.toExt_zero, zero_mul]
  mul_zero x := by apply E.toExt_injective; simp only [E.toExt_mul, E.toExt_zero, mul_zero]
  mul_assoc x y z := by apply E.toExt_injective; simp only [E.toExt_mul, mul_assoc]
  one_mul x := by apply E.toExt_injective; simp only [E.toExt_mul, E.toExt_one, one_mul]
  mul_one x := by apply E.toExt_injective; simp only [E.toExt_mul, E.toExt_one, mul_one]
  mul_comm x y := by apply E.toExt_injective; simp only [E.toExt_mul, mul_comm]
  npow n x := x ^ n
  npow_zero _ := rfl
  npow_succ n x := by apply E.toExt_injective; simp only [E.toExt_pow, E.toExt_mul, pow_succ]
  natCast_zero := rfl
  natCast_succ n := by
    show (if (n + 1) % 2 = 0 then (0 : E) else 1) = (if n % 2 = 0 then 0 else 1) + 1
    split_ifs <;> first | rfl | omega
  exists_pair_ne := ⟨0, 1, by decide⟩
  inv_zero := by
    have h0 : E.frobenius 0 = 0 := by
      rw [E.frobenius_def, E.zero_def]
      simp only [add_zero]
    apply E.toExt_injective
    rw [E.inv_def, E.toExt_mul, E.toExt_mul, h0, E.toExt_zero, zero_mul, zero_mul]
  mul_inv_cancel _ hx := E.mul_inv_cancel hx
  qsmul := (Rat.castRec · * ·)
  nnqsmul := (NNRat.castRec · * ·)

instance instCharPE : CharP E 2 := ⟨fun n ↦ by
  show (if n % 2 = 0 then (0 : E) else 1) = 0 ↔ 2 ∣ n
  rw [Nat.dvd_iff_mod_eq_zero]
  split <;> simp_all [show (1 : E) ≠ 0 by native_decide]⟩

instance : Finite E := Finite.of_equiv (Fin 3 → K) E.equivFn.symm

/-- A proof-only enumeration of `E`. -/
noncomputable instance instFintypeE : Fintype E := Fintype.ofFinite E

theorem E.card : Fintype.card E = 2 ^ 192 := by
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

end LeanVM.Parameters
