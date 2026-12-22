module

public import Common.FieldBridgeK
import Mathlib.Tactic.LinearCombination
public meta import CompPoly.Fields.Binary.BF64.Impl
public meta import CompPoly.Fields.Binary.BF64.Ext3

/-!
# The modulus of `E`

`E = K[y]/(y^3 + y + 1)` is CompPoly's `BF64.Ext3`, the extension of `BF64` by the same cubic,
which has no root in `GF(2^64)` and so is irreducible (`BF64.ext3Poly_irreducible`). `E.toExt`
reads a word's limbs as `Ext3`'s coefficients and carries `E`'s sum, product and powers to `Ext3`'s
(`E.toExt_mul`: the product in `K[y]` reduced by `y^3 = y + 1`), so `E` has no zero divisors
(`E.eq_zero_or_eq_zero_of_mul_eq_zero`). `Common.FieldLaws` builds `E`'s field on these, and
`Common.FieldBridge` the ring isomorphism.
-/

@[expose] public section

namespace LeanVM.Parameters

open CompPoly.Extension BF64

/-- `Ext3`'s coefficient indices. -/
abbrev eIdx0 : Fin ext3Params.d := ⟨0, by decide⟩
abbrev eIdx1 : Fin ext3Params.d := ⟨1, by decide⟩
abbrev eIdx2 : Fin ext3Params.d := ⟨2, by decide⟩

/-- An `E` word as CompPoly's `Ext3`: limb `i` is the coefficient of `y^i`. -/
def E.toExt (x : E) : Ext3 := Ext.ofVector #v[x.c0.toBF, x.c1.toBF, x.c2.toBF]

/-- An `Ext3` word as an `E` word. -/
def E.ofExt (z : Ext3) : E :=
  ⟨K.ofBF (Ext.coeff z eIdx0), K.ofBF (Ext.coeff z eIdx1), K.ofBF (Ext.coeff z eIdx2)⟩

@[simp] theorem E.ofExt_toExt (x : E) : E.ofExt x.toExt = x := by
  cases x
  rfl

@[simp] theorem E.toExt_ofExt (z : Ext3) : (E.ofExt z).toExt = z := by
  apply Ext.ext
  intro i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

theorem E.toExt_injective : Function.Injective E.toExt :=
  fun a b h ↦ by rw [← E.ofExt_toExt a, h, E.ofExt_toExt]

/-- A word's image is fixed by its three coefficients. -/
theorem E.toExt_eq_iff {x : E} {z : Ext3} :
    x.toExt = z ↔ x.c0.toBF = Ext.coeff z eIdx0 ∧ x.c1.toBF = Ext.coeff z eIdx1 ∧
      x.c2.toBF = Ext.coeff z eIdx2 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    apply Ext.ext
    intro i
    match i with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2

@[simp] theorem E.toExt_zero : (0 : E).toExt = 0 := E.toExt_eq_iff.mpr ⟨rfl, rfl, rfl⟩
@[simp] theorem E.toExt_one : (1 : E).toExt = 1 := E.toExt_eq_iff.mpr ⟨rfl, rfl, rfl⟩
@[simp] theorem E.toExt_add (x y : E) : (x + y).toExt = x.toExt + y.toExt :=
  E.toExt_eq_iff.mpr ⟨rfl, rfl, rfl⟩

/-- A word is `c0 + c1·y + c2·y^2` in `Ext3`, `y` the adjoined root `ext3Gen`. -/
theorem E.toExt_eq (x : E) : x.toExt = algebraMap BF64 Ext3 x.c0.toBF +
    algebraMap BF64 Ext3 x.c1.toBF * ext3Gen + algebraMap BF64 Ext3 x.c2.toBF * ext3Gen ^ 2 := by
  have hgen2 :
      ext3Gen ^ 2 = Ext.ofFn fun i : Fin ext3Params.d ↦ if (i : ℕ) = 2 then 1 else 0 := by
    rw [show ext3Gen ^ 2 = Ext.monomialMod 2 from Ext.toQuot_injective (by
      rw [Ext.toQuot_pow, toQuot_ext3Gen, Ext.toQuot_monomialMod])]
    native_decide
  rw [← Algebra.smul_def, ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one, hgen2,
    ext3Gen_eq_gen]
  refine E.toExt_eq_iff.mpr ⟨?_, ?_, ?_⟩ <;>
    simp only [Ext.coeff_add, Ext.coeff_smul, Ext.coeff_one, Ext.coeff_gen, Ext.coeff_ofFn] <;>
    simp

/-- **`E`'s product is `Ext3`'s**: both are the product in `K[y]` reduced by `y^3 = y + 1`. -/
@[simp] theorem E.toExt_mul (x y : E) : (x * y).toExt = x.toExt * y.toExt := by
  have h0 : (x * y).c0 = x.c0 * y.c0 + (x.c1 * y.c2 + x.c2 * y.c1) := rfl
  have h1 : (x * y).c1 =
      x.c0 * y.c1 + x.c1 * y.c0 + (x.c1 * y.c2 + x.c2 * y.c1) + x.c2 * y.c2 := rfl
  have h2 : (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 + x.c2 * y.c2 := rfl
  rw [E.toExt_eq, E.toExt_eq x, E.toExt_eq y, h0, h1, h2]
  simp only [K.toBF_add, K.toBF_mul, map_add, map_mul]
  set a1 := algebraMap BF64 Ext3 x.c1.toBF
  set a2 := algebraMap BF64 Ext3 x.c2.toBF
  set b1 := algebraMap BF64 Ext3 y.c1.toBF
  set b2 := algebraMap BF64 Ext3 y.c2.toBF
  linear_combination (-(a1 * b2 + a2 * b1 + a2 * b2 * ext3Gen)) * ext3Gen_pow_three

@[simp] theorem E.toExt_pow (x : E) (n : ℕ) : (x ^ n).toExt = x.toExt ^ n := by
  rw [show x ^ n = powBySquaring n x n 1 from rfl,
    powBySquaring_map _ E.toExt_mul n x n 1 le_rfl, E.toExt_one, one_mul]

/-- `E` has no zero divisors, as `Ext3` is a field. -/
theorem E.eq_zero_or_eq_zero_of_mul_eq_zero {x y : E} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have h' : x.toExt * y.toExt = 0 := by rw [← E.toExt_mul, h, E.toExt_zero]
  refine (mul_eq_zero.mp h').imp (fun hx ↦ ?_) (fun hy ↦ ?_)
  · exact E.toExt_injective (hx.trans E.toExt_zero.symm)
  · exact E.toExt_injective (hy.trans E.toExt_zero.symm)

end LeanVM.Parameters

end
