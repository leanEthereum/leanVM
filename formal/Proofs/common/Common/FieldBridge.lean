module

public import Common.FieldLaws
public import Common.FieldBridgeK
public import Common.FieldModulus

/-!
# The statement's fields are CompPoly's

`K` is CompPoly's `BF64` and `E` its extension `BF64.Ext3` by `y^3 + y + 1`, as fields:
`K.ringEquivBF` and `E.ringEquivExt` carry every operation of the statement to CompPoly's
(`K.toBF_mul`, `E.toExt_mul`). The fields' laws are `Common.FieldLaws`', `E.toExt`'s sums and
products `Common.FieldModulus`'; a module imports this one only where its proof reads CompPoly.
-/

@[expose] public section

namespace LeanVM.Parameters

open CompPoly.Extension BF64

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

/-! ## `E` is `Ext3` -/

/-- `E` and `Ext3`, as sets. -/
def E.equivExt : E ≃ Ext3 := ⟨E.toExt, E.ofExt, E.ofExt_toExt, E.toExt_ofExt⟩

@[simp] theorem E.coeff_toExt_zero (x : E) : Ext.coeff x.toExt eIdx0 = x.c0.toBF := rfl
@[simp] theorem E.coeff_toExt_one (x : E) : Ext.coeff x.toExt eIdx1 = x.c1.toBF := rfl
@[simp] theorem E.coeff_toExt_two (x : E) : Ext.coeff x.toExt eIdx2 = x.c2.toBF := rfl

@[simp] theorem E.toExt_neg (x : E) : (-x).toExt = -x.toExt :=
  E.toExt_eq_iff.mpr ⟨rfl, rfl, rfl⟩
@[simp] theorem E.toExt_sub (x y : E) : (x - y).toExt = x.toExt - y.toExt := by
  rw [show x - y = x + y from rfl, E.add_def]; exact E.toExt_eq_iff.mpr ⟨rfl, rfl, rfl⟩

/-- `E` and `Ext3`, as fields. -/
def E.ringEquivExt : E ≃+* Ext3 :=
  { E.equivExt with
    map_mul' := E.toExt_mul
    map_add' := E.toExt_add }

@[simp] theorem E.toExt_inv (x : E) : x⁻¹.toExt = x.toExt⁻¹ := map_inv₀ E.ringEquivExt x

@[simp] theorem E.toExt_div (x y : E) : (x / y).toExt = x.toExt / y.toExt :=
  map_div₀ E.ringEquivExt x y

/-! ## The statement's field primitives are CompPoly's

Each primitive of the statement's fields is, through the ring isomorphisms `K.toBF` and `E.toExt`,
the CompPoly definition it stands for (`K` as `BF64`, `E` as `Ext3`): the arithmetic above, and the
conversions below (`K.ofLane`, `K.lane` and `E.ofLimbs` by `K.toBF`'s and `E.toExt`'s
definitions). -/

theorem E.toBF_limb (x : E) (i : Fin 3) : (x.limb i).toBF = Ext.coeff x.toExt i := by
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

theorem E.toExt_ofK (a : K) : (ofK a).toExt = Ext.ofBase a.toBF := by
  rw [ofK_def]
  apply Ext.ext
  intro i
  rw [Ext.coeff_ofBase]
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

theorem E.nat_card : Nat.card E = 2 ^ 192 := by
  rw [Nat.card_congr E.equivExt, nat_card_ext3]

end LeanVM.Parameters

end
