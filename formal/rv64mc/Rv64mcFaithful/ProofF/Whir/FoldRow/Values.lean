/-
  Rv64mcFaithful.ProofF.Whir.FoldRow.Values

  **The words `fold_row`'s inner loop stores** are the limbs of `values[2 j + 1] + affine * values[2 j]`
  (`c0_eq`, `c1_eq`): the code's expressions over the named products' halves, as the executor leaves them, against
  `Model.eMul` by `eMul_eq_halves`, `field_norm` and `ac_rfl`. The code takes the second product's low word's top
  bit from its fourth class (`cls3v`, `lo_top`), and its doubled high word from the reversed product with the low
  bit cleared (`shr1_shl1`, `top_bit`). Bit facts about the masks (`cls3`, `cls3_top`, `swap1_hi`) are checked bit by
  bit.

  ## Main definitions

  * `cls0v`, `cls1v`, `cls2v`, `cls3v`: the classes of `clmul_low`'s product before their masks

  ## Main results

  * `cls3`, `cls3_top`, `swap1_hi`, `top_bit`, `lo_top`, `shr1_shl1`, `c0_eq`, `c1_eq`
-/

import Rv64mcFaithful.ProofF.Whir.FoldRow.Defs

namespace Rv64mc.ProofF.Whir.FoldRow

open RiscvZkvm.Rv64 Rv64mc.ProofF.Shared Rv64mc.Spec.Field

/-- A class of the masked product: the three other classes' bits are off `0x8888…`. -/
theorem cls3 (A B C D : Word) :
    (A &&& 0x1111111111111111#64 ||| B &&& 0x2222222222222222#64 ||| C &&& 0x4444444444444444#64 |||
      D &&& 0x8888888888888888#64) &&& 0x8888888888888888#64 = D &&& 0x8888888888888888#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  interval_cases i <;> simp

theorem cls3_top (x : Word) : (x &&& 0x8888888888888888#64) >>> 63 = x >>> 63 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp

/-- The last swap of the reversal, its high bits. -/
theorem swap1_hi (x : Word) :
    (x >>> 1 &&& 0x5555555555555555#64 ||| (x &&& 0x5555555555555555#64) <<< 1) &&& 0xaaaaaaaaaaaaaaaa#64 =
      (x &&& 0x5555555555555555#64) <<< 1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp

theorem top_bit (r : Word) : (r &&& 0xfffffffffffffffe#64) >>> 63 = (r &&& 0xaaaaaaaaaaaaaaaa#64) >>> 63 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp

/-- The fourth class of `clmul_low a b`'s product, before its mask. -/
def cls3v (a b : Word) : Word :=
  (a &&& 0x1111111111111111#64) * (b &&& 0x8888888888888888#64) ^^^
    (a &&& 0x2222222222222222#64) * (b &&& 0x4444444444444444#64) ^^^
    (a &&& 0x4444444444444444#64) * (b &&& 0x2222222222222222#64) ^^^
    (a &&& 0x8888888888888888#64) * (b &&& 0x1111111111111111#64)

/-- **A product's low word's top bit** is its fourth class's. -/
theorem lo_top (a b : Word) : lo128 (Model.clmul a b) >>> 63 = (cls3v a b &&& 0x8888888888888888#64) >>> 63 := by
  rw [Model.clmul, lo128_join, ← cls3_top, Model.clmulLow]
  simp only [classMask_0, classMask_1, classMask_2, classMask_3]
  rw [cls3]
  rfl

/-- The classes of `clmul_low a b`'s product, before their masks (`Model.clmulLow`'s `z0` to `z2`). -/
def cls0v (a b : Word) : Word :=
  (a &&& 0x1111111111111111#64) * (b &&& 0x1111111111111111#64) ^^^
    (a &&& 0x2222222222222222#64) * (b &&& 0x8888888888888888#64) ^^^
    (a &&& 0x4444444444444444#64) * (b &&& 0x4444444444444444#64) ^^^
    (a &&& 0x8888888888888888#64) * (b &&& 0x2222222222222222#64)

def cls1v (a b : Word) : Word :=
  (a &&& 0x1111111111111111#64) * (b &&& 0x2222222222222222#64) ^^^
    (a &&& 0x2222222222222222#64) * (b &&& 0x1111111111111111#64) ^^^
    (a &&& 0x4444444444444444#64) * (b &&& 0x8888888888888888#64) ^^^
    (a &&& 0x8888888888888888#64) * (b &&& 0x4444444444444444#64)

def cls2v (a b : Word) : Word :=
  (a &&& 0x1111111111111111#64) * (b &&& 0x4444444444444444#64) ^^^
    (a &&& 0x2222222222222222#64) * (b &&& 0x2222222222222222#64) ^^^
    (a &&& 0x4444444444444444#64) * (b &&& 0x1111111111111111#64) ^^^
    (a &&& 0x8888888888888888#64) * (b &&& 0x8888888888888888#64)

/-- **The scratch words** at label 655: the slots' addresses, the cursor `c`, the destination `d`, `values[2 j + 1]`
(`w0`, `w1`), the first product's low word and reversed high word, the second's fourth class; `z0`, `z1` the
overwritten partial sums. -/
def scr (top c d w0 w1 z0 l0 r0 z1 q : Word) : List (Word × Word) :=
  [(top + 0xffffffffffffff48#64, d), (top + 0xffffffffffffff40#64, c), (top + 0xffffffffffffff38#64, w0),
    (top + 0xffffffffffffff30#64, w1), (top + 0xffffffffffffff28#64, z0), (top + 0xffffffffffffff28#64, l0),
    (top + 0xffffffffffffff20#64, r0), (top + 0xffffffffffffff18#64, z1), (top + 0xffffffffffffff10#64, q)]

theorem shr1_shl1 (x : Word) : x >>> 1 <<< 1 = x &&& 0xfffffffffffffffe#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp

/-- **The stored low limb.** -/
theorem c0_eq (a0 a1 v0 v1 w0 : Word) :
    w0 ^^^ (lo128 (Model.clmul a1 v1) ^^^ lo128 (Model.clmul a0 v0)) ^^^
      ((hi128 (Model.clmul a1 v1) ^^^ hi128 (Model.clmul a0 v0)) >>> 60 ^^^
      (hi128 (Model.clmul a1 v1) ^^^ hi128 (Model.clmul a0 v0)) >>> 61 ^^^
      (hi128 (Model.clmul a1 v1) ^^^ hi128 (Model.clmul a0 v0))) <<< 1 ^^^
      (((hi128 (Model.clmul a1 v1) ^^^ hi128 (Model.clmul a0 v0)) >>> 60 ^^^
      (hi128 (Model.clmul a1 v1) ^^^ hi128 (Model.clmul a0 v0)) >>> 61 ^^^
      (hi128 (Model.clmul a1 v1) ^^^ hi128 (Model.clmul a0 v0))) <<< 3 ^^^
      ((hi128 (Model.clmul a1 v1) ^^^ hi128 (Model.clmul a0 v0)) >>> 60 ^^^
      (hi128 (Model.clmul a1 v1) ^^^ hi128 (Model.clmul a0 v0)) >>> 61 ^^^
      (hi128 (Model.clmul a1 v1) ^^^ hi128 (Model.clmul a0 v0))) <<< 4) ^^^
      ((hi128 (Model.clmul a1 v1) ^^^ hi128 (Model.clmul a0 v0)) >>> 60 ^^^
      (hi128 (Model.clmul a1 v1) ^^^ hi128 (Model.clmul a0 v0)) >>> 61 ^^^
      (hi128 (Model.clmul a1 v1) ^^^ hi128 (Model.clmul a0 v0))) =
      (Model.eMul (a0, a1) (v0, v1)).1 ^^^ w0 := by
  rw [eMul_eq_halves]
  field_norm
  ac_rfl

/-- **The stored high limb.** -/
theorem c1_eq (a0 a1 v0 v1 w1 : Word) :
    w1 ^^^ (lo128 (Model.clmul a1 v1) ^^^ lo128 (Model.clmul a0 v0)) ^^^
      (lo128 (Model.clmul a1 v1) <<< 1 ^^^ lo128 (Model.clmul (a0 ^^^ a1) (v0 ^^^ v1))) ^^^
      ((((Model.clmulLow a1.reverse v1.reverse).reverse &&& 18446744073709551614#64 |||
      (cls3v a1 v1 &&& 9838263505978427528#64) >>> 63) ^^^ hi128 (Model.clmul (a0 ^^^ a1) (v0 ^^^ v1)) ^^^
      (hi128 (Model.clmul a1 v1) ^^^ hi128 (Model.clmul a0 v0))) >>> 61 ^^^
      ((Model.clmulLow a1.reverse v1.reverse).reverse &&& 12297829382473034410#64) >>> 63 ^^^
      ((((Model.clmulLow a1.reverse v1.reverse).reverse &&& 18446744073709551614#64 |||
      (cls3v a1 v1 &&& 9838263505978427528#64) >>> 63) ^^^ hi128 (Model.clmul (a0 ^^^ a1) (v0 ^^^ v1)) ^^^
      (hi128 (Model.clmul a1 v1) ^^^ hi128 (Model.clmul a0 v0))) >>> 60 ^^^
      (((Model.clmulLow a1.reverse v1.reverse).reverse &&& 18446744073709551614#64 |||
      (cls3v a1 v1 &&& 9838263505978427528#64) >>> 63) ^^^ hi128 (Model.clmul (a0 ^^^ a1) (v0 ^^^ v1)) ^^^
      (hi128 (Model.clmul a1 v1) ^^^ hi128 (Model.clmul a0 v0))))) <<< 1 ^^^
      (((((Model.clmulLow a1.reverse v1.reverse).reverse &&& 18446744073709551614#64 |||
      (cls3v a1 v1 &&& 9838263505978427528#64) >>> 63) ^^^ hi128 (Model.clmul (a0 ^^^ a1) (v0 ^^^ v1)) ^^^
      (hi128 (Model.clmul a1 v1) ^^^ hi128 (Model.clmul a0 v0))) >>> 61 ^^^
      ((Model.clmulLow a1.reverse v1.reverse).reverse &&& 12297829382473034410#64) >>> 63 ^^^
      ((((Model.clmulLow a1.reverse v1.reverse).reverse &&& 18446744073709551614#64 |||
      (cls3v a1 v1 &&& 9838263505978427528#64) >>> 63) ^^^ hi128 (Model.clmul (a0 ^^^ a1) (v0 ^^^ v1)) ^^^
      (hi128 (Model.clmul a1 v1) ^^^ hi128 (Model.clmul a0 v0))) >>> 60 ^^^
      (((Model.clmulLow a1.reverse v1.reverse).reverse &&& 18446744073709551614#64 |||
      (cls3v a1 v1 &&& 9838263505978427528#64) >>> 63) ^^^ hi128 (Model.clmul (a0 ^^^ a1) (v0 ^^^ v1)) ^^^
      (hi128 (Model.clmul a1 v1) ^^^ hi128 (Model.clmul a0 v0))))) <<< 3 ^^^
      ((((Model.clmulLow a1.reverse v1.reverse).reverse &&& 18446744073709551614#64 |||
      (cls3v a1 v1 &&& 9838263505978427528#64) >>> 63) ^^^ hi128 (Model.clmul (a0 ^^^ a1) (v0 ^^^ v1)) ^^^
      (hi128 (Model.clmul a1 v1) ^^^ hi128 (Model.clmul a0 v0))) >>> 61 ^^^
      ((Model.clmulLow a1.reverse v1.reverse).reverse &&& 12297829382473034410#64) >>> 63 ^^^
      ((((Model.clmulLow a1.reverse v1.reverse).reverse &&& 18446744073709551614#64 |||
      (cls3v a1 v1 &&& 9838263505978427528#64) >>> 63) ^^^ hi128 (Model.clmul (a0 ^^^ a1) (v0 ^^^ v1)) ^^^
      (hi128 (Model.clmul a1 v1) ^^^ hi128 (Model.clmul a0 v0))) >>> 60 ^^^
      (((Model.clmulLow a1.reverse v1.reverse).reverse &&& 18446744073709551614#64 |||
      (cls3v a1 v1 &&& 9838263505978427528#64) >>> 63) ^^^ hi128 (Model.clmul (a0 ^^^ a1) (v0 ^^^ v1)) ^^^
      (hi128 (Model.clmul a1 v1) ^^^ hi128 (Model.clmul a0 v0))))) <<< 4) ^^^
      ((((Model.clmulLow a1.reverse v1.reverse).reverse &&& 18446744073709551614#64 |||
      (cls3v a1 v1 &&& 9838263505978427528#64) >>> 63) ^^^ hi128 (Model.clmul (a0 ^^^ a1) (v0 ^^^ v1)) ^^^
      (hi128 (Model.clmul a1 v1) ^^^ hi128 (Model.clmul a0 v0))) >>> 61 ^^^
      ((Model.clmulLow a1.reverse v1.reverse).reverse &&& 12297829382473034410#64) >>> 63 ^^^
      ((((Model.clmulLow a1.reverse v1.reverse).reverse &&& 18446744073709551614#64 |||
      (cls3v a1 v1 &&& 9838263505978427528#64) >>> 63) ^^^ hi128 (Model.clmul (a0 ^^^ a1) (v0 ^^^ v1)) ^^^
      (hi128 (Model.clmul a1 v1) ^^^ hi128 (Model.clmul a0 v0))) >>> 60 ^^^
      (((Model.clmulLow a1.reverse v1.reverse).reverse &&& 18446744073709551614#64 |||
      (cls3v a1 v1 &&& 9838263505978427528#64) >>> 63) ^^^ hi128 (Model.clmul (a0 ^^^ a1) (v0 ^^^ v1)) ^^^
      (hi128 (Model.clmul a1 v1) ^^^ hi128 (Model.clmul a0 v0))))) =
      (Model.eMul (a0, a1) (v0, v1)).2 ^^^ w1 := by
  rw [eMul_eq_halves]
  field_norm
  simp only [lo_top]
  simp only [Model.clmul, lo128_join, hi128_join, shr1_shl1, top_bit]
  ac_rfl

end Rv64mc.ProofF.Whir.FoldRow
