/-
  Rv64mcFaithful.ProofF.Whir.RingWeight.Bits

  **What parts P3 to P6 of `RingWeight::evaluate` share beyond `Lemmas.lean`**: the inner loop's product one
  coordinate on (`prodAt_succ`), and the bit facts of the Karatsuba combination: the second product's low word's top
  bit is its fourth class's (`lo_top`), its doubled high word is its reversed low product with the low bit cleared
  (`shr1_shl1`, `top_bit`), and the reversal's last swap keeps its high bits (`swap1_hi`). The bit facts are checked
  bit by bit, as `FoldRow/Values.lean` checks its own.

  ## Main results

  * `prodAt_succ`, `cls3_top`, `swap1_hi`, `top_bit`, `shr1_shl1`, `lo_top`
-/

import Rv64mcFaithful.ProofF.Whir.RingWeight.Lemmas

namespace Rv64mc.ProofF.Whir.RingWeight

open RiscvZkvm.Rv64 Rv64mc.ProofF.Shared Rv64mc.Spec.Field

/-! ## The product one coordinate on -/

/-- **The product at `(k, j + 1)`** is the product at `(k, j)` times the iteration's factor. -/
theorem prodAt_succ (X : Ctx) {k j : Nat} (hl : X.x.length = X.n) (hj : j < X.n) :
    X.prodAt k (j + 1) = X.prodAt k j * X.sAt k j := by
  have h1 : j < (X.passes k).2.length := by rw [passes_len]; exact hj
  have h2 : j < X.x.length := by omega
  unfold Ctx.prodAt Ctx.innerAt Ctx.sAt Ctx.valAt Ctx.chAt
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.toList_some, Option.toList_some, innerP_snoc _ _ _ _ _ (by simp only [List.length_take]; omega)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some]

/-! ## Bit facts of the Karatsuba combination -/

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

theorem shr1_shl1 (x : Word) : x >>> 1 <<< 1 = x &&& 0xfffffffffffffffe#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp

/-- The masked product's fourth class: the three other classes' bits are off `0x8888…`. -/
theorem cls3 (A B C D : Word) :
    (A &&& 0x1111111111111111#64 ||| B &&& 0x2222222222222222#64 ||| C &&& 0x4444444444444444#64 |||
      D &&& 0x8888888888888888#64) &&& 0x8888888888888888#64 = D &&& 0x8888888888888888#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  interval_cases i <;> simp

/-- **A product's low word's top bit** is its class sum `z3`'s, masked. -/
theorem lo_top (a b : Word) : lo128 (Model.clmul a b) >>> 63 = (zc a b 3 &&& Model.classMask 3) >>> 63 := by
  have h : Model.clmulLow a b &&& 0x8888888888888888#64 = zc a b 3 &&& 0x8888888888888888#64 := by
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    rw [cls3]
    simp only [zc, zq, pm, List.foldl, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, classMask_0, classMask_1,
      classMask_2, classMask_3]
    ac_rfl
  rw [Model.clmul, lo128_join, ← cls3_top, h, classMask_3]

end Rv64mc.ProofF.Whir.RingWeight
