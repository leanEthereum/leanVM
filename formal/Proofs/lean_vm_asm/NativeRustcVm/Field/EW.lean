module

public import NativeRustcVm.Field.Clmul

/-! Karatsuba multiplication in the cubic extension. The reduction is linear, so the
six wide products can be reduced after their coefficients have been combined. -/

namespace NativeRustcVm.Field

open Polynomial BinaryField

public section

private theorem reduce_xor (a b c d : BitVec 64) :
    reduce (a ^^^ c) (b ^^^ d) = reduce a b ^^^ reduce c d := by
  simp only [reduce, BitVec.shiftLeft_xor_distrib, BitVec.ushiftRight_xor_distrib]
  ac_rfl

private theorem reduce_clmul (a b : BitVec 64) :
    reduce (clmul a b).1 (clmul a b).2 = kmul a b := rfl

private theorem kmul_cross (a c b d : BitVec 64) :
    kmul (a ^^^ c) (b ^^^ d) ^^^ kmul a b ^^^ kmul c d = kmul a d ^^^ kmul c b := by
  have hx (x y : BitVec 64) : BF64.toQuot (BF64.ofBitVec (x ^^^ y)) =
      BF64.toQuot (BF64.ofBitVec x) + BF64.toQuot (BF64.ofBitVec y) :=
    BF64.toQuot_add _ _
  suffices BF64.toQuot (BF64.ofBitVec (kmul (a ^^^ c) (b ^^^ d) ^^^ kmul a b ^^^ kmul c d)) =
      BF64.toQuot (BF64.ofBitVec (kmul a d ^^^ kmul c b)) from
    congrArg BF64.toBitVec (BF64.toQuot_injective this)
  simp only [hx, toQuot_kmul, toPoly_xor, ← map_mul, ← map_add]
  apply congrArg (AdjoinRoot.mk BF64.basePoly)
  have two_zero (p : (ZMod 2)[X]) : p + p = 0 := by
    rw [← two_mul]
    exact ZMod2Poly.two_mul p
  linear_combination two_zero (toPoly a * toPoly b) + two_zero (toPoly c * toPoly d)

/-- `EW::mul` is the model's `EW.mul`. -/
theorem ewMul_eq (a0 a1 a2 b0 b1 b2 : BitVec 64) :
    ewMul a0 a1 a2 b0 b1 b2 =
      let r := NativeVm.Model.EW.mul ⟨.ofBitVec a0, .ofBitVec a1, .ofBitVec a2⟩
        ⟨.ofBitVec b0, .ofBitVec b1, .ofBitVec b2⟩
      (r.c0.toBitVec, r.c1.toBitVec, r.c2.toBitVec) := by
  simp only [ewMul, NativeVm.Model.EW.mul, UInt64.toBitVec_xor, ← kmul_eq, reduce_xor,
    reduce_clmul, kmul_cross, Prod.mk.injEq]
  simp only [BitVec.xor_assoc, BitVec.xor_comm, true_and]
  ac_rfl

end

end NativeRustcVm.Field
