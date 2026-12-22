module

public import NativeRustcVm.Field.Clmul

/-! Karatsuba multiplication in the cubic extension. The reduction is linear, so the
six wide products can be reduced after their coefficients have been combined. -/

namespace NativeRustcVm.Field

public section

/-- `EW::mul` is the model's `EW.mul`, by Karatsuba (`reduce_xor`, `kmul_cross`). -/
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
