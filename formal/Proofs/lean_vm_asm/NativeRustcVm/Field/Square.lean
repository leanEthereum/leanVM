module

public import NativeRustcVm.Field.Clmul
public import Common.Clmul.Square

/-!
# The square in `K` and in `E`

`ksquare a`, the carry-less square by spreading, is `kmul a a` (`Common.Clmul.Square`'s
`ksquare_eq_kmul`), the model's `ksquare` (`ksquare_eq`). `timesX` is the model's `mulX`
(`timesX_eq`), so `EW::square` is the model's `EW.square` (`ewSquare_eq`).
-/

namespace NativeRustcVm.Field

public section

/-- **`ksquare` is the model's.** -/
theorem ksquare_eq (a : BitVec 64) :
    ksquare a = (NativeVm.Model.ksquare (UInt64.ofBitVec a)).toBitVec := by
  rw [ksquare_eq_kmul, kmul_eq]
  rfl

/-! ## The square in `E` -/

/-- **`times_x` is the model's `mulX`.** -/
theorem timesX_eq (a : BitVec 64) :
    timesX a = (NativeVm.Model.mulX (UInt64.ofBitVec a)).toBitVec := by
  simp only [timesX, NativeVm.Model.mulX, UInt64.toBitVec_xor, UInt64.toBitVec_and,
    UInt64.toBitVec_sub, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight]
  rfl

/-- **`EW::square` is the model's `EW.square`.** -/
theorem ewSquare_eq (a0 a1 a2 : BitVec 64) :
    ewSquare a0 a1 a2 =
      let r := NativeVm.Model.EW.square ⟨.ofBitVec a0, .ofBitVec a1, .ofBitVec a2⟩
      (r.c0.toBitVec, r.c1.toBitVec, r.c2.toBitVec) := by
  simp only [ewSquare, ksquare_eq, NativeVm.Model.EW.square, UInt64.toBitVec_xor]

end

end NativeRustcVm.Field
