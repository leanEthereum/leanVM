module

public import Common.Clmul
public import NativeRustcVm.Field.Rust
public import NativeVm.Model.Field
public import Common.FieldBridgeK

/-!
# The product in `K`

`clmul a b` is CompPoly's `carryLessMul` (`wide_ofBitVec_clmul`, `Common.Clmul`). `reduce` is the
statement's `K.reduce` (`reduce_eq`), so `kmul` is `BF64.mul`, which is the statement's product of
the lanes (`K.toBF_mul`), the model's `kmul` (`kmul_eq`).
-/

namespace NativeRustcVm.Field

open Polynomial BinaryField LeanVM.Parameters
open LeanVM.Fast.Field (wide getLsbD_wide)

public section

/-- **`reduce` is the statement's `K.reduce`.** -/
theorem reduce_eq (lo hi : BitVec 64) :
    reduce lo hi = (K.reduce (UInt64.ofBitVec hi) (UInt64.ofBitVec lo)).toBitVec := by
  simp only [reduce, K.reduce, K.tailLow, K.tailHigh, UInt64.toBitVec_xor,
    UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight]
  simp [BitVec.shiftLeft_xor_distrib]
  ac_rfl

/-- **`reduce` gives the element the pair stands for** in `GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)`. -/
theorem toQuot_reduce (lo hi : BitVec 64) :
    BF64.toQuot (BF64.ofBitVec (reduce lo hi)) =
      AdjoinRoot.mk BF64.basePoly (toPoly hi * X ^ 64 + toPoly lo) := by
  rw [reduce_eq, BF64.reduce_wide, BF64.toQuot, BF64.toPolyBF64, BF64.toBitVec_ofBitVec,
    BF64.toPoly_reduce, toPoly_wide, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec,
    AdjoinRoot.mk_eq_mk]
  refine ⟨-((toPoly hi * X ^ 64 + toPoly lo) / BF64.basePoly), ?_⟩
  rw [EuclideanDomain.mod_eq_sub_mul_div]
  ring

/-- The product in the quotient. -/
theorem toQuot_kmul (a b : BitVec 64) :
    BF64.toQuot (BF64.ofBitVec (kmul a b)) =
      AdjoinRoot.mk BF64.basePoly (toPoly a) * AdjoinRoot.mk BF64.basePoly (toPoly b) := by
  rw [kmul, toQuot_reduce, toPoly_clmul, map_mul]

/-- `kmul` is `BF64.mul`. -/
theorem kmul_eq_mul (a b : BitVec 64) :
    kmul a b = (BF64.mul (BF64.ofBitVec a) (BF64.ofBitVec b)).toBitVec := by
  rw [kmul, reduce_eq, BF64.reduce_wide, wide_ofBitVec_clmul]
  rfl

/-- **`kmul` is the model's**, the statement's product of the lanes (`K.toBF_mul`). -/
theorem kmul_eq (a b : BitVec 64) :
    kmul a b = (NativeVm.Model.kmul (UInt64.ofBitVec a) (UInt64.ofBitVec b)).toBitVec := by
  rw [kmul_eq_mul]
  show _ = (K.ofLane (UInt64.ofBitVec a) * K.ofLane (UInt64.ofBitVec b)).toBF.toBitVec
  rw [K.toBF_mul]
  rfl

/-- `kmul` on the model's lanes. -/
theorem kmul_toBitVec (a b : UInt64) :
    kmul a.toBitVec b.toBitVec = (NativeVm.Model.kmul a b).toBitVec :=
  kmul_eq a.toBitVec b.toBitVec

end

end NativeRustcVm.Field
