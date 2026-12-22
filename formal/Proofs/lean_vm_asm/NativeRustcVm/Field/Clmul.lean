module

public import Common.Clmul
public import NativeRustcVm.Field.Rust
public import NativeVm.Model.Field

/-!
# The product in `K`

`kmul` is `BF64.mul` (`kmul_eq_mul`, `Common.Clmul`), which is the statement's product of the lanes
(`K.toBF_mul`), the model's `kmul` (`kmul_eq`).
-/

namespace NativeRustcVm.Field

open LeanVM.Parameters

public section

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
