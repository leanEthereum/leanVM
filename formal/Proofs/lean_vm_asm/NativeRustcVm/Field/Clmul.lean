module

public import Common.Clmul
public import NativeRustcVm.Field.Rust
public import NativeVm.Model.Field

/-!
# The product in `K`

`kmul` is the statement's product of the lanes (`kmul_lane`, `Common.Clmul`), the model's `kmul` (`kmul_eq`).
-/

namespace NativeRustcVm.Field

open LeanVM.Parameters

public section

/-- **`kmul` is the model's**, the statement's product of the lanes (`kmul_lane`). -/
theorem kmul_eq (a b : BitVec 64) :
    kmul a b = (NativeVm.Model.kmul (UInt64.ofBitVec a) (UInt64.ofBitVec b)).toBitVec :=
  kmul_lane (K.ofLane (UInt64.ofBitVec a)) (K.ofLane (UInt64.ofBitVec b))

/-- `kmul` on the model's lanes. -/
theorem kmul_toBitVec (a b : UInt64) :
    kmul a.toBitVec b.toBitVec = (NativeVm.Model.kmul a b).toBitVec :=
  kmul_eq a.toBitVec b.toBitVec

end

end NativeRustcVm.Field
