module

public import NativeRustcVmArm.Top.Assembly.Sumcheck
public import NativeRustcVmArm.Sumcheck.Leaf
public import NativeRustcVmArm.Sumcheck.QueryOpenings

/-!
# The Merkle openings, placed in `leanvm_verify`'s program

`keccak256_words::<query_openings's closure>` (a leaf's hash) and `TState::query_openings`,
instantiated at their places in `Vm.code` with their callees' instantiated contracts.
-/

namespace NativeRustcVmArm.Assembly

open NativeRustcArm NativeRustcVmArm.Placement

public section

variable [NativeRustcArm.Host] (hP : VmAsm.Statement.Arm.AllPlaced)
include hP

theorem keccak256WordsLeaf : ∀ a q rows,
    Spec (label NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.entryLabel)
      (Keccak256WordsLeafPre a q rows) (Keccak256WordsLeafPost rows) :=
  Sumcheck.Leaf.keccak256WordsLeaf_spec (placed_Keccak256WordsOfQueryOpenings hP) (memset hP)
    (keccakF hP)

theorem queryOpenings : ∀ a s Q, Spec (label NativeRustcVmArm.Vm.TStateQueryOpenings.entryLabel)
    (QueryOpeningsPre a s Q) (QueryOpeningsPost a s Q) :=
  Sumcheck.QueryOpenings.queryOpenings_spec (placed_TStateQueryOpenings hP) (insD hP)
    (keccak256WordsLeaf hP) (climbLevel hP) (memcpy hP)

end

end NativeRustcVmArm.Assembly
