module

public import NativeRustcVmX64.Top.Assembly.Sumcheck
public import NativeRustcVmX64.Sumcheck.Leaf
public import NativeRustcVmX64.Sumcheck.QueryOpenings

/-!
# The Merkle openings, placed in `leanvm_verify`'s program

`keccak256_words::<query_openings's closure>` (a leaf's hash) and `TState::query_openings`,
instantiated at their places in `Vm.code` with their callees' instantiated contracts.
-/

namespace NativeRustcVmX64.Assembly

open NativeRustcX64 NativeRustcVmX64.Placement

public section

variable [Host] (hP : VmAsm.Statement.X64.AllPlaced)
include hP

theorem keccak256WordsLeaf : ∀ a q rows,
    Spec (Kraken.label! NativeRustcVmX64.Vm.Keccak256WordsOfQueryOpenings.entryLabel)
      (Keccak256WordsLeafPre a q rows) (Keccak256WordsLeafPost rows) :=
  Sumcheck.Leaf.keccak256WordsLeaf_spec (placed_Keccak256WordsOfQueryOpenings hP) (memset hP)
    (keccakF hP)

theorem queryOpenings : ∀ a s Q, Spec (Kraken.label! NativeRustcVmX64.Vm.TStateQueryOpenings.entryLabel)
    (QueryOpeningsPre a s Q) (QueryOpeningsPost a s Q) :=
  Sumcheck.QueryOpenings.queryOpenings_spec (placed_TStateQueryOpenings hP) (insD hP)
    (keccak256WordsLeaf hP) (climbLevel hP)

end

end NativeRustcVmX64.Assembly
