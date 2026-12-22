module

public import NativeRustcVmArm.Top.Assembly.Base
public import NativeRustcVmArm.Sumcheck.ClimbLevel
public import NativeRustcVmArm.Sumcheck.InsD
public import NativeRustcVmArm.Sumcheck.RowsLeaf
public import NativeRustcVmArm.Sumcheck.Leaf
public import NativeRustcVmArm.Sumcheck.QueryOpenings

/-!
# The Merkle openings, placed in `leanvm_verify`'s program

`TState::query_openings` and its helpers, instantiated at their places in `Vm.code`.
They authenticate leaves in Merkle word order. At level zero the leaf has the configured zero
prefix; at deeper levels each extension element occupies three consecutive words. The leaf hash
takes the full width in words, whereas the transcript consumes only the carried row bytes.
-/

namespace NativeRustcVmArm.Assembly

open NativeRustcArm NativeRustcVmArm.Placement

public section

variable [NativeRustcArm.Host] (hP : VmAsm.Statement.Arm.AllPlaced)
include hP

theorem insD : ∀ ps, Spec (Kraken.label! NativeRustcVmArm.Vm.TranscriptInsD.entryLabel)
    (InsDPre ps) (InsDPost ps) :=
  Sumcheck.InsD.insD_spec (placed_TranscriptInsD hP)

theorem rowsLeaf : ∀ a q rows, Spec (Kraken.label! NativeRustcVmArm.Vm.RowsLeaf.entryLabel)
    (RowsLeafPre a q rows) (RowsLeafPost rows) :=
  Sumcheck.RowsLeaf.rowsLeaf_spec (placed_RowsLeaf hP)

theorem climbLevel : ∀ a s ns, Spec (Kraken.label! NativeRustcVmArm.Vm.TStateClimbLevel.entryLabel)
    (ClimbLevelPre a s ns) (ClimbLevelPost a s ns) :=
  Sumcheck.ClimbLevel.climbLevel_spec (placed_TStateClimbLevel hP) (backDigest hP) (hashPair hP)

theorem keccak256WordsLeaf : ∀ a q rows,
    Spec (Kraken.label! NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.entryLabel)
      (Keccak256WordsLeafPre a q rows) (Keccak256WordsLeafPost rows) :=
  Sumcheck.Leaf.keccak256WordsLeaf_spec (placed_Keccak256WordsOfQueryOpenings hP) (memset hP)
    (keccakF hP)

theorem queryOpenings : ∀ a s Q, Spec (Kraken.label! NativeRustcVmArm.Vm.TStateQueryOpenings.entryLabel)
    (QueryOpeningsPre a s Q) (QueryOpeningsPost a s Q) :=
  Sumcheck.QueryOpenings.queryOpenings_spec (placed_TStateQueryOpenings hP) (insD hP)
    (keccak256WordsLeaf hP) (climbLevel hP) (memcpy hP)

end

end NativeRustcVmArm.Assembly
