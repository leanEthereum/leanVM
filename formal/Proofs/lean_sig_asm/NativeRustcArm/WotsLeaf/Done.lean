module

public import NativeRustcArm.WotsLeaf.Final
public import NativeRustcArm.WotsLeaf.ChainLoop
public import NativeRustcArm.WotsLeaf.Leaf

/-!
# `wots_leaf` meets its contract (AArch64)

The chains (`chains_spec`, from the hash step's statement) and the leaf (`leaf_spec`) close
`wots_leaf_spec_of`.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

public section

variable [Host]

/-- **`wots_leaf` meets its contract**, given the hash step's statement. -/
theorem wots_leaf_spec_of_step (hstep : StepSpec) {k : Nat} (hp : Placed code k) (hc : Callees) :
    Spec (Kraken.Labels.label! entryLabel) WotsLeafPre WotsLeafPost :=
  wots_leaf_spec_of (chains_spec hstep) leaf_spec hp hc

end

end NativeRustcArm.WotsLeaf
