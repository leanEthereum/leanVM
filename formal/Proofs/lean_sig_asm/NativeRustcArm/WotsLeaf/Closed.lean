module

public import NativeRustcArm.WotsLeaf.Done
public import NativeRustcArm.WotsLeaf.ChainStep

/-!
# `wots_leaf` meets its contract (AArch64), closed

The hash step (`step_spec`) closes `wots_leaf_spec_of_step`.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

public section

variable [Host]

/-- **`wots_leaf` meets its contract.** -/
theorem wots_leaf_spec {k : Nat} (hp : Placed code k) (hc : Callees) :
    Spec (Kraken.Labels.label! entryLabel) WotsLeafPre WotsLeafPost :=
  wots_leaf_spec_of_step step_spec hp hc

end

end NativeRustcArm.WotsLeaf
