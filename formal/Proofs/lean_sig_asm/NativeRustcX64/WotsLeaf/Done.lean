module

public import NativeRustcX64.WotsLeaf.Final
public import NativeRustcX64.WotsLeaf.EncodeSpec
public import NativeRustcX64.WotsLeaf.ChainLoop

/-!
# `wots_leaf` meets its contract (x86-64)

The encoding's region (`encode_spec`) and the chains (`chainsSpec`) close `wots_leaf_spec_of`.
-/

namespace NativeRustcX64.WotsLeafProof

public section

theorem encodeExit [Host] : EncodeExit :=
  fun r hp hc hpre ↦ by
    refine Eventually.mono (encode_spec r hp hc hpre) ?_
    rintro st (h1 | ⟨x, hx, hpc, hlen, hAC⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨x, hx, hlen, hpc, hAC⟩

/-- **`wots_leaf` meets its contract.** -/
theorem wots_leaf_spec [Host] {k : Nat} (hp : Placed Sphincs.WotsLeaf.code k) (hc : Callees) :
    Spec (Kraken.Labels.label! NativeRustcX64.Sphincs.WotsLeaf.entryLabel) WotsLeafPre WotsLeafPost :=
  wots_leaf_spec_of encodeExit chainsSpec hp hc

end

end NativeRustcX64.WotsLeafProof
