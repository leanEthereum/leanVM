module

public import NativeRustcX64.XmssVerify.Leaf.Stages

/-!
# Region 5, the leaf (x86-64)

From the chain ends at `1776` (`b55`), the stages `b55` to `b61` reach the fold's first state at
`b62` with the leaf `wotsLeafHash pp e ends` in RCX and RDX (`leaf_spec`).
-/

namespace NativeRustcX64.XmssVerifyProof

open NativeRustc Leaf

public section

variable [Host]

/-- **Region 5, the leaf**: from `b55` to `b62`, the fold's level 0. -/
theorem leaf_spec : LeafSpec := by
  intro ends r hp hc hpre m h
  refine Eventually.bind (stage55 hp hc hpre h) fun st ⟨hpc, h⟩ ↦ pc_at hpc ?_
  refine Eventually.bind (stage56 hp hc hpre h) fun st ⟨hpc, h, hbx, hA, hH⟩ ↦ pc_at hpc ?_
  refine Eventually.bind (stage57 hp hc hpre h hbx hA hH)
    fun st ⟨hpc, h, hbx, hA, hH⟩ ↦ pc_at hpc ?_
  refine Eventually.bind (stage58 hp hc hpre h hbx hA hH) fun st ⟨hpc, h, hbx, hH⟩ ↦ pc_at hpc ?_
  refine Eventually.bind (stage59 hp hc hpre h hbx hH) fun st ⟨hpc, h, hbx, hH⟩ ↦ pc_at hpc ?_
  refine Eventually.bind (stage60 hp hc hpre h hbx hH) fun st ⟨hpc, h, hbx, hL⟩ ↦ pc_at hpc ?_
  exact stage61 hp hpre h hbx hL

end

end NativeRustcX64.XmssVerifyProof
