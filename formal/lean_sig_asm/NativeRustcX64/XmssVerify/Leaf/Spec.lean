module

public import NativeRustcX64.XmssVerify.Leaf.Stages

/-!
# Region 5, the leaf (x86-64)

From the chain ends at `2104` (`b48`), the stages `b48` to `b53` reach `b54` with the leaf
`wotsLeafHash pp e ends` at `136` (`leaf_spec`): the hasher absorbs `P` from `90`, the address
from `2104` and the ends' copy from `704`.
-/

namespace NativeRustcX64.XmssVerifyProof

open NativeRustc NativeRustcX64.Xmss.XmssVerify Leaf

public section

variable [Host]

/-- **Region 5, the leaf**: from `b48` to `b54`. -/
theorem leaf_spec : LeafSpec := by
  intro ends r hp hc hpre m h
  refine Eventually.bind (stage48 hp hc hpre h) fun st ⟨hpc, h, hB⟩ ↦ pc_at hpc ?_
  refine Eventually.bind (stage49 hp hc hpre h hB) fun st ⟨hpc, h⟩ ↦ pc_at hpc ?_
  refine Eventually.bind (stage_update hp hc hpre b50_in_code run_b50 h (pp_at h.1.2.2.1)
    (length_pp r) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl)
    fun st ⟨hpc, h⟩ ↦ pc_at (hpc.trans (by rw [b50_next])) ?_
  refine Eventually.bind (stage_update hp hc hpre b51_in_code run_b51 h h.2.2.1
    (length_adrs 1 r.e 0 0) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
    rfl rfl) fun st ⟨hpc, h⟩ ↦ pc_at (hpc.trans (by rw [b51_next])) ?_
  refine Eventually.bind (stage_update hp hc hpre b52_in_code run_b52 h h.1.2.2.2.2.2 h.1.1
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl)
    fun st ⟨hpc, h⟩ ↦ pc_at (hpc.trans (by rw [b52_next])) ?_
  exact stage53 hp hc hpre h

end

end NativeRustcX64.XmssVerifyProof
