module

public import NativeRustcX64.XmssVerify.Leaf.Stages

/-!
# Region 5, the leaf (x86-64)

From the chain ends at `1952` (`b46`), the stages `b46` to `b51` reach `b52` with the leaf
`wotsLeafHash pp e ends` at `120` (`leaf_spec`): the hasher absorbs `P` from `74`, the address
from `1648` and the ends' copy from `352`.
-/

namespace NativeRustcX64.XmssVerifyProof

open NativeRustc NativeRustcX64.Xmss.XmssVerify Leaf

public section

variable [Host]

/-- **Region 5, the leaf**: from `b46` to `b52`. -/
theorem leaf_spec : LeafSpec := by
  intro ends r hp hc hpre m h
  refine Eventually.bind (stage46 hp hc hpre h) fun st ⟨hpc, h, hB⟩ ↦ pc_at hpc ?_
  refine Eventually.bind (stage47 hp hc hpre h hB) fun st ⟨hpc, h⟩ ↦ pc_at hpc ?_
  refine Eventually.bind (stage_update hp hc hpre b48_in_code run_b48 h (pp_at h.1.2.2.1)
    (length_pp r) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl)
    fun st ⟨hpc, h⟩ ↦ pc_at (hpc.trans (by rw [b48_next])) ?_
  refine Eventually.bind (stage_update hp hc hpre b49_in_code run_b49 h h.2.2.1
    (length_adrs 1 r.e 0 0) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
    rfl rfl) fun st ⟨hpc, h⟩ ↦ pc_at (hpc.trans (by rw [b49_next])) ?_
  refine Eventually.bind (stage_update hp hc hpre b50_in_code run_b50 h h.1.2.2.2.2.2 h.1.1
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl)
    fun st ⟨hpc, h⟩ ↦ pc_at (hpc.trans (by rw [b50_next])) ?_
  exact stage51 hp hc hpre h

end

end NativeRustcX64.XmssVerifyProof
