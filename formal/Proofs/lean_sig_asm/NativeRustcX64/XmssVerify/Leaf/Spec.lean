module

public import NativeRustcX64.XmssVerify.Leaf.Stages

/-!
# Region 5, the leaf (x86-64)

From the chain ends at `2736` (`b45`), the stages `b45` to `b50` reach `b51` with the leaf
`wotsLeafHash pp e ends` at `200` (`leaf_spec`): the hasher at `2736` absorbs `P` from `180`, the
address from `440` and the ends' copy from `1136`.
-/

namespace NativeRustcX64.XmssVerifyProof

open NativeRustc NativeRustcX64.Xmss.XmssVerify Leaf

public section

variable [Host]

/-- **Region 5, the leaf**: from `b45` to `b51`. -/
theorem leaf_spec : LeafSpec := by
  intro ends r hp hc hpre m h
  refine Eventually.bind (stage46 hp hc hpre h) fun st ⟨hpc, h, hB⟩ ↦ pc_at hpc ?_
  refine Eventually.bind (stage47 hp hc hpre h hB) fun st ⟨hpc, h⟩ ↦ pc_at hpc ?_
  refine Eventually.bind (stage_update hp hc hpre b47_in_code run_b47 h (pp_at h.1.2.2.1)
    (length_pp r) (by native_decide) (by native_decide) (by native_decide) (by native_decide) rfl rfl rfl rfl rfl rfl rfl)
    fun st ⟨hpc, h⟩ ↦ pc_at (hpc.trans (by rw [b47_next])) ?_
  refine Eventually.bind (stage_update hp hc hpre b48_in_code run_b48 h h.2.2.1
    (length_adrs 1 r.e 0 0) (by native_decide) (by native_decide) (by native_decide) (by native_decide) rfl rfl rfl rfl rfl
    rfl rfl) fun st ⟨hpc, h⟩ ↦ pc_at (hpc.trans (by rw [b48_next])) ?_
  refine Eventually.bind (stage_update hp hc hpre b49_in_code run_b49 h h.1.2.2.2.2.2.2 h.1.1
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) rfl rfl rfl rfl rfl rfl rfl)
    fun st ⟨hpc, h⟩ ↦ pc_at (hpc.trans (by rw [b49_next])) ?_
  exact stage51 hp hc hpre h

end

end NativeRustcX64.XmssVerifyProof
