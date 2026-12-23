/-
  LeanVM.Guest.CoreMode.Fn.child_claim_list_mono_last.Sound

  `child_claim_list_mono_last`'s own routing facts and families, sound (`CoreMode/FnReg.lean`): its
  divisor, its ghost family's reads and links.
-/

module

public import LeanVM.Guest.EndExecCoreFn
import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.EndExecCoreMono
import LeanVM.Guest.CoreMode.Gen.MonoWalkOk
public import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono_last.Data
import LeanVM.Guest.EndExecCoreLink
import LeanVM.Guest.B1.Common.Find
import Clean.Circuit.Basic
import Std.Tactic.BVDecide.Normalize.Prop

namespace LeanVM.Guest.CoreMode.Own.child_claim_list_mono_last

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
    LeanVM.Guest.EndExec
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Digest (listFns5_mem listFns3_mem)

public section

/-- **Its divisor, nonzero** (the gap walk, `mono_ok`): the region of the last claims with no entry
left, at each entry size. -/
theorem nzs_ok : ∀ c ∈ nzs, NzOk c := by
  simp only [nzs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, NzOk]
  exact ⟨nzVal_ml_of listFns5_mem (mono_ok _ listFns5_mem)
      find% «child_claim_list_mono_last__L0_L5» (by decide) (by decide +kernel),
    nzVal_ml_of listFns3_mem (mono_ok _ listFns3_mem)
      find% «child_claim_list_mono_last__L0_L3» (by decide) (by decide +kernel)⟩

/-- **Its ghost family's reads and links** (the gap walk, `mono_ok`). -/
theorem mlLoops_ok : ∀ c ∈ mlLoops, MlLoopOk c := by
  intro c _ r hr I hI σ bufs kids ht fn hf hk hdr
  obtain ⟨hpar4, a, ha, h5, hm5, hsub⟩ := ml_inst hr mono_ok hI ht hf hk
  exact ⟨_, hsub,
      fun Cf hCf hgl hgh ↦ by subst hCf; exact mlGlF hk hgl hgh hpar4 (rd_hdr hdr ha) h5 hm5⟩

end

end LeanVM.Guest.CoreMode.Own.child_claim_list_mono_last
