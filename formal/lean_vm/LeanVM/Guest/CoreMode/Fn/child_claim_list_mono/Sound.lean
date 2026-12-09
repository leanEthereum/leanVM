/-
  LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.Sound

  `child_claim_list_mono`'s own routing facts and families, sound (`CoreMode/FnReg.lean`): its frame loops and
  its first frame's table reads in range.
-/

module

public import LeanVM.Guest.EndExecCoreFn
import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.EndExecCoreMono
import LeanVM.Guest.CoreMode.Gen.MonoWalkOk
public import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.Data
public import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.Fam
import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.ResMG
import LeanVM.Guest.EndExecCoreLink

namespace LeanVM.Guest.CoreMode.Own.child_claim_list_mono

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec

public section

/-- **Its frame loops' reads and links** (the gap walk, `mono_ok`). -/
theorem cmLoops_ok : ∀ c ∈ cmLoops, CmLoopOk c := by
  intro c _ r hr I hI σ bufs kids ht fn hf hk hdr
  obtain ⟨a, ha, ha5, hsub⟩ := cm_inst hr mono_ok hI ht hf hk
  exact ⟨_, hsub, fun Cf hCf hgl hgh ↦ by subst hCf; exact cmGlF hk hgl hgh (rd_hdr hdr ha) ha5⟩

/-- **Its first frame's table reads in range** (`mgFam`, by the replay). -/
theorem fams_ok : ∀ c ∈ fams, OwnOk c := by
  simp only [fams, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  exact fun hr I hI σ bufs kids ht fn hf x h ↦ mgFam_inst mono_ok hr hI ht hf x h

end

end LeanVM.Guest.CoreMode.Own.child_claim_list_mono
