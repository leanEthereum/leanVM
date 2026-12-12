module

public import NativeRustcX64.SphincsVerify.Digest.Index

/-!
# Region 2, the digest: `DigestSpec` (x86-64)

From `AtHMsg` at `b28` to `AtFors` at `b32`: `keccak256::hash` of the `H_msg` input (`hash_step`),
the alignment (`align_step`), `digest_fields`' leaves (`loop_spec`), then the index's words, the
copy of the leaves and the FORS loop's registers (`copy_step`). The direction flag, clear at the
start, is kept by every step (`DfKept`): the `rep movsq` of `b31` runs with it clear.
-/

namespace NativeRustcX64.SphincsVerifyProof

open Digest NativeRustcX64.Sphincs.SphincsVerify

public section

/-- **Region 2, the digest** (x86-64). -/
theorem digest_spec [Host] : DigestSpec := by
  intro r hp hc hdfk hpre m ⟨hA, hdf⟩
  have pre : Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b31Offset ∧ AfterLoop r (hdigest r) st.data) ⟨m, r.pc b28Offset⟩ :=
    Run.stage r (hash_step r hp hc hpre hA) fun m₁ h₁ ↦
      Run.stage r (align_step r hp hpre h₁) fun m₂ h₂ ↦
        loop_spec r hp hpre (length_hdigest r) h₂
  refine eventually_trans _ _ _ _ (Eventually.dfKept hdfk pre) fun st ⟨⟨hpc, hL⟩, hdf'⟩ ↦ ?_
  obtain ⟨m₃, pc₃⟩ := st
  simp only at hpc hdf'
  subst hpc
  exact copy_step r hp hpre hdfk hL (hdf'.trans hdf)

end

end NativeRustcX64.SphincsVerifyProof
