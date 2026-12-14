module

public import NativeRustcX64.SphincsVerify.Digest.Index

/-!
# Region 2, the digest: `DigestSpec` (x86-64)

From `AtHMsg` at `b29` to `AtFors` at `b34`: `keccak256::hash` of the `H_msg` input (`hash_step`),
the alignment (`align_step`), `digest_fields`' leaves (`loop_spec`), the index's words and the copy
of the leaves (`fields_step`), then the FORS loop's registers (`setup_step`). No step reads the
direction flag.
-/

namespace NativeRustcX64.SphincsVerifyProof

open Digest NativeRustcX64.Sphincs.SphincsVerify

public section

/-- **Region 2, the digest** (x86-64). -/
theorem digest_spec [Host] : DigestSpec := by
  intro r hp hc _ hpre m ⟨hA, _⟩
  exact Run.stage r (hash_step r hp hc hpre hA) fun m₁ h₁ ↦
    Run.stage r (align_step r hp hpre h₁) fun m₂ h₂ ↦
      Run.stage r (loop_spec r hp hpre (length_hdigest r) h₂) fun m₃ h₃ ↦
        Run.stage r (fields_step r hp hc hpre h₃) fun m₄ h₄ ↦ setup_step r hp hpre h₄

end

end NativeRustcX64.SphincsVerifyProof
