module

public import NativeRustcX64.SphincsVerify.Digest.Spill

/-!
# Region 2, the digest: `DigestSpec` (x86-64)

From `AtHMsg` at `b34` to `AtFors` at `b44`: `H_msg`'s input is built and copied (`build_spec`),
hashed twice (`clear_spec` to `hash1_spec`), its 7 bytes copied (`tail_spec`), `digest_fields`'
leaves extracted (`loop_spec`), the index and the leaves' copy (`idx_spec`), the FORS loop's
registers (`spill_spec`).
-/

namespace NativeRustcX64.SphincsVerifyProof

open Digest NativeRustcX64.Sphincs.SphincsVerify

public section

/-- **Region 2, the digest** (x86-64). -/
theorem digest_spec [Host] : DigestSpec := by
  intro r hp hc hpre m hA
  refine Run.stage r (build_spec r hp hc hpre hA) fun m₁ h₁ ↦
    Run.stage r (clear_spec r hp hc hpre h₁) fun m₂ h₂ ↦
    Run.stage r (absorb_spec r hp hc hpre h₂) fun m₃ h₃ ↦
    Run.stage r (hash0_spec r hp hc hpre h₃) fun m₄ h₄ ↦
    Run.stage r (one_spec r hp hc hpre h₄) fun m₅ h₅ ↦
    Run.stage r (hash1_spec r hp hc hpre h₅) fun m₆ h₆ ↦
    Run.stage r (tail_spec r hp hpre h₆) fun m₇ h₇ ↦ ?_
  obtain ⟨hK, hbx, h15, hD⟩ := h₇
  have hS : LoopInv r (hDigest r) 0 m₇ := ⟨by decide, hK, by simpa using h15, by simpa using hbx, hD,
    fun i hi ↦ absurd hi (by rw [length_leavesBytes]; omega)⟩
  exact Run.stage r (loop_spec r hp hpre (length_hDigest r) hS) fun m₈ h₈ ↦
    Run.stage r (idx_spec r hp hc hpre h₈) fun m₉ h₉ ↦ spill_spec r hp hpre h₉

end

end NativeRustcX64.SphincsVerifyProof
