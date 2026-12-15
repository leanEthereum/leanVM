module

public import NativeRustcArm.SphincsVerify.Digest.Index

/-!
# Region 2, the digest: `DigestSpec`

From `AtDigest` at `b28` to `AtFors` at `b33`: the digest input and `H_msg` (`hash_spec`), the
loop's start (`init_spec`), the 17 leaves (`loop_spec`), the index words and the leaves' copy
(`words_spec`).
-/

namespace NativeRustcArm.SphincsVerifyProof.Digest

public section

/-- **Region 2, the digest.** -/
theorem digest_spec [NativeRustcArm.Host] : DigestSpec := by
  intro r hp hc hpre m hA
  have hlen := Run.length_dg r
  refine Run.stage r (hash_spec r hp hpre hc.1 hA) fun m₂ h₂ ↦
    Run.stage r (init_spec r hp hpre h₂) fun m₃ h₃ ↦
    Run.stage r (loop_spec r hp hpre hlen h₃) fun m₄ h₄ ↦ words_spec r hp hpre hc.1 h₄

end

end NativeRustcArm.SphincsVerifyProof.Digest
