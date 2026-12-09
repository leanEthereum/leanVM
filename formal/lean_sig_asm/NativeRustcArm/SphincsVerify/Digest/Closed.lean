module

public import NativeRustcArm.SphincsVerify.Digest.Spec

/-!
# Region 2, the digest, closed

`AtDigest` carries X20 as its last conjunct, which `digest_spec_of` asks for.
-/

namespace NativeRustcArm.SphincsVerifyProof.Digest

public section

/-- **Region 2, the digest.** -/
theorem digest_spec [NativeRustcArm.Host] : DigestSpec :=
  digest_spec_of fun _ _ h ↦ h.2.2.2.2.2.2

end

end NativeRustcArm.SphincsVerifyProof.Digest
