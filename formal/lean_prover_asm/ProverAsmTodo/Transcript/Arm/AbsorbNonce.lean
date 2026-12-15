module

public import ProverAsm.Statement.Transcript.Arm

/-!
# Open obligations of `transcript_absorb_nonce` on AArch64

The two end lemmas of `transcript_absorb_nonce` that `ProverAsm.Transcript.Arm.theorems_of_open` assumes. No
proof of them exists: each is a field of `AbsorbNonce`, and `NativeRustcProverArm.Transcript.Proof.AbsorbNonce`
is to prove a theorem of the same name and statement. This module goes once it does.
-/

@[expose] public section

namespace ProverAsmTodo.Transcript.Arm

open ProverAsm.Statement.Transcript.Arm

/-- The lemmas of `transcript_absorb_nonce` to prove. -/
structure AbsorbNonce : Prop where
  /-- `transcript_absorb_nonce` binds a grinding nonce, from an entry state with every byte outside its regions unmapped. -/
  absorb_nonce_confined : AbsorbNonceConfined
  /-- `transcript_absorb_nonce` binds a grinding nonce: `absorb_nonce_confined` on the whole memory, by the frame of a restricted run. -/
  absorb_nonce_correct : AbsorbNonceCorrect

end ProverAsmTodo.Transcript.Arm

end
