module

public import ProverAsm.Statement.Transcript.X64

/-!
# Open obligations of `transcript_absorb_nonce` on x86-64

The two end lemmas of `transcript_absorb_nonce` that `ProverAsm.Transcript.X64.theorems_of_open` assumes. No
proof of them exists: each is a field of `AbsorbNonce`, and `NativeRustcProverX64.Transcript.Proof.AbsorbNonce`
is to prove a theorem of the same name and statement. This module goes once it does.
-/

@[expose] public section

namespace ProverAsmTodo.Transcript.X64

open ProverAsm.Statement.Transcript.X64

/-- The lemmas of `transcript_absorb_nonce` to prove. -/
structure AbsorbNonce : Prop where
  /-- `transcript_absorb_nonce` binds a grinding nonce, from an entry state with every byte outside its regions unmapped. -/
  absorb_nonce_confined : AbsorbNonceConfined
  /-- `transcript_absorb_nonce` binds a grinding nonce: `absorb_nonce_confined` on the whole memory, by the frame of a restricted run. -/
  absorb_nonce_correct : AbsorbNonceCorrect

end ProverAsmTodo.Transcript.X64

end
