module

public import NativeRustcArm.SphincsVerify.Compose
public import NativeRustc.Sphincs.Verify

/-!
# `sphincs_verify` is the Rust model's verification, from its regions

`verify_correct_of`: placed in a program, given its callees' contracts and its regions'
statements, `sphincs_verify` on raw `(pk, msg, sig)` byte buffers (36, 36 and 9930 bytes) returns
to its caller `verifyFieldsWithKeccak (decodePk pk) (decodeMsg msg) (decodeSig sig)` in X0, SP and
the callee-saved registers kept, no byte changed outside its stack (`NativeRustc.Sphincs.verify_decode_bytes`).
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs

public section

variable [NativeRustcArm.Host]

/-- **`sphincs_verify` from its regions is the Rust model's verification.** -/
theorem verify_correct_of {k : Nat} (hp : Placed Sphincs.SphincsVerify.code k) (hc : AllCallees)
    (h1 : ParseSpec) (h2 : DigestSpec) (h3 : ForsSpec) (h4 : LayersSpec)
    {pk msg sig : List UInt8} (hpk : pk.length = 36) (hmsg : msg.length = 36)
    (hsig : sig.length = 9930) {m : MachineData}
    (hpre : (Run.mk m pk msg sig hpk hmsg hsig k).Pre) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦ st.pc = retOf m ∧
      st.data.regs.X0 = (if Native.SphincsVerifier.verifyFieldsWithKeccak (Native.SphincsVerifier.decodePk pk)
        (Native.SphincsVerifier.decodeMsg msg) (Native.SphincsVerifier.decodeSig sig) then 1 else 0) ∧
      SameOutside m.dmem st.data.dmem (InRange (stackBelow m sphincsStack) sphincsStack) ∧
      Saved m st.data) ⟨m, label NativeRustcArm.Sphincs.SphincsVerify.entryLabel⟩ := by
  have h0 := NativeRustcArm.Sphincs.SphincsVerify.entry_at
  have hl : label NativeRustcArm.Sphincs.SphincsVerify.entryLabel =
      NativeRustcArm.Host.addrOf (k + NativeRustcArm.Sphincs.SphincsVerify.b0Offset) := hp.label h0
  rw [hl, NativeRustcArm.Sphincs.SphincsVerify.b0Offset, Nat.add_zero]
  have := run_correct ⟨m, pk, msg, sig, hpk, hmsg, hsig, k⟩ hp hc hpre h1 h2 h3 h4
  rw [NativeRustc.Sphincs.verify_decode_bytes pk msg sig hpk hmsg hsig] at this
  exact this

end

end NativeRustcArm.SphincsVerifyProof
