module

public import NativeRustcX64.Code.Sphincs.SphincsVerify.Names

public import NativeRustcX64.SphincsVerify.Compose

/-!
# `sphincs_verify` returns the byte model's verdict, from its regions

`verify_correct_of`: placed in a program, given its callees' contracts (`Callees`,
`LayerCallees`) and its regions' statements, `sphincs_verify` on raw `(pk, msg, sig)` byte buffers
(36, 36 and 9930 bytes) returns to its caller `sphincsVerifyBytes pk msg sig` in RAX, RSP 8 above,
its registers and memory kept. `NativeRustc.Sphincs.verify_decode_bytes` turns the verdict into
the Statement's `verifyFieldsWithKeccak` of the decoded inputs.
-/

namespace NativeRustcX64.SphincsVerifyProof

open NativeRustc

public section

variable [Host]

/-- **`sphincs_verify` from its regions returns the byte model's verdict.** -/
theorem verify_correct_of {k : Nat} (hp : Placed Sphincs.SphincsVerify.code k) (hc : Callees)
    (hl : LayerCallees) (h1 : ParseSpec) (h2 : DigestSpec) (h3 : ForsSpec) (h4 : LayersSpec)
    {pk msg sig : List UInt8} (hpk : pk.length = 36) (hmsg : msg.length = 36)
    (hsig : sig.length = 9930)
    {m : MachineData} (hpre : (Run.mk m pk msg sig hpk hmsg hsig k).Pre) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧
      rspOf st.data = rspOf m + 8#64 ∧
      reg st.data .rax = (if Sphincs.sphincsVerifyBytes pk msg sig then 1 else 0) ∧
      SameOutside m.dmem st.data.dmem (InRange (stackBelow m sphincsStack) sphincsStack) ∧
      Saved m st.data) ⟨m, label NativeRustcX64.Sphincs.SphincsVerify.entryLabel⟩ := by
  have h0 := NativeRustcX64.Sphincs.SphincsVerify.entry_at
  have hl' : label NativeRustcX64.Sphincs.SphincsVerify.entryLabel =
      Host.addrOf (k + NativeRustcX64.Sphincs.SphincsVerify.b0Offset) := hp.label h0
  rw [hl', NativeRustcX64.Sphincs.SphincsVerify.b0Offset, Nat.add_zero]
  exact run_correct ⟨m, pk, msg, sig, hpk, hmsg, hsig, k⟩ hp hc hl hpre h1 h2 h3 h4

end

end NativeRustcX64.SphincsVerifyProof
