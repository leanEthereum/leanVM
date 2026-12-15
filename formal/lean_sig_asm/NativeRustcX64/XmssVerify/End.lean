module

public import NativeRustcX64.Code.Xmss.XmssVerify.Names

public import NativeRustcX64.XmssVerify.Compose
public import NativeRustc.Xmss.Verify
public import XmssAsm.Statement.Sizes

/-!
# `xmss_verify` is leanXMSS verification, from its regions

`verify_correct_of`: placed in a program, given its callees' contracts and its regions'
statements, `xmss_verify` on raw `(pk, msg, sig)` byte buffers returns to its caller
`verifyFieldsWithKeccak (decodePk pk) (leafIndexOf rcx) (decodeMsg msg) (decodeSig sig)` in RAX, RSP 8 above, its
registers and memory kept; the leaf index is the low 32 bits of RCX (`leafIndexOf`).
-/

namespace NativeRustcX64.XmssVerifyProof

public section

/-- The leaf index of the statement is the run's `e`. -/
theorem leafOf_e (m : MachineData) :
    Native.XmssVerifier.leafOf (UInt32.ofNat (reg m .rcx).toNat) =
      XmssAsm.Statement.leafIndexOf (reg m .rcx) := by
  apply Fin.ext
  simp [Native.XmssVerifier.leafOf, XmssAsm.Statement.leafIndexOf]

variable [Host]

/-- **`xmss_verify` from its regions is leanXMSS verification.** -/
theorem verify_correct_of {k : Nat} (hp : Placed Xmss.XmssVerify.code k) (hc : Callees)
    (h1 : ParseSpec) (h2 : DigestSpec) (h3 : CodewordSpec) (h4 : ChainsSpec) (h5 : LeafSpec)
    (h6 : FoldSpec)
    {pk msg sig : List UInt8} (hpk : pk.length = 40) (hmsg : msg.length = 40)
    (hsig : sig.length = 2260)
    {m : MachineData} (hpre : (Run.mk m pk msg sig hpk hmsg hsig k).Pre) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧
      rspOf st.data = rspOf m + 8#64 ∧
      reg st.data .rax = (if Native.XmssVerifier.verifyFieldsWithKeccak
        (Native.XmssVerifier.decodePk pk) (XmssAsm.Statement.leafIndexOf (reg m .rcx))
        (Native.XmssVerifier.decodeMsg msg) (Native.XmssVerifier.decodeSig sig) then 1 else 0) ∧
      SameOutside m.dmem st.data.dmem (InRange (stackBelow m xmssStack) xmssStack) ∧
      Saved m st.data) ⟨m, label NativeRustcX64.Xmss.XmssVerify.entryLabel⟩ := by
  have h0 := NativeRustcX64.Xmss.XmssVerify.entry_at
  have hl : label NativeRustcX64.Xmss.XmssVerify.entryLabel =
      Host.addrOf (k + NativeRustcX64.Xmss.XmssVerify.b0Offset) := hp.label h0
  rw [hl, NativeRustcX64.Xmss.XmssVerify.b0Offset, Nat.add_zero]
  have := run_correct ⟨m, pk, msg, sig, hpk, hmsg, hsig, k⟩ hp hc hpre h1 h2 h3 h4 h5 h6
  rw [NativeRustc.Xmss.verify_decode_bytes pk msg sig _ hpk hmsg hsig] at this
  rw [← leafOf_e]
  exact this

end

end NativeRustcX64.XmssVerifyProof
