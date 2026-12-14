module

public import Bridge.NativeRustcArm.Code.Xmss.XmssVerify.Names

public import NativeRustcArm.XmssVerify.Compose
public import NativeRustc.Xmss.Verify

/-!
# `xmss_verify` is leanXMSS verification, from its regions

`verify_correct_of`: placed in a program, given its callees' contracts and its regions'
statements, `xmss_verify` on raw `(pk, msg, sig)` byte buffers returns to its caller (X30)
`verifyFieldsWithKeccak (decodePk pk) (decodeMsg msg) (decodeSig sig)` in X0, no byte changed
outside its stack, its registers and memory kept.
-/

namespace NativeRustcArm.XmssVerifyProof

public section

variable [NativeRustcArm.Host]

/-- **`xmss_verify` from its regions is leanXMSS verification.** -/
theorem verify_correct_of {k : Nat} (hp : Placed Xmss.XmssVerify.code k) (hc : Callees)
    (h1 : ParseSpec) (h2 : DigestSpec) (h3 : CodewordSpec) (h4 : ChainsSpec) (h5 : LeafSpec)
    (h6 : FoldSpec)
    {pk msg sig : List UInt8} (hpk : pk.length = 36) (hmsg : msg.length = 36)
    (hsig : sig.length = 1894)
    {m : MachineData} (hpre : (Run.mk m pk msg sig hpk hmsg hsig k).Pre) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦ st.pc = retOf m ∧
      st.data.regs.X0 = (if Native.XmssVerifier.verifyFieldsWithKeccak
        (Native.XmssVerifier.decodePk pk) (Native.XmssVerifier.decodeMsg msg)
        (Native.XmssVerifier.decodeSig sig) then 1 else 0) ∧
      SameOutside m.dmem st.data.dmem (InRange (stackBelow m xmssStack) xmssStack) ∧
      Saved m st.data) ⟨m, label NativeRustcArm.Xmss.XmssVerify.entryLabel⟩ := by
  have hl : label NativeRustcArm.Xmss.XmssVerify.entryLabel =
      NativeRustcArm.Host.addrOf (k + NativeRustcArm.Xmss.XmssVerify.b0Offset) :=
    hp.label NativeRustcArm.Xmss.XmssVerify.entry_at
  rw [hl, NativeRustcArm.Xmss.XmssVerify.b0Offset, Nat.add_zero]
  have := run_correct ⟨m, pk, msg, sig, hpk, hmsg, hsig, k⟩ hp hc hpre h1 h2 h3 h4 h5 h6
  rw [NativeRustc.Xmss.verify_decode_bytes pk msg sig hpk hmsg hsig] at this
  exact this

end

end NativeRustcArm.XmssVerifyProof
