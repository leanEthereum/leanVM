module

public import Bridge.NativeRustcX64.Code.Xmss.XmssVerify.Names

public import NativeRustcX64.XmssVerify.Compose

/-!
# `xmss_verify` is the native model, from its regions

`verify_correct_of`: placed in a program, given its callees' contracts and its regions'
statements, `xmss_verify` on raw `(pk, msg, sig)` byte buffers returns to its caller
the native model `xmssVerifyBytes pk msg sig` in RAX, RSP 8 above, its
registers and memory kept.
-/

namespace NativeRustcX64.XmssVerifyProof

public section

variable [Host]

/-- **`xmss_verify` from its regions is the native model `xmssVerifyBytes`.** -/
theorem verify_correct_of {k : Nat} (hp : Placed Xmss.XmssVerify.code k) (hc : Callees)
    (h1 : ParseSpec) (h2 : DigestSpec) (h3 : CodewordSpec) (h4 : ChainsSpec) (h5 : LeafSpec)
    (h6 : FoldSpec)
    {pk msg sig : List UInt8} (hpk : pk.length = 40) (hmsg : msg.length = 40)
    (hsig : sig.length = 2264)
    {m : MachineData} (hpre : (Run.mk m pk msg sig hpk hmsg hsig k).Pre) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧
      rspOf st.data = rspOf m + 8#64 ∧
      reg st.data .rax = (if NativeRustc.Xmss.xmssVerifyBytes pk msg sig then 1 else 0) ∧
      SameOutside m.dmem st.data.dmem (InRange (stackBelow m xmssStack) xmssStack) ∧
      Saved m st.data) ⟨m, Kraken.label! NativeRustcX64.Xmss.XmssVerify.entryLabel⟩ := by
  have h0 := NativeRustcX64.Xmss.XmssVerify.entry_at
  have hl : Kraken.label! NativeRustcX64.Xmss.XmssVerify.entryLabel =
      Host.addrOf (k + NativeRustcX64.Xmss.XmssVerify.b0Offset) := hp.label h0
  rw [hl, NativeRustcX64.Xmss.XmssVerify.b0Offset, Nat.add_zero]
  exact run_correct ⟨m, pk, msg, sig, hpk, hmsg, hsig, k⟩ hp hc hpre h1 h2 h3 h4 h5 h6

end

end NativeRustcX64.XmssVerifyProof
