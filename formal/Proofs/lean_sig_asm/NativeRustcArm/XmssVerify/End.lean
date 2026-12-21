module

public import Bridge.NativeRustcArm.Code.Xmss.XmssVerify.Names

public import NativeRustcArm.XmssVerify.Compose

/-!
# `xmss_verify` is the native model, from its regions

`verify_correct_of`: placed in a program, given its callees' contracts and its regions'
statements, `xmss_verify` on raw `(pk, msg, sig)` byte buffers returns to its caller (X30)
the native model `xmssVerifyBytes pk msg sig` in X0, no byte changed
outside its stack, its registers and memory kept.
-/

namespace NativeRustcArm.XmssVerifyProof

public section

variable [NativeRustcArm.Host]

/-- **`xmss_verify` from its regions is the native model `xmssVerifyBytes`.** -/
theorem verify_correct_of {k : Nat} (hp : Placed Xmss.XmssVerify.code k) (hc : Callees)
    (h1 : ParseSpec) (h2 : DigestSpec) (h3 : CodewordSpec) (h4 : ChainsSpec) (h5 : LeafSpec)
    (h6 : FoldSpec)
    {pk msg sig : List UInt8} (hpk : pk.length = 40) (hmsg : msg.length = 40)
    (hsig : sig.length = 2264)
    {m : MachineData} (hpre : (Run.mk m pk msg sig hpk hmsg hsig k).Pre) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦ st.pc = retOf m ∧
      st.data.regs.X0 = (if NativeRustc.Xmss.xmssVerifyBytes pk msg sig then 1 else 0) ∧
      SameOutside m.dmem st.data.dmem (InRange (stackBelow m xmssStack) xmssStack) ∧
      Saved m st.data) ⟨m, Kraken.label! NativeRustcArm.Xmss.XmssVerify.entryLabel⟩ := by
  have hl : Kraken.label! NativeRustcArm.Xmss.XmssVerify.entryLabel =
      NativeRustcArm.Host.addrOf (k + NativeRustcArm.Xmss.XmssVerify.b0Offset) :=
    hp.label NativeRustcArm.Xmss.XmssVerify.entry_at
  rw [hl, NativeRustcArm.Xmss.XmssVerify.b0Offset, Nat.add_zero]
  exact run_correct ⟨m, pk, msg, sig, hpk, hmsg, hsig, k⟩ hp hc hpre h1 h2 h3 h4 h5 h6

end

end NativeRustcArm.XmssVerifyProof
