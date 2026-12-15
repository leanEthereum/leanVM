module

public import NativeRustcArm.Code.Xmss.XmssVerify.Names

public import NativeRustcArm.XmssVerify.Compose
public import NativeRustc.Xmss.Verify
public import XmssAsm.Statement.Sizes

/-!
# `xmss_verify` is leanXMSS verification, from its regions

`verify_correct_of`: placed in a program, given its callees' contracts and its regions'
statements, `xmss_verify` on raw `(pk, msg, sig)` byte buffers and the leaf index in the low 32
bits of X3 returns to its caller (X30)
`verifyFieldsWithKeccak (decodePk pk) (leafOf e) (decodeMsg msg) (decodeSig sig)` in X0, no byte
changed outside its stack, its registers and memory kept. `leafOf_X3` relates that index to the
statement's `leafIndexOf`.
-/

namespace NativeRustcArm.XmssVerifyProof

public section

variable [NativeRustcArm.Host]

/-- **`xmss_verify` from its regions is leanXMSS verification.** -/
theorem verify_correct_of {k : Nat} (hp : Placed Xmss.XmssVerify.code k) (hc : Callees)
    (h1 : ParseSpec) (h2 : DigestSpec) (h3 : CodewordSpec) (h4 : ChainsSpec) (h5 : LeafSpec)
    (h6 : FoldSpec)
    {pk msg sig : List UInt8} (hpk : pk.length = 40) (hmsg : msg.length = 40)
    (hsig : sig.length = 2260)
    {m : MachineData} (hpre : (Run.mk m pk msg sig hpk hmsg hsig k).Pre) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦ st.pc = retOf m ∧
      st.data.regs.X0 = (if Native.XmssVerifier.verifyFieldsWithKeccak
        (Native.XmssVerifier.decodePk pk) (Native.XmssVerifier.leafOf (UInt32.ofNat m.regs.X3.toNat))
        (Native.XmssVerifier.decodeMsg msg)
        (Native.XmssVerifier.decodeSig sig) then 1 else 0) ∧
      SameOutside m.dmem st.data.dmem (InRange (stackBelow m xmssStack) xmssStack) ∧
      Saved m st.data) ⟨m, label NativeRustcArm.Xmss.XmssVerify.entryLabel⟩ := by
  have hl : label NativeRustcArm.Xmss.XmssVerify.entryLabel =
      NativeRustcArm.Host.addrOf (k + NativeRustcArm.Xmss.XmssVerify.b0Offset) :=
    hp.label NativeRustcArm.Xmss.XmssVerify.entry_at
  rw [hl, NativeRustcArm.Xmss.XmssVerify.b0Offset, Nat.add_zero]
  have := run_correct ⟨m, pk, msg, sig, hpk, hmsg, hsig, k⟩ hp hc hpre h1 h2 h3 h4 h5 h6
  rw [NativeRustc.Xmss.verify_decode_bytes pk msg sig _ hpk hmsg hsig] at this
  exact this

omit [NativeRustcArm.Host] in
/-- The leaf index the statement reads from a register word is the run's `e`. -/
theorem leafOf_X3 (x : UInt64) :
    Native.XmssVerifier.leafOf (UInt32.ofNat x.toNat) = XmssAsm.Statement.leafIndexOf x.toBitVec := by
  apply Fin.ext
  simp [Native.XmssVerifier.leafOf, XmssAsm.Statement.leafIndexOf]

end

end NativeRustcArm.XmssVerifyProof
