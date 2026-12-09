module

public import XmssAsm.Statement.Arm
public import NativeRustcArm.Xmss

/-!
# Root theorem witness for the AArch64 leanXMSS verifier

Proves `XmssAsm.Statement.Arm.Theorems` (`XmssAsm.Arm.theorems_hold`) from
`NativeRustcArm.XmssVerifier.verify_correct` and `verify_confined`, and pins its axiom footprint to
Lean's three standard axioms.
-/

public section

namespace XmssAsm.Arm

open XmssAsm.Statement XmssAsm.Statement.Arm NativeRustcArm

/-- The table rustc's data holds at the framed context's label is the model's `FRAME`. -/
private theorem framedContextBytes_eq : framedContextBytes = NativeRustc.Xmss.frame :=
  tableAt_of_dataAt XmssVerifyProof.framedContext_data

/-- **The AArch64 leanXMSS machine-code end theorems hold.** -/
theorem theorems_hold : Theorems where
  verifyCorrect := by
    intro _ _ _ _ _ _ _ _ hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash pkBytes
      msgBytes sigBytes initState hRet hStackOk hRoundConsts hFramedContext hPkBuf hMsgBuf hSigBuf
    rw [framedContextBytes_eq] at hFramedContext
    exact XmssVerifier.verify_correct hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize
      hpHash pkBytes msgBytes sigBytes initState hRet hStackOk hRoundConsts hFramedContext hPkBuf
      hMsgBuf hSigBuf
  verifyConfined := by
    intro _ _ _ _ _ _ _ _ hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash pkBytes
      msgBytes sigBytes initState hRet hStackOk hRoundConsts hFramedContext hPkBuf hMsgBuf hSigBuf
    rw [framedContextBytes_eq] at hFramedContext
    exact XmssVerifier.verify_confined hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize
      hpHash pkBytes msgBytes sigBytes initState hRet hStackOk hRoundConsts hFramedContext hPkBuf
      hMsgBuf hSigBuf

end XmssAsm.Arm

/-- info: 'XmssAsm.Arm.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.Arm.theorems_hold

end
