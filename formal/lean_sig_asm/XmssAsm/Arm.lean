module

public import XmssAsm.Statement.Arm
public import XmssAsm.Statement.BinaryArm
public import NativeRustcArm.Xmss

/-!
# Root theorem witness for the AArch64 leanXMSS verifier

Proves `XmssAsm.Statement.Arm.Theorems` (`XmssAsm.Arm.theorems_hold`) from
`NativeRustcArm.XmssVerifier.verify_correct` and `verify_confined`, and pins its axiom footprint to
Lean's three standard axioms.
-/

public section

namespace XmssAsm.Arm

open XmssAsm.Statement XmssAsm.Statement.Arm XmssAsm.Statement.BinaryArm
open NativeRustcArm NativeRustcArm.BinaryBridge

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

/-- **Linked-ELF binary end theorem (AArch64)**: any raw ELF64 byte array that `verifyArmElf`
accepts against `xmssArmElfSpec` satisfies, on `mkArmHost`, the conclusion of `VerifyConfined`. -/
theorem linkedElfVerifyConfined : LinkedElfVerifyConfined := by
  intro elfBytes lay hok
  have ⟨hPlaced, hRodata⟩ := verifyArmElf_layout _ elfBytes lay hok
  let _ : NativeRustcArm.Host := mkArmHost _ lay (verifyArmElf_structuralOk hok)
  obtain ⟨_, hVerify⟩   := hPlaced 0 (by decide)
  obtain ⟨_, hMemcpy⟩   := hPlaced 1 (by decide)
  obtain ⟨_, hMemset⟩   := hPlaced 2 (by decide)
  obtain ⟨_, hKeccakF⟩  := hPlaced 3 (by decide)
  obtain ⟨_, hUpdate⟩   := hPlaced 4 (by decide)
  obtain ⟨_, hFinalize⟩ := hPlaced 5 (by decide)
  obtain ⟨_, hHash⟩     := hPlaced 6 (by decide)
  have hRc := congrArg Int64.toBitVec (hRodata 0 (show 0 < 2 by decide))
  have hFc := congrArg Int64.toBitVec (hRodata 1 (show 1 < 2 by decide))
  exact ⟨hRc, hFc,
    theorems_hold.verifyConfined hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash⟩

end XmssAsm.Arm

/-- info: 'XmssAsm.Arm.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.Arm.theorems_hold

/-- info: 'XmssAsm.Arm.linkedElfVerifyConfined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.Arm.linkedElfVerifyConfined

end
