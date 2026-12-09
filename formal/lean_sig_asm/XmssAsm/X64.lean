module

public import XmssAsm.Statement.X64
public import XmssAsm.Statement.BinaryX64
public import NativeRustcX64.Xmss

/-!
# Root theorem witness for the x86-64 leanXMSS verifier

Proves `XmssAsm.Statement.X64.Theorems` (`XmssAsm.X64.theorems_hold`) from
`NativeRustcX64.XmssVerifier.verify_correct` and `verify_confined`, and pins its axiom footprint to
Lean's three standard axioms.
-/

public section

namespace XmssAsm.X64

open XmssAsm.Statement XmssAsm.Statement.X64 XmssAsm.Statement.BinaryX64
open NativeRustcX64 NativeRustcX64.BinaryBridge

/-- **The x86-64 leanXMSS machine-code end theorems hold.** -/
theorem theorems_hold : Theorems where
  verifyCorrect := by
    intro _ _ hVerify _ hMemcpy _ hMemset _ hKeccakF _ hUpdate _ hFinalize _ hHash pkBytes msgBytes
      sigBytes initState retAddr hStackOk hRetAddr hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots
    exact XmssVerifier.verify_correct hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash
      pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr hRoundConsts hPkBuf hMsgBuf
      hSigBuf hGotSlots
  verifyConfined := by
    intro _ _ hVerify _ hMemcpy _ hMemset _ hKeccakF _ hUpdate _ hFinalize _ hHash pkBytes msgBytes
      sigBytes initState retAddr hStackOk hRetAddr hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots
    exact XmssVerifier.verify_confined hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash
      pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr hRoundConsts hPkBuf hMsgBuf
      hSigBuf hGotSlots

/-- **Linked-ELF binary end theorem (x86-64)**: any raw ELF64 byte array that `verifyX64Elf`
accepts against `xmssX64ElfSpec` satisfies, on `mkX64Host`, the conclusion of `VerifyConfined`. -/
theorem linkedElfVerifyConfined : LinkedElfVerifyConfined := by
  intro elfBytes lay hok
  have ⟨hPlaced, hRodata, _⟩ := verifyX64Elf_layout _ elfBytes lay hok
  let _ : Host := mkX64Host _ lay (verifyX64Elf_structuralOk hok)
  obtain ⟨_, hVerify⟩   := hPlaced 0 (by decide)
  obtain ⟨_, hMemcpy⟩   := hPlaced 1 (by decide)
  obtain ⟨_, hMemset⟩   := hPlaced 2 (by decide)
  obtain ⟨_, hKeccakF⟩  := hPlaced 3 (by decide)
  obtain ⟨_, hUpdate⟩   := hPlaced 4 (by decide)
  obtain ⟨_, hFinalize⟩ := hPlaced 5 (by decide)
  obtain ⟨_, hHash⟩     := hPlaced 6 (by decide)
  have hRc := congrArg Int64.toBitVec (hRodata 0 (show 0 < 1 by decide))
  exact ⟨hRc, theorems_hold.verifyConfined hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash⟩

end XmssAsm.X64

/-- info: 'XmssAsm.X64.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.X64.theorems_hold

/-- info: 'XmssAsm.X64.linkedElfVerifyConfined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.X64.linkedElfVerifyConfined

end
