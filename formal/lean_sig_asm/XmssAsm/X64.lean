module

public import XmssAsm.Statement.X64
public import NativeRustcX64.Xmss

/-!
# Root theorem witness for the x86-64 leanXMSS verifier

Proves `XmssAsm.Statement.X64.Theorems` (`XmssAsm.X64.theorems_hold`) from
`NativeRustcX64.XmssVerifier.verify_correct` and `verify_confined`, and pins its axiom footprint to
Lean's three standard axioms.
-/

public section

namespace XmssAsm.X64

open XmssAsm.Statement XmssAsm.Statement.X64 NativeRustcX64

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

end XmssAsm.X64

/-- info: 'XmssAsm.X64.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.X64.theorems_hold

end
