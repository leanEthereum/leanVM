module

public import SphincsAsm.Statement.X64
public import NativeRustcX64
public import Native.Sphincs.DecodeInj

/-!
# Root theorem witness for x86-64 `lean_sphincs_asm`

Proves `SphincsAsm.Statement.X64.Theorems` (`SphincsAsm.X64.theorems_hold`) and pins its
axiom footprint to Lean's three standard axioms.
-/

public section

namespace SphincsAsm.X64

/-- **The end theorems of the x86-64 leanSPHINCS machine-code verifier hold.** -/
theorem theorems_hold : SphincsAsm.Statement.X64.Theorems where
  verifyCorrect := fun {_ _ _} hVerify {_ _} hMemcpy {_ _} hMemset {_ _} hKeccakF {_ _} hUpdate {_ _} hFinalize
      pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf hGotSlots =>
    NativeRustcX64.SphincsVerifier.verify_correct hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize
      pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf hGotSlots
  verifyConfined := fun {_ _ _} hVerify {_ _} hMemcpy {_ _} hMemset {_ _} hKeccakF {_ _} hUpdate {_ _} hFinalize
      pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf hGotSlots =>
    NativeRustcX64.SphincsVerifier.verify_confined hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize
      pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf hGotSlots
  decode := {
    decodePkInj := fun _ _ ha hb h => Native.SphincsVerifier.decodePk_inj ha hb h
    decodeMsgInj := fun _ _ ha hb h => Native.SphincsVerifier.decodeMsg_inj ha hb h
    decodeSigInj := fun _ _ ha hb h => Native.SphincsVerifier.decodeSig_inj ha hb h
  }

end SphincsAsm.X64

/-- info: 'SphincsAsm.X64.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.X64.theorems_hold

end
