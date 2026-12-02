module

public import SphincsAsm.Statement.Arm
public import NativeRustcArm
public import Native.Sphincs.DecodeInj

/-!
# Root theorem witness for AArch64 `lean_sig_asm`

Proves `SphincsAsm.Statement.Arm.Theorems` (`SphincsAsm.Arm.theorems_hold`) and pins its
axiom footprint to Lean's three standard axioms.
-/

public section

namespace SphincsAsm.Arm

/-- **The end theorems of the AArch64 leanSPHINCS machine-code verifier hold.** -/
theorem theorems_hold : SphincsAsm.Statement.Arm.Theorems where
  verifyCorrect := fun {_ _ _ _ _ _ _} hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize
      pkBytes msgBytes sigBytes initState hStackOk
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf =>
    NativeRustcArm.SphincsVerifier.verify_correct hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize
      pkBytes msgBytes sigBytes initState hStackOk
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf
  verifyConfined := fun {_ _ _ _ _ _ _} hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize
      pkBytes msgBytes sigBytes initState hStackOk
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf =>
    NativeRustcArm.SphincsVerifier.verify_confined hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize
      pkBytes msgBytes sigBytes initState hStackOk
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf
  rcData := NativeRustcArm.Sphincs.rc_data
  lhData := NativeRustcArm.Sphincs.lh_data
  decode := {
    decodePkInj := fun _ _ ha hb h => Native.SphincsVerifier.decodePk_inj ha hb h
    decodeMsgInj := fun _ _ ha hb h => Native.SphincsVerifier.decodeMsg_inj ha hb h
    decodeSigInj := fun _ _ ha hb h => Native.SphincsVerifier.decodeSig_inj ha hb h
  }

end SphincsAsm.Arm

/-- info: 'SphincsAsm.Arm.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.Arm.theorems_hold

end
