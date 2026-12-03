module

public import SphincsAsm.Statement.Arm
public import SphincsAsm.Statement.BinaryArm
public import NativeRustcArm
public import NativeRustcArm.Wrapper.Proof
public import Native.Sphincs.DecodeInj
public import Native.Sphincs.SufCmaBytes
public import Elf.Arm.Frame

/-!
# Root theorem witness for AArch64 `lean_sig_asm`

Proves `SphincsAsm.Statement.Arm.Theorems` (`SphincsAsm.Arm.theorems_hold`) and pins its
axiom footprint to Lean's three standard axioms.
-/

public section

namespace SphincsAsm.Arm

private theorem frame_sameOutside {initDmem d₁' d₂ : Mem 64} {regs : List (BitVec 64 × Nat)} {P : BitVec 64 → Prop}
    (hframe : NativeRustc.MemFrame (NativeRustc.restrictMemory initDmem regs) initDmem d₁' d₂)
    (hsame : NativeRustcArm.SameOutside (NativeRustc.restrictMemory initDmem regs) d₁' P) :
    NativeRustcArm.SameOutside initDmem d₂ P := by
  intro p hp
  cases hd0 : (NativeRustc.restrictMemory initDmem regs).get? p with
  | none => exact hframe.out p hd0
  | some b =>
    have hsub := NativeRustc.restrictMemory_sub initDmem regs p b hd0
    have hs := hsame p hp
    rw [hd0] at hs
    rw [hframe.sub p b hs, hsub]

private theorem frame_memKept {initDmem d₁' d₂ : Mem 64} {regs : List (BitVec 64 × Nat)}
    (hframe : NativeRustc.MemFrame (NativeRustc.restrictMemory initDmem regs) initDmem d₁' d₂) :
    NativeRustcArm.Kept initDmem d₂ := by
  intro p hp
  cases hd0 : (NativeRustc.restrictMemory initDmem regs).get? p with
  | none =>
    rw [hframe.out p hd0]
    exact hp
  | some b =>
    cases hd1 : d₁'.get? p with
    | none =>
      have hnone := (hframe.dom p).mp hd1
      rw [hd0] at hnone
      cases hnone
    | some b' =>
      rw [hframe.sub p b' hd1]
      rfl

private theorem frame_dmemUnchanged {initDmem d₂ : Mem 64} {regs : List (BitVec 64 × Nat)}
    (hframe : NativeRustc.MemFrame (NativeRustc.restrictMemory initDmem regs) initDmem
      (NativeRustc.restrictMemory initDmem regs) d₂) :
    NativeRustcArm.SameOutside initDmem d₂ (fun _ => False) := by
  intro p _
  cases hd0 : (NativeRustc.restrictMemory initDmem regs).get? p with
  | none => exact hframe.out p hd0
  | some b =>
    rw [hframe.sub p b hd0, NativeRustc.restrictMemory_sub initDmem regs p b hd0]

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
  wrapperBoolConfined := fun {_ _ _ _ _ _ _ _} hpBool hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize
      pkBytes msgBytes sigBytes initState hStackOk
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf =>
    NativeRustcArm.Wrapper.verify_bool_confined hpBool hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize
      pkBytes msgBytes sigBytes initState hStackOk
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf
  wrapperBoolCorrect := fun {_ _ _ _ _ _ _ _} hpBool hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize
      pkBytes msgBytes sigBytes initState hStackOk
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf => by
    have ⟨_, hev⟩ := NativeRustcArm.Wrapper.verify_bool_confined hpBool hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize
      pkBytes msgBytes sigBytes initState hStackOk
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf
    refine NativeRustcArm.Eventually.mono (NativeRustcArm.Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hx0, hsame, ⟨hsavedRegs, hsp, _⟩⟩
    exact ⟨hpc, hx0, frame_sameOutside hframe hsame, ⟨hsavedRegs, hsp, frame_memKept hframe⟩⟩
  wrapperCheckedInvalid := fun {_ _} hpChk initState errCode hErr =>
    NativeRustcArm.Wrapper.verify_checked_invalid hpChk initState errCode hErr
  wrapperCheckedInvalidCorrect := fun {_ _} hpChk initState errCode hErr => by
    have ⟨_, hev⟩ := NativeRustcArm.Wrapper.verify_checked_invalid hpChk initState errCode hErr
    refine NativeRustcArm.Eventually.mono (NativeRustcArm.Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hx0, hdmem, ⟨hsavedRegs, hsp, _⟩⟩
    have hd1 : d₁' = NativeRustc.restrictMemory initState.dmem [] := hdmem
    subst hd1
    exact ⟨hpc, hx0, frame_dmemUnchanged hframe, ⟨hsavedRegs, hsp, frame_memKept hframe⟩⟩
  wrapperCheckedValidConfined := fun {_ _ _ _ _ _ _ _} hpChk hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize
      pkBytes msgBytes sigBytes initState hValid hStackOk
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf =>
    NativeRustcArm.Wrapper.verify_checked_valid_confined hpChk hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize
      pkBytes msgBytes sigBytes initState hValid hStackOk
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf
  wrapperCheckedValidCorrect := fun {_ _ _ _ _ _ _ _} hpChk hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize
      pkBytes msgBytes sigBytes initState hValid hStackOk
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf => by
    have ⟨_, hev⟩ := NativeRustcArm.Wrapper.verify_checked_valid_confined hpChk hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize
      pkBytes msgBytes sigBytes initState hValid hStackOk
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf
    refine NativeRustcArm.Eventually.mono (NativeRustcArm.Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hx0, hsame, ⟨hsavedRegs, hsp, _⟩⟩
    exact ⟨hpc, hx0, frame_sameOutside hframe hsame, ⟨hsavedRegs, hsp, frame_memKept hframe⟩⟩
  decode := {
    decodePkInj := fun _ _ ha hb h => Native.SphincsVerifier.decodePk_inj ha hb h
    decodeMsgInj := fun _ _ ha hb h => Native.SphincsVerifier.decodeMsg_inj ha hb h
    decodeSigInj := fun _ _ ha hb h => Native.SphincsVerifier.decodeSig_inj ha hb h
    decodePkEncodePk := Native.SphincsVerifier.decodePk_encodePk
    decodeMsgEncodeMsg := Native.SphincsVerifier.decodeMsg_encodeMsg
    decodeSigEncodeSig := Native.SphincsVerifier.decodeSig_encodeSig
  }
  byteSufCmaLift := Native.SphincsVerifier.byteLeanSphincsStronglyUnforgeable

/-- Memory-framing corollary: `VerifyConfined` implies `VerifyCorrect` directly via
`Eventually.frame_restrict`, without re-running the symbolic proof. -/
theorem verify_confined_implies_correct (hConf : SphincsAsm.Statement.Arm.VerifyConfined) :
    SphincsAsm.Statement.Arm.VerifyCorrect := by
  intro host kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize
    hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize
    pkBytes msgBytes sigBytes initState hStackOk
    hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf
  have ⟨_, hev⟩ := hConf hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize
    pkBytes msgBytes sigBytes initState hStackOk
    hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf
  refine NativeRustcArm.Eventually.mono (NativeRustcArm.Eventually.frame_restrict hev) ?_
  intro st₂ ⟨d₁', hframe, hpc, hx0, hsame, ⟨hsavedRegs, hsp, hkept⟩⟩
  refine ⟨hpc, hx0, ?_, ⟨hsavedRegs, hsp, ?_⟩⟩
  · intro p hp
    cases hd0 : (NativeRustc.restrictMemory initState.dmem _).get? p with
    | none => exact hframe.out p hd0
    | some b =>
      have hsub := NativeRustc.restrictMemory_sub initState.dmem _ p b hd0
      have hs := hsame p hp
      rw [hd0] at hs
      have h1 := hframe.sub p b hs
      rw [h1, hsub]
  · intro p hp
    cases hd0 : (NativeRustc.restrictMemory initState.dmem _).get? p with
    | none =>
      rw [hframe.out p hd0]
      exact hp
    | some b =>
      cases hd1 : d₁'.get? p with
      | none =>
        have hnone := (hframe.dom p).mp hd1
        rw [hd0] at hnone
        cases hnone
      | some b' =>
        rw [hframe.sub p b' hd1]
        rfl

/-- **Linked-ELF binary end theorem (AArch64)**: any raw ELF64 byte array accepted by `verifyArmElf`
satisfies the confined machine-code verifier and bindings-wrapper theorems on `mkArmHost`. -/
theorem linkedElfVerifyConfined : SphincsAsm.Statement.BinaryArm.LinkedElfVerifyConfined := by
  intro elfBytes lay hok
  have ⟨hPlaced, hRodata⟩ := NativeRustcArm.BinaryBridge.verifyArmElf_layout _ elfBytes lay hok
  let _ : NativeRustcArm.Host :=
    NativeRustcArm.BinaryBridge.mkArmHost _ lay
      (NativeRustcArm.BinaryBridge.verifyArmElf_structuralOk hok)
  obtain ⟨_, hVerify⟩   := hPlaced 0 (by decide)
  obtain ⟨_, hMemcpy⟩   := hPlaced 1 (by decide)
  obtain ⟨_, hMemset⟩   := hPlaced 2 (by decide)
  obtain ⟨_, hKeccakF⟩  := hPlaced 3 (by decide)
  obtain ⟨_, hUpdate⟩   := hPlaced 4 (by decide)
  obtain ⟨_, hFinalize⟩ := hPlaced 5 (by decide)
  obtain ⟨_, hBool⟩     := hPlaced 6 (by decide)
  obtain ⟨_, hChecked⟩  := hPlaced 7 (by decide)
  have hRc       := congrArg Int64.toBitVec (hRodata 0 (by decide))
  have hLh       := congrArg Int64.toBitVec (hRodata 1 (by decide))
  refine ⟨hRc, hLh, ?_, ?_, ?_, ?_⟩
  · intro pkBytes msgBytes sigBytes initState hStackOk
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf
    exact theorems_hold.verifyConfined hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize
      pkBytes msgBytes sigBytes initState hStackOk
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf
  · intro pkBytes msgBytes sigBytes initState hStackOk
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf
    exact theorems_hold.wrapperBoolConfined hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize
      pkBytes msgBytes sigBytes initState hStackOk
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf
  · intro initState errCode hErr
    exact theorems_hold.wrapperCheckedInvalid hChecked initState errCode hErr
  · intro pkBytes msgBytes sigBytes initState hValid hStackOk
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf
    exact theorems_hold.wrapperCheckedValidConfined hChecked hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize
      pkBytes msgBytes sigBytes initState hValid hStackOk
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf

end SphincsAsm.Arm

/-- info: 'SphincsAsm.Arm.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.Arm.theorems_hold

/-- info: 'SphincsAsm.Arm.verify_confined_implies_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.Arm.verify_confined_implies_correct

/-- info: 'SphincsAsm.Arm.linkedElfVerifyConfined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.Arm.linkedElfVerifyConfined

end
