module

public import SphincsAsm.Statement.X64
public import SphincsAsm.Statement.BinaryX64
public import NativeRustcX64
public import NativeRustcX64.Wrapper.Proof
public import Native.Sphincs.DecodeInj
public import Native.Sphincs.SufCmaBytes
public import Elf.X64.Frame

/-!
# Root theorem witness for x86-64 `lean_sig_asm`

Proves `SphincsAsm.Statement.X64.Theorems` (`SphincsAsm.X64.theorems_hold`) and pins its
axiom footprint to Lean's three standard axioms.
-/

public section

namespace SphincsAsm.X64

private theorem frame_sameOutside {initDmem d₁' d₂ : Mem 64} {regs : List (BitVec 64 × Nat)} {P : BitVec 64 → Prop}
    (hframe : NativeRustc.MemFrame (NativeRustc.restrictMemory initDmem regs) initDmem d₁' d₂)
    (hsame : NativeRustcX64.SameOutside (NativeRustc.restrictMemory initDmem regs) d₁' P) :
    NativeRustcX64.SameOutside initDmem d₂ P := by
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
    NativeRustcX64.Kept initDmem d₂ := by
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
    NativeRustcX64.SameOutside initDmem d₂ (fun _ => False) := by
  intro p _
  cases hd0 : (NativeRustc.restrictMemory initDmem regs).get? p with
  | none => exact hframe.out p hd0
  | some b =>
    rw [hframe.sub p b hd0, NativeRustc.restrictMemory_sub initDmem regs p b hd0]

/-- **The end theorems of the x86-64 leanSPHINCS machine-code verifier hold.** -/
theorem theorems_hold : SphincsAsm.Statement.X64.Theorems where
  verifyCorrect := fun {_ _} hVerify {_} hMemcpy {_} hMemset {_} hKeccakF {_} hUpdate {_} hFinalize
      pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf hGotSlots =>
    NativeRustcX64.SphincsVerifier.verify_correct hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize
      pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf hGotSlots
  verifyConfined := fun {_ _} hVerify {_} hMemcpy {_} hMemset {_} hKeccakF {_} hUpdate {_} hFinalize
      pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf hGotSlots =>
    NativeRustcX64.SphincsVerifier.verify_confined hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize
      pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf hGotSlots
  rcData := NativeRustcX64.Sphincs.rc_data
  lhData := NativeRustcX64.Sphincs.lh_data
  wrapperBoolConfined := fun {_ _ _ _ _ _ _ _} hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize
      pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf hGotSlots =>
    NativeRustcX64.Wrapper.verify_bool_confined hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize
      pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf hGotSlots
  wrapperBoolCorrect := fun {_ _ _ _ _ _ _ _} hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize
      pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf hGotSlots => by
    have ⟨_, hev⟩ := NativeRustcX64.Wrapper.verify_bool_confined hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize
      pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf hGotSlots
    refine NativeRustcX64.Eventually.mono (NativeRustcX64.Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hrsp, hrax, hsame, ⟨hsavedRegs, _⟩, hzmms, hdf⟩
    exact ⟨hpc, hrsp, hrax, frame_sameOutside hframe hsame, ⟨hsavedRegs, frame_memKept hframe⟩, hzmms, hdf⟩
  wrapperCheckedInvalid := fun {_ _} hChk initState retAddr errCode hsp8 hRetAddr hErr =>
    NativeRustcX64.Wrapper.verify_checked_invalid hChk initState retAddr errCode hsp8 hRetAddr hErr
  wrapperCheckedInvalidCorrect := fun {_ _} hChk initState retAddr errCode hsp8 hRetAddr hErr => by
    have ⟨_, hev⟩ := NativeRustcX64.Wrapper.verify_checked_invalid hChk initState retAddr errCode hsp8 hRetAddr hErr
    refine NativeRustcX64.Eventually.mono (NativeRustcX64.Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hrsp, hrax, hdmem, ⟨hsavedRegs, _⟩, hzmms, hdf⟩
    have hd1 : d₁' = NativeRustc.restrictMemory initState.dmem [(NativeRustcX64.rspOf initState, NativeRustcX64.SphincsVerifier.retAddrSize)] := hdmem
    subst hd1
    exact ⟨hpc, hrsp, hrax, frame_dmemUnchanged hframe, ⟨hsavedRegs, frame_memKept hframe⟩, hzmms, hdf⟩
  wrapperCheckedValidConfined := fun {_ _ _ _ _ _ _ _} hChk hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize
      pkBytes msgBytes sigBytes initState retAddr hValid hStackOk hRetAddr
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf hGotSlots =>
    NativeRustcX64.Wrapper.verify_checked_valid_confined hChk hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize
      pkBytes msgBytes sigBytes initState retAddr hValid hStackOk hRetAddr
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf hGotSlots
  wrapperCheckedValidCorrect := fun {_ _ _ _ _ _ _ _} hChk hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize
      pkBytes msgBytes sigBytes initState retAddr hValid hStackOk hRetAddr
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf hGotSlots => by
    have ⟨_, hev⟩ := NativeRustcX64.Wrapper.verify_checked_valid_confined hChk hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize
      pkBytes msgBytes sigBytes initState retAddr hValid hStackOk hRetAddr
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf hGotSlots
    refine NativeRustcX64.Eventually.mono (NativeRustcX64.Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hrsp, hrax, hsame, ⟨hsavedRegs, _⟩, hzmms, hdf⟩
    exact ⟨hpc, hrsp, hrax, frame_sameOutside hframe hsame, ⟨hsavedRegs, frame_memKept hframe⟩, hzmms, hdf⟩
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
theorem verify_confined_implies_correct (hConf : SphincsAsm.Statement.X64.VerifyConfined) :
    SphincsAsm.Statement.X64.VerifyCorrect := by
  intro host kVerify hVerify kMemcpy hMemcpy kMemset hMemset
    kKeccakF hKeccakF kUpdate hUpdate kFinalize hFinalize
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
    hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf hGotSlots
  have ⟨_, hev⟩ := hConf hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
    hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf hGotSlots
  refine NativeRustcX64.Eventually.mono (NativeRustcX64.Eventually.frame_restrict hev) ?_
  intro st₂ ⟨d₁', hframe, hpc, hrsp, hrax, hsame, ⟨hsavedRegs, hkept⟩, hzmms, hdf⟩
  refine ⟨hpc, hrsp, hrax, ?_, ⟨hsavedRegs, ?_⟩, hzmms, hdf⟩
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

/-- **Linked-ELF binary end theorem (x86-64)**: any raw ELF64 byte array accepted by `verifyX64Elf`
satisfies the confined machine-code verifier and bindings-wrapper theorems on `mkX64Host`. -/
theorem linkedElfVerifyConfined : SphincsAsm.Statement.BinaryX64.LinkedElfVerifyConfined := by
  intro elfBytes lay hok
  have ⟨hPlaced, hRodata, _⟩ := NativeRustcX64.BinaryBridge.verifyX64Elf_layout _ elfBytes lay hok
  let _ : Host :=
    NativeRustcX64.BinaryBridge.mkX64Host _ lay
      (NativeRustcX64.BinaryBridge.verifyX64Elf_structuralOk hok)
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
  · intro pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf hGotSlots
    exact theorems_hold.verifyConfined hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize
      pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf hGotSlots
  · intro pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf hGotSlots
    exact theorems_hold.wrapperBoolConfined hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize
      pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf hGotSlots
  · intro initState retAddr errCode hsp8 hRetAddr hErr
    exact theorems_hold.wrapperCheckedInvalid hChecked initState retAddr errCode hsp8 hRetAddr hErr
  · intro pkBytes msgBytes sigBytes initState retAddr hValid hStackOk hRetAddr
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf hGotSlots
    exact theorems_hold.wrapperCheckedValidConfined hChecked hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize
      pkBytes msgBytes sigBytes initState retAddr hValid hStackOk hRetAddr
      hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf hGotSlots

end SphincsAsm.X64

/-- info: 'SphincsAsm.X64.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.X64.theorems_hold

/-- info: 'SphincsAsm.X64.verify_confined_implies_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.X64.verify_confined_implies_correct

/-- info: 'SphincsAsm.X64.linkedElfVerifyConfined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.X64.linkedElfVerifyConfined

end
