module

public import XmssAsm.Statement.X64
public import XmssAsm.Statement.BinaryX64
public import NativeRustcX64.Xmss
public import NativeRustcX64.Wrapper.Xmss.Proof
public import Elf.X64.Frame

/-!
# Root theorem witness for the x86-64 leanXMSS verifier

Proves `XmssAsm.Statement.X64.Theorems` (`XmssAsm.X64.theorems_hold`) from
`NativeRustcX64.XmssVerifier.verify_correct` and `verify_confined` and the wrappers' theorems of
`NativeRustcX64.Wrapper.Xmss`, and pins its axiom footprint to Lean's three standard axioms.
-/

public section

namespace XmssAsm.X64

open XmssAsm.Statement XmssAsm.Statement.X64 XmssAsm.Statement.BinaryX64
open NativeRustcX64 NativeRustcX64.BinaryBridge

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
  wrapperBoolConfined := by
    intro _ _ _ _ _ _ _ _ _ hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash pkBytes
      msgBytes sigBytes initState retAddr hStackOk hRetAddr hRoundConsts hPkBuf hMsgBuf hSigBuf
      hGotSlots
    exact Wrapper.Xmss.verify_bool_confined hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize
      hHash pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr hRoundConsts hPkBuf
      hMsgBuf hSigBuf hGotSlots
  wrapperBoolCorrect := by
    intro _ _ _ _ _ _ _ _ _ hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash pkBytes
      msgBytes sigBytes initState retAddr hStackOk hRetAddr hRoundConsts hPkBuf hMsgBuf hSigBuf
      hGotSlots
    have ⟨_, hev⟩ := Wrapper.Xmss.verify_bool_confined hBool hVerify hMemcpy hMemset hKeccakF
      hUpdate hFinalize hHash pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
      hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots
    refine Eventually.mono (Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hrsp, hrax, hsame, ⟨hsavedRegs, _⟩, hzmms, hdf⟩
    exact ⟨hpc, hrsp, hrax, frame_sameOutside hframe hsame,
      ⟨hsavedRegs, frame_memKept hframe⟩, hzmms, hdf⟩
  wrapperCheckedInvalid := by
    intro _ _ hChk initState retAddr errCode hsp8 hRetAddr hErr
    exact Wrapper.Xmss.verify_checked_invalid hChk initState retAddr errCode hsp8 hRetAddr hErr
  wrapperCheckedInvalidCorrect := by
    intro _ _ hChk initState retAddr errCode hsp8 hRetAddr hErr
    have ⟨_, hev⟩ :=
      Wrapper.Xmss.verify_checked_invalid hChk initState retAddr errCode hsp8 hRetAddr hErr
    refine Eventually.mono (Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hrsp, hrax, hdmem, ⟨hsavedRegs, _⟩, hzmms, hdf⟩
    have hd1 : d₁' = NativeRustc.restrictMemory initState.dmem
        [(rspOf initState, XmssVerifier.retAddrSize)] := hdmem
    subst hd1
    exact ⟨hpc, hrsp, hrax, frame_dmemUnchanged hframe,
      ⟨hsavedRegs, frame_memKept hframe⟩, hzmms, hdf⟩
  wrapperCheckedValidConfined := by
    intro _ _ _ _ _ _ _ _ _ hChk hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash pkBytes
      msgBytes sigBytes initState retAddr leafWord hValid hStackOk hRetAddr hLeafArg hLeafNoWrap
      hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots
    exact Wrapper.Xmss.verify_checked_valid_confined hChk hVerify hMemcpy hMemset hKeccakF hUpdate
      hFinalize hHash pkBytes msgBytes sigBytes initState retAddr leafWord hValid hStackOk hRetAddr
      hLeafArg hLeafNoWrap hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots
  wrapperCheckedValidCorrect := by
    intro _ _ _ _ _ _ _ _ _ hChk hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash pkBytes
      msgBytes sigBytes initState retAddr leafWord hValid hStackOk hRetAddr hLeafArg hLeafNoWrap
      hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots
    have ⟨_, hev⟩ := Wrapper.Xmss.verify_checked_valid_confined hChk hVerify hMemcpy hMemset
      hKeccakF hUpdate hFinalize hHash pkBytes msgBytes sigBytes initState retAddr leafWord hValid
      hStackOk hRetAddr hLeafArg hLeafNoWrap hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots
    refine Eventually.mono (Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hrsp, hrax, hsame, ⟨hsavedRegs, _⟩, hzmms, hdf⟩
    exact ⟨hpc, hrsp, hrax, frame_sameOutside hframe hsame,
      ⟨hsavedRegs, frame_memKept hframe⟩, hzmms, hdf⟩

/-- **Linked-ELF binary end theorem (x86-64)**: for every wrapper mode `mode`, any raw ELF64 byte
array that `verifyX64Elf` accepts against `xmssX64ElfSpecFor mode` satisfies, on `mkX64Host`, the
conclusions of `VerifyConfined` and of the confined theorems of the wrappers that `mode` includes. -/
theorem linkedElfVerifyConfined (mode : WrapperMode) : LinkedElfVerifyConfined mode := by
  intro elfBytes lay hok
  have ⟨hPlaced, hRodata, _⟩ := verifyX64Elf_layout _ elfBytes lay hok
  let _ : Host := mkX64Host _ lay (verifyX64Elf_structuralOk hok)
  have hlen : 7 ≤ (xmssX64ElfSpecFor mode).codeFns.length := by cases mode <;> decide
  obtain ⟨_, hVerify⟩   := hPlaced 0 (by omega)
  obtain ⟨_, hMemcpy⟩   := hPlaced 1 (by omega)
  obtain ⟨_, hMemset⟩   := hPlaced 2 (by omega)
  obtain ⟨_, hKeccakF⟩  := hPlaced 3 (by omega)
  obtain ⟨_, hUpdate⟩   := hPlaced 4 (by omega)
  obtain ⟨_, hFinalize⟩ := hPlaced 5 (by omega)
  obtain ⟨_, hHash⟩     := hPlaced 6 (by omega)
  have hRc := congrArg Int64.toBitVec (hRodata 0 (show 0 < 1 by decide))
  refine ⟨hRc, theorems_hold.verifyConfined hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash, ?_⟩
  -- The wrappers follow the seven core functions in `codeFns`, in the order `bool`, `checked`.
  cases mode with
  | none => trivial
  | bool =>
    obtain ⟨_, hBool⟩ := hPlaced 7 (by decide)
    exact theorems_hold.wrapperBoolConfined hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash
  | checked =>
    obtain ⟨_, hChecked⟩ := hPlaced 7 (by decide)
    exact ⟨theorems_hold.wrapperCheckedInvalid hChecked,
      theorems_hold.wrapperCheckedValidConfined hChecked hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash⟩
  | all =>
    obtain ⟨_, hBool⟩ := hPlaced 7 (by decide)
    obtain ⟨_, hChecked⟩ := hPlaced 8 (by decide)
    exact ⟨theorems_hold.wrapperBoolConfined hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash,
      theorems_hold.wrapperCheckedInvalid hChecked,
      theorems_hold.wrapperCheckedValidConfined hChecked hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash⟩

end XmssAsm.X64

/-- info: 'XmssAsm.X64.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.X64.theorems_hold

/-- info: 'XmssAsm.X64.linkedElfVerifyConfined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.X64.linkedElfVerifyConfined

end
