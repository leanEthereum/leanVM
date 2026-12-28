module

public import Bridge.XmssAsm.Statement.X64
public import Bridge.XmssAsm.Statement.BinaryX64
public import NativeRustcX64.Xmss
public import NativeRustcX64.Wrapper.Xmss.Proof
public import Elf.X64.Frame
public import Elf.X64.Returns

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

/-- `VerifyCorrect`, for every host. -/
private theorem verifyCorrect_reaches : VerifyCorrect := by
  intro _ _ hVerify _ hMemcpy _ hMemset _ hKeccakF _ hUpdate _ hFinalize _ hHash pkBytes msgBytes
    sigBytes initState retAddr hStackOk hRetAddr hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots
  exact XmssVerifier.verify_correct hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr hRoundConsts hPkBuf hMsgBuf
    hSigBuf hGotSlots

/-- `VerifyConfined`, for every host. -/
private theorem verifyConfined_reaches : VerifyConfined := by
  intro _ _ hVerify _ hMemcpy _ hMemset _ hKeccakF _ hUpdate _ hFinalize _ hHash pkBytes msgBytes
    sigBytes initState retAddr hStackOk hRetAddr hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots
  exact XmssVerifier.verify_confined hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr hRoundConsts hPkBuf hMsgBuf
    hSigBuf hGotSlots

/-- `WrapperBoolConfined`, for every host. -/
private theorem wrapperBoolConfined_reaches : WrapperBoolConfined := by
  intro _ _ _ _ _ _ _ _ _ hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash pkBytes
    msgBytes sigBytes initState retAddr hStackOk hRetAddr hRoundConsts hPkBuf hMsgBuf hSigBuf
    hGotSlots
  exact Wrapper.Xmss.verify_bool_confined hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize
    hHash pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr hRoundConsts hPkBuf
    hMsgBuf hSigBuf hGotSlots

/-- `WrapperBoolCorrect`, for every host. -/
private theorem wrapperBoolCorrect_reaches : WrapperBoolCorrect := by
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

/-- `WrapperCheckedInvalid`, for every host. -/
private theorem wrapperCheckedInvalid_reaches : WrapperCheckedInvalid := by
  intro _ _ hChk initState retAddr errCode hsp8 hRetAddr hErr
  exact Wrapper.Xmss.verify_checked_invalid hChk initState retAddr errCode hsp8 hRetAddr hErr

/-- `WrapperCheckedInvalidCorrect`, for every host. -/
private theorem wrapperCheckedInvalidCorrect_reaches : WrapperCheckedInvalidCorrect := by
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

/-- `WrapperCheckedValidConfined`, for every host. -/
private theorem wrapperCheckedValidConfined_reaches : WrapperCheckedValidConfined := by
  intro _ _ _ _ _ _ _ _ _ hChk hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash pkBytes
    msgBytes sigBytes initState retAddr hValid hStackOk hRetAddr hRoundConsts hPkBuf hMsgBuf
    hSigBuf hGotSlots
  exact Wrapper.Xmss.verify_checked_valid_confined hChk hVerify hMemcpy hMemset hKeccakF hUpdate
    hFinalize hHash pkBytes msgBytes sigBytes initState retAddr hValid hStackOk hRetAddr
    hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots

/-- `WrapperCheckedValidCorrect`, for every host. -/
private theorem wrapperCheckedValidCorrect_reaches : WrapperCheckedValidCorrect := by
  intro _ _ _ _ _ _ _ _ _ hChk hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash pkBytes
    msgBytes sigBytes initState retAddr hValid hStackOk hRetAddr hRoundConsts hPkBuf hMsgBuf
    hSigBuf hGotSlots
  have ⟨_, hev⟩ := Wrapper.Xmss.verify_checked_valid_confined hChk hVerify hMemcpy hMemset
    hKeccakF hUpdate hFinalize hHash pkBytes msgBytes sigBytes initState retAddr hValid hStackOk
    hRetAddr hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots
  refine Eventually.mono (Eventually.frame_restrict hev) ?_
  intro st₂ ⟨d₁', hframe, hpc, hrsp, hrax, hsame, ⟨hsavedRegs, _⟩, hzmms, hdf⟩
  exact ⟨hpc, hrsp, hrax, frame_sameOutside hframe hsame,
    ⟨hsavedRegs, frame_memKept hframe⟩, hzmms, hdf⟩

/-! Each statement is proved for every `Host`, so it holds in the host confined to the functions
the call runs, where the functions are placed and the labels are those of the program. A run of
that host to the return address, outside them, stays in them until it leaves them there
(`RunsUntilExit.of_confine`). -/

/-- `VerifyCorrect` in the host confined to the functions the call runs gives `VerifyCorrectReturns`. -/
private theorem verifyCorrect_returns (h : VerifyCorrect) : VerifyCorrectReturns := by
  intro _ _ hVerify _ hMemcpy _ hMemset _ hKeccakF _ hUpdate _ hFinalize _ hHash
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots hRet
  have h := @h (Host.confineTo verifyCodes)
  have h := h
    (hVerify.confineTo (by mem_codes))
    (hMemcpy.confineTo (by mem_codes))
    (hMemset.confineTo (by mem_codes))
    (hKeccakF.confineTo (by mem_codes))
    (hUpdate.confineTo (by mem_codes))
    (hFinalize.confineTo (by mem_codes))
    (hHash.confineTo (by mem_codes))
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
    (by rw [Host.labels_confineTo]; exact hRoundConsts) hPkBuf hMsgBuf hSigBuf (by rw [Host.labels_confineTo]; exact hGotSlots)
  rw [Host.labels_confineTo] at h
  exact RunsUntilExit.of_confine h fun _ hst => hst.1 ▸ hRet

/-- `VerifyConfined` in the host confined to the functions the call runs gives `VerifyConfinedReturns`. -/
private theorem verifyConfined_returns (h : VerifyConfined) : VerifyConfinedReturns := by
  intro _ _ hVerify _ hMemcpy _ hMemset _ hKeccakF _ hUpdate _ hFinalize _ hHash
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots
  have h := @h (Host.confineTo verifyCodes)
  have h := h
    (hVerify.confineTo (by mem_codes))
    (hMemcpy.confineTo (by mem_codes))
    (hMemset.confineTo (by mem_codes))
    (hKeccakF.confineTo (by mem_codes))
    (hUpdate.confineTo (by mem_codes))
    (hFinalize.confineTo (by mem_codes))
    (hHash.confineTo (by mem_codes))
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
    (by rw [Host.labels_confineTo]; exact hRoundConsts) hPkBuf hMsgBuf hSigBuf (by rw [Host.labels_confineTo]; exact hGotSlots)
  rw [Host.labels_confineTo] at h
  exact ⟨h.1, fun hRet => RunsUntilExit.of_confine h.2 fun _ hst => hst.1 ▸ hRet⟩

/-- `WrapperBoolConfined` in the host confined to the functions the call runs gives `WrapperBoolConfinedReturns`. -/
private theorem wrapperBoolConfined_returns (h : WrapperBoolConfined) : WrapperBoolConfinedReturns := by
  intro _ _ _ _ _ _ _ _ _ hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots
  have h := @h (Host.confineTo (NativeRustcX64.Wrapper.XmssBool.code :: verifyCodes))
  have h := h
    (hBool.confineTo (by mem_codes))
    (hVerify.confineTo (by mem_codes))
    (hMemcpy.confineTo (by mem_codes))
    (hMemset.confineTo (by mem_codes))
    (hKeccakF.confineTo (by mem_codes))
    (hUpdate.confineTo (by mem_codes))
    (hFinalize.confineTo (by mem_codes))
    (hHash.confineTo (by mem_codes))
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
    (by rw [Host.labels_confineTo]; exact hRoundConsts) hPkBuf hMsgBuf hSigBuf (by rw [Host.labels_confineTo]; exact hGotSlots)
  rw [Host.labels_confineTo] at h
  exact ⟨h.1, fun hRet => RunsUntilExit.of_confine h.2 fun _ hst => hst.1 ▸ hRet⟩

/-- `WrapperBoolCorrect` in the host confined to the functions the call runs gives `WrapperBoolCorrectReturns`. -/
private theorem wrapperBoolCorrect_returns (h : WrapperBoolCorrect) : WrapperBoolCorrectReturns := by
  intro _ _ _ _ _ _ _ _ _ hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots hRet
  have h := @h (Host.confineTo (NativeRustcX64.Wrapper.XmssBool.code :: verifyCodes))
  have h := h
    (hBool.confineTo (by mem_codes))
    (hVerify.confineTo (by mem_codes))
    (hMemcpy.confineTo (by mem_codes))
    (hMemset.confineTo (by mem_codes))
    (hKeccakF.confineTo (by mem_codes))
    (hUpdate.confineTo (by mem_codes))
    (hFinalize.confineTo (by mem_codes))
    (hHash.confineTo (by mem_codes))
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
    (by rw [Host.labels_confineTo]; exact hRoundConsts) hPkBuf hMsgBuf hSigBuf (by rw [Host.labels_confineTo]; exact hGotSlots)
  rw [Host.labels_confineTo] at h
  exact RunsUntilExit.of_confine h fun _ hst => hst.1 ▸ hRet

/-- `WrapperCheckedInvalid` in the host confined to the functions the call runs gives `WrapperCheckedInvalidReturns`. -/
private theorem wrapperCheckedInvalid_returns (h : WrapperCheckedInvalid) : WrapperCheckedInvalidReturns := by
  intro _ _ hChk
    initState retAddr errCode hsp8 hRetAddr hErr
  have h := @h (Host.confineTo [NativeRustcX64.Wrapper.XmssChecked.code])
  have h := h
    (hChk.confineTo (by mem_codes))
    initState retAddr errCode hsp8 hRetAddr hErr
  rw [Host.labels_confineTo] at h
  exact ⟨h.1, fun hRet => RunsUntilExit.of_confine h.2 fun _ hst => hst.1 ▸ hRet⟩

/-- `WrapperCheckedInvalidCorrect` in the host confined to the functions the call runs gives `WrapperCheckedInvalidCorrectReturns`. -/
private theorem wrapperCheckedInvalidCorrect_returns (h : WrapperCheckedInvalidCorrect) : WrapperCheckedInvalidCorrectReturns := by
  intro _ _ hChk
    initState retAddr errCode hsp8 hRetAddr hErr hRet
  have h := @h (Host.confineTo [NativeRustcX64.Wrapper.XmssChecked.code])
  have h := h
    (hChk.confineTo (by mem_codes))
    initState retAddr errCode hsp8 hRetAddr hErr
  rw [Host.labels_confineTo] at h
  exact RunsUntilExit.of_confine h fun _ hst => hst.1 ▸ hRet

/-- `WrapperCheckedValidConfined` in the host confined to the functions the call runs gives `WrapperCheckedValidConfinedReturns`. -/
private theorem wrapperCheckedValidConfined_returns (h : WrapperCheckedValidConfined) : WrapperCheckedValidConfinedReturns := by
  intro _ _ _ _ _ _ _ _ _ hChk hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash
    pkBytes msgBytes sigBytes initState retAddr hValid hStackOk hRetAddr hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots
  have h := @h (Host.confineTo (NativeRustcX64.Wrapper.XmssChecked.code :: verifyCodes))
  have h := h
    (hChk.confineTo (by mem_codes))
    (hVerify.confineTo (by mem_codes))
    (hMemcpy.confineTo (by mem_codes))
    (hMemset.confineTo (by mem_codes))
    (hKeccakF.confineTo (by mem_codes))
    (hUpdate.confineTo (by mem_codes))
    (hFinalize.confineTo (by mem_codes))
    (hHash.confineTo (by mem_codes))
    pkBytes msgBytes sigBytes initState retAddr hValid hStackOk hRetAddr
    (by rw [Host.labels_confineTo]; exact hRoundConsts) hPkBuf hMsgBuf hSigBuf (by rw [Host.labels_confineTo]; exact hGotSlots)
  rw [Host.labels_confineTo] at h
  exact ⟨h.1, fun hRet => RunsUntilExit.of_confine h.2 fun _ hst => hst.1 ▸ hRet⟩

/-- `WrapperCheckedValidCorrect` in the host confined to the functions the call runs gives `WrapperCheckedValidCorrectReturns`. -/
private theorem wrapperCheckedValidCorrect_returns (h : WrapperCheckedValidCorrect) : WrapperCheckedValidCorrectReturns := by
  intro _ _ _ _ _ _ _ _ _ hChk hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash
    pkBytes msgBytes sigBytes initState retAddr hValid hStackOk hRetAddr hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots hRet
  have h := @h (Host.confineTo (NativeRustcX64.Wrapper.XmssChecked.code :: verifyCodes))
  have h := h
    (hChk.confineTo (by mem_codes))
    (hVerify.confineTo (by mem_codes))
    (hMemcpy.confineTo (by mem_codes))
    (hMemset.confineTo (by mem_codes))
    (hKeccakF.confineTo (by mem_codes))
    (hUpdate.confineTo (by mem_codes))
    (hFinalize.confineTo (by mem_codes))
    (hHash.confineTo (by mem_codes))
    pkBytes msgBytes sigBytes initState retAddr hValid hStackOk hRetAddr
    (by rw [Host.labels_confineTo]; exact hRoundConsts) hPkBuf hMsgBuf hSigBuf (by rw [Host.labels_confineTo]; exact hGotSlots)
  rw [Host.labels_confineTo] at h
  exact RunsUntilExit.of_confine h fun _ hst => hst.1 ▸ hRet


/-- **The x86-64 leanXMSS machine-code end theorems hold.** -/
theorem theorems_hold : Theorems where
  verifyCorrect := verifyCorrect_reaches
  verifyConfined := verifyConfined_reaches
  wrapperBoolConfined := wrapperBoolConfined_reaches
  wrapperBoolCorrect := wrapperBoolCorrect_reaches
  wrapperCheckedInvalid := wrapperCheckedInvalid_reaches
  wrapperCheckedInvalidCorrect := wrapperCheckedInvalidCorrect_reaches
  wrapperCheckedValidConfined := wrapperCheckedValidConfined_reaches
  wrapperCheckedValidCorrect := wrapperCheckedValidCorrect_reaches
  verifyCorrectReturns := verifyCorrect_returns verifyCorrect_reaches
  verifyConfinedReturns := verifyConfined_returns verifyConfined_reaches
  wrapperBoolConfinedReturns := wrapperBoolConfined_returns wrapperBoolConfined_reaches
  wrapperBoolCorrectReturns := wrapperBoolCorrect_returns wrapperBoolCorrect_reaches
  wrapperCheckedInvalidReturns := wrapperCheckedInvalid_returns wrapperCheckedInvalid_reaches
  wrapperCheckedInvalidCorrectReturns :=
    wrapperCheckedInvalidCorrect_returns wrapperCheckedInvalidCorrect_reaches
  wrapperCheckedValidConfinedReturns :=
    wrapperCheckedValidConfined_returns wrapperCheckedValidConfined_reaches
  wrapperCheckedValidCorrectReturns :=
    wrapperCheckedValidCorrect_returns wrapperCheckedValidCorrect_reaches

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

/-- **Linked-ELF binary end theorem (x86-64), of calls that return**: `linkedElfVerifyConfined`
with the conclusions of `VerifyConfinedReturns` and of the wrappers' confined theorems that state
the return. -/
theorem linkedElfVerifyReturns (mode : WrapperMode) : LinkedElfVerifyReturns mode := by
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
  refine ⟨hRc, theorems_hold.verifyConfinedReturns hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash, ?_⟩
  -- The wrappers follow the seven core functions in `codeFns`, in the order `bool`, `checked`.
  cases mode with
  | none => trivial
  | bool =>
    obtain ⟨_, hBool⟩ := hPlaced 7 (by decide)
    exact theorems_hold.wrapperBoolConfinedReturns hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash
  | checked =>
    obtain ⟨_, hChecked⟩ := hPlaced 7 (by decide)
    exact ⟨theorems_hold.wrapperCheckedInvalidReturns hChecked,
      theorems_hold.wrapperCheckedValidConfinedReturns hChecked hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash⟩
  | all =>
    obtain ⟨_, hBool⟩ := hPlaced 7 (by decide)
    obtain ⟨_, hChecked⟩ := hPlaced 8 (by decide)
    exact ⟨theorems_hold.wrapperBoolConfinedReturns hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash,
      theorems_hold.wrapperCheckedInvalidReturns hChecked,
      theorems_hold.wrapperCheckedValidConfinedReturns hChecked hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash⟩

variable [Host] in
/-- **The premise on the return address is needed.** With the return address at a directive of
`xmss_verify_checked`, such as its second instruction, the premise of
`WrapperCheckedInvalidCorrectReturns` fails, and no run from any state stays in the wrapper until it
leaves it at that address, whatever else the conclusion asks. -/
theorem checked_ret_inside {kChk : Nat} (hp : Placed Wrapper.XmssChecked.code kChk) {retAddr : Int64}
    {j : Nat} (hj : j < Wrapper.XmssChecked.code.length) (hret : retAddr = Host.addrOf (kChk + j)) :
    Inside [Wrapper.XmssChecked.code] retAddr ∧
      ∀ (post : MachineState → Prop) (s : MachineState),
        ¬ RunsUntilExit [Wrapper.XmssChecked.code] (fun st ↦ st.pc = retAddr ∧ post st) s :=
  have h : Inside [Wrapper.XmssChecked.code] retAddr :=
    ⟨_, List.mem_singleton_self _, kChk, hp, j, hj, hret⟩
  ⟨h, fun _ _ => not_runsUntilExit_of_inside h⟩

end XmssAsm.X64

/-- info: 'XmssAsm.X64.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.X64.theorems_hold

/-- info: 'XmssAsm.X64.linkedElfVerifyConfined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.X64.linkedElfVerifyConfined

/-- info: 'XmssAsm.X64.linkedElfVerifyReturns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.X64.linkedElfVerifyReturns

/-- info: 'XmssAsm.X64.checked_ret_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.X64.checked_ret_inside

end
