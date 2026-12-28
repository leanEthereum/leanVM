module

public import Bridge.SphincsAsm.Statement.X64
public import Bridge.SphincsAsm.Statement.BinaryX64
public import NativeRustcX64
public import NativeRustcX64.Wrapper.Proof
public import Elf.X64.Frame
public import Elf.X64.Returns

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

/-- `sphincs_verify_bool` on the whole memory, from its confined statement. -/
private theorem wrapper_bool_correct : SphincsAsm.Statement.X64.WrapperBoolCorrect :=
  fun {_ _ _ _ _ _ _ _ _ _ _} hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash hWots hTree
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
    hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots => by
  have ⟨_, hev⟩ := NativeRustcX64.Wrapper.verify_bool_confined hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash hWots hTree
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
    hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots
  refine NativeRustcX64.Eventually.mono (NativeRustcX64.Eventually.frame_restrict hev) ?_
  intro st₂ ⟨d₁', hframe, hpc, hrsp, hrax, hsame, ⟨hsavedRegs, _⟩, hzmms, hdf⟩
  exact ⟨hpc, hrsp, hrax, frame_sameOutside hframe hsame, ⟨hsavedRegs, frame_memKept hframe⟩, hzmms, hdf⟩

/-- `sphincs_verify_checked` on rejected arguments and the whole memory, from its confined
statement. -/
private theorem wrapper_checked_invalid_correct :
    SphincsAsm.Statement.X64.WrapperCheckedInvalidCorrect :=
  fun {_ _} hChk initState retAddr errCode hsp8 hRetAddr hErr => by
  have ⟨_, hev⟩ := NativeRustcX64.Wrapper.verify_checked_invalid hChk initState retAddr errCode hsp8 hRetAddr hErr
  refine NativeRustcX64.Eventually.mono (NativeRustcX64.Eventually.frame_restrict hev) ?_
  intro st₂ ⟨d₁', hframe, hpc, hrsp, hrax, hdmem, ⟨hsavedRegs, _⟩, hzmms, hdf⟩
  have hd1 : d₁' = NativeRustc.restrictMemory initState.dmem [(NativeRustcX64.rspOf initState, NativeRustcX64.SphincsVerifier.retAddrSize)] := hdmem
  subst hd1
  exact ⟨hpc, hrsp, hrax, frame_dmemUnchanged hframe, ⟨hsavedRegs, frame_memKept hframe⟩, hzmms, hdf⟩

/-- `sphincs_verify_checked` on valid arguments and the whole memory, from its confined
statement. -/
private theorem wrapper_checked_valid_correct :
    SphincsAsm.Statement.X64.WrapperCheckedValidCorrect :=
  fun {_ _ _ _ _ _ _ _ _ _ _} hChk hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash hWots hTree
    pkBytes msgBytes sigBytes initState retAddr hValid hStackOk hRetAddr
    hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots => by
  have ⟨_, hev⟩ := NativeRustcX64.Wrapper.verify_checked_valid_confined hChk hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash hWots hTree
    pkBytes msgBytes sigBytes initState retAddr hValid hStackOk hRetAddr
    hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots
  refine NativeRustcX64.Eventually.mono (NativeRustcX64.Eventually.frame_restrict hev) ?_
  intro st₂ ⟨d₁', hframe, hpc, hrsp, hrax, hsame, ⟨hsavedRegs, _⟩, hzmms, hdf⟩
  exact ⟨hpc, hrsp, hrax, frame_sameOutside hframe hsame, ⟨hsavedRegs, frame_memKept hframe⟩, hzmms, hdf⟩

section Returns

open NativeRustcX64 SphincsAsm.Statement.X64

/-! Each statement is proved for every `Host`, so it holds in the host confined to the functions
the call runs, where the functions are placed and the labels are those of the program. A run of
that host to the return address, outside them, stays in them until it leaves them there
(`RunsUntilExit.of_confine`). -/

/-- `VerifyCorrect` in the host confined to the functions the call runs gives `VerifyCorrectReturns`. -/
private theorem verifyCorrect_returns (h : VerifyCorrect) : VerifyCorrectReturns := by
  intro _ _ hVerify _ hMemcpy _ hMemset _ hKeccakF _ hUpdate _ hFinalize _ hHash _ hWots _ hTree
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
    (hWots.confineTo (by mem_codes))
    (hTree.confineTo (by mem_codes))
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
    (by rw [Host.labels_confineTo]; exact hRoundConsts) hPkBuf hMsgBuf hSigBuf (by rw [Host.labels_confineTo]; exact hGotSlots)
  rw [Host.labels_confineTo] at h
  exact RunsUntilExit.of_confine h fun _ hst => hst.1 ▸ hRet

/-- `VerifyConfined` in the host confined to the functions the call runs gives `VerifyConfinedReturns`. -/
private theorem verifyConfined_returns (h : VerifyConfined) : VerifyConfinedReturns := by
  intro _ _ hVerify _ hMemcpy _ hMemset _ hKeccakF _ hUpdate _ hFinalize _ hHash _ hWots _ hTree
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
    (hWots.confineTo (by mem_codes))
    (hTree.confineTo (by mem_codes))
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
    (by rw [Host.labels_confineTo]; exact hRoundConsts) hPkBuf hMsgBuf hSigBuf (by rw [Host.labels_confineTo]; exact hGotSlots)
  rw [Host.labels_confineTo] at h
  exact ⟨h.1, fun hRet => RunsUntilExit.of_confine h.2 fun _ hst => hst.1 ▸ hRet⟩

/-- `WrapperBoolConfined` in the host confined to the functions the call runs gives `WrapperBoolConfinedReturns`. -/
private theorem wrapperBoolConfined_returns (h : WrapperBoolConfined) : WrapperBoolConfinedReturns := by
  intro _ _ _ _ _ _ _ _ _ _ _ hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash hWots hTree
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots
  have h := @h (Host.confineTo (NativeRustcX64.Wrapper.Bool.code :: verifyCodes))
  have h := h
    (hBool.confineTo (by mem_codes))
    (hVerify.confineTo (by mem_codes))
    (hMemcpy.confineTo (by mem_codes))
    (hMemset.confineTo (by mem_codes))
    (hKeccakF.confineTo (by mem_codes))
    (hUpdate.confineTo (by mem_codes))
    (hFinalize.confineTo (by mem_codes))
    (hHash.confineTo (by mem_codes))
    (hWots.confineTo (by mem_codes))
    (hTree.confineTo (by mem_codes))
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
    (by rw [Host.labels_confineTo]; exact hRoundConsts) hPkBuf hMsgBuf hSigBuf (by rw [Host.labels_confineTo]; exact hGotSlots)
  rw [Host.labels_confineTo] at h
  exact ⟨h.1, fun hRet => RunsUntilExit.of_confine h.2 fun _ hst => hst.1 ▸ hRet⟩

/-- `WrapperBoolCorrect` in the host confined to the functions the call runs gives `WrapperBoolCorrectReturns`. -/
private theorem wrapperBoolCorrect_returns (h : WrapperBoolCorrect) : WrapperBoolCorrectReturns := by
  intro _ _ _ _ _ _ _ _ _ _ _ hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash hWots hTree
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots hRet
  have h := @h (Host.confineTo (NativeRustcX64.Wrapper.Bool.code :: verifyCodes))
  have h := h
    (hBool.confineTo (by mem_codes))
    (hVerify.confineTo (by mem_codes))
    (hMemcpy.confineTo (by mem_codes))
    (hMemset.confineTo (by mem_codes))
    (hKeccakF.confineTo (by mem_codes))
    (hUpdate.confineTo (by mem_codes))
    (hFinalize.confineTo (by mem_codes))
    (hHash.confineTo (by mem_codes))
    (hWots.confineTo (by mem_codes))
    (hTree.confineTo (by mem_codes))
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
    (by rw [Host.labels_confineTo]; exact hRoundConsts) hPkBuf hMsgBuf hSigBuf (by rw [Host.labels_confineTo]; exact hGotSlots)
  rw [Host.labels_confineTo] at h
  exact RunsUntilExit.of_confine h fun _ hst => hst.1 ▸ hRet

/-- `WrapperCheckedInvalid` in the host confined to the functions the call runs gives `WrapperCheckedInvalidReturns`. -/
private theorem wrapperCheckedInvalid_returns (h : WrapperCheckedInvalid) : WrapperCheckedInvalidReturns := by
  intro _ _ hChk
    initState retAddr errCode hsp8 hRetAddr hErr
  have h := @h (Host.confineTo [NativeRustcX64.Wrapper.Checked.code])
  have h := h
    (hChk.confineTo (by mem_codes))
    initState retAddr errCode hsp8 hRetAddr hErr
  rw [Host.labels_confineTo] at h
  exact ⟨h.1, fun hRet => RunsUntilExit.of_confine h.2 fun _ hst => hst.1 ▸ hRet⟩

/-- `WrapperCheckedInvalidCorrect` in the host confined to the functions the call runs gives `WrapperCheckedInvalidCorrectReturns`. -/
private theorem wrapperCheckedInvalidCorrect_returns (h : WrapperCheckedInvalidCorrect) : WrapperCheckedInvalidCorrectReturns := by
  intro _ _ hChk
    initState retAddr errCode hsp8 hRetAddr hErr hRet
  have h := @h (Host.confineTo [NativeRustcX64.Wrapper.Checked.code])
  have h := h
    (hChk.confineTo (by mem_codes))
    initState retAddr errCode hsp8 hRetAddr hErr
  rw [Host.labels_confineTo] at h
  exact RunsUntilExit.of_confine h fun _ hst => hst.1 ▸ hRet

/-- `WrapperCheckedValidConfined` in the host confined to the functions the call runs gives `WrapperCheckedValidConfinedReturns`. -/
private theorem wrapperCheckedValidConfined_returns (h : WrapperCheckedValidConfined) : WrapperCheckedValidConfinedReturns := by
  intro _ _ _ _ _ _ _ _ _ _ _ hChk hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash hWots hTree
    pkBytes msgBytes sigBytes initState retAddr hValid hStackOk hRetAddr hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots
  have h := @h (Host.confineTo (NativeRustcX64.Wrapper.Checked.code :: verifyCodes))
  have h := h
    (hChk.confineTo (by mem_codes))
    (hVerify.confineTo (by mem_codes))
    (hMemcpy.confineTo (by mem_codes))
    (hMemset.confineTo (by mem_codes))
    (hKeccakF.confineTo (by mem_codes))
    (hUpdate.confineTo (by mem_codes))
    (hFinalize.confineTo (by mem_codes))
    (hHash.confineTo (by mem_codes))
    (hWots.confineTo (by mem_codes))
    (hTree.confineTo (by mem_codes))
    pkBytes msgBytes sigBytes initState retAddr hValid hStackOk hRetAddr
    (by rw [Host.labels_confineTo]; exact hRoundConsts) hPkBuf hMsgBuf hSigBuf (by rw [Host.labels_confineTo]; exact hGotSlots)
  rw [Host.labels_confineTo] at h
  exact ⟨h.1, fun hRet => RunsUntilExit.of_confine h.2 fun _ hst => hst.1 ▸ hRet⟩

/-- `WrapperCheckedValidCorrect` in the host confined to the functions the call runs gives `WrapperCheckedValidCorrectReturns`. -/
private theorem wrapperCheckedValidCorrect_returns (h : WrapperCheckedValidCorrect) : WrapperCheckedValidCorrectReturns := by
  intro _ _ _ _ _ _ _ _ _ _ _ hChk hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash hWots hTree
    pkBytes msgBytes sigBytes initState retAddr hValid hStackOk hRetAddr hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots hRet
  have h := @h (Host.confineTo (NativeRustcX64.Wrapper.Checked.code :: verifyCodes))
  have h := h
    (hChk.confineTo (by mem_codes))
    (hVerify.confineTo (by mem_codes))
    (hMemcpy.confineTo (by mem_codes))
    (hMemset.confineTo (by mem_codes))
    (hKeccakF.confineTo (by mem_codes))
    (hUpdate.confineTo (by mem_codes))
    (hFinalize.confineTo (by mem_codes))
    (hHash.confineTo (by mem_codes))
    (hWots.confineTo (by mem_codes))
    (hTree.confineTo (by mem_codes))
    pkBytes msgBytes sigBytes initState retAddr hValid hStackOk hRetAddr
    (by rw [Host.labels_confineTo]; exact hRoundConsts) hPkBuf hMsgBuf hSigBuf (by rw [Host.labels_confineTo]; exact hGotSlots)
  rw [Host.labels_confineTo] at h
  exact RunsUntilExit.of_confine h fun _ hst => hst.1 ▸ hRet


end Returns

/-- **The end theorems of the x86-64 leanSPHINCS machine-code verifier hold.** -/
theorem theorems_hold : SphincsAsm.Statement.X64.Theorems where
  verifyCorrect := NativeRustcX64.SphincsVerifier.verify_correct
  verifyConfined := NativeRustcX64.SphincsVerifier.verify_confined
  wrapperBoolConfined := NativeRustcX64.Wrapper.verify_bool_confined
  wrapperBoolCorrect := wrapper_bool_correct
  wrapperCheckedInvalid := NativeRustcX64.Wrapper.verify_checked_invalid
  wrapperCheckedInvalidCorrect := wrapper_checked_invalid_correct
  wrapperCheckedValidConfined := NativeRustcX64.Wrapper.verify_checked_valid_confined
  wrapperCheckedValidCorrect := wrapper_checked_valid_correct
  verifyCorrectReturns := verifyCorrect_returns NativeRustcX64.SphincsVerifier.verify_correct
  verifyConfinedReturns := verifyConfined_returns NativeRustcX64.SphincsVerifier.verify_confined
  wrapperBoolConfinedReturns :=
    wrapperBoolConfined_returns NativeRustcX64.Wrapper.verify_bool_confined
  wrapperBoolCorrectReturns := wrapperBoolCorrect_returns wrapper_bool_correct
  wrapperCheckedInvalidReturns :=
    wrapperCheckedInvalid_returns NativeRustcX64.Wrapper.verify_checked_invalid
  wrapperCheckedInvalidCorrectReturns :=
    wrapperCheckedInvalidCorrect_returns wrapper_checked_invalid_correct
  wrapperCheckedValidConfinedReturns :=
    wrapperCheckedValidConfined_returns NativeRustcX64.Wrapper.verify_checked_valid_confined
  wrapperCheckedValidCorrectReturns :=
    wrapperCheckedValidCorrect_returns wrapper_checked_valid_correct

/-- Memory-framing corollary: `VerifyConfined` implies `VerifyCorrect` directly via
`Eventually.frame_restrict`, without re-running the symbolic proof. -/
theorem verify_confined_implies_correct (hConf : SphincsAsm.Statement.X64.VerifyConfined) :
    SphincsAsm.Statement.X64.VerifyCorrect := by
  intro host kVerify hVerify kMemcpy hMemcpy kMemset hMemset
    kKeccakF hKeccakF kUpdate hUpdate kFinalize hFinalize kHash hHash kWots hWots kTree hTree
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
    hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots
  have ⟨_, hev⟩ := hConf hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash hWots hTree
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
    hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots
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

open NativeRustc NativeRustcX64 SphincsAsm.Statement.X64 in
/-- `VerifyCorrect` implies `VerifyConfined`: the confined statement is `VerifyCorrect` applied to
the entry state whose memory is restricted to the declared stack, input, `.rodata` and GOT regions,
which still meets every hypothesis of `VerifyCorrect`. -/
theorem verify_correct_implies_confined (h : VerifyCorrect) : VerifyConfined := by
  intro host kV hV kMc hMc kMs hMs kK hK kU hU kF hF kH hH kW hW kT hT pk msg sig s r hS hR hRc hPk hMsg hSig hG
  dsimp only
  let A : List (BitVec 64 × Nat) := [
      (stackBottom s sphincsStackSize, sphincsStackSize + retAddrSize),
      (reg s .rdi, SphincsAsm.Statement.pkSize), (reg s .rsi, SphincsAsm.Statement.msgSize),
      (reg s .rdx, SphincsAsm.Statement.sigSize),
      (roundConstsAddr, roundConstsSize),
      (gotAddr "memcpy", gotSlotSize), (gotAddr "memset", gotSlotSize)]
  let c : MachineData := { s with dmem := restrictMemory s.dmem A }
  -- A read-only buffer of `s` whose region is declared stays one in the restricted state.
  have rb : ∀ {a : BitVec 64} {bs : List UInt8} {n : Nat}, ReadOnlyBuf s.dmem a bs s n →
      (a, bs.length) ∈ A → ReadOnlyBuf c.dmem a bs c n :=
    fun hb hm => ⟨hb.1.restrict hm, hb.2.1, hb.2.2⟩
  have hs : StackOk c sphincsStackSize :=
    ⟨hS.1, hS.2.1, hS.2.2.restrict (by simp [A, stackBottom, rspOf])⟩
  -- The return address lies in the declared stack region, just above the frame.
  have hr : BytesAt c.dmem (rspOf c) (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec r.toBitVec)) := by
    intro i hi
    have hi8 : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
    have haddr : rspOf s + BitVec.ofNat 64 i =
        stackBottom s sphincsStackSize + BitVec.ofNat 64 (sphincsStackSize + i) := by
      simp only [stackBottom]
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    show (restrictMemory s.dmem A).get? (rspOf s + BitVec.ofNat 64 i) = _
    rw [haddr, restrictMemory_inside s.dmem (n := sphincsStackSize + retAddrSize)
      (by simp [A]) (by unfold retAddrSize; omega), ← haddr]
    exact hR i hi
  refine ⟨fun addr hOut => restrictMemory_outside s.dmem hOut, ?_⟩
  exact h hV hMc hMs hK hU hF hH hW hT pk msg sig c r hs hr
    (rb (a := roundConstsAddr) hRc (by simp [A]))
    (rb (a := reg s .rdi) hPk (by simp [A, pk.length_toList]))
    (rb (a := reg s .rsi) hMsg (by simp [A, msg.length_toList]))
    (rb (a := reg s .rdx) hSig (by simp [A, sig.length_toList]))
    (by
      refine ⟨?_, hG.2⟩
      intro l hl
      obtain ⟨hb, hn, hst, ha⟩ := hG.1 l hl
      refine ⟨hb.restrict ?_, hn, hst, ha⟩
      simp only [Int.toBytes_length]
      simp at hl
      rcases hl with rfl | rfl <;> simp [A])

/-- The two statements of x86-64 `sphincs_verify`'s correctness are equivalent: `VerifyConfined`
says neither more nor less than `VerifyCorrect`. -/
theorem verifyConfined_iff_verifyCorrect :
    SphincsAsm.Statement.X64.VerifyConfined ↔ SphincsAsm.Statement.X64.VerifyCorrect :=
  ⟨verify_confined_implies_correct, verify_correct_implies_confined⟩

open SphincsAsm.Statement.BinaryX64 NativeRustcX64.BinaryBridge in
/-- **Linked-ELF binary end theorem (x86-64)**: for every wrapper mode `mode`, any raw ELF64 byte
array that `verifyX64Elf` accepts against `sphincsX64ElfSpecFor mode` satisfies, on `mkX64Host`, the
conclusions of `VerifyConfined` and of the confined theorems of the wrappers that `mode` includes. -/
theorem linkedElfVerifyConfined (mode : WrapperMode) : LinkedElfVerifyConfined mode := by
  intro elfBytes lay hok
  have ⟨hPlaced, hRodata, _⟩ := verifyX64Elf_layout _ elfBytes lay hok
  let _ : Host := mkX64Host _ lay (verifyX64Elf_structuralOk hok)
  have hlen : 9 ≤ (sphincsX64ElfSpecFor mode).codeFns.length := by cases mode <;> decide
  obtain ⟨_, hVerify⟩   := hPlaced 0 (by omega)
  obtain ⟨_, hMemcpy⟩   := hPlaced 1 (by omega)
  obtain ⟨_, hMemset⟩   := hPlaced 2 (by omega)
  obtain ⟨_, hKeccakF⟩  := hPlaced 3 (by omega)
  obtain ⟨_, hUpdate⟩   := hPlaced 4 (by omega)
  obtain ⟨_, hFinalize⟩ := hPlaced 5 (by omega)
  obtain ⟨_, hHash⟩     := hPlaced 6 (by omega)
  obtain ⟨_, hWots⟩     := hPlaced 7 (by omega)
  obtain ⟨_, hTree⟩     := hPlaced 8 (by omega)
  have hRc := congrArg Int64.toBitVec (hRodata 0 (show 0 < 1 by decide))
  refine ⟨hRc, theorems_hold.verifyConfined hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash hWots hTree, ?_⟩
  -- The wrappers follow the nine core functions in `codeFns`, in the order `bool`, `checked`.
  cases mode with
  | none => trivial
  | bool =>
    obtain ⟨_, hBool⟩ := hPlaced 9 (by decide)
    exact theorems_hold.wrapperBoolConfined hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash hWots hTree
  | checked =>
    obtain ⟨_, hChecked⟩ := hPlaced 9 (by decide)
    exact ⟨theorems_hold.wrapperCheckedInvalid hChecked,
      theorems_hold.wrapperCheckedValidConfined hChecked hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash hWots hTree⟩
  | all =>
    obtain ⟨_, hBool⟩ := hPlaced 9 (by decide)
    obtain ⟨_, hChecked⟩ := hPlaced 10 (by decide)
    exact ⟨theorems_hold.wrapperBoolConfined hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash hWots hTree,
      theorems_hold.wrapperCheckedInvalid hChecked,
      theorems_hold.wrapperCheckedValidConfined hChecked hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash hWots hTree⟩

open SphincsAsm.Statement.BinaryX64 NativeRustcX64.BinaryBridge in
/-- **Linked-ELF binary end theorem (x86-64), of calls that return**: `linkedElfVerifyConfined`
with the conclusions of `VerifyConfinedReturns` and of the wrappers' confined theorems that state
the return. -/
theorem linkedElfVerifyReturns (mode : WrapperMode) : LinkedElfVerifyReturns mode := by
  intro elfBytes lay hok
  have ⟨hPlaced, hRodata, _⟩ := verifyX64Elf_layout _ elfBytes lay hok
  let _ : Host := mkX64Host _ lay (verifyX64Elf_structuralOk hok)
  have hlen : 9 ≤ (sphincsX64ElfSpecFor mode).codeFns.length := by cases mode <;> decide
  obtain ⟨_, hVerify⟩   := hPlaced 0 (by omega)
  obtain ⟨_, hMemcpy⟩   := hPlaced 1 (by omega)
  obtain ⟨_, hMemset⟩   := hPlaced 2 (by omega)
  obtain ⟨_, hKeccakF⟩  := hPlaced 3 (by omega)
  obtain ⟨_, hUpdate⟩   := hPlaced 4 (by omega)
  obtain ⟨_, hFinalize⟩ := hPlaced 5 (by omega)
  obtain ⟨_, hHash⟩     := hPlaced 6 (by omega)
  obtain ⟨_, hWots⟩     := hPlaced 7 (by omega)
  obtain ⟨_, hTree⟩     := hPlaced 8 (by omega)
  have hRc := congrArg Int64.toBitVec (hRodata 0 (show 0 < 1 by decide))
  refine ⟨hRc, theorems_hold.verifyConfinedReturns hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash hWots hTree, ?_⟩
  -- The wrappers follow the nine core functions in `codeFns`, in the order `bool`, `checked`.
  cases mode with
  | none => trivial
  | bool =>
    obtain ⟨_, hBool⟩ := hPlaced 9 (by decide)
    exact theorems_hold.wrapperBoolConfinedReturns hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash hWots hTree
  | checked =>
    obtain ⟨_, hChecked⟩ := hPlaced 9 (by decide)
    exact ⟨theorems_hold.wrapperCheckedInvalidReturns hChecked,
      theorems_hold.wrapperCheckedValidConfinedReturns hChecked hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash hWots hTree⟩
  | all =>
    obtain ⟨_, hBool⟩ := hPlaced 9 (by decide)
    obtain ⟨_, hChecked⟩ := hPlaced 10 (by decide)
    exact ⟨theorems_hold.wrapperBoolConfinedReturns hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash hWots hTree,
      theorems_hold.wrapperCheckedInvalidReturns hChecked,
      theorems_hold.wrapperCheckedValidConfinedReturns hChecked hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash hWots hTree⟩

open NativeRustcX64 in
variable [Host] in
/-- **The premise on the return address is needed.** With the return address at a directive of
`sphincs_verify_checked`, such as its second instruction, the premise of
`WrapperCheckedInvalidCorrectReturns` fails, and no run from any state stays in the wrapper until it
leaves it at that address, whatever else the conclusion asks. -/
theorem checked_ret_inside {kChk : Nat} (hp : Placed Wrapper.Checked.code kChk) {retAddr : Int64}
    {j : Nat} (hj : j < Wrapper.Checked.code.length) (hret : retAddr = Host.addrOf (kChk + j)) :
    Inside [Wrapper.Checked.code] retAddr ∧
      ∀ (post : MachineState → Prop) (s : MachineState),
        ¬ RunsUntilExit [Wrapper.Checked.code] (fun st ↦ st.pc = retAddr ∧ post st) s :=
  have h : Inside [Wrapper.Checked.code] retAddr :=
    ⟨_, List.mem_singleton_self _, kChk, hp, j, hj, hret⟩
  ⟨h, fun _ _ => not_runsUntilExit_of_inside h⟩

end SphincsAsm.X64

/-- info: 'SphincsAsm.X64.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.X64.theorems_hold

/-- info: 'SphincsAsm.X64.verify_confined_implies_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.X64.verify_confined_implies_correct

/-- info: 'SphincsAsm.X64.verifyConfined_iff_verifyCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.X64.verifyConfined_iff_verifyCorrect

/-- info: 'SphincsAsm.X64.linkedElfVerifyConfined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.X64.linkedElfVerifyConfined

/-- info: 'SphincsAsm.X64.linkedElfVerifyReturns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.X64.linkedElfVerifyReturns

/-- info: 'SphincsAsm.X64.checked_ret_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.X64.checked_ret_inside

end
