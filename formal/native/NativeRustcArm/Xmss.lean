module

public import NativeRustcArm.Code.Xmss.XmssVerify.Names

public import NativeRustcArm.XmssVerify
public import NativeRustcArm.XmssVerify.Placed
public import NativeRustcArm.LayerRead
public import NativeRustcArm.WotsLeaf
public import NativeRustcArm.Mem.Memcpy
public import NativeRustcArm.Mem.Memset
public import NativeRustcArm.KeccakF.Spec
public import NativeRustcArm.Hasher.Update
public import NativeRustcArm.Hasher.Finalize
public import NativeRustc.Xmss.Verify
public import NativeRustcArm.Restrict
public import NativeRustcArm.Sphincs

/-!
# The rustc-compiled leanXMSS verifier on AArch64 is correct

`xmss_verify` with `memcpy`, `memset`, `keccak_f`, `Hasher::update`, `Hasher::finalize`,
`LayerSignature::read` and `wots_leaf`, each placed in a section of a multi-section `ElfHost`
(`PlacedIn`): from `xmss_verify`'s entry on raw byte buffers `pk` (32 bytes at X0), `msg` (32 bytes
at X1) and `sig` (2404 bytes at X2), with its ABI stack and the round constants in place, the
machine returns `LeanXmss.verifyWithKeccak` of the decoded input in X0 and preserves its
callee-saved registers, SP and every byte outside its stack. The three buffers are each apart from
the stack; nothing is assumed of their positions relative to one another or to the round
constants. `verify_decode_bytes` connects the byte model to that Statement specification for
every input. `verify_confined` removes every data-memory byte outside the stated regions.

The proof: each function's contract at its placement (`memcpy_spec_elf`, `memset_spec_elf`,
`keccakF_spec_elf`, `update_spec_elf`, `finalize_spec_elf`, `layerRead_spec`, `wotsLeaf_spec`,
`xmssVerify_spec`) and the byte model's equality with the statement
(`NativeRustc.Xmss.verify_decode_bytes`). The statement's generic vocabulary (`stackBottomAddr`,
`returnAddrOf`, `CalleeSavedAndMemKept`, `Disjoint`, `InRegions`, the round constants) is
`NativeRustcArm.SphincsVerifier`'s.
-/

namespace NativeRustcArm.XmssVerifier

open NativeRustc NativeRustcArm.Xmss.Placement LeanVM.Protocol.KeccakHash
open NativeRustcArm.SphincsVerifier (roundConstsSize roundConstsBytes roundConstsAddr
  stackBottomAddr returnAddrOf CalleeSavedAndMemKept Disjoint InRegions roundConstsSize_eq)

@[expose] public section

/-! ## Byte sizes -/

/-- Canonical byte length of a leanXMSS public key (`merkle_root || public_param`). -/
abbrev pkSize : Nat := 32

/-- Canonical byte length of a leanXMSS message. -/
abbrev msgSize : Nat := 32

/-- Canonical byte length of a leanXMSS signature. -/
abbrev sigSize : Nat := 2404

/-- Total stack bytes below entry SP used by `xmss_verify` and its callees (6,752 bytes). -/
abbrev xmssStackSize : Nat := xmssVerifyStack

/-- Non-wrapping read-only byte buffer at `addr`, disjoint from the entry stack span. -/
def ReadOnlyBuf (dmem : DataMem) (addr : BitVec 64) (bytes : List UInt8)
    (initState : MachineData) (stackSpan : Nat) : Prop :=
  BytesAt dmem addr bytes ∧ NoWrap addr bytes.length ∧
    Disjoint addr bytes.length (stackBottomAddr initState xmssStackSize) stackSpan

end

public section

theorem xmssStackSize_eq : xmssStackSize = 6752 := rfl

private theorem ReadOnlyBuf.restrict {d : DataMem} {addr : BitVec 64} {bytes : List UInt8}
    {initState : MachineData} {stackSpan : Nat}
    (h : ReadOnlyBuf d addr bytes initState stackSpan)
    {areas : List (BitVec 64 × Nat)} (ha : (addr, bytes.length) ∈ areas) :
    ReadOnlyBuf (restrictMemory d areas) addr bytes { initState with dmem := restrictMemory d areas } stackSpan :=
  ⟨h.1.restrict ha, h.2.1, h.2.2⟩

/-- **The rustc-compiled leanXMSS verifier is correct** (AArch64). -/
theorem verify_correct
    -- 1. Loaded program: a multi-section AArch64 `ElfHost` containing `xmss_verify` and its seven
    --    callees (`LayerSignature::read`, `wots_leaf`, `memcpy`, `memset`, `keccak_f`,
    --    `Hasher::update`, `Hasher::finalize`).
    [ElfHost]
    {secVerify kVerify secLayerRead kLayerRead secWotsLeaf kWotsLeaf secMemcpy kMemcpy
      secMemset kMemset secKeccakF kKeccakF secUpdate kUpdate secFinalize kFinalize : Nat}
    (hpVerify : PlacedIn Xmss.XmssVerify.code secVerify kVerify)
    (hpLayerRead : PlacedIn Xmss.LayerRead.code secLayerRead kLayerRead)
    (hpWotsLeaf : PlacedIn Xmss.WotsLeaf.code secWotsLeaf kWotsLeaf)
    (hpMemcpy : PlacedIn Common.Memcpy.code secMemcpy kMemcpy)
    (hpMemset : PlacedIn Common.Memset.code secMemset kMemset)
    (hpKeccakF : PlacedIn Common.KeccakF.code secKeccakF kKeccakF)
    (hpUpdate : PlacedIn Common.Update.code secUpdate kUpdate)
    (hpFinalize : PlacedIn Common.Finalize.code secFinalize kFinalize)
    -- 2. Canonical byte inputs (32 B pk, 32 B msg, 2404 B sig).
    (pkBytes : Vector UInt8 pkSize)
    (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize)
    -- 3. Initial CPU state and ABI stack (16-byte aligned SP with `xmssStackSize` bytes below SP;
    --    return address is in link register X30).
    (initState : MachineData)
    (hStackOk : StackOk initState xmssStackSize)
    -- 4. Read-only program data (.rodata) and caller input buffers (X0, X1, X2),
    --    each present in memory, non-wrapping, and disjoint from the entry stack span.
    --    The three input buffers may overlap one another.
    (hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes
      initState xmssStackSize)
    (hPkBuf : ReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList
      initState xmssStackSize)
    (hMsgBuf : ReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList
      initState xmssStackSize)
    (hSigBuf : ReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList
      initState xmssStackSize) :
    -- Statement: starting at `xmss_verify`'s entry in `initState`, every execution under
    -- `ElfHost.exe` terminates in finitely many steps (`Eventually (elfStep1 ElfHost.exe)`) at a
    -- `finalState` satisfying:
    Eventually (elfStep1 ElfHost.exe)
      (fun finalState ↦
        -- A. Control-flow return:
        --    PC reaches the caller's link register (X30) from entry.
        finalState.pc = returnAddrOf initState ∧
        -- B. Functional correctness (return value in X0):
        --    X0 is 1 iff the mathematical leanXMSS verifier accepts the decoded raw bytes.
        finalState.data.regs.X0 = (if LeanXmss.verifyWithKeccak
          (Native.XmssVerifier.decodePk pkBytes.toList)
          (Native.XmssVerifier.decodeMsg msgBytes.toList)
          (Native.XmssVerifier.decodeSig sigBytes.toList) then 1 else 0) ∧
        -- C. Memory framing (write confinement):
        --    Every byte outside the `xmssStackSize` bytes below entry SP is unchanged
        --    (including input buffers and .rodata).
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottomAddr initState xmssStackSize) xmssStackSize) ∧
        -- D. Callee-saved ABI preservation:
        --    AAPCS64 callee-saved registers (X19..X29) and SP are unchanged, and no mapped
        --    data-memory byte becomes unmapped.
        CalleeSavedAndMemKept initState finalState.data)
      -- Entry machine state: registers and data memory `initState`, PC at `xmss_verify`.
      ⟨initState, label NativeRustcArm.Xmss.XmssVerify.entryLabel⟩ := by
  have hPkLen : pkBytes.toList.length = pkSize := pkBytes.length_toList
  have hMsgLen : msgBytes.toList.length = msgSize := msgBytes.length_toList
  have hSigLen : sigBytes.toList.length = sigSize := sigBytes.length_toList
  rw [← NativeRustc.Xmss.verify_decode_bytes pkBytes.toList msgBytes.toList sigBytes.toList
    hPkLen hMsgLen hSigLen]
  have hmemcpy := Mem.Memcpy.memcpy_spec_elf hpMemcpy
  have hmemset := Mem.Memset.memset_spec_elf hpMemset
  have hkf := keccakF_spec_elf hpKeccakF
  have hupdate := Hasher.Update.update_spec_elf hpUpdate hmemcpy hkf
  have hfinalize := Hasher.Finalize.finalize_spec_elf hpFinalize hmemcpy hkf
  have hspec := Xmss.XmssVerify.xmssVerify_spec hpVerify
    (w := ⟨pkBytes.toList, msgBytes.toList, sigBytes.toList, hPkLen, hMsgLen, hSigLen⟩)
    hmemset hmemcpy hupdate hfinalize
    (WotsLeaf.wotsLeaf_spec hpWotsLeaf hmemcpy hmemset hupdate hfinalize hkf)
    (Xmss.LayerRead.layerRead_spec hpLayerRead hmemcpy)
  have hrc : RcAt initState xmssVerifyStack := by
    obtain ⟨hb, hw, ha⟩ := hRoundConsts
    exact ⟨hb, by simpa [roundConstsSize_eq] using hw, by simpa [roundConstsSize_eq] using ha⟩
  exact hspec initState ⟨hStackOk, hrc, hPkBuf, hMsgBuf, hSigBuf⟩


/-- Correctness with every byte outside the contract, ABI and loader regions unmapped.
Kraken gives `nonmem_load` the proposition `False`. -/
theorem verify_confined
    -- 1. Loaded program: a multi-section AArch64 `ElfHost` containing `xmss_verify` and its seven
    --    callees (`LayerSignature::read`, `wots_leaf`, `memcpy`, `memset`, `keccak_f`,
    --    `Hasher::update`, `Hasher::finalize`).
    [ElfHost]
    {secVerify kVerify secLayerRead kLayerRead secWotsLeaf kWotsLeaf secMemcpy kMemcpy
      secMemset kMemset secKeccakF kKeccakF secUpdate kUpdate secFinalize kFinalize : Nat}
    (hpVerify : PlacedIn Xmss.XmssVerify.code secVerify kVerify)
    (hpLayerRead : PlacedIn Xmss.LayerRead.code secLayerRead kLayerRead)
    (hpWotsLeaf : PlacedIn Xmss.WotsLeaf.code secWotsLeaf kWotsLeaf)
    (hpMemcpy : PlacedIn Common.Memcpy.code secMemcpy kMemcpy)
    (hpMemset : PlacedIn Common.Memset.code secMemset kMemset)
    (hpKeccakF : PlacedIn Common.KeccakF.code secKeccakF kKeccakF)
    (hpUpdate : PlacedIn Common.Update.code secUpdate kUpdate)
    (hpFinalize : PlacedIn Common.Finalize.code secFinalize kFinalize)
    -- 2. Canonical byte inputs (32 B pk, 32 B msg, 2404 B sig).
    (pkBytes : Vector UInt8 pkSize)
    (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize)
    -- 3. Initial CPU state and ABI stack (16-byte aligned SP with `xmssStackSize` bytes below SP;
    --    return address is in link register X30).
    (initState : MachineData)
    (hStackOk : StackOk initState xmssStackSize)
    -- 4. Read-only program data (.rodata) and caller input buffers (X0, X1, X2),
    --    each present in memory, non-wrapping, and disjoint from the entry stack span.
    --    The three input buffers may overlap one another.
    (hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes
      initState xmssStackSize)
    (hPkBuf : ReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList
      initState xmssStackSize)
    (hMsgBuf : ReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList
      initState xmssStackSize)
    (hSigBuf : ReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList
      initState xmssStackSize) :
    -- Allowed data-memory footprint of `xmss_verify` (everything else will be unmapped):
    let allowedRegions := [
      -- Stack frame below entry SP (return address lives in X30, not on the stack).
      (stackBottomAddr initState xmssStackSize, xmssStackSize),
      -- Caller input buffers (pk: 32 B, msg: 32 B, sig: 2404 B).
      (initState.regs.X0.toBitVec, pkSize), (initState.regs.X1.toBitVec, msgSize),
      (initState.regs.X2.toBitVec, sigSize),
      -- Read-only program table (.rodata: Keccak round constants).
      (roundConstsAddr, roundConstsSize)]
    -- Restricted entry state: identical registers, data memory masked down to `allowedRegions`.
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    -- Statement:
    -- 1. Read/write confinement setup: every address outside `allowedRegions` is unmapped (`none`),
    --    so any out-of-footprint load or store would fail Kraken's memory semantics.
    (∀ addr, ¬ InRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    -- 2. Execution under the restricted memory still terminates in finitely many steps and
    --    satisfies the full correctness, framing, and ABI postcondition:
    Eventually (elfStep1 ElfHost.exe)
      (fun finalState ↦
        -- A. Control-flow return (PC reaches entry X30).
        finalState.pc = returnAddrOf confinedState ∧
        -- B. Functional correctness (return value in X0).
        finalState.data.regs.X0 = (if LeanXmss.verifyWithKeccak
          (Native.XmssVerifier.decodePk pkBytes.toList)
          (Native.XmssVerifier.decodeMsg msgBytes.toList)
          (Native.XmssVerifier.decodeSig sigBytes.toList) then 1 else 0) ∧
        -- C. Memory framing (no writes outside the `xmssStackSize` bytes below entry SP).
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottomAddr confinedState xmssStackSize) xmssStackSize) ∧
        -- D. Callee-saved ABI preservation (X19..X29, SP, and mapped memory kept).
        CalleeSavedAndMemKept confinedState finalState.data)
      -- Entry machine state: restricted memory `confinedState`, PC at `xmss_verify`.
      ⟨confinedState, label NativeRustcArm.Xmss.XmssVerify.entryLabel⟩ := by
  dsimp only
  let allowedRegions := [(stackBottomAddr initState xmssStackSize, xmssStackSize),
      (initState.regs.X0.toBitVec, pkSize), (initState.regs.X1.toBitVec, msgSize),
      (initState.regs.X2.toBitVec, sigSize),
      (roundConstsAddr, roundConstsSize)]
  let confinedState : MachineData := { initState with dmem := restrictMemory initState.dmem allowedRegions }
  have hs : StackOk confinedState xmssStackSize :=
    ⟨hStackOk.1, hStackOk.2.1, hStackOk.2.2.restrict (by simp [allowedRegions, stackBelow])⟩
  refine ⟨fun addr hOut => restrictMemory_outside initState.dmem hOut, ?_⟩
  exact verify_correct hpVerify hpLayerRead hpWotsLeaf hpMemcpy hpMemset hpKeccakF hpUpdate
    hpFinalize pkBytes msgBytes sigBytes confinedState hs
    (hRoundConsts.restrict (by simp [allowedRegions]))
    (hPkBuf.restrict (by simp [allowedRegions, pkBytes.length_toList]))
    (hMsgBuf.restrict (by simp [allowedRegions, msgBytes.length_toList]))
    (hSigBuf.restrict (by simp [allowedRegions, sigBytes.length_toList]))

end

end NativeRustcArm.XmssVerifier
