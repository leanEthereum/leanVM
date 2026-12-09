module

public import NativeRustcArm.Rodata.Names
public import NativeRustcArm.Rodata
public import NativeRustcArm.Code.Sphincs.SphincsVerify.Names

public import NativeRustcArm.SphincsVerify.End
public import NativeRustcArm.SphincsVerify.Rodata
public import NativeRustcArm.SphincsVerify.Digest.Closed
public import NativeRustcArm.SphincsVerify.Layers
public import NativeRustcArm.SphincsVerify.Parse.Spec
public import NativeRustcArm.SphincsVerify.Fors.Spec
public import NativeRustcArm.WotsLeaf.ChainStep
public import NativeRustcArm.WotsLeaf.Done
public import NativeRustcArm.TreeFold.Final
public import NativeRustc.Sphincs.Verify
public import NativeRustcArm.Callees
public import NativeRustcArm.Rodata
public import NativeRustcArm.Code.Sphincs.SphincsVerify.Names
public import Elf.Arm.Restrict

/-!
# The rustc-compiled leanSPHINCS verifier on AArch64 is correct

`NativeRustcArm.Sphincs.code` (`sphincs_verify` with `wots_leaf`, `tree_fold`, `memcpy`, `memset`,
`keccak_f`, `Hasher::update`, `Hasher::finalize`, `keccak256::hash`) as the host's program: from
`sphincs_verify`'s entry on raw byte buffers `pk` (36 bytes at X0), `msg` (36 bytes at X1) and `sig`
(9930 bytes at X2), with its ABI stack, round constants, the framed context `FRAME` and the byte `1`
in place, the machine returns
`verifyFieldsWithKeccak` of the decoded input in X0 and preserves its callee-saved registers, SP
and every byte outside its stack. `verify_decode_bytes` connects the byte model to that Statement
specification for every input. `verify_confined` removes every data-memory byte outside the stated
regions.

`callees`: the callees' contracts for this program; the regions' statements are the regions'
theorems (`NativeRustcArm.SphincsVerify.*`), composed by `run_correct`. The parse, the FORS recovery
and the hash step of `wots_leaf` are hypotheses.
-/

namespace NativeRustcArm.SphincsVerifier

open NativeRustc NativeRustc.Keccak NativeRustcArm.SphincsVerifyProof Native.Keccak

@[expose] public section

/-! ## Statement vocabulary and byte sizes -/

/-- Canonical byte length of a leanSPHINCS public key (`PK.seed || PK.root`). -/
abbrev pkSize : Nat := 36

/-- Canonical byte length of a leanSPHINCS message. -/
abbrev msgSize : Nat := 36

/-- Canonical byte length of a leanSPHINCS signature. -/
abbrev sigSize : Nat := 9930

/-- Byte length of the one-byte constant (`H_msg`'s second hash's domain byte). -/
abbrev oneByteSize : Nat := 1

/-- Byte length of the framed context `FRAME`. -/
abbrev frameCtxSize : Nat := 42

/-- Byte length of the 24 Keccak-f[1600] round constants (192 bytes). -/
abbrev roundConstsSize : Nat := rcTable.length

/-- Total stack bytes below entry SP used by `sphincs_verify` and its callees (30,016 bytes). -/
abbrev sphincsStackSize : Nat := sphincsStack

/-- The bytes rustc's assembly holds at the label of the byte `1`. -/
abbrev oneByteBytes : List UInt8 := tableAt oneLabel Sphincs.rodata

/-- The bytes rustc's assembly holds at the `FRAME` label. -/
abbrev frameCtxBytes : List UInt8 := tableAt frameLabel Sphincs.rodata

/-- The bytes rustc's assembly holds at the round-constants label. -/
abbrev roundConstsBytes : List UInt8 := rcTable

/-- Address of the Keccak round constants table in `.rodata`. -/
abbrev roundConstsAddr [Labels] : BitVec 64 := rcAddr

/-- Address of the byte `1` in `.rodata`. -/
abbrev oneByteAddr [Labels] : BitVec 64 := (label oneLabel).toBitVec

/-- Address of `FRAME` in `.rodata`. -/
abbrev frameCtxAddr [Labels] : BitVec 64 := (label frameLabel).toBitVec

/-- Lowest address of the `stackSize`-byte stack frame below entry SP. -/
abbrev stackBottomAddr (m : MachineData) (stackSize : Nat) : BitVec 64 := stackBelow m stackSize

/-- Caller's 64-bit return PC from entry link register `X30`. -/
abbrev returnAddrOf (m : MachineData) : Int64 := retOf m

/-- AAPCS64 callee-saved registers (`X19` to `X29`) and `SP` are unchanged and mapped memory is preserved. -/
abbrev CalleeSavedAndMemKept (m m' : MachineData) : Prop := Saved m m'

/-- Byte ranges `[a, a + n)` and `[a', a' + n')` are disjoint. -/
abbrev Disjoint (a : BitVec 64) (n : Nat) (a' : BitVec 64) (n' : Nat) : Prop := Apart a n a' n'

/-- Address `addr` lies in at least one `(base, byteLen)` region of `areas`. -/
abbrev InRegions (areas : List (BitVec 64 × Nat)) (addr : BitVec 64) : Prop := ReadRegions areas addr

/-- Non-wrapping read-only byte buffer at `addr`, disjoint from the entry stack span. -/
def ReadOnlyBuf (dmem : DataMem) (addr : BitVec 64) (bytes : List UInt8)
    (initState : MachineData) (stackSpan : Nat) : Prop :=
  BytesAt dmem addr bytes ∧ NoWrap addr bytes.length ∧
    Disjoint addr bytes.length (stackBottomAddr initState sphincsStackSize) stackSpan

end

public section

/-- The generated ELF witnesses (`run/elf_witness.py`) use this. -/
theorem sphincsStackSize_eq : sphincsStackSize = 30016 := rfl
theorem roundConstsSize_eq : roundConstsSize = 192 := by
  show rcTable.length = 192
  rw [rcTable_eq, show rcBytes.length = (Native.Keccak.wordsBytes LeanVM.Parameters.keccakRC).length
    from rfl, Native.Keccak.Proof.length_wordsBytes]
  rfl
theorem oneByteBytes_eq : oneByteBytes = [1] := tableAt_of_dataAt one_data
theorem oneByteBytes_length : oneByteBytes.length = oneByteSize := by
  rw [oneByteBytes_eq]; rfl
theorem frameCtxBytes_eq : frameCtxBytes = NativeRustc.Sphincs.frame := tableAt_of_dataAt frame_data
theorem frameCtxBytes_length : frameCtxBytes.length = frameCtxSize := by
  rw [frameCtxBytes_eq]; decide +kernel

private theorem ReadOnlyBuf.restrict {d : DataMem} {addr : BitVec 64} {bytes : List UInt8}
    {initState : MachineData} {stackSpan : Nat}
    (h : ReadOnlyBuf d addr bytes initState stackSpan)
    {areas : List (BitVec 64 × Nat)} (ha : (addr, bytes.length) ∈ areas) :
    ReadOnlyBuf (restrictMemory d areas) addr bytes { initState with dmem := restrictMemory d areas } stackSpan :=
  ⟨h.1.restrict ha, h.2.1, h.2.2⟩

/-- **The rustc-compiled leanSPHINCS verifier is correct** (AArch64). -/
theorem verify_correct
    -- 1. Loaded program: an AArch64 `Host` containing `sphincs_verify` and its
    --    eight callees (`memcpy`, `memset`, `keccak_f`, `Hasher::update`, `Hasher::finalize`,
    --    `keccak256::hash`, `wots_leaf`, `tree_fold`).
    [NativeRustcArm.Host]
    {kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash kWots kTree : Nat}
    (hpVerify : Placed Sphincs.SphincsVerify.code kVerify)
    (hpMemcpy : Placed Common.Memcpy.code kMemcpy)
    (hpMemset : Placed Common.Memset.code kMemset)
    (hpKeccakF : Placed Common.KeccakF.code kKeccakF)
    (hpUpdate : Placed Common.Update.code kUpdate)
    (hpFinalize : Placed Common.Finalize.code kFinalize)
    (hpHash : Placed Common.Hash.code kHash)
    (hpWots : Placed Sphincs.WotsLeaf.code kWots)
    (hpTree : Placed Sphincs.TreeFold.code kTree)
    -- 2. Canonical byte inputs (36 B pk, 36 B msg, 9930 B sig).
    (pkBytes : Vector UInt8 pkSize)
    (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize)
    -- 3. Initial CPU state and ABI stack (16-byte aligned SP with `sphincsStackSize` bytes below SP;
    --    return address is in link register X30).
    (initState : MachineData)
    (hStackOk : StackOk initState sphincsStackSize)
    -- 4. Read-only program data (.rodata) and caller input buffers (X0, X1, X2),
    --    each present in memory, non-wrapping, and disjoint from the entry stack span.
    (hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes
      initState sphincsStackSize)
    (hOneByte : ReadOnlyBuf initState.dmem oneByteAddr oneByteBytes
      initState sphincsStackSize)
    (hFrame : ReadOnlyBuf initState.dmem frameCtxAddr frameCtxBytes
      initState sphincsStackSize)
    (hPkBuf : ReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList
      initState sphincsStackSize)
    (hMsgBuf : ReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList
      initState sphincsStackSize)
    (hSigBuf : ReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList
      initState sphincsStackSize) :
    -- Statement: starting at `sphincs_verify`'s entry in `initState`, every execution under
    -- `Host.exe` terminates in finitely many steps (`Eventually (step1 Host.exe)`) at a
    -- `finalState` satisfying:
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        -- A. Control-flow return:
        --    PC reaches the caller's link register (X30) from entry.
        finalState.pc = returnAddrOf initState ∧
        -- B. Functional correctness (return value in X0):
        --    X0 is 1 iff the mathematical leanSPHINCS verifier accepts the decoded raw bytes.
        finalState.data.regs.X0 = (if Native.SphincsVerifier.verifyFieldsWithKeccak
          (Native.SphincsVerifier.decodePk pkBytes.toList)
          (Native.SphincsVerifier.decodeMsg msgBytes.toList)
          (Native.SphincsVerifier.decodeSig sigBytes.toList) then 1 else 0) ∧
        -- C. Memory framing (write confinement):
        --    Every byte outside the `sphincsStackSize` bytes below entry SP is unchanged
        --    (including input buffers and .rodata).
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottomAddr initState sphincsStackSize) sphincsStackSize) ∧
        -- D. Callee-saved ABI preservation:
        --    AAPCS64 callee-saved registers (X19 to X29) and SP are unchanged, and no mapped
        --    data-memory byte becomes unmapped.
        CalleeSavedAndMemKept initState finalState.data)
      -- Entry machine state: registers and data memory `initState`, PC at `sphincs_verify`.
      ⟨initState, label NativeRustcArm.Sphincs.SphincsVerify.entryLabel⟩ := by
  have hPkLen : pkBytes.toList.length = pkSize := pkBytes.length_toList
  have hMsgLen : msgBytes.toList.length = msgSize := msgBytes.length_toList
  have hSigLen : sigBytes.toList.length = sigSize := sigBytes.length_toList
  have hrc : RcAt initState sphincsStack := by
    obtain ⟨hb, hw, ha⟩ := hRoundConsts
    exact RcAt.of_table hb hw ha
  obtain ⟨hobb, hobw, hoba⟩ := hOneByte
  replace hobb : BytesAt initState.dmem oneByteAddr [1] := oneByteBytes_eq ▸ hobb
  obtain ⟨hfb, hfw, hfa⟩ := hFrame
  replace hfb : BytesAt initState.dmem frameCtxAddr NativeRustc.Sphincs.frame := frameCtxBytes_eq ▸ hfb
  obtain ⟨hpkb, hpkw, hpka⟩ := hPkBuf
  obtain ⟨hmsgb, hmsgw, hmsga⟩ := hMsgBuf
  obtain ⟨hsigb, hsigw, hsiga⟩ := hSigBuf
  rw [oneByteBytes_length] at hobw hoba
  rw [frameCtxBytes_length] at hfw hfa
  rw [hPkLen] at hpkw hpka
  rw [hMsgLen] at hmsgw hmsga
  rw [hSigLen] at hsigw hsiga
  have hcs := callees hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash
  have hls : LayerCallees :=
    ⟨NativeRustcArm.WotsLeaf.wots_leaf_spec_of_step NativeRustcArm.WotsLeaf.step_spec hpWots hcs,
      NativeRustcArm.TreeFold.tree_fold_spec hpTree hcs⟩
  exact verify_correct_of hpVerify ⟨hcs, hls⟩ Parse.parse_spec
    Digest.digest_spec Fors.fors_spec layers_spec hPkLen hMsgLen hSigLen
    (m := initState)
    ⟨hStackOk, hrc, hfb, hfw, hfa, hobb, hobw, hoba, hpkb, hpkw, hpka, hmsgb, hmsgw, hmsga,
      hsigb, hsigw, hsiga⟩

/-- Correctness with every byte outside the contract, ABI and loader regions unmapped.
Kraken gives `nonmem_load` the proposition `False`. -/
theorem verify_confined
    -- 1. Loaded program: an AArch64 `Host` containing `sphincs_verify` and its
    --    eight callees (`memcpy`, `memset`, `keccak_f`, `Hasher::update`, `Hasher::finalize`,
    --    `keccak256::hash`, `wots_leaf`, `tree_fold`).
    [NativeRustcArm.Host]
    {kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash kWots kTree : Nat}
    (hpVerify : Placed Sphincs.SphincsVerify.code kVerify)
    (hpMemcpy : Placed Common.Memcpy.code kMemcpy)
    (hpMemset : Placed Common.Memset.code kMemset)
    (hpKeccakF : Placed Common.KeccakF.code kKeccakF)
    (hpUpdate : Placed Common.Update.code kUpdate)
    (hpFinalize : Placed Common.Finalize.code kFinalize)
    (hpHash : Placed Common.Hash.code kHash)
    (hpWots : Placed Sphincs.WotsLeaf.code kWots)
    (hpTree : Placed Sphincs.TreeFold.code kTree)
    -- 2. Canonical byte inputs (36 B pk, 36 B msg, 9930 B sig).
    (pkBytes : Vector UInt8 pkSize)
    (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize)
    -- 3. Initial CPU state and ABI stack (16-byte aligned SP with `sphincsStackSize` bytes below SP;
    --    return address is in link register X30).
    (initState : MachineData)
    (hStackOk : StackOk initState sphincsStackSize)
    -- 4. Read-only program data (.rodata) and caller input buffers (X0, X1, X2),
    --    each present in memory, non-wrapping, and disjoint from the entry stack span.
    (hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes
      initState sphincsStackSize)
    (hOneByte : ReadOnlyBuf initState.dmem oneByteAddr oneByteBytes
      initState sphincsStackSize)
    (hFrame : ReadOnlyBuf initState.dmem frameCtxAddr frameCtxBytes
      initState sphincsStackSize)
    (hPkBuf : ReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList
      initState sphincsStackSize)
    (hMsgBuf : ReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList
      initState sphincsStackSize)
    (hSigBuf : ReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList
      initState sphincsStackSize) :
    -- Allowed data-memory footprint of `sphincs_verify` (everything else will be unmapped):
    let allowedRegions := [
      -- Stack frame below entry SP (return address lives in X30, not on the stack).
      (stackBottomAddr initState sphincsStackSize, sphincsStackSize),
      -- Caller input buffers (pk: 36 B, msg: 36 B, sig: 9930 B).
      (initState.regs.X0.toBitVec, pkSize), (initState.regs.X1.toBitVec, msgSize),
      (initState.regs.X2.toBitVec, sigSize),
      -- Read-only program tables (.rodata: Keccak round constants, the byte `1` and `FRAME`).
      (roundConstsAddr, roundConstsSize),
      (oneByteAddr, oneByteSize), (frameCtxAddr, frameCtxSize)]
    -- Restricted entry state: identical registers, data memory masked down to `allowedRegions`.
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    -- Statement:
    -- 1. Read/write confinement setup: every address outside `allowedRegions` is unmapped (`none`),
    --    so any out-of-footprint load or store would fail Kraken's memory semantics.
    (∀ addr, ¬ InRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    -- 2. Execution under the restricted memory still terminates in finitely many steps and
    --    satisfies the full correctness, framing, and ABI postcondition:
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        -- A. Control-flow return (PC reaches entry X30).
        finalState.pc = returnAddrOf confinedState ∧
        -- B. Functional correctness (return value in X0).
        finalState.data.regs.X0 = (if Native.SphincsVerifier.verifyFieldsWithKeccak
          (Native.SphincsVerifier.decodePk pkBytes.toList)
          (Native.SphincsVerifier.decodeMsg msgBytes.toList)
          (Native.SphincsVerifier.decodeSig sigBytes.toList) then 1 else 0) ∧
        -- C. Memory framing (no writes outside the `sphincsStackSize` bytes below entry SP).
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottomAddr confinedState sphincsStackSize) sphincsStackSize) ∧
        -- D. Callee-saved ABI preservation (X19 to X29, SP, and mapped memory kept).
        CalleeSavedAndMemKept confinedState finalState.data)
      -- Entry machine state: restricted memory `confinedState`, PC at `sphincs_verify`.
      ⟨confinedState, label NativeRustcArm.Sphincs.SphincsVerify.entryLabel⟩ := by
  dsimp only
  let allowedRegions := [(stackBottomAddr initState sphincsStackSize, sphincsStackSize),
      (initState.regs.X0.toBitVec, pkSize), (initState.regs.X1.toBitVec, msgSize),
      (initState.regs.X2.toBitVec, sigSize),
      (roundConstsAddr, roundConstsSize),
      (oneByteAddr, oneByteSize), (frameCtxAddr, frameCtxSize)]
  let confinedState : MachineData := { initState with dmem := restrictMemory initState.dmem allowedRegions }
  have hs : StackOk confinedState sphincsStackSize :=
    ⟨hStackOk.1, hStackOk.2.1, hStackOk.2.2.restrict (by simp [allowedRegions, stackBelow])⟩
  refine ⟨fun addr hOut => restrictMemory_outside initState.dmem hOut, ?_⟩
  exact verify_correct hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash hpWots hpTree
    pkBytes msgBytes sigBytes confinedState hs
    (hRoundConsts.restrict (by simp [allowedRegions]))
    (hOneByte.restrict (by simp [allowedRegions, oneByteBytes_length]))
    (hFrame.restrict (by simp [allowedRegions, frameCtxBytes_length]))
    (hPkBuf.restrict (by simp [allowedRegions, pkBytes.length_toList]))
    (hMsgBuf.restrict (by simp [allowedRegions, msgBytes.length_toList]))
    (hSigBuf.restrict (by simp [allowedRegions, sigBytes.length_toList]))

end

end NativeRustcArm.SphincsVerifier
