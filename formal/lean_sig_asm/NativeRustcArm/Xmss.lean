module

public import NativeRustcArm.Rodata
public import NativeRustcArm.Code.Xmss.XmssVerify.Names

public import NativeRustcArm.XmssVerify.End
public import NativeRustcArm.XmssVerify.Parse.Spec
public import NativeRustcArm.XmssVerify.Digest.Spec
public import NativeRustcArm.XmssVerify.Codeword.Spec
public import NativeRustcArm.XmssVerify.Chains.Spec
public import NativeRustcArm.XmssVerify.Leaf.Spec
public import NativeRustcArm.XmssVerify.Fold.Spec
public import Native.Xmss.Fields
public import NativeRustcArm.Mem.Memcpy
public import NativeRustcArm.Mem.Memset
public import NativeRustcArm.KeccakF.Spec
public import NativeRustcArm.Hasher.Update
public import NativeRustcArm.Hasher.Finalize
public import NativeRustcArm.Hasher.Hash
public import Elf.Arm.Restrict

/-!
# The rustc-compiled leanXMSS verifier on AArch64 is correct

`NativeRustcArm.Xmss.code` (`xmss_verify` with `memcpy`, `memset`, `keccak_f`, `Hasher::update`,
`Hasher::finalize`, `keccak256::hash`) as the host's program: from `xmss_verify`'s entry on raw byte
buffers `pk` (36 bytes at X0), `msg` (36 bytes at X1) and `sig` (1894 bytes at X2), with its ABI stack and
round constants in place and a return address in X30 other than the entry, the machine returns
`LeanXmss.verifyWithKeccak` of the bytes in X0 and preserves its callee-saved registers, SP and
every byte outside its stack (`verify_correct`). `verify_confined` removes every data-memory byte
outside the stated regions.

`callees`: the callees' contracts for this program; the regions' statements are the regions'
theorems (`NativeRustcArm.XmssVerify.*`), composed by `verify_correct_of`.
-/

namespace NativeRustcArm.XmssVerifier

open NativeRustc NativeRustc.Keccak NativeRustcArm.XmssVerifyProof Native.Keccak

@[expose] public section

/-! ## Statement vocabulary and byte sizes -/

/-- Byte length of a leanXMSS public key (the root, then `P`). -/
abbrev pkSize : Nat := 36

/-- Byte length of a leanXMSS message. -/
abbrev msgSize : Nat := 36

/-- Byte length of a leanXMSS signature. -/
abbrev sigSize : Nat := 1894

/-- Byte length of the 24 Keccak-f[1600] round constants (192 bytes). -/
abbrev roundConstsSize : Nat := rcTable.length

/-- Total stack bytes below entry SP used by `xmss_verify` and its callees. -/
abbrev xmssStackSize : Nat := xmssStack

/-- The bytes rustc's assembly holds at the round-constants label. -/
abbrev roundConstsBytes : List UInt8 := rcTable

/-- Address of the Keccak round constants table in `.rodata`. -/
abbrev roundConstsAddr [Labels] : BitVec 64 := rcAddr

/-- The bytes rustc's assembly holds at the framed context's label (`framedContext_data`):
leanXMSS's `FRAME`, which the digest's input copies. -/
abbrev framedContextBytes : List UInt8 := NativeRustc.Xmss.frame

/-- Byte length of the framed context (28 bytes). -/
abbrev framedContextSize : Nat := 28

/-- Address of the framed context in `.rodata`. -/
abbrev framedContextAddr' [Labels] : BitVec 64 := framedContextAddr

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
    Disjoint addr bytes.length (stackBottomAddr initState xmssStackSize) stackSpan

end

public section

/-- The generated ELF witnesses (`run/elf_witness.py`) use this. -/
theorem xmssStackSize_eq : xmssStackSize = 5776 := rfl
theorem length_framedContextBytes : framedContextBytes.length = framedContextSize := rfl
theorem roundConstsSize_eq : roundConstsSize = 192 := by
  show rcTable.length = 192
  rw [rcTable_eq, show rcBytes.length = (Native.Keccak.wordsBytes LeanVM.Parameters.keccakRC).length
    from rfl, Native.Keccak.Proof.length_wordsBytes]
  rfl
private theorem ReadOnlyBuf.restrict {d : DataMem} {addr : BitVec 64} {bytes : List UInt8}
    {initState : MachineData} {stackSpan : Nat}
    (h : ReadOnlyBuf d addr bytes initState stackSpan)
    {areas : List (BitVec 64 × Nat)} (ha : (addr, bytes.length) ∈ areas) :
    ReadOnlyBuf (restrictMemory d areas) addr bytes { initState with dmem := restrictMemory d areas } stackSpan :=
  ⟨h.1.restrict ha, h.2.1, h.2.2⟩

/-- **The rustc-compiled leanXMSS verifier is correct** (AArch64). -/
theorem verify_correct
    -- 1. Loaded program: an AArch64 `Host` containing `xmss_verify` and its
    --    six callees (`memcpy`, `memset`, `keccak_f`, `Hasher::update`, `Hasher::finalize`,
    --    `keccak256::hash`).
    [NativeRustcArm.Host]
    {kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash : Nat}
    (hpVerify : Placed Xmss.XmssVerify.code kVerify)
    (hpMemcpy : Placed Common.Memcpy.code kMemcpy)
    (hpMemset : Placed Common.Memset.code kMemset)
    (hpKeccakF : Placed Common.KeccakF.code kKeccakF)
    (hpUpdate : Placed Common.Update.code kUpdate)
    (hpFinalize : Placed Common.Finalize.code kFinalize)
    (hpHash : Placed Common.Hash.code kHash)
    -- 2. Byte inputs (36 B pk, 36 B msg, 1894 B sig).
    (pkBytes : Vector UInt8 pkSize)
    (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize)
    -- 3. Initial CPU state and ABI stack (16-byte aligned SP with `xmssStackSize` bytes below SP;
    --    return address is in link register X30).
    (initState : MachineData)
    -- The return address in X30 is not the entry: `retOf initState = entry` would make the
    -- entry state itself a return.
    (_hRet : retOf initState ≠ label NativeRustcArm.Xmss.XmssVerify.entryLabel)
    (hStackOk : StackOk initState xmssStackSize)
    -- 4. Read-only program data (.rodata) and caller input buffers (X0, X1, X2),
    --    each present in memory, non-wrapping, and disjoint from the entry stack span.
    (hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes
      initState xmssStackSize)
    (hFramedContext : ReadOnlyBuf initState.dmem framedContextAddr' framedContextBytes
      initState xmssStackSize)
    (hPkBuf : ReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList
      initState xmssStackSize)
    (hMsgBuf : ReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList
      initState xmssStackSize)
    (hSigBuf : ReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList
      initState xmssStackSize) :
    -- Statement: starting at `xmss_verify`'s entry in `initState`, every execution under
    -- `Host.exe` terminates in finitely many steps (`Eventually (step1 Host.exe)`) at a
    -- `finalState` satisfying:
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        -- A. Control-flow return:
        --    PC reaches the caller's link register (X30) from entry.
        finalState.pc = returnAddrOf initState ∧
        -- B. Functional correctness (return value in X0):
        --    X0 is 1 iff the leanXMSS verifier accepts the bytes.
        finalState.data.regs.X0 =
          (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        -- C. Memory framing (write confinement):
        --    Every byte outside the `xmssStackSize` bytes below entry SP is unchanged
        --    (including input buffers and .rodata).
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottomAddr initState xmssStackSize) xmssStackSize) ∧
        -- D. Callee-saved ABI preservation:
        --    AAPCS64 callee-saved registers (X19 to X29) and SP are unchanged, and no mapped
        --    data-memory byte becomes unmapped.
        CalleeSavedAndMemKept initState finalState.data)
      -- Entry machine state: registers and data memory `initState`, PC at `xmss_verify`.
      ⟨initState, label NativeRustcArm.Xmss.XmssVerify.entryLabel⟩ := by
  have hPkLen : pkBytes.toList.length = pkSize := pkBytes.length_toList
  have hMsgLen : msgBytes.toList.length = msgSize := msgBytes.length_toList
  have hSigLen : sigBytes.toList.length = sigSize := sigBytes.length_toList
  rw [Native.XmssVerifier.verifyWithKeccak_mk]
  have hrc : RcAt initState xmssStack := by
    obtain ⟨hb, hw, ha⟩ := hRoundConsts
    exact RcAt.of_table hb hw ha
  obtain ⟨hpkb, hpkw, hpka⟩ := hPkBuf
  obtain ⟨hmsgb, hmsgw, hmsga⟩ := hMsgBuf
  obtain ⟨hsigb, hsigw, hsiga⟩ := hSigBuf
  obtain ⟨hfcb, hfcw, hfca⟩ := hFramedContext
  rw [hPkLen] at hpkw hpka
  rw [hMsgLen] at hmsgw hmsga
  rw [hSigLen] at hsigw hsiga
  exact verify_correct_of hpVerify (callees hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash)
    parse_spec digest_spec codeword_spec chains_spec leaf_spec fold_spec hPkLen hMsgLen hSigLen
    ⟨hStackOk, hrc, hpkb, hpkw, hpka, hmsgb, hmsgw, hmsga, hsigb, hsigw, hsiga, hfcb, hfcw, hfca⟩

/-- Correctness with every byte outside the contract, ABI and loader regions unmapped.
Kraken gives `nonmem_load` the proposition `False`. -/
theorem verify_confined
    -- 1. Loaded program: an AArch64 `Host` containing `xmss_verify` and its
    --    six callees (`memcpy`, `memset`, `keccak_f`, `Hasher::update`, `Hasher::finalize`,
    --    `keccak256::hash`).
    [NativeRustcArm.Host]
    {kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash : Nat}
    (hpVerify : Placed Xmss.XmssVerify.code kVerify)
    (hpMemcpy : Placed Common.Memcpy.code kMemcpy)
    (hpMemset : Placed Common.Memset.code kMemset)
    (hpKeccakF : Placed Common.KeccakF.code kKeccakF)
    (hpUpdate : Placed Common.Update.code kUpdate)
    (hpFinalize : Placed Common.Finalize.code kFinalize)
    (hpHash : Placed Common.Hash.code kHash)
    -- 2. Byte inputs (36 B pk, 36 B msg, 1894 B sig).
    (pkBytes : Vector UInt8 pkSize)
    (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize)
    -- 3. Initial CPU state and ABI stack (16-byte aligned SP with `xmssStackSize` bytes below SP;
    --    return address is in link register X30).
    (initState : MachineData)
    -- The return address in X30 is not the entry: `retOf initState = entry` would make the
    -- entry state itself a return.
    (_hRet : retOf initState ≠ label NativeRustcArm.Xmss.XmssVerify.entryLabel)
    (hStackOk : StackOk initState xmssStackSize)
    -- 4. Read-only program data (.rodata) and caller input buffers (X0, X1, X2),
    --    each present in memory, non-wrapping, and disjoint from the entry stack span.
    (hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes
      initState xmssStackSize)
    (hFramedContext : ReadOnlyBuf initState.dmem framedContextAddr' framedContextBytes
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
      -- Caller input buffers (pk: 36 B, msg: 36 B, sig: 1894 B).
      (initState.regs.X0.toBitVec, pkSize), (initState.regs.X1.toBitVec, msgSize),
      (initState.regs.X2.toBitVec, sigSize),
      -- Read-only program tables (.rodata: the Keccak round constants, the framed context).
      (roundConstsAddr, roundConstsSize), (framedContextAddr', framedContextSize)]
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
        finalState.data.regs.X0 =
          (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        -- C. Memory framing (no writes outside the `xmssStackSize` bytes below entry SP).
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottomAddr confinedState xmssStackSize) xmssStackSize) ∧
        -- D. Callee-saved ABI preservation (X19 to X29, SP, and mapped memory kept).
        CalleeSavedAndMemKept confinedState finalState.data)
      -- Entry machine state: restricted memory `confinedState`, PC at `xmss_verify`.
      ⟨confinedState, label NativeRustcArm.Xmss.XmssVerify.entryLabel⟩ := by
  dsimp only
  let allowedRegions := [(stackBottomAddr initState xmssStackSize, xmssStackSize),
      (initState.regs.X0.toBitVec, pkSize), (initState.regs.X1.toBitVec, msgSize),
      (initState.regs.X2.toBitVec, sigSize),
      (roundConstsAddr, roundConstsSize), (framedContextAddr', framedContextSize)]
  let confinedState : MachineData := { initState with dmem := restrictMemory initState.dmem allowedRegions }
  have hs : StackOk confinedState xmssStackSize :=
    ⟨hStackOk.1, hStackOk.2.1, hStackOk.2.2.restrict (by simp [allowedRegions, stackBelow])⟩
  refine ⟨fun addr hOut => restrictMemory_outside initState.dmem hOut, ?_⟩
  exact verify_correct hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash
    pkBytes msgBytes sigBytes confinedState _hRet hs
    (hRoundConsts.restrict (by simp [allowedRegions]))
    (hFramedContext.restrict (by simp [allowedRegions, length_framedContextBytes]))
    (hPkBuf.restrict (by simp [allowedRegions, pkBytes.length_toList]))
    (hMsgBuf.restrict (by simp [allowedRegions, msgBytes.length_toList]))
    (hSigBuf.restrict (by simp [allowedRegions, sigBytes.length_toList]))

end

end NativeRustcArm.XmssVerifier
