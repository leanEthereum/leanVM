module

public import NativeRustcX64.Code.Xmss.XmssVerify.Names

public import NativeRustcX64.XmssVerify
public import NativeRustcX64.XmssVerify.Placed
public import NativeRustcX64.LayerRead
public import NativeRustcX64.WotsLeaf
public import NativeRustcX64.Mem.Memcpy
public import NativeRustcX64.Mem.Memset
public import NativeRustcX64.KeccakF.Spec
public import NativeRustcX64.Hasher.Update
public import NativeRustcX64.Hasher.Finalize
public import NativeRustc.Xmss.Verify
public import NativeRustcX64.Restrict

/-!
# The rustc-compiled leanXMSS verifier on x86-64 is correct

`xmss_verify` with `memcpy`, `memset`, `keccak_f`, `Hasher::update`, `Hasher::finalize`,
`LayerSignature::read` and `wots_leaf`, each placed in a section of a multi-section `ElfHost`
(`PlacedIn`): from `xmss_verify`'s entry on any 309 input words from byte 1024, with its ABI
stack, round constants and loader-provided GOT slots in place, the machine returns `LeanXmss.verifyWithKeccak` of the
decoded input in RAX, RSP 8 above, preserving its callee-saved registers and every byte outside
its stack. `verify_decode` connects the byte model to that Statement specification for every input.
`verify_confined` removes every data-memory byte outside the stated regions.

The proof: each function's contract at its placement (`memcpy_spec_elf`, `memset_spec_elf`,
`keccakF_spec_elf`, `update_spec_elf`, `finalize_spec_elf`, `layerRead_spec`, `wotsLeaf_spec`,
`xmssVerify_spec`) and the byte model's equality with the statement (`NativeRustc.Xmss.verify_decode`).
-/

namespace NativeRustcX64.XmssVerifier

open NativeRustc NativeRustcX64.Xmss.Placement LeanVM.Protocol.KeccakHash

public section

private theorem wordBytes_getElem_eq_byteOf (x : BitVec 64) {i : Nat} (hi : i < 8) :
    (wordBytes (UInt64.ofBitVec x))[i]'(by simp [wordBytes, hi]) = Sym.byteOf x i := by
  rw [Sym.byteOf_mod]
  simp only [wordBytes, List.getElem_map, List.getElem_range]
  apply UInt8.toNat_inj.mp
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofBitVec,
    UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  have hmod : (8 * i) % 64 = 8 * i := Nat.mod_eq_of_lt (by omega)
  simp [hmod]

private theorem retOf_of_bytesAt_retAddr {m : MachineData} {retAddr : Int64}
    (hRet : BytesAt m.dmem (rspOf m) (wordBytes (UInt64.ofBitVec retAddr.toBitVec))) :
    retOf m = retAddr := by
  have hload : Mem.loadInt m.dmem (rspOf m) 8 = some (retAddr.toBitVec.toNat : Int) := by
    have h1 := Sym.loadInt_of_get? m.dmem (rspOf m) 8 (fun i => Sym.byteOf retAddr.toBitVec i) (by
      intro i hi
      have hb := hRet i (by simp [wordBytes, hi])
      rwa [wordBytes_getElem_eq_byteOf retAddr.toBitVec hi] at hb)
    have h2 := Sym.ofBytes_byteOf retAddr.toBitVec 0 8
    simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt retAddr.toBitVec.isLt] at h2
    rw [h1, h2]
  rw [retOf_of_loadInt hload, Int64.ofBitVec_toBitVec]

/-- **The rustc-compiled leanXMSS verifier is correct on x86-64.**
`hret` names the return address at the entry's RSP. `hgot` supplies the actual eight-byte
`memcpy` and `memset` pointers in data memory, with nonwrapping, mutually disjoint slots apart
from the stack including its return address. -/
theorem verify_correct
    [ElfHost]
    {secVerify kVerify : Nat} (hVerify : PlacedIn Xmss.XmssVerify.code secVerify kVerify)
    {secLayerRead kLayerRead : Nat}
    (hLayerRead : PlacedIn Xmss.LayerRead.code secLayerRead kLayerRead)
    {secWotsLeaf kWotsLeaf : Nat} (hWotsLeaf : PlacedIn Xmss.WotsLeaf.code secWotsLeaf kWotsLeaf)
    {secMemcpy kMemcpy : Nat} (hMemcpy : PlacedIn Common.Memcpy.code secMemcpy kMemcpy)
    {secMemset kMemset : Nat} (hMemset : PlacedIn Common.Memset.code secMemset kMemset)
    {secKeccakF kKeccakF : Nat} (hKeccakF : PlacedIn Common.KeccakF.code secKeccakF kKeccakF)
    {secUpdate kUpdate : Nat} (hUpdate : PlacedIn Common.Update.code secUpdate kUpdate)
    {secFinalize kFinalize : Nat} (hFinalize : PlacedIn Common.Finalize.code secFinalize kFinalize)
    (w : Nat → UInt64)
    (m : MachineData) (retAddr : Int64) (hstack : StackOk m xmssVerifyStack)
    (hret : BytesAt m.dmem (rspOf m) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (hrc : RcAt m xmssVerifyStack)
    (hin : BytesAt m.dmem (reg m .rdi + BitVec.ofNat 64 1024)
      (Native.Keccak.wordsBytes ((List.range 309).map w)))
    (hinw : NoWrap (reg m .rdi + BitVec.ofNat 64 1024) (8 * 309))
    (hina : Apart (reg m .rdi + BitVec.ofNat 64 1024) (8 * 309)
      (stackBelow m xmssVerifyStack) (xmssVerifyStack + 8))
    (hgot : GotAt m xmssVerifyStack [] ["memcpy", "memset"]) :
    Eventually (elfStep1 ElfHost.exe) (fun st ↦ st.pc = retAddr ∧
      rspOf st.data = rspOf m + 8#64 ∧
      reg st.data .rax = (if LeanXmss.verifyWithKeccak (Native.XmssVerifier.decode w).1
        (Native.XmssVerifier.decode w).2.1 (Native.XmssVerifier.decode w).2.2 then 1 else 0) ∧
      SameOutside m.dmem st.data.dmem (InRange (stackBelow m xmssVerifyStack) xmssVerifyStack) ∧
      Saved m st.data) ⟨m, label NativeRustcX64.Xmss.XmssVerify.entryLabel⟩ := by
  have hRet : retOf m = retAddr := retOf_of_bytesAt_retAddr hret
  rw [← hRet, ← NativeRustc.Xmss.verify_decode w]
  have hmemcpy := Mem.Memcpy.memcpy_spec_elf hMemcpy
  have hmemset := Mem.Memset.memset_spec_elf hMemset
  have hkf := keccakF_spec_elf hKeccakF
  have hupdate : ElfSpec (label NativeRustcX64.Common.Update.entryLabel) UpdatePre UpdatePost :=
    fun m hpre => Hasher.Update.update_spec_elf hUpdate hmemcpy hkf m hpre.toUpdatePreElf
  have hfinalize := Hasher.Finalize.finalize_spec_elf hFinalize hmemcpy hmemset hkf
  have hspec := Xmss.XmssVerify.xmssVerify_spec hVerify
    (w := w) hmemset hmemcpy hupdate hfinalize
    (wotsLeaf_spec hWotsLeaf ⟨hmemcpy, hmemset, hupdate, hfinalize, hkf⟩)
    (Xmss.LayerRead.layerRead_spec hLayerRead hmemcpy)
  exact hspec m ⟨hstack, hrc, Xmss.XmssVerify.words_at _ 309 hin, hinw, hina, hgot⟩


/-- Correctness with every byte outside the contract, ABI and loader regions unmapped.
Kraken gives `nonmem_load` the proposition `False`. -/
theorem verify_confined
    [ElfHost]
    {secVerify kVerify : Nat} (hVerify : PlacedIn Xmss.XmssVerify.code secVerify kVerify)
    {secLayerRead kLayerRead : Nat}
    (hLayerRead : PlacedIn Xmss.LayerRead.code secLayerRead kLayerRead)
    {secWotsLeaf kWotsLeaf : Nat} (hWotsLeaf : PlacedIn Xmss.WotsLeaf.code secWotsLeaf kWotsLeaf)
    {secMemcpy kMemcpy : Nat} (hMemcpy : PlacedIn Common.Memcpy.code secMemcpy kMemcpy)
    {secMemset kMemset : Nat} (hMemset : PlacedIn Common.Memset.code secMemset kMemset)
    {secKeccakF kKeccakF : Nat} (hKeccakF : PlacedIn Common.KeccakF.code secKeccakF kKeccakF)
    {secUpdate kUpdate : Nat} (hUpdate : PlacedIn Common.Update.code secUpdate kUpdate)
    {secFinalize kFinalize : Nat} (hFinalize : PlacedIn Common.Finalize.code secFinalize kFinalize)
    (w : Nat → UInt64)
    (m : MachineData) (retAddr : Int64) (hstack : StackOk m xmssVerifyStack)
    (hret : BytesAt m.dmem (rspOf m) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (hrc : RcAt m xmssVerifyStack)
    (hin : BytesAt m.dmem (reg m .rdi + BitVec.ofNat 64 1024)
      (Native.Keccak.wordsBytes ((List.range 309).map w)))
    (hinw : NoWrap (reg m .rdi + BitVec.ofNat 64 1024) (8 * 309))
    (hina : Apart (reg m .rdi + BitVec.ofNat 64 1024) (8 * 309)
      (stackBelow m xmssVerifyStack) (xmssVerifyStack + 8))
    (hgot : GotAt m xmssVerifyStack [] ["memcpy", "memset"]) :
    let areas := [(stackBelow m xmssVerifyStack, xmssVerifyStack + 8),
      ((reg m .rdi + BitVec.ofNat 64 1024), (Native.Keccak.wordsBytes ((List.range 309).map w)).length), (rcAddr, rcBytes.length), (gotAddr "memcpy", 8), (gotAddr "memset", 8)]
    let m' := { m with dmem := restrictMemory m.dmem areas }
    (∀ p, ¬ ReadRegions areas p → m'.dmem.get? p = none) ∧
    Eventually (elfStep1 ElfHost.exe) (fun st ↦ st.pc = retAddr ∧
      rspOf st.data = rspOf m' + 8#64 ∧
      reg st.data .rax = (if LeanXmss.verifyWithKeccak (Native.XmssVerifier.decode w).1
        (Native.XmssVerifier.decode w).2.1 (Native.XmssVerifier.decode w).2.2 then 1 else 0) ∧
      SameOutside m'.dmem st.data.dmem (InRange (stackBelow m' xmssVerifyStack) xmssVerifyStack) ∧
      Saved m' st.data) ⟨m', label NativeRustcX64.Xmss.XmssVerify.entryLabel⟩ := by
  dsimp only
  let areas := [(stackBelow m xmssVerifyStack, xmssVerifyStack + 8),
      ((reg m .rdi + BitVec.ofNat 64 1024), (Native.Keccak.wordsBytes ((List.range 309).map w)).length), (rcAddr, rcBytes.length), (gotAddr "memcpy", 8), (gotAddr "memset", 8)]
  let m' : MachineData := { m with dmem := restrictMemory m.dmem areas }
  have hs : StackOk m' xmssVerifyStack :=
    ⟨hstack.1, hstack.2.1, hstack.2.2.restrict (by simp [areas, stackBelow, rspOf])⟩
  have hr : RcAt m' xmssVerifyStack :=
    ⟨hrc.1.restrict (by simp [areas]), hrc.2⟩
  have hret' : BytesAt m'.dmem (rspOf m') (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) := by
    intro i hi
    have hi8 : i < 8 := by simpa [wordBytes] using hi
    have haddr : rspOf m + BitVec.ofNat 64 i =
        stackBelow m xmssVerifyStack + BitVec.ofNat 64 (xmssVerifyStack + i) := by
      simp only [stackBelow]
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    show (restrictMemory m.dmem areas).get? (rspOf m + BitVec.ofNat 64 i) = _
    rw [haddr, restrictMemory_inside m.dmem (n := xmssVerifyStack + 8)
      (by simp [areas]) (by omega), ← haddr]
    exact hret i hi
  refine ⟨fun p hp => restrictMemory_outside m.dmem hp, ?_⟩
  exact verify_correct hVerify hLayerRead hWotsLeaf hMemcpy hMemset hKeccakF hUpdate hFinalize
    w m' retAddr hs hret' hr
    (hin.restrict (by simp [areas])) hinw hina (by
      refine ⟨?_, hgot.2⟩
      intro l hl
      obtain ⟨hb, hn, hs, ha⟩ := hgot.1 l hl
      refine ⟨hb.restrict ?_, hn, hs, ha⟩
      simp only [Int.toBytes_length]
      simp at hl
      rcases hl with rfl | rfl <;> simp [areas])

end

end NativeRustcX64.XmssVerifier
