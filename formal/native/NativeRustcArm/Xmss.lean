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

/-!
# The rustc-compiled leanXMSS verifier on AArch64 is correct

`xmss_verify` with `memcpy`, `memset`, `keccak_f`, `Hasher::update`, `Hasher::finalize`,
`LayerSignature::read` and `wots_leaf`, each placed in a section of a multi-section `ElfHost`
(`PlacedIn`): from `xmss_verify`'s entry on any 309 input words from byte 1024, with its ABI stack and loader
round constants in place, the machine returns `LeanXmss.verifyWithKeccak` of the decoded input
in X0 and preserves its callee-saved registers, SP and every byte outside its stack.
`verify_decode` connects the byte model to that Statement specification for every input.
`verify_confined` removes every data-memory byte outside the stated input, stack and loader regions.

The proof: each function's contract at its placement (`memcpy_spec_elf`, `memset_spec_elf`,
`keccakF_spec_elf`, `update_spec_elf`, `finalize_spec_elf`, `layerRead_spec`, `wotsLeaf_spec`,
`xmssVerify_spec`) and the byte model's equality with the statement (`NativeRustc.Xmss.verify_decode`).
-/

namespace NativeRustcArm.XmssVerifier

open NativeRustc NativeRustcArm.Xmss.Placement LeanVM.Protocol.KeccakHash

public section

/-- **The rustc-compiled leanXMSS verifier is correct on AArch64.** -/
theorem verify_correct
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
    (w : Nat → UInt64)
    (m : MachineData) (hstack : StackOk m xmssVerifyStack) (hrc : RcAt m xmssVerifyStack)
    (hin : BytesAt m.dmem (m.regs.X0.toBitVec + BitVec.ofNat 64 1024)
      (Native.Keccak.wordsBytes ((List.range 309).map w)))
    (hinw : NoWrap (m.regs.X0.toBitVec + BitVec.ofNat 64 1024) (8 * 309))
    (hina : Apart (m.regs.X0.toBitVec + BitVec.ofNat 64 1024) (8 * 309)
      (stackBelow m xmssVerifyStack) xmssVerifyStack) :
    Eventually (elfStep1 ElfHost.exe) (fun st ↦ st.pc = retOf m ∧
      st.data.regs.X0 = (if LeanXmss.verifyWithKeccak (Native.XmssVerifier.decode w).1
        (Native.XmssVerifier.decode w).2.1 (Native.XmssVerifier.decode w).2.2 then 1 else 0) ∧
      SameOutside m.dmem st.data.dmem (InRange (stackBelow m xmssVerifyStack) xmssVerifyStack) ∧
      Saved m st.data) ⟨m, label NativeRustcArm.Xmss.XmssVerify.entryLabel⟩ := by
  rw [← NativeRustc.Xmss.verify_decode w]
  have hmemcpy := Mem.Memcpy.memcpy_spec_elf hpMemcpy
  have hmemset := Mem.Memset.memset_spec_elf hpMemset
  have hkf := keccakF_spec_elf hpKeccakF
  have hupdate := Hasher.Update.update_spec_elf hpUpdate hmemcpy hkf
  have hfinalize := Hasher.Finalize.finalize_spec_elf hpFinalize hmemcpy hkf
  have hspec := Xmss.XmssVerify.xmssVerify_spec hpVerify
    (w := w) hmemset hmemcpy hupdate hfinalize
    (WotsLeaf.wotsLeaf_spec hpWotsLeaf hmemcpy hmemset hupdate hfinalize hkf)
    (Xmss.LayerRead.layerRead_spec hpLayerRead hmemcpy)
  have hwords : ∀ i < xmssInputWords, BytesAt m.dmem (xmssInput m + BitVec.ofNat 64 (8 * i))
      (wordBytes (w i)) := by
    intro i hi
    rw [Xmss.XmssVerify.wordsBytes_map] at hin
    exact bytesAt_flatten_piece 309 (fun _ _ => length_wordBytes _) hin i hi
  exact hspec m ⟨hstack, hrc, hwords, hinw, hina⟩


/-- Correctness with every byte outside the contract, ABI and loader regions unmapped.
Kraken gives `nonmem_load` the proposition `False`. -/
theorem verify_confined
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
    (w : Nat → UInt64)
    (m : MachineData) (hstack : StackOk m xmssVerifyStack) (hrc : RcAt m xmssVerifyStack)
    (hin : BytesAt m.dmem (m.regs.X0.toBitVec + BitVec.ofNat 64 1024)
      (Native.Keccak.wordsBytes ((List.range 309).map w)))
    (hinw : NoWrap (m.regs.X0.toBitVec + BitVec.ofNat 64 1024) (8 * 309))
    (hina : Apart (m.regs.X0.toBitVec + BitVec.ofNat 64 1024) (8 * 309)
      (stackBelow m xmssVerifyStack) xmssVerifyStack) :
    let areas := [(stackBelow m xmssVerifyStack, xmssVerifyStack),
      ((m.regs.X0.toBitVec + BitVec.ofNat 64 1024), (Native.Keccak.wordsBytes ((List.range 309).map w)).length), (rcAddr, rcBytes.length)]
    let m' := { m with dmem := restrictMemory m.dmem areas }
    (∀ p, ¬ ReadRegions areas p → m'.dmem.get? p = none) ∧
    Eventually (elfStep1 ElfHost.exe) (fun st ↦ st.pc = retOf m' ∧
      st.data.regs.X0 = (if LeanXmss.verifyWithKeccak (Native.XmssVerifier.decode w).1
        (Native.XmssVerifier.decode w).2.1 (Native.XmssVerifier.decode w).2.2 then 1 else 0) ∧
      SameOutside m'.dmem st.data.dmem (InRange (stackBelow m' xmssVerifyStack) xmssVerifyStack) ∧
      Saved m' st.data) ⟨m', label NativeRustcArm.Xmss.XmssVerify.entryLabel⟩ := by
  dsimp only
  let areas := [(stackBelow m xmssVerifyStack, xmssVerifyStack),
      ((m.regs.X0.toBitVec + BitVec.ofNat 64 1024), (Native.Keccak.wordsBytes ((List.range 309).map w)).length), (rcAddr, rcBytes.length)]
  let m' : MachineData := { m with dmem := restrictMemory m.dmem areas }
  have hs : StackOk m' xmssVerifyStack :=
    ⟨hstack.1, hstack.2.1, hstack.2.2.restrict (by simp [areas, stackBelow])⟩
  have hr : RcAt m' xmssVerifyStack :=
    ⟨hrc.1.restrict (by simp [areas]), hrc.2⟩
  refine ⟨fun p hp => restrictMemory_outside m.dmem hp, ?_⟩
  exact verify_correct hpVerify hpLayerRead hpWotsLeaf hpMemcpy hpMemset hpKeccakF hpUpdate
    hpFinalize w m' hs hr
    (hin.restrict (by simp [areas])) hinw hina

end

end NativeRustcArm.XmssVerifier
