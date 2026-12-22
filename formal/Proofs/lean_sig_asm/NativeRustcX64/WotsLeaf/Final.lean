module

public import NativeRustcX64.WotsLeaf.Leaf
public import NativeRustcX64.WotsLeaf.ChainSpec
public import NativeRustcX64.Callees

/-!
# `wots_leaf` meets its contract (x86-64)

The three regions, composed: the encoding (`EncodeExit`: from the entry to the `None` return or to
`b7` with the codeword), the chains (`ChainsSpec`: `b7` to `b42`) and the leaf (`LeafSpec`:
`b42` to the return). **`wots_leaf_spec_of`**: from the encoding's and the chains' statements,
`wots_leaf` placed anywhere meets `WotsLeafPre`, `WotsLeafPost`.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Keccak LeanVM.Protocol.KeccakHash NativeRustcX64.Sym

public section

section

theorem post_none (r : Run) {m' : MachineData}
    (hw : Sphincs.wotsLeaf r.seed r.key r.msg r.counter r.sig = none)
    (hb : BytesAt m'.dmem r.outPtr [0])
    (hs : SameOutside r.m0.dmem m'.dmem (fun p ↦ InRange r.outPtr 61 p ∨ r.StackArea p))
    (hS : Saved r.m0 m') : WotsLeafPost r.m0 m' := by
  unfold WotsLeafPost
  refine ⟨?_, hs, hS⟩
  rw [show bytesOf r.m0.dmem (reg r.m0 .rsi) 20 = r.seed from rfl,
    show keyOfMem r.m0.dmem (reg r.m0 .rdx) = r.key from rfl,
    show bytesOf r.m0.dmem (reg r.m0 .rcx) 20 = r.msg from rfl,
    show UInt32.ofNat (reg r.m0 .r8).toNat = r.counter from rfl,
    show digestsOfMem r.m0.dmem (reg r.m0 .r9) 40 = r.sig from rfl, hw]
  exact hb

/-- The postcondition from the run's facts, with a leaf. -/
theorem post_some (r : Run) {m' : MachineData} {x leaf : List UInt8}
    (hw : Sphincs.wotsLeaf r.seed r.key r.msg r.counter r.sig = some (x, leaf))
    (hb : BytesAt m'.dmem r.outPtr (1 :: (x ++ leaf)))
    (hs : SameOutside r.m0.dmem m'.dmem (fun p ↦ InRange r.outPtr 61 p ∨ r.StackArea p))
    (hS : Saved r.m0 m') : WotsLeafPost r.m0 m' := by
  unfold WotsLeafPost
  refine ⟨?_, hs, hS⟩
  rw [show bytesOf r.m0.dmem (reg r.m0 .rsi) 20 = r.seed from rfl,
    show keyOfMem r.m0.dmem (reg r.m0 .rdx) = r.key from rfl,
    show bytesOf r.m0.dmem (reg r.m0 .rcx) 20 = r.msg from rfl,
    show UInt32.ofNat (reg r.m0 .r8).toNat = r.counter from rfl,
    show digestsOfMem r.m0.dmem (reg r.m0 .r9) 40 = r.sig from rfl, hw]
  exact hb

end

section
variable [Host]

/-- **The encoding's region**: from the entry, the machine returns `0` when there is no
codeword, or reaches `b7` with the codeword. -/
@[expose] def EncodeExit : Prop :=
  ∀ r : Run, Placed Sphincs.WotsLeaf.code r.k → Callees → r.Pre →
    Eventually (step1 Host.exe) (fun st ↦
      (Sphincs.encode r.seed r.key r.msg r.counter = none ∧ r.Done [0] st) ∨
        ∃ x, Sphincs.encode r.seed r.key r.msg r.counter = some x ∧ x.length = 40 ∧
          st.pc = Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b7Offset) ∧
          r.AtChains x st.data)
      ⟨r.m0, Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b0Offset)⟩

/-- **`wots_leaf` meets its contract**, given the encoding's and the chains' regions. -/
theorem wots_leaf_spec_of (hEnc : EncodeExit) (hCh : ChainsSpec) {k : Nat}
    (hp : Placed Sphincs.WotsLeaf.code k) (hc : Callees) :
    Spec (Kraken.Labels.label! NativeRustcX64.Sphincs.WotsLeaf.entryLabel) WotsLeafPre WotsLeafPost := by
  intro m hpre
  let r : Run := ⟨m, k⟩
  have hpre' : r.Pre := hpre
  rw [hp.label Sphincs.WotsLeaf.entry_at]
  refine Eventually.bind (hEnc r hp hc hpre') fun st h ↦ ?_
  rcases h with ⟨hn, hD⟩ | ⟨x, hx, hlen, hpc, hAC⟩
  · have hw : Sphincs.wotsLeaf r.seed r.key r.msg r.counter r.sig = none := by
      simp [Sphincs.wotsLeaf, hn]
    exact .done _ ⟨hD.1, hD.2.1, post_none r hw hD.2.2.1 hD.2.2.2.1 hD.2.2.2.2⟩
  · refine goto' hpc ?_
    refine Eventually.bind (hCh x r hp hc hpre' st.data hAC) fun st2 ⟨pc2, hE⟩ ↦ ?_
    refine goto' pc2 ?_
    refine Eventually.bind (leaf_spec x r hp hc hpre' hlen st2.data hE) fun st3 hD ↦ ?_
    have hw : Sphincs.wotsLeaf r.seed r.key r.msg r.counter r.sig = some (x, r.leafOf x) := by
      simp [Sphincs.wotsLeaf, hx]
      rfl
    exact .done _ ⟨hD.1, hD.2.1, post_some r hw hD.2.2.1 hD.2.2.2.1 hD.2.2.2.2⟩

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

theorem code_noZmmsDf : Sphincs.WotsLeaf.code.all noZmmsDf = true := by decide +kernel

/-- **`wots_leaf` meets its contract and keeps `zmms` and `df`**, from the placements of the shared
functions: the contract proved in `stripZmmsDfHost h` (no AVX, `cld` or `std` instruction in any of
the code), lifted. -/
theorem wots_leaf_spec_keep [h : Host] (hEnc : ∀ [Host], EncodeExit) (hCh : ∀ [Host], ChainsSpec)
    {k : Nat} (hp : Placed Sphincs.WotsLeaf.code k)
    {kMemcpy : Nat} (hMemcpy : Placed Common.Memcpy.code kMemcpy)
    {kMemset : Nat} (hMemset : Placed Common.Memset.code kMemset)
    {kKeccakF : Nat} (hKeccakF : Placed Common.KeccakF.code kKeccakF)
    {kUpdate : Nat} (hUpdate : Placed Common.Update.code kUpdate)
    {kFinalize : Nat} (hFinalize : Placed Common.Finalize.code kFinalize)
    {kHash : Nat} (hHash : Placed Common.Hash.code kHash) :
    Spec (Kraken.Labels.label! NativeRustcX64.Sphincs.WotsLeaf.entryLabel) WotsLeafPre
      (KeepsZmmsDf WotsLeafPost) := by
  have hL : @instLabelsOfHost (stripZmmsDfHost h) = @instLabelsOfHost h :=
    stripZmmsDfHost_labels h
  have hs := @wots_leaf_spec_of (stripZmmsDfHost h) (@hEnc (stripZmmsDfHost h)) (@hCh (stripZmmsDfHost h)) k (hp.toStripZmmsDf code_noZmmsDf)
    (callees_stripZmmsDf hMemcpy hMemset hKeccakF hUpdate hFinalize hHash)
  rw [hL] at hs
  exact Spec.keepZmmsDf hs

end

end NativeRustcX64.WotsLeafProof
