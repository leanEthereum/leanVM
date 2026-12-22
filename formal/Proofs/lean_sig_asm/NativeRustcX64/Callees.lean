module

public import NativeRustcX64.Mem.Memcpy
public import NativeRustcX64.Mem.Memset
public import NativeRustcX64.KeccakF.Spec
public import NativeRustcX64.Hasher.Update
public import NativeRustcX64.Hasher.Finalize
public import NativeRustcX64.Hasher.Hash
public import Elf.X64.Frame

/-!
# The shared functions' contracts in one place

`Callees`: the contracts of `memcpy`, `memset`, `Hasher::update`, `Hasher::finalize`, `keccak_f`
and `keccak256::hash`, each at its entry. `callees`: the six functions meet them wherever they are
placed, from their `Placed` facts alone; it supplies the contracts that `update_spec`,
`finalize_spec` and `hash_spec` take as hypotheses. `Common.<Fn>.code_noZmmsDf`: no shared function writes the vector registers or the
direction flag, which `Eventually.lift_stripZmmsDf` (`Elf.X64.Frame`) reads.

`callees_stripZmmsDf`: the same contracts in `stripZmmsDfHost h`, from the `Placed` facts in `h`, for
a caller that proves its own run there and lifts it with `Eventually.lift_stripZmmsDf`.
`callees_keepZmmsDf`: the contracts in `h` with `zmms` and `df` unchanged at the return
(`CalleesKeepZmmsDf`), through `Spec.keepZmmsDf`.
-/

namespace NativeRustcX64

@[expose] public section

/-- **The shared functions' contracts**, each at its entry. -/
def Callees [Host] : Prop :=
  Spec (Kraken.label! NativeRustcX64.Common.Memcpy.entryLabel) MemcpyPre MemcpyPost ∧
    Spec (Kraken.label! NativeRustcX64.Common.Memset.entryLabel) MemsetPre MemsetPost ∧
    Spec (Kraken.label! NativeRustcX64.Common.Update.entryLabel) UpdatePre UpdatePost ∧
    Spec (Kraken.label! NativeRustcX64.Common.Finalize.entryLabel) FinalizePre FinalizePost ∧
    Spec (Kraken.label! NativeRustcX64.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost ∧
    Spec (Kraken.label! NativeRustcX64.Common.Hash.entryLabel) HashPre HashPost

/-- `Q`, and the vector registers (`zmms`) and the direction flag (`df`) unchanged. -/
def KeepsZmmsDf (Q : MachineData → MachineData → Prop) (m m' : MachineData) : Prop :=
  Q m m' ∧ m'.zmms = m.zmms ∧ m'.df = m.df

/-- **The shared functions' contracts, keeping `zmms` and `df`**, each at its entry. -/
def CalleesKeepZmmsDf [Host] : Prop :=
  Spec (Kraken.label! NativeRustcX64.Common.Memcpy.entryLabel) MemcpyPre (KeepsZmmsDf MemcpyPost) ∧
    Spec (Kraken.label! NativeRustcX64.Common.Memset.entryLabel) MemsetPre (KeepsZmmsDf MemsetPost) ∧
    Spec (Kraken.label! NativeRustcX64.Common.Update.entryLabel) UpdatePre (KeepsZmmsDf UpdatePost) ∧
    Spec (Kraken.label! NativeRustcX64.Common.Finalize.entryLabel) FinalizePre
      (KeepsZmmsDf FinalizePost) ∧
    Spec (Kraken.label! NativeRustcX64.Common.KeccakF.entryLabel) KeccakFPre (KeepsZmmsDf KeccakFPost) ∧
    Spec (Kraken.label! NativeRustcX64.Common.Hash.entryLabel) HashPre (KeepsZmmsDf HashPost)

end

public section

/-- **The shared functions meet their contracts** wherever they are placed. -/
theorem callees [Host]
    {kMemcpy : Nat} (hMemcpy : Placed Common.Memcpy.code kMemcpy)
    {kMemset : Nat} (hMemset : Placed Common.Memset.code kMemset)
    {kKeccakF : Nat} (hKeccakF : Placed Common.KeccakF.code kKeccakF)
    {kUpdate : Nat} (hUpdate : Placed Common.Update.code kUpdate)
    {kFinalize : Nat} (hFinalize : Placed Common.Finalize.code kFinalize)
    {kHash : Nat} (hHash : Placed Common.Hash.code kHash) :
    Callees :=
  have hmemcpy := Mem.Memcpy.memcpy_spec hMemcpy
  have hmemset := Mem.Memset.memset_spec hMemset
  have hkf := keccakF_spec hKeccakF
  ⟨hmemcpy, hmemset, Hasher.Update.update_spec hUpdate hmemcpy hkf,
    Hasher.Finalize.finalize_spec hFinalize hmemcpy hmemset hkf, hkf,
    Hasher.Hash.hash_spec hHash hmemcpy hmemset hkf⟩

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

theorem Common.Memcpy.code_noZmmsDf : Common.Memcpy.code.all noZmmsDf = true := by decide +kernel

theorem Common.Memset.code_noZmmsDf : Common.Memset.code.all noZmmsDf = true := by decide +kernel

theorem Common.KeccakF.code_noZmmsDf : Common.KeccakF.code.all noZmmsDf = true := by decide +kernel

theorem Common.Update.code_noZmmsDf : Common.Update.code.all noZmmsDf = true := by decide +kernel

theorem Common.Finalize.code_noZmmsDf : Common.Finalize.code.all noZmmsDf = true := by decide +kernel

theorem Common.Hash.code_noZmmsDf : Common.Hash.code.all noZmmsDf = true := by decide +kernel

/-- **A contract proved without AVX, `cld` and `std` keeps `zmms` and `df`**: a contract that
holds in `stripZmmsDfHost h` holds in `h`, with the vector registers and the direction flag
unchanged at the return. -/
theorem Spec.keepZmmsDf [h : Host] {entry : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (hs : @Spec (stripZmmsDfHost h) entry P Q) :
    Spec entry P (KeepsZmmsDf Q) := fun m hp =>
  NativeRustcX64.Eventually.mono (Eventually.lift_stripZmmsDf (hs m hp)) fun _ ⟨⟨hpc, hrsp, hq⟩, hz, hd⟩ =>
    ⟨hpc, hrsp, hq, hz, hd⟩

/-- **The shared functions meet their contracts in `stripZmmsDfHost h`**, from their `Placed`
facts in `h`: none of them holds an AVX, `cld` or `std` instruction (`code_noZmmsDf`). -/
theorem callees_stripZmmsDf [h : Host]
    {kMemcpy : Nat} (hMemcpy : Placed Common.Memcpy.code kMemcpy)
    {kMemset : Nat} (hMemset : Placed Common.Memset.code kMemset)
    {kKeccakF : Nat} (hKeccakF : Placed Common.KeccakF.code kKeccakF)
    {kUpdate : Nat} (hUpdate : Placed Common.Update.code kUpdate)
    {kFinalize : Nat} (hFinalize : Placed Common.Finalize.code kFinalize)
    {kHash : Nat} (hHash : Placed Common.Hash.code kHash) :
    @Callees (stripZmmsDfHost h) :=
  @callees (stripZmmsDfHost h) _ (hMemcpy.toStripZmmsDf Common.Memcpy.code_noZmmsDf)
    _ (hMemset.toStripZmmsDf Common.Memset.code_noZmmsDf)
    _ (hKeccakF.toStripZmmsDf Common.KeccakF.code_noZmmsDf)
    _ (hUpdate.toStripZmmsDf Common.Update.code_noZmmsDf)
    _ (hFinalize.toStripZmmsDf Common.Finalize.code_noZmmsDf)
    _ (hHash.toStripZmmsDf Common.Hash.code_noZmmsDf)

/-- **The shared functions meet their contracts and keep `zmms` and `df`** wherever they are
placed. -/
theorem callees_keepZmmsDf [h : Host]
    {kMemcpy : Nat} (hMemcpy : Placed Common.Memcpy.code kMemcpy)
    {kMemset : Nat} (hMemset : Placed Common.Memset.code kMemset)
    {kKeccakF : Nat} (hKeccakF : Placed Common.KeccakF.code kKeccakF)
    {kUpdate : Nat} (hUpdate : Placed Common.Update.code kUpdate)
    {kFinalize : Nat} (hFinalize : Placed Common.Finalize.code kFinalize)
    {kHash : Nat} (hHash : Placed Common.Hash.code kHash) :
    CalleesKeepZmmsDf := by
  have hL : @instLabelsOfHost (stripZmmsDfHost h) = @instLabelsOfHost h := stripZmmsDfHost_labels h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    callees_stripZmmsDf hMemcpy hMemset hKeccakF hUpdate hFinalize hHash
  rw [hL] at h1 h2 h3 h4 h5 h6
  exact ⟨h1.keepZmmsDf, h2.keepZmmsDf, h3.keepZmmsDf, h4.keepZmmsDf, h5.keepZmmsDf, h6.keepZmmsDf⟩

end

end NativeRustcX64
