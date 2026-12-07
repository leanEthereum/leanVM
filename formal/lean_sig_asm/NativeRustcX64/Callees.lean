module

public import NativeRustcX64.Mem.Memcpy
public import NativeRustcX64.Mem.Memset
public import NativeRustcX64.KeccakF.Spec
public import NativeRustcX64.Hasher.Update
public import NativeRustcX64.Hasher.Finalize
public import Elf.X64.Frame

/-!
# The shared functions' contracts in one place

`Callees`: the contracts of `memcpy`, `memset`, `Hasher::update`, `Hasher::finalize` and `keccak_f`,
each at its entry. `callees`: the five functions meet them wherever they are placed, from their
`Placed` facts alone; it supplies the contracts that `update_spec` and `finalize_spec` take as
hypotheses. `Common.<Fn>.code_noZmmsDf`: no shared function writes the vector registers or the
direction flag, which `Eventually.lift_stripZmmsDf` (`Elf.X64.Frame`) reads.
-/

namespace NativeRustcX64

@[expose] public section

/-- **The shared functions' contracts**, each at its entry. -/
def Callees [Host] : Prop :=
  Spec (label NativeRustcX64.Common.Memcpy.entryLabel) MemcpyPre MemcpyPost ∧
    Spec (label NativeRustcX64.Common.Memset.entryLabel) MemsetPre MemsetPost ∧
    Spec (label NativeRustcX64.Common.Update.entryLabel) UpdatePre UpdatePost ∧
    Spec (label NativeRustcX64.Common.Finalize.entryLabel) FinalizePre FinalizePost ∧
    Spec (label NativeRustcX64.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost

end

public section

/-- **The shared functions meet their contracts** wherever they are placed. -/
theorem callees [Host]
    {kMemcpy : Nat} (hMemcpy : Placed Common.Memcpy.code kMemcpy)
    {kMemset : Nat} (hMemset : Placed Common.Memset.code kMemset)
    {kKeccakF : Nat} (hKeccakF : Placed Common.KeccakF.code kKeccakF)
    {kUpdate : Nat} (hUpdate : Placed Common.Update.code kUpdate)
    {kFinalize : Nat} (hFinalize : Placed Common.Finalize.code kFinalize) :
    Callees :=
  have hmemcpy := Mem.Memcpy.memcpy_spec hMemcpy
  have hmemset := Mem.Memset.memset_spec hMemset
  have hkf := keccakF_spec hKeccakF
  ⟨hmemcpy, hmemset, Hasher.Update.update_spec hUpdate hmemcpy hkf,
    Hasher.Finalize.finalize_spec hFinalize hmemcpy hmemset hkf, hkf⟩

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

theorem Common.Memcpy.code_noZmmsDf : Common.Memcpy.code.all noZmmsDf = true := by decide +kernel

theorem Common.Memset.code_noZmmsDf : Common.Memset.code.all noZmmsDf = true := by decide +kernel

theorem Common.KeccakF.code_noZmmsDf : Common.KeccakF.code.all noZmmsDf = true := by decide +kernel

theorem Common.Update.code_noZmmsDf : Common.Update.code.all noZmmsDf = true := by decide +kernel

theorem Common.Finalize.code_noZmmsDf : Common.Finalize.code.all noZmmsDf = true := by decide +kernel

end

end NativeRustcX64
