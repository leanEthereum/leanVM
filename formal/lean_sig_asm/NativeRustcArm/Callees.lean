module

public import NativeRustcArm.Mem.Memcpy
public import NativeRustcArm.Mem.Memset
public import NativeRustcArm.KeccakF.Spec
public import NativeRustcArm.Hasher.Update
public import NativeRustcArm.Hasher.Finalize

/-!
# The shared functions' contracts in one place

`Callees`: the contracts of `memcpy`, `memset`, `Hasher::update`, `Hasher::finalize` and `keccak_f`,
each at its entry. `callees`: the five functions meet them wherever they are placed, from their
`Placed` facts alone; it supplies the contracts that `update_spec` and `finalize_spec` take as
hypotheses.
-/

namespace NativeRustcArm

@[expose] public section

/-- **The shared functions' contracts**, each at its entry. -/
def Callees [NativeRustcArm.Host] : Prop :=
  Spec (label NativeRustcArm.Common.Memcpy.entryLabel) MemcpyPre MemcpyPost ∧
    Spec (label NativeRustcArm.Common.Memset.entryLabel) MemsetPre MemsetPost ∧
    Spec (label NativeRustcArm.Common.Update.entryLabel) UpdatePre UpdatePost ∧
    Spec (label NativeRustcArm.Common.Finalize.entryLabel) FinalizePre FinalizePost ∧
    Spec (label NativeRustcArm.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost

end

public section

/-- **The shared functions meet their contracts** wherever they are placed. -/
theorem callees [NativeRustcArm.Host]
    {kMemcpy kMemset kKeccakF kUpdate kFinalize : Nat}
    (hpMemcpy : Placed Common.Memcpy.code kMemcpy)
    (hpMemset : Placed Common.Memset.code kMemset)
    (hpKeccakF : Placed Common.KeccakF.code kKeccakF)
    (hpUpdate : Placed Common.Update.code kUpdate)
    (hpFinalize : Placed Common.Finalize.code kFinalize) : Callees :=
  have hmemcpy := Mem.Memcpy.memcpy_spec hpMemcpy
  have hkf := keccakF_spec hpKeccakF
  ⟨hmemcpy, Mem.Memset.memset_spec hpMemset,
    Hasher.Update.update_spec hpUpdate hmemcpy hkf,
    Hasher.Finalize.finalize_spec hpFinalize hmemcpy hkf, hkf⟩

end

end NativeRustcArm
