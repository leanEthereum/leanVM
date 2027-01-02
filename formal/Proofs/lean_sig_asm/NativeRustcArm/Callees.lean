module

public import NativeRustcArm.Mem.Memcpy
public import NativeRustcArm.Mem.Memset
public import NativeRustcArm.KeccakF.Spec
public import NativeRustcArm.Hasher.Update
public import NativeRustcArm.Hasher.Finalize
public import NativeRustcArm.Hasher.Hash

/-!
# The shared functions' contracts in one place

`Callees`: the contracts of `memcpy`, `memset`, `Hasher::update`, `Hasher::finalize`, `keccak_f`
and `keccak256::hash`, each at its entry. `callees`: the six functions meet them wherever they are
placed, from their `Placed` facts alone; it supplies the contracts that `update_spec`,
`finalize_spec` and `hash_spec` take as hypotheses.
-/

namespace NativeRustcArm

@[expose] public section

/-- **The shared functions' contracts**, each at its entry. -/
def Callees [NativeRustcArm.Host] : Prop :=
  Spec (label NativeRustcArm.Lib.Memcpy.entryLabel) MemcpyPre MemcpyPost ∧
    Spec (label NativeRustcArm.Lib.Memset.entryLabel) MemsetPre MemsetPost ∧
    Spec (label NativeRustcArm.Lib.Update.entryLabel) UpdatePre UpdatePost ∧
    Spec (label NativeRustcArm.Lib.Finalize.entryLabel) FinalizePre FinalizePost ∧
    Spec (label NativeRustcArm.Lib.KeccakF.entryLabel) KeccakFPre KeccakFPost ∧
    Spec (label NativeRustcArm.Lib.Hash.entryLabel) HashPre HashPost

end

public section

/-- **The shared functions meet their contracts** wherever they are placed. -/
theorem callees [NativeRustcArm.Host]
    {kMemcpy kMemset kKeccakF kUpdate kFinalize kHash : Nat}
    (hpMemcpy : Placed Lib.Memcpy.code kMemcpy)
    (hpMemset : Placed Lib.Memset.code kMemset)
    (hpKeccakF : Placed Lib.KeccakF.code kKeccakF)
    (hpUpdate : Placed Lib.Update.code kUpdate)
    (hpFinalize : Placed Lib.Finalize.code kFinalize)
    (hpHash : Placed Lib.Hash.code kHash) : Callees :=
  have hmemcpy := Mem.Memcpy.memcpy_spec hpMemcpy
  have hmemset := Mem.Memset.memset_spec hpMemset
  have hkf := keccakF_spec hpKeccakF
  ⟨hmemcpy, hmemset,
    Hasher.Update.update_spec hpUpdate hmemcpy hkf,
    Hasher.Finalize.finalize_spec hpFinalize hmemcpy hkf, hkf,
    Hasher.Hash.hash_spec hpHash hmemcpy hmemset hkf⟩

end

end NativeRustcArm
