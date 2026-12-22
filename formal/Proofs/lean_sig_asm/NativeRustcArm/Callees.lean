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
  Spec (Kraken.label! NativeRustcArm.Common.Memcpy.entryLabel) MemcpyPre MemcpyPost ∧
    Spec (Kraken.label! NativeRustcArm.Common.Memset.entryLabel) MemsetPre MemsetPost ∧
    Spec (Kraken.label! NativeRustcArm.Common.Update.entryLabel) UpdatePre UpdatePost ∧
    Spec (Kraken.label! NativeRustcArm.Common.Finalize.entryLabel) FinalizePre FinalizePost ∧
    Spec (Kraken.label! NativeRustcArm.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost ∧
    Spec (Kraken.label! NativeRustcArm.Common.Hash.entryLabel) HashPre HashPost

end

public section

/-- **The shared functions meet their contracts** wherever they are placed. -/
theorem callees [NativeRustcArm.Host]
    {kMemcpy kMemset kKeccakF kUpdate kFinalize kHash : Nat}
    (hpMemcpy : Placed Common.Memcpy.code kMemcpy)
    (hpMemset : Placed Common.Memset.code kMemset)
    (hpKeccakF : Placed Common.KeccakF.code kKeccakF)
    (hpUpdate : Placed Common.Update.code kUpdate)
    (hpFinalize : Placed Common.Finalize.code kFinalize)
    (hpHash : Placed Common.Hash.code kHash) : Callees :=
  have hmemcpy := Mem.Memcpy.memcpy_spec hpMemcpy
  have hmemset := Mem.Memset.memset_spec hpMemset
  have hkf := keccakF_spec hpKeccakF
  ⟨hmemcpy, hmemset,
    Hasher.Update.update_spec hpUpdate hmemcpy hkf,
    Hasher.Finalize.finalize_spec hpFinalize hmemcpy hkf, hkf,
    Hasher.Hash.hash_spec hpHash hmemcpy hmemset hkf⟩

end

end NativeRustcArm
