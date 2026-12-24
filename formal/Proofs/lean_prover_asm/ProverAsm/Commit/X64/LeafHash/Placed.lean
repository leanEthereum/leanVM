module

public import ProverAsm.Commit.X64.LeafHash.Outer
public import ProverAsm.Keccak.X64.HashMany.Spec

/-!
# `LeafHasher::hash`'s confined contract, its callees placed

`leaf_hash_specIn_placed`: with `hash_many_from_state_uninit` and `keccak_f` placed in the program,
`LeafHasher::hash` meets `LeafHashSpecIn S`, `hash_many_from_state_uninit`'s confined contract its
proof's (`hash_many_specIn`).
-/

namespace ProverAsm.Commit.X64.LeafHash

open NativeRustcX64

public section

/-- **`LeafHasher::hash` meets its confined contract**, `hash_many_from_state_uninit` and `keccak_f`
placed. -/
theorem leaf_hash_specIn_placed [Host] {k : Nat}
    (hp : Placed ProverX64V3Clmul.Commit.LeafHasherHash.code k) {S km kf : Nat}
    (hpm : Placed ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code km)
    (hpf : Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf) : LeafHashSpecIn S :=
  leaf_hash_specIn hp (ProverAsm.Keccak.X64.HashMany.hash_many_specIn hpm hpf)

end

#guard_axioms leaf_hash_specIn_placed

end ProverAsm.Commit.X64.LeafHash
