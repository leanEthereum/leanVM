module

public import ProverX64V3Clmul.KeccakGkr.Prove.Callees
import ProverAsm.Heavy

/-!
# `Witness::prove`'s `Vec` growth (x86-64)

`kg_rawVec_specs`: `keccak_gkr`'s `grow_one` and `do_reserve_and_handle` meet `KgRawVecSpecs`,
given the allocator's contracts (`GrowOneKg.grow_one_kg_spec`, `ReserveKg.reserve_kg_spec`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 ProverAsm.Runtime

public section

/-- **`keccak_gkr`'s `Vec` growth meets its contracts**, from `malloc`'s and `realloc`'s with
`96` bytes less of stack. -/
theorem kg_rawVec_specs [Host] {k kr kf : Nat}
    (hg : Placed ProverX64V3Clmul.Std.RawVecGrowOne5.code k)
    (hr : Placed ProverX64V3Clmul.Std.AllocGlobal4.code kr)
    (hf : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow4.code kf) {rt : Runtime} {N Sr : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 96 ≤ N) :
    KgRawVecSpecs rt N :=
  ⟨ProverAsm.Runtime.X64.GrowOneKg.grow_one_kg_spec hg hf hmal hre hS,
    ProverAsm.Runtime.X64.ReserveKg.reserve_kg_spec hr hf hmal hre hS⟩

end

#guard_axioms kg_rawVec_specs
end ProverX64V3Clmul.KeccakGkr.Prove
