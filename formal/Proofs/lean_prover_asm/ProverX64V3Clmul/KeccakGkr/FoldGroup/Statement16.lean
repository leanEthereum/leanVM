module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Head16Mem
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Tail

/-!
# `fold_group::<16>` meets its contract (x86-64)

`foldGroupStatement16`: `FoldGroupStatement 16`, the head (`head16`, entry to the cut) and the tail
(`tailSpec`, cut to the return) composed by `foldGroupSpec_of`.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 ProverAsm.Runtime

public section

/-- **`fold_group::<16>`'s contract.** -/
theorem foldGroupStatement16 [Host] (k S S' : Nat) : FoldGroupStatement 16 k S S' :=
  fun _ hp hdk hS hset ↦ foldGroupSpec_of (H16.head16 hp hdk hS hset) (tailSpec (by decide) hp)

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.FoldGroup.foldGroupStatement16

end ProverX64V3Clmul.KeccakGkr.FoldGroup
