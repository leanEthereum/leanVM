module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Head32Mem
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Tail

/-!
# `fold_group::<32>` meets its contract (x86-64)

`foldGroupStatement32`: `FoldGroupStatement 32`, the head (`head32`, entry to the cut) and the tail
(`tailSpec`, cut to the return) composed by `foldGroupSpec_of`.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 ProverAsm.Runtime

public section

/-- **`fold_group::<32>`'s contract.** -/
theorem foldGroupStatement32 [Host] (k S S' : Nat) : FoldGroupStatement 32 k S S' :=
  fun _ hp hdk hS hset ↦ foldGroupSpec_of (H32.head32 hp hdk hS hset) (tailSpec (by decide) hp)

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.FoldGroup.foldGroupStatement32

end ProverX64V3Clmul.KeccakGkr.FoldGroup
