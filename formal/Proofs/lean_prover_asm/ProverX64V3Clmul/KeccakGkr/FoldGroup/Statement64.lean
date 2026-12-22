module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Head64Mem
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Tail

/-!
# `fold_group::<64>` meets its contract (x86-64)

`foldGroupStatement64`: `FoldGroupStatement 64`, the head (`head64`, entry to the cut) and the tail
(`tailSpec`, cut to the return) composed by `foldGroupSpec_of`.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 ProverAsm.Runtime

public section

/-- **`fold_group::<64>`'s contract.** -/
theorem foldGroupStatement64 [Host] (k S S' : Nat) : FoldGroupStatement 64 k S S' :=
  fun _ hp hdk hS hset ↦ foldGroupSpec_of (head64 hp hdk hS hset) (tailSpec (by decide) hp)

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.FoldGroup.foldGroupStatement64

end ProverX64V3Clmul.KeccakGkr.FoldGroup
