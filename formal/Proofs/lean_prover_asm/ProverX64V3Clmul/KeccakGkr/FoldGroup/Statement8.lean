module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Head8Mem
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Tail

/-!
# `fold_group::<8>` meets its contract (x86-64)

`foldGroupStatement8`: `FoldGroupStatement 8`, the head (`head8`, entry to the cut) and the tail
(`tailSpec`, cut to the return) composed by `foldGroupSpec_of`.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 ProverAsm.Runtime

public section

/-- **`fold_group::<8>`'s contract.** -/
theorem foldGroupStatement8 [Host] (k S S' : Nat) : FoldGroupStatement 8 k S S' :=
  fun _ hp hdk hS hset ↦ foldGroupSpec_of (head8 hp hdk hS hset) (tailSpec (by decide) hp)

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.FoldGroup.foldGroupStatement8

end ProverX64V3Clmul.KeccakGkr.FoldGroup
