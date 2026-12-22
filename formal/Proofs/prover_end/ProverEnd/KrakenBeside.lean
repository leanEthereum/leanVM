module

public import Bridge.ProverAsm.Statement.Prove
public import LeanVM.Arithmetization.Statement

/-!
# The prover's end statement beside `lean_vm`

The prover's end statement (`ProverAsm.Statement.ProveCorrect`) is on Kraken's machine, and
`lean_vm`'s statement imports Clean. Kraken's instruction type is `Kraken.X64.Operation` and
Clean's is the root `Operation`, so the two import together. This module builds only if they do.
-/

namespace ProverEnd

example := @ProverAsm.Statement.ProveCorrect
example := @Kraken.X64.Operation
example := @Operation

end ProverEnd
