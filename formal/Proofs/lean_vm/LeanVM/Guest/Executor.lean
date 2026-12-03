/-
  LeanVM.Guest.Executor

  The guest's execution on a node, computed from its statement and witness alone.
-/

module

public import Functional.Prover.Execute
public import Functional.Data.AdviceHints
public import LeanVM.Guest.Hints
public import LeanVM.Facts.Guest

/-!
# The guest's execution

`honestAdvice iv s w` is `main`'s frame size and the compiler's hints by pc, as data
(`Data.adviceMainFrame`, `Data.adviceHints`, `Functional/Data/AdviceHints*.lean`: the text
`Data.adviceText` that `guest-export` writes, which `tests/LeanVMTests/Guest/Vc.lean` checks
against its parse), with the honest witness streams (`Hints.honestStreams`); `honestExecution iv s
w` runs the guest on the statement's digest with it (`Exec.execute`). The honest streams read the
bytecode only through its length, `2^23` words. The proofs are about these; `Functional/`'s
`guestAdvice` is the same advice (`EndExec.prover_guestAdvice_eq`).
-/

@[expose] public section

namespace LeanVM.Guest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node
open LeanVM.Prover LeanVM.Prover.Exec

/-- The bytecode's words as the honest streams read them: its length. -/
def bytecodeShape : List K := List.replicate (2 ^ 23) 0

/-- The guest's advice on a node. -/
def honestAdvice (iv : Digest256) (s : NodeStatement) (w : NodeWitness) : Advice :=
  ⟨Data.adviceMainFrame, Data.adviceHints, Hints.honestStreams bytecodeShape iv s w⟩

end LeanVM.Guest
