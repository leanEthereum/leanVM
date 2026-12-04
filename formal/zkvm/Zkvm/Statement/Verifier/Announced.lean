module

public import Zkvm.Statement.Verifier.Lib
public import Zkvm.Statement.Encoding

/-!
# The stack size a proof announces

The stack log-size a proof of a program announces, read off its first messages by the verifier's
own parser (`Verifier.announcedLayoutAndRate`, `Lib.lean`): the extractor's budget is a function of
it (`CostMachine.lean`).
-/

namespace LeanVM.CostMachine

@[expose] public section

open LeanVM.Parameters LeanVM.Semantics Common LeanVM.Protocol.Compile Iop Common.Parameters

/-- The stack log-size a proof of `program` announces (`Verifier.announcedLayoutAndRate`), `0` if
it announces none. -/
def announcedStackLog (program : Semantics.LeanIsaProgram) (proof : Iop.Proof) : ℕ :=
  ((Protocol.Verifier.announcedLayoutAndRate (bytecodeWords program) proof.stream).map
    (·.1.stackLog)).getD 0

end

end LeanVM.CostMachine
