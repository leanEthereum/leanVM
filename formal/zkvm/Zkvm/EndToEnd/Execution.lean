/-
  Zkvm.EndToEnd.Execution

  From a stack satisfying the leanISA instance's relation to a valid execution: the adaptor's
  soundness composed with leanISA's constraint soundness.
-/

module

import Zkvm.Piop.LeanIsa.Sound
import Zkvm.Piop.Arithmetization.Soundness.Theorem
public import Zkvm.Piop.LeanIsa
public import Pcs.Statement.Scheme
public import Zkvm.Statement.CostMachine

/-!
# The extracted stack has an execution

`execution_of_extracted`: a stack `q` satisfying `Holds` of the
leanISA instance at admissible sizes, for well-formed bytecode, carries a witness
(`witnessOf`, the adaptor's read-back) that represents a valid execution of the program on the
input. It composes `satisfiedBy_witnessOf` (the adaptor's soundness) with `constraintSoundness`
(`Arithmetization.Soundness.Theorem`). Nothing is transcribed. The witness is kept, as recursion
needs it.
-/

namespace LeanVM.Protocol.EndToEnd

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol.LeanIsa Iop Snark

@[expose] public section

/-- **The extracted stack has an execution.** On admissible sizes and well-formed bytecode, a
stack satisfying the leanISA instance's relation reads back to a witness that represents a valid
execution of the program on the input, within leanVM's limits. -/
theorem execution_of_extracted {prog : LeanIsaProgram} {input : PublicInput}
    {s : Sizes} {q : Column (leanIsaμ prog s)} (hs : s.Admissible prog) (h : (leanIsaInstance prog s).toOracle.Holds input q) :
    ∃ t, AssignmentRepresents (witnessOf prog s q) t ∧ ValidExecution prog input t ∧ WithinLimits t :=
  constraintSoundness (satisfiedBy_witnessOf prog s q hs h)

end
end LeanVM.Protocol.EndToEnd
