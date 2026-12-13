/-
  Zkvm.Verifier.BusEv

  The bus phase, then its bytecode check.
-/

module

public import Spec.Zkvm.Verifier.Lib

/-!
# The bus phase with its bytecode check

`verifyExecution` checks the bus's bytecode claim last; the phase proofs read it right after the
bus (`verifyBusBalanceEv`).
-/

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters LeanVM.Protocol.Compile Common.Parameters Iop

@[expose] public section

/-- The bus phase, then its bytecode claim checked by `ev`. -/
def verifyBusBalanceEv (ev : List K → List E → E → VerifierProgram Unit) (layout : Layout) :
    VerifierProgram BusResult := do
  let bus ← verifyBusBalance layout
  ev layout.bytecode bus.bytecodePoint bus.bytecodeValue
  return bus

end

end LeanVM.Protocol.Verifier
