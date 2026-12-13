import ZkvmTests.Protocol.EndToEnd.Complete.Small
import Executable.Prover.Complete.Rpm

/-!
# Adaptive completeness at an adversary that queries the permutation

`LeanVM.adaptiveCompletenessVcv_holds` (VCVio's form of `LeanVM.adaptiveCompleteness_holds`) at
`oneQuery q` (`ZkvmTests.Protocol.EndToEnd.Complete.Small`), which queries `π` or `π⁻¹` once and
chooses its rate from the answer, at `Q = 1`.
-/

namespace ExecutableTests.Prover.Complete.Rpm

open LeanVM LeanVMTests.Protocol.EndToEnd.Complete.Rpm
open Common (PermutationQuery)
open Common
open Common (KeccakState)
open OracleComp

/-- The end theorem at the adversary, for a query to `π` or to `π⁻¹`. -/
example (q : PermutationQuery KeccakState) :
    Pr{let outcome ← adaptiveCompletenessExperimentVcv (oneQuery q)}[
        outcome.1.Valid ∧ outcome.2 = false] ≤ completenessBoundVcv 1 :=
  adaptiveCompletenessVcv_holds (oneQuery q) 1 (oneQuery_cost q)

end ExecutableTests.Prover.Complete.Rpm
