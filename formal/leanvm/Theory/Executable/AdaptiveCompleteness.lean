module

public import Zkvm.Statement.CompletenessChoice
public import VCVio.EvalDist.ProbabilityNotation
public import Executable.Statement.Prover.Prove

/-!
# leanVM's adaptive completeness, for the executable prover

`LeanVM.AdaptiveCompleteness`: an adversary querying `π` and `π⁻¹` chooses the statement, the
execution and the rate (`CompletenessChoice`, `zkvm/Zkvm/Statement/LeanVm.lean`), and the honest
prover `LeanVM.Prover.prove` (`Prover/Prove.lean`) proves it over the same `π`. The choice, its
scope (`CompletenessChoice.Valid`), the prover then the verifier (`proveAndVerify`) and the bound
(`completenessBound`) are `zkvm`'s; the experiment and the statement run the executable prover, so
they are here. `LeanVM.Completeness` (`zkvm/Zkvm/Statement/LeanVm.lean`) is the other completeness
statement: every honest prover, compiled, on a statement fixed in advance.
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Iop
open OracleComp OracleSpec
open Common (queryPermutation)
open scoped ENNReal

/-- **The completeness experiment in the random-permutation model**: the adversary's choice, then
the honest prover (`LeanVM.Prover.prove`, `Statement/Prover/Prove.lean`, trying `2^35` nonces per
proof of work) on it and the verifier's verdict on its proof (`proveAndVerify`), all over the same
`π`, the whole game run against the lazily sampled permutation. The outcome is the choice and the
verdict. -/
noncomputable def adaptiveCompletenessExperiment (adversary : CompletenessAdversary) :
    ProbComp (CompletenessChoice × Bool) :=
  Common.runWithRandomPermutation do
    let choice ← adversary
    let accepted ← proveAndVerify choice.program choice.input
      (Prover.prove queryPermutation choice.program choice.input choice.execution choice.ρ
        (2 ^ 35))
    return (choice, accepted)

/-- **Completeness in the random-permutation model**: an adversary of at most `Q` queries to `π`
and `π⁻¹` (its coins free) chooses a program, a public input, an execution and a rate; the choice
is in scope and yet the honest prover's proof is rejected, or none is made, with probability at
most `completenessBound Q` (`2^-256` for a statement fixed in advance, `Q = 0`). The `2^35` nonces
per proof of work cover the widest grind within the cap, the bus's `27` bits (`busGrindingBits` at
depth `30`), and miss it with probability at most `2^-320`. -/
def AdaptiveCompleteness : Prop :=
  ∀ (adversary : CompletenessAdversary) (Q : ℕ),
    Common.QueryCostAtMost adversary Common.permutationCallCost Q →
    Pr{let outcome ← adaptiveCompletenessExperiment adversary}[outcome.1.Valid ∧ outcome.2 = false] ≤
      completenessBound Q

end LeanVM

end
