module

public import Statement.LeanVm

/-!
# leanVM: adaptive completeness

Staged here, as it is to appear in `Statement/LeanVm.lean` after `Completeness`.

`Completeness` fixes the statement before the permutation is sampled. Here an adversary with
private coins and oracle access to `π` and `π⁻¹` chooses the program, the public input, the
execution and the rate, after its queries, so possibly correlated with `π`; it wins if the
execution is valid and within the verifier's size cap, the rate valid, and the verifier rejects the
honest prover's proof (or the prover makes none). `AdaptiveCompleteness` bounds that probability
by `adaptiveCompletenessBound Q` for `Q` queries to `π` and `π⁻¹`.
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec
open Common
  (RandomPermutationOracles OracleQueryLog PermutationQuery PermutationEdges queryPermutation)
open scoped ENNReal

/-! ### Adaptive completeness -/

/-- **A completeness adversary's choice**: a program, a public input, an execution of the program,
and the commitment's rate exponent `ρ`. -/
structure CompletenessChoice where
  /-- The program. -/
  program : LeanIsaProgram
  /-- Its public input. -/
  input : PublicInput
  /-- An execution of the program. -/
  execution : Execution program
  /-- The commitment's rate exponent. -/
  ρ : ℕ

/-- A completeness adversary in the random-permutation model: a computation with private coins and
oracle access to `π` and `π⁻¹` that outputs its choice. -/
abbrev CompletenessAdversary : Type := OracleComp RandomPermutationOracles CompletenessChoice

/-- **The adaptive completeness experiment in the random-permutation model**: the adversary's
choice, then the prover `prover` on it and the verifier's verdict on its proof, all over the same
`π`, the whole game run against the lazily sampled permutation; no proof is a failure. The outcome
is the choice and the verdict. -/
noncomputable def adaptiveCompletenessExperiment (adversary : CompletenessAdversary)
    (prover : CompletenessChoice → OracleComp RandomPermutationOracles (Option Proof)) :
    ProbComp (CompletenessChoice × Bool) :=
  Common.runWithRandomPermutation do
    let choice ← adversary
    let accepted ← match ← prover choice with
      | none => pure false
      | some proof => leanVmVerifier queryPermutation choice.program choice.input proof
    return (choice, accepted)

/-- **The adaptive completeness bound** for `Q` queries to `π` and `π⁻¹`: `2^-320` for each query
of the adversary and each of the at most `2^52` calls of the honest prover and the verifier to
Keccak-256 and Keccak-f[1600] (each may complete a proof of work whose `2^35` nonces all failed),
and `2^-508` for each ordered pair among the adversary's queries and the at most `2^82`
permutation calls of the honest prover and the verifier (Keccak-256 and Keccak-f[1600] built from
one permutation). It is at most `2^-256` at `Q = 0`, below `1` for every `Q ≤ 2^252`, and at
least `1` for every `Q ≥ 2^254`. -/
noncomputable def adaptiveCompletenessBound (Q : ℕ) : ℝ≥0∞ :=
  (Q + 2 ^ 52 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 320 + (Q + 2 ^ 82 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 508

/-- **Adaptive completeness in the random-permutation model**: an adversary of at most `Q` queries
to `π` and `π⁻¹` (its coins free) chooses a program, a public input, an execution and a rate; the
honest prover (`LeanVM.Prover.prove`, trying `2^35` nonces per proof of work) then proves it. The
execution is valid and within the verifier's size cap, the rate is valid, and yet the verifier
rejects the proof, or the prover makes none, with probability at most
`adaptiveCompletenessBound Q`. -/
def AdaptiveCompleteness : Prop :=
  ∀ (adversary : CompletenessAdversary) (Q : ℕ),
    Common.QueryCostAtMost adversary Common.permutationCallCost Q →
    Pr{let outcome ← adaptiveCompletenessExperiment adversary fun choice ↦
        Prover.prove queryPermutation choice.program choice.input choice.execution choice.ρ
          (2 ^ 35)}[
        ValidExecution outcome.1.program outcome.1.input outcome.1.execution ∧
          outcome.1.execution.committedSize ≤ 2 ^ 30 ∧ 1 ≤ outcome.1.ρ ∧ outcome.1.ρ ≤ 4 ∧
          outcome.2 = false] ≤
      adaptiveCompletenessBound Q

end LeanVM

end
