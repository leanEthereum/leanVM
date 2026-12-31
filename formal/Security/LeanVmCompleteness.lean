module

public import Security.LeanVmSoundness
public import Spec.Prover.Prove

/-!
# leanVM: completeness

leanVM's completeness in the random-permutation model (`Probability.lean`), `LeanVM.Completeness`,
for its honest prover (`LeanVM.Prover.prove`, `Spec/Prover/Prove.lean`), proved as a field of
`Security.Theorems` by `LeanVM.theorems_hold`. An adversary querying `π` and `π⁻¹` chooses the
statement, the execution and the rate. The soundness side is `LeanVmSoundness.lean`.
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash

structure CompletenessChoice where
  program : LeanIsaProgram
  input : PublicInput
  execution : Execution program
  /-- The commitment's rate exponent. -/
  ρ : Nat

/-- **A choice in scope**: a valid execution within the verifier's size cap, at a valid rate. -/
def CompletenessChoice.Valid (c : CompletenessChoice) : Prop :=
  ValidExecution c.program c.input c.execution ∧ c.execution.committedSize ≤ Prover.maxCommitted ∧
    1 ≤ c.ρ ∧ c.ρ ≤ 4

/-- A completeness adversary in the random-permutation model: a computation of the model that
outputs its choice. -/
abbrev CompletenessAdversary : Type := Rpm.Comp CompletenessChoice

def proveAndVerify {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (program : LeanIsaProgram) (input : PublicInput) (prover : m (Option Proof)) : m Bool := do
  match ← prover with
  | none => pure false
  | some proof => leanVmVerifier π program input proof

/-- **The completeness experiment in the random-permutation model**: the adversary's choice, then
the honest prover (`LeanVM.Prover.prove`, `Spec/Prover/Prove.lean`, trying `Prover.grindTries`
nonces per proof of work) on it and the verifier's verdict on its proof (`proveAndVerify`), all
over the same `π` (`Rpm.queryPermutation`). The outcome is the choice and the verdict. -/
def completenessExperiment (adversary : CompletenessAdversary) :
    Rpm.Comp (CompletenessChoice × Bool) := do
  let choice ← adversary
  let accepted ← proveAndVerify Rpm.queryPermutation choice.program choice.input
    (Prover.prove Rpm.queryPermutation choice.program choice.input choice.execution choice.ρ)
  return (choice, accepted)

/-- **The completeness bound** for `Q` queries to `π` and `π⁻¹`: `2^-320` for each query of the
adversary and each of the at most `2^52` calls of the honest prover and the verifier to Keccak-256
and Keccak-f[1600] (each may complete a proof of work whose nonces all failed), and
`(Q + 2^82)^2 · 2^-508` for building Keccak-256 and Keccak-f[1600] from one permutation, over the
adversary's queries and the at most `2^82` permutation calls of the honest prover and the
verifier: `(Q + 2^52) / 2^320 + (Q + 2^82)² / 2^508`. It is at most `2^-256` at `Q = 0` and below
`1` for every `Q ≤ 2^252`. -/
def completenessBound (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 52) / 2 ^ 320 + ((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508

/-- **Completeness in the random-permutation model**: an adversary of at most `Q` queries to `π`
and `π⁻¹` on every path (its coins free) chooses a program, a public input, an execution and a
rate; against the lazily sampled permutation, the choice is in scope and yet the honest prover's
proof is rejected, or none is made, with probability at most `completenessBound Q` (`2^-256` for a
statement fixed in advance, `Q = 0`). The nonces of a proof of work (`Prover.grindTries`) cover the
only grind, WHIR's `17`-bit query grind (`Whir.queryGrindingBits`), and miss it with probability at
most `2^-320`. -/
def Completeness : Prop :=
  ∀ (adversary : CompletenessAdversary) (Q : Nat),
    adversary.QueryCostAtMost Rpm.permutationCallCost Q →
    Rpm.Pr (Rpm.run (completenessExperiment adversary))
        (fun outcome ↦ outcome.1.Valid ∧ outcome.2 = false) ≤
      completenessBound Q

end LeanVM

end
