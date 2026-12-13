module

public import Spec.Zkvm.LeanVm
public import Security.Snark

/-!
# leanVM's adaptive completeness: the choice, the prover then the verifier, the bound

**Adaptive completeness**, in the statement's model (`Rpm`, `Security/Permutation.lean`): an adversary querying `π` and `π⁻¹` chooses the statement, the execution and the rate (`CompletenessChoice`), and the honest prover `LeanVM.Prover.prove` proves it; the choice is in scope (`CompletenessChoice.Valid`) and yet the proof is rejected, or none is made (`proveAndVerify`), with probability at most `completenessBound Q`. The choice, the prover then the verifier and the bound are here, and `zkvm` proves adaptive completeness for any prover it covers (`LeanVM.RpmVcv.adaptiveCompleteness_of_spec`); the experiment and the statement (`LeanVM.AdaptiveCompleteness`) run the executable prover, so they are `executable`'s (`leanvm/Theory/Executable/AdaptiveCompleteness.lean`), as is the guest's form (`GuestProverComplete`).
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Iop Snark Common

structure CompletenessChoice where
  program : LeanIsaProgram
  input : PublicInput
  execution : Execution program
  /-- The commitment's rate exponent. -/
  ρ : Nat

/-- **A choice in scope**: a valid execution within the verifier's size cap, at a valid rate. -/
def CompletenessChoice.Valid (c : CompletenessChoice) : Prop :=
  ValidExecution c.program c.input c.execution ∧ c.execution.committedSize ≤ 2 ^ 30 ∧
    1 ≤ c.ρ ∧ c.ρ ≤ 4

/-- A completeness adversary in the random-permutation model: a computation of the model
(`Rpm.Comp`: coins, `π` and `π⁻¹`) that outputs its choice. -/
abbrev CompletenessAdversary : Type := Rpm.Comp CompletenessChoice

/-- The prover's proof, then the verifier over `π` on it; no proof is a rejection. -/
def proveAndVerify {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (program : LeanIsaProgram) (input : PublicInput) (prover : m (Option Proof)) : m Bool := do
  match ← prover with
  | none => pure false
  | some proof => leanVmVerifier π program input proof

/-- **The completeness bound** for `Q` queries to `π` and `π⁻¹`: `2^-320` for each query of the
adversary and each of the at most `2^52` calls of the honest prover and the verifier to Keccak-256
and Keccak-f[1600] (each may complete a proof of work whose `2^35` nonces all failed), and
`(Q + 2^82)^2 · 2^-508` for building Keccak-256 and Keccak-f[1600] from one permutation, over the
adversary's queries and the at most `2^82` permutation calls of the honest prover and the
verifier: `(Q + 2^52) / 2^320 + (Q + 2^82)² / 2^508`. It is at most `2^-256` at `Q = 0` and below
`1` for every `Q ≤ 2^252`. -/
def completenessBound (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 52) / 2 ^ 320 + ((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508

end LeanVM

end
