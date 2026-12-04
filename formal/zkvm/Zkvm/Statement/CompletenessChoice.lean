module

public import Zkvm.Statement.LeanVmSpec
public import Zkvm.Statement.CostMachine

/-!
# leanVM's adaptive completeness: the choice, the prover then the verifier, the bound

**Adaptive completeness**: an adversary querying `π` and `π⁻¹` chooses the statement, the execution and the rate (`CompletenessChoice`), and the honest prover `LeanVM.Prover.prove` proves it; the choice is in scope (`CompletenessChoice.Valid`) and yet the proof is rejected, or none is made (`proveAndVerify`), with probability at most `completenessBound Q`. The choice, the prover then the verifier and the bound are here, and `zkvm` proves adaptive completeness for any prover it covers (`LeanVM.Rpm.adaptiveCompleteness_of_spec`); the experiment and the statement (`LeanVM.AdaptiveCompleteness`) run the executable prover, so they are `executable`'s (`executable/Executable/Statement/AdaptiveCompleteness.lean`), as is the guest's form (`GuestProverComplete`).
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Iop Snark Common
open OracleComp OracleSpec
open scoped ENNReal

open Common (RandomPermutationOracles queryPermutation)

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

/-- **A choice in scope**: a valid execution within the verifier's size cap, at a valid rate. -/
def CompletenessChoice.Valid (c : CompletenessChoice) : Prop :=
  ValidExecution c.program c.input c.execution ∧ c.execution.committedSize ≤ 2 ^ 30 ∧
    1 ≤ c.ρ ∧ c.ρ ≤ 4

/-- A completeness adversary in the random-permutation model: a computation with private coins and
oracle access to `π` and `π⁻¹` that outputs its choice. -/
abbrev CompletenessAdversary : Type := OracleComp RandomPermutationOracles CompletenessChoice

/-- **The prover, then the verifier**: the prover `prover`, then the verifier's verdict on its proof
of `program` on `input`, both over `π`; no proof is a failure. -/
def proveAndVerify (program : LeanIsaProgram) (input : PublicInput)
    (prover : OracleComp RandomPermutationOracles (Option Proof)) :
    OracleComp RandomPermutationOracles Bool := do
  match ← prover with
  | none => pure false
  | some proof => leanVmVerifier queryPermutation program input proof

/-- **The completeness bound** for `Q` queries to `π` and `π⁻¹`: `2^-320` for each query of the
adversary and each of the at most `2^52` calls of the honest prover and the verifier to Keccak-256
and Keccak-f[1600] (each may complete a proof of work whose `2^35` nonces all failed), and
`(Q + 2^82)^2 · 2^-508` for building Keccak-256 and Keccak-f[1600] from one permutation, over the
adversary's queries and the at most `2^82` permutation calls of the honest prover and the
verifier. It is at most `2^-256` at `Q = 0` and below `1` for every `Q ≤ 2^252`. -/
noncomputable def completenessBound (Q : ℕ) : ℝ≥0∞ :=
  (Q + 2 ^ 52 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 320 + (Q + 2 ^ 82 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 508

end LeanVM

end
