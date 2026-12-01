module

public import Guest.Statement.LeanVmGuestCompleteness
public import Executable.Statement.Prover.Prove

/-!
# The guest's prover, from a node's statement and witness

`guestProve` proves the guest program's run on a node from its statement `s` and witness `w`: the
executor's run on the guest's advice (`guestExecution`, `LeanVmGuestAdvice.lean`), then the honest
prover (`LeanVM.Prover.prove`). `GuestProverComplete`: on every node `GuestExecutionComplete`
covers, unless a child's proof exhibits a collision, its proof is accepted except with probability
at most `2^-256` (`completenessExperiment`).
-/

@[expose] public section

open scoped ENNReal

namespace LeanVM.Guest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Prover

/-- **The guest's prover**: the honest prover's (`prove`, over `π`, at the rate `2^-ρ`, `fuel`
nonces per proof of work) proof of the guest's execution on the node; `none` if the executor
stops. -/
def guestProve {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (guest : LeanIsaProgram) (s : NodeStatement) (w : NodeWitness) (ρ fuel : ℕ) :
    m (Option Proof) :=
  match guestExecution guest s w with
  | .ok t => prove π guest (PublicInput.ofDigest (statementDigest (deployedSeed guest) s)) t ρ fuel
  | .error _ => pure none

open OracleComp OracleSpec in
/-- **The completeness experiment of a prover** in the random-permutation model: the prover's
proof, then leanVM's verifier on it for `program` on `input`, both over `π`, against the lazily
sampled permutation; no proof is a failure. `Snark.Argument.completenessExperiment` is this
experiment for a compiled script; `guestProve` is a prover that is not one. -/
noncomputable def completenessExperiment (program : LeanIsaProgram) (input : PublicInput)
    (prover : OracleComp Common.RandomPermutationOracles (Option Proof)) : ProbComp Bool :=
  Common.runWithRandomPermutation do
    match ← prover with
    | none => pure false
    | some proof => leanVmVerifier Common.queryPermutation program input proof

end LeanVM.Guest

namespace LeanVM.Guest.Completeness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Node

open OracleComp OracleSpec in
/-- **The guest's prover makes a proof the verifier accepts, or a child's proof exhibits a
collision.** On every node `GuestExecutionComplete` covers (`NodeRelation` under the deployed seed,
`DeployedLimits`), unless some child's proof exhibits a Keccak-256 collision (`OpeningsCollide`), in
the random-permutation model, at an inverse rate `2^ρ`, `1 ≤ ρ ≤ 4`, with `2^35` nonces per proof
of work: the guest's prover (`LeanVM.Guest.guestProve`: the advice from the statement and the
witness, the executor, then the honest prover) makes no proof, or the verifier rejects it, with
probability at most `2^-256`. From `GuestExecutionComplete`, `Completeness` and the executable
prover's honesty (`IsHonest Prover.executableScript`, `ProveRunsExecutableScript`). -/
def GuestProverComplete : Prop :=
  ∀ (statement : NodeStatement) (witness : NodeWitness),
    NodeRelation (bytecodeWords guestProgram) (deployedSeed guestProgram) statement witness →
    DeployedLimits statement witness →
    (∀ ρ : ℕ, 1 ≤ ρ ∧ ρ ≤ 4 →
      let input := PublicInput.ofDigest (statementDigest (deployedSeed guestProgram) statement)
      Pr{let accepted ← completenessExperiment guestProgram input
          (guestProve Common.queryPermutation guestProgram statement witness ρ (2 ^ 35))}[
          accepted = false] ≤ (2 : ℝ≥0∞)⁻¹ ^ 256) ∨
    ∃ child ∈ witness.children, OpeningsCollide child.proof

end LeanVM.Guest.Completeness

end
