module

public import Guest.Statement.LeanVmGuestCompleteness
public import Executable.Statement.Prover.Prove
public import Zkvm.Statement.CompletenessChoice
public import VCVio.EvalDist.ProbabilityNotation

/-!
# The guest's prover, from a node's statement and witness

`guestProve` proves the guest program's run on a node from its statement `s` and witness `w`: the
executor's run on the guest's advice (`guestExecution`, `LeanVmGuestAdvice.lean`), then the honest
prover (`LeanVM.Prover.prove`). `GuestProverComplete`: an adversary querying `π` and `π⁻¹`
chooses a node's statement and witness and a rate (`GuestChoice`); on a choice in scope
(`GuestChoice.Valid`: a node `GuestExecutionComplete` covers, no collision in a child's openings),
the guest's prover's proof is accepted except with probability at most `completenessBound Q`
(`guestCompletenessExperiment`).
-/

@[expose] public section

namespace LeanVM.Guest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop
  LeanVM.Protocol.Verifier Common
open LeanVM.Node LeanVM.Prover

/-- **The guest's prover**: the honest prover's (`prove`, over `π`, at the rate `2^-ρ`, `fuel`
nonces per proof of work) proof of the guest's execution on the node; `none` if the executor
stops. -/
def guestProve {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (guest : LeanIsaProgram) (s : NodeStatement) (w : NodeWitness) (ρ fuel : ℕ) :
    m (Option Proof) :=
  match guestExecution guest s w with
  | .ok t => prove π guest (PublicInput.ofDigest (statementDigest (deployedIv guest) s)) t ρ fuel
  | .error _ => pure none

end LeanVM.Guest

namespace LeanVM.Guest.Completeness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Common.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Node

/-- **A guest completeness adversary's choice**: a node's statement and witness, and the
commitment's rate exponent `ρ`. -/
structure GuestChoice where
  /-- The node's statement. -/
  statement : NodeStatement
  /-- Its witness. -/
  witness : NodeWitness
  /-- The commitment's rate exponent. -/
  ρ : ℕ

/-- **A guest choice in scope**: a node `GuestExecutionComplete` covers (`NodeRelation` under the
deployed IV, `DeployedLimits`), a valid rate, and no Keccak-256 collision in a child's openings
(`OpeningsCollide`). -/
def GuestChoice.Valid (c : GuestChoice) : Prop :=
  NodeRelation (bytecodeWords guestProgram) (deployedIv guestProgram) c.statement c.witness ∧
    DeployedLimits c.statement c.witness ∧ 1 ≤ c.ρ ∧ c.ρ ≤ 4 ∧
    ∀ child ∈ c.witness.children, ¬ OpeningsCollide child.proof

/-- **The guest completeness experiment in the random-permutation model**: the adversary's choice,
then the guest's prover (`LeanVM.Guest.guestProve`, `LeanVmGuestProver.lean`: the advice from the
statement and the witness, the executor, then the honest prover, trying `2^35` nonces per proof of
work) on it and the verifier's verdict on its proof of the guest program on the statement's digest
under the deployed IV (`proveAndVerify`), all over the same `π`, the whole game run against the
lazily sampled permutation. The outcome is the choice and the verdict. -/
noncomputable def guestCompletenessExperiment
    (adversary : OracleComp Common.RandomPermutationOracles GuestChoice) :
    ProbComp (GuestChoice × Bool) :=
  Common.runWithRandomPermutation do
    let c ← adversary
    let accepted ← proveAndVerify guestProgram
      (PublicInput.ofDigest (statementDigest (deployedIv guestProgram) c.statement))
      (guestProve Common.queryPermutation guestProgram c.statement c.witness c.ρ (2 ^ 35))
    return (c, accepted)

open OracleComp OracleSpec in
/-- **The guest's prover makes a proof the verifier accepts.** In the random-permutation model, an
adversary of at most `Q` queries to `π` and `π⁻¹` (its coins free) chooses a node's statement and
witness and a rate; the choice is in scope (`GuestChoice.Valid`) and yet the guest's prover makes
no proof, or the verifier rejects it, with probability at most `completenessBound Q` (`2^-256` for
a choice fixed in advance, `Q = 0`). From `GuestExecutionComplete` and `AdaptiveCompleteness`. -/
def GuestProverComplete : Prop :=
  ∀ (adversary : OracleComp Common.RandomPermutationOracles GuestChoice) (Q : ℕ),
    Common.QueryCostAtMost adversary Common.permutationCallCost Q →
    Pr{let outcome ← guestCompletenessExperiment adversary}[outcome.1.Valid ∧ outcome.2 = false] ≤
      completenessBound Q

end LeanVM.Guest.Completeness

end
