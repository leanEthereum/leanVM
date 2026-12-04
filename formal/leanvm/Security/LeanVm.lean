module

public import Spec.Zkvm.LeanVm
public import Security.Snark
public import Spec.Iop.Verifier.Interact
public import VCVio.EvalDist.ProbabilityNotation

/-!
# The main theorem: leanVM is a SNARK for leanISA

The last of `Security`'s four parts (leanISA, the permutation model, the SNARK notion for leanISA, the main theorem). leanVM's argument is `leanVmArgument` (`Spec/Zkvm/LeanVm.lean`, over the verifier of `Spec/Zkvm/Verifier/`), an instance of the generic Fiat-Shamir argument (`Snark.Argument`, `Security/Snark.lean`). Its end statements, in the random-permutation model (`Security/Permutation.lean`), are the generic notions at leanVM's relation and bounds. Two sections: leanVM's knowledge soundness and completeness, then the main theorem, `Zkvm.Statement.Theorems`, which bundles them with leanVM's security level.

**Knowledge soundness** (`KnowledgeSoundness`) is `Snark.Argument.KnowledgeSound` of `leanVmArgument` for the relation of a valid execution within leanVM's limits (`ValidExecution`, `WithinLimits`) at the bound `knowledgeSoundnessBound`, for a straight-line extractor (`StraightLineExtractor`, `Security/Snark.lean`), which reads the statement, the proof and the adversary's transcript, and nothing else. The main theorem states it for the extractor a cost-machine program computes (`LeanVM.extractorComputedBy`, `Security/Snark.lean`).

**Completeness** (`Completeness`) is stated for every honest prover: a prover is a script of its moves against the verifier's program (`ProverScript`), honest when the interactive run of the argument's program against it accepts for every choice of challenges (`IsHonest`). Compiled by the argument's prover (`Snark.Argument.prover`), which owns the transcript, the Merkle commitments and the nonce search, it is rejected in the generic completeness experiment (`Snark.Argument.completenessExperiment`) with probability at most `2^-256` (`CompletenessFor`). The executable prover `LeanVM.Prover.prove` is such a compiled script (`ProveRunsExecutableScript`, `leanvm/Theory/Executable/Prover.lean`), and `Executable.Statement.Theorems` (`leanvm/Theory/Executable/Theorems.lean`) states its script honest.
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol Iop Snark Common
  Common.Parameters
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Common.KeccakHash
open OracleComp OracleSpec
open scoped ENNReal

/-! ### Knowledge soundness -/

/-- **The knowledge-soundness bound** for `Q` queries to `π` and `π⁻¹`: `2^-125`, the round-by-round
error of every verifier message after its proof of work, for each query and each of the verifier's
own calls, and a quadratic term. -/
noncomputable def knowledgeSoundnessBound (Q : ℕ) : ℝ≥0∞ :=
  (Q + 2 ^ 14 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 125 + 5 * (Q + 2 ^ 14 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256

/-- **Knowledge soundness in the random-permutation model**, for the extractor `extractor`: the
generic knowledge soundness of leanVM's argument (`Snark.Argument.KnowledgeSound`). In its
experiment (`Snark.Argument.knowledgeExperiment`) an adversary of at most `Q` queries to `π` and
`π⁻¹` (its coins free) outputs a statement and a proof; the verifier accepts while the extractor
returns no valid execution of the program on the input within leanVM's limits (`WithinLimits`; no
execution, `none`, counts) with probability at most `knowledgeSoundnessBound Q`. The extractor
must output some valid execution of the program on the input, not necessarily the one the proof
commits to. -/
def KnowledgeSoundness (extractor : StraightLineExtractor) : Prop :=
  leanVmArgument.KnowledgeSound
    (fun (x : ProgramAndInput) (execution : Execution x.1) ↦
      ValidExecution x.1 x.2 execution ∧ WithinLimits execution)
    extractor knowledgeSoundnessBound

/-! ### Completeness -/

/-- **A prover**: from a program, a public input, an execution and the rate exponent `ρ`, a script
of its moves against the verifier's program (`Prover.Script`): the scalars it sends, the words it
commits and its proofs of work, each a function of the challenges and opened rows so far. -/
abbrev ProverScript : Type :=
  (program : LeanIsaProgram) → PublicInput → Execution program → ℕ → Prover.Script Unit

/-- **An honest prover**: on every valid execution within leanVM's limits (`WithinLimits`) and the
verifier's size cap, at every rate exponent `1 ≤ ρ ≤ 4`, its script makes the interactive run of
leanVM's argument's program accept for every choice of the verifier's challenges
(`VerifierProgram.AlwaysAccepts`): perfect interactive completeness, a property of the script
against the verifier program alone. -/
def IsHonest (P : ProverScript) : Prop :=
  ∀ (program : LeanIsaProgram) (input : PublicInput) (execution : Execution program) (ρ : ℕ),
    ValidExecution program input execution → WithinLimits execution →
    execution.committedSize ≤ 2 ^ 30 → 1 ≤ ρ ∧ ρ ≤ 4 →
    (leanVmArgument.program (program, input)).AlwaysAccepts (P program input execution ρ)

/-- **Completeness for the prover `P`**: in the generic completeness experiment of leanVM's
argument (`Snark.Argument.completenessExperiment`: `P`'s script compiled by the argument's prover,
then the verifier on its proof, against the lazily sampled permutation; no proof is a failure),
trying `2^35` nonces per proof of work, `P`'s proof of an execution within leanVM's limits
(`WithinLimits`) and the verifier's size cap is rejected with probability at most `2^-256`. Within
that cap the widest grind is the bus's, `busGrindingBits` of a push tree of depth at most `30`,
`27` bits, and `2^35 = 2^27 · 2^8` nonces miss a `27`-bit proof of work with probability at most
`2^-320`. -/
def CompletenessFor (P : ProverScript) : Prop :=
  ∀ (program : LeanIsaProgram) (input : PublicInput) (execution : Execution program) (ρ : ℕ),
    ValidExecution program input execution → WithinLimits execution →
    execution.committedSize ≤ 2 ^ 30 → 1 ≤ ρ ∧ ρ ≤ 4 →
    Pr{let v ← leanVmArgument.completenessExperiment (P program input execution ρ)
        (program, input) (2 ^ 35)}[v = false] ≤
      (2 : ℝ≥0∞)⁻¹ ^ 256

/-- **Completeness in the random-permutation model**: Fiat-Shamir compilation keeps perfect
interactive completeness. Every honest prover (`IsHonest`), compiled, is complete
(`CompletenessFor`). -/
def Completeness : Prop :=
  ∀ P : ProverScript, IsHonest P → CompletenessFor P

end LeanVM

end

/-!
## The main theorem

leanVM's end statements, one field of `Theorems` each, from the notions above, for the extractor a cost-machine program computes (`LeanVM.extractorComputedBy`, `Security/Snark.lean`). Its knowledge soundness and completeness are the generic notions (`Snark.Argument.KnowledgeSound`, `Snark.Argument.completenessExperiment`) at leanVM's relation and bounds, proved from the generic theorems (`Snark.Statement.Theorems`, `leanvm/Theory/Snark/Theorems.lean`). Its security level (`leanVmSecurityLevel`) is the knowledge-soundness experiment read at `2^120` and `2^123` permutation calls: an adversary breaks knowledge soundness with probability at most `2^-4`, respectively below `1/2`. Its batch knowledge soundness at the same bound follows from these fields (`Zkvm.Statement.Corollaries`, `leanvm/Theory/Zkvm/Corollaries.lean`). `leanvm/Proofs/zkvm/Zkvm.lean` proves `Theorems` for the compiled extractor (`Zkvm.theorems_hold`) with Lean's three axioms. The executable prover's theorems are `executable`'s (`Executable.Statement.Theorems`, `leanvm/Theory/Executable/Theorems.lean`).
-/

@[expose] public section

namespace Zkvm.Statement

open OracleComp in
/-- **The end theorems of leanVM**, for the extractor program, a cost-machine program
(`LeanVM.extractorComputedBy`), named at every use. -/
structure Theorems (leanVmKnowledgeExtractor : Cost.Machine.Program) : Prop where
  /-- leanVM is knowledge sound for the extractor the program computes (`KnowledgeSoundness`). -/
  leanVmKnowledgeSoundness : LeanVM.KnowledgeSoundness
      (LeanVM.extractorComputedBy leanVmKnowledgeExtractor)
  /-- **leanVM's security level**, for the same extractor: in the knowledge-soundness experiment,
  an adversary of at most `2^120` permutation calls makes the verifier accept while the extractor
  returns no valid execution within leanVM's limits with probability at most `2^-4`, and one of at
  most `2^123` calls with probability below `1/2` (`knowledgeSoundnessBound` at those
  counts). -/
  leanVmSecurityLevel :
    (∀ adversary : Snark.Adversary LeanVM.leanVmArgument.Statement,
      Common.QueryCostAtMost adversary Common.permutationCallCost (2 ^ 120) →
      Pr{let o ← LeanVM.leanVmArgument.knowledgeExperiment adversary}[
          o.accepted ∧ ¬ ∃ w, LeanVM.extractorComputedBy leanVmKnowledgeExtractor o.statement
            o.transcript o.proof = some w ∧
            LeanVM.Semantics.ValidExecution o.statement.1 o.statement.2 w ∧ LeanVM.WithinLimits w] ≤
        (2 : ENNReal)⁻¹ ^ 4) ∧
    (∀ adversary : Snark.Adversary LeanVM.leanVmArgument.Statement,
      Common.QueryCostAtMost adversary Common.permutationCallCost (2 ^ 123) →
      Pr{let o ← LeanVM.leanVmArgument.knowledgeExperiment adversary}[
          o.accepted ∧ ¬ ∃ w, LeanVM.extractorComputedBy leanVmKnowledgeExtractor o.statement
            o.transcript o.proof = some w ∧
            LeanVM.Semantics.ValidExecution o.statement.1 o.statement.2 w ∧ LeanVM.WithinLimits w] <
        (2 : ENNReal)⁻¹)
  /-- leanVM is complete for every honest prover: Fiat-Shamir compilation keeps perfect
  interactive completeness (`Completeness`). -/
  leanVmCompleteness : LeanVM.Completeness

end Zkvm.Statement

end
