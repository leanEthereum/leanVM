module

public import Zkvm.Statement.LeanVmSpec
public import Zkvm.Statement.CostMachine
public import Iop.Statement.Verifier.Interact
public import VCVio.EvalDist.ProbabilityNotation

/-!
# leanVM: knowledge soundness and completeness

leanVM's argument is `leanVmArgument` (`LeanVmSpec.lean`), an instance of the generic Fiat-Shamir argument (`Snark.Argument`, `snark/Snark/Statement/Compiler/Snark.lean`). Its end statements, in the random-permutation model (`Common/Statement/RandomPermutation.lean`), are the generic notions at leanVM's relation and bounds, proved by `LeanVM.knowledgeSoundness_holds` and `completeness_holds`.

**Knowledge soundness** (`KnowledgeSoundness`) is `Snark.Argument.KnowledgeSound` of `leanVmArgument` for the relation of a valid execution within leanVM's limits (`ValidExecution`, `WithinLimits`) at the bound `knowledgeSoundnessBound`, for a straight-line extractor (`StraightLineExtractor`, `CostMachine.lean`), which reads the statement, the proof and the adversary's transcript, and nothing else. `Zkvm.Statement.Theorems` (`Theorems.lean`) states it for the extractor a cost-machine program computes (`LeanVM.extractorComputedBy`, `CostMachine.lean`).

**Completeness** (`Completeness`) is stated for every honest prover: a prover is a script of its moves against the verifier's program (`ProverScript`), honest when the interactive run of the argument's program against it accepts for every choice of challenges (`IsHonest`). Compiled by the argument's prover (`Snark.Argument.prover`), which owns the transcript, the Merkle commitments and the nonce search, it is rejected in the generic completeness experiment (`Snark.Argument.completenessExperiment`) with probability at most `2^-256` (`CompletenessFor`). The executable prover `LeanVM.Prover.prove` is such a compiled script (`ProveRunsExecutableScript`, `executable/Executable/Statement/ExecutableProver.lean`), and `Executable.Statement.Theorems` (`executable/Executable/Statement/Theorems.lean`) states its script honest.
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
