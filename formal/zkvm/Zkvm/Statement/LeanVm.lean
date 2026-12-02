module

public import Zkvm.Statement.Verifier.Lib
public import Zkvm.Statement.Encoding
public import Zkvm.Statement.Limits
public import Snark.Statement.Compiler.Snark
public import Iop.Statement.Verifier.RoundByRound
public import Common.Statement.RandomPermutation
public import VCVio.EvalDist.ProbabilityNotation

/-!
# leanVM: knowledge soundness and completeness

leanVM is a Fiat-Shamir argument (`leanVmArgument`), an instance of snark's generic one (`Snark.Argument`, `snark/Snark/Statement/Compiler/Snark.lean`): a statement is a program and a public input (`ProgramAndInput`), the sponge is seeded from the version tag, the bytecode and the public input (`leanVmSeeding`), and the verifier program is leanVM's (`leanVmVerifierProgram`). The verifier (`leanVmVerifier π`) is the argument's (`Snark.Argument.verifier`), over a permutation `π` in any monad: in the model `π` is `Common.queryPermutation`, and with Keccak-f[1600] in `Id` it is the deployed one.

The end statements, in the random-permutation model (`Common/Statement/RandomPermutation.lean`), are the generic notions at leanVM's relation and bounds, proved by `LeanVM.knowledgeSoundness_holds` and `completeness_holds`.

**Knowledge soundness** (`KnowledgeSoundness`) is `Snark.Argument.KnowledgeSound` of `leanVmArgument` for the relation of a valid execution within leanVM's limits (`ValidExecution`, `WithinLimits`) at the bound `knowledgeSoundnessBound`, for a straight-line extractor (`StraightLineExtractor`), which reads the statement, the proof and the adversary's transcript, and nothing else. `Zkvm.Statement.Theorems` (`Theorems.lean`) states it for the extractor a cost-machine program computes (`LeanVM.extractorComputedBy`, `CostMachine.lean`).

**Completeness** (`Completeness`) is stated for every honest prover: a prover is a script of its moves against the verifier's program (`ProverScript`), honest when the interactive run of the argument's program against it accepts for every choice of challenges (`IsHonest`). Compiled by the argument's prover (`Snark.Argument.prover`), which owns the transcript, the Merkle commitments and the nonce search, it is rejected in the generic completeness experiment (`Snark.Argument.completenessExperiment`) with probability at most `2^-256` (`CompletenessFor`). The executable prover `LeanVM.Prover.prove` is such a compiled script (`ProveRunsExecutableScript`, `executable/Executable/Statement/ExecutableProver.lean`), and `Executable.Statement.Theorems` (`executable/Executable/Statement/Theorems.lean`) states its script honest.

**Adaptive completeness**: an adversary querying `π` and `π⁻¹` chooses the statement, the execution and the rate (`CompletenessChoice`), and the honest prover `LeanVM.Prover.prove` proves it; the choice is in scope (`CompletenessChoice.Valid`) and yet the proof is rejected, or none is made (`proveAndVerify`), with probability at most `completenessBound Q`. The choice, the prover then the verifier and the bound are here; the experiment and the statement (`LeanVM.AdaptiveCompleteness`) run the executable prover, so they are `executable`'s (`executable/Executable/Statement/AdaptiveCompleteness.lean`), as is the guest's form (`GuestProverComplete`).
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol Iop Snark Common
  Common.Parameters
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Common.KeccakHash
open OracleComp OracleSpec
open scoped ENNReal

/-! ### leanVM as a Fiat-Shamir argument -/

-- The bytecode the verifier reads (`bytecodeWords`) and the public input as it reads it
-- (`publicInputDigest`) are `Encoding.lean`'s.

/-- A statement: a program and a public input. -/
abbrev ProgramAndInput : Type := LeanIsaProgram × PublicInput

/-- **The seeding of leanVM's sponge**: the IV's preimage is the version tag then the bytecode's
words as bytes, the public digest the public input's. -/
def leanVmSeeding : Seeding ProgramAndInput where
  ivPreimage x := versionTag ++ (bytecodeWords x.1).flatMap K.toBytes
  publicDigest x := publicInputDigest x.2

/-- **leanVM as a Fiat-Shamir argument**: its statements, its seeding, and leanVM's verifier
program of the statement's bytecode and public digest. -/
def leanVmArgument : Argument where
  Statement := ProgramAndInput
  seeding := leanVmSeeding
  program x := leanVmVerifierProgram (bytecodeWords x.1) (publicInputDigest x.2)

/-- **The leanVM verifier** over a permutation `π` in any monad `m`, Keccak-256 the sponge over
`π`: does `proof` show that `program` runs on `input`? The argument's verifier: the sponge seeded
from the statement, then the verifier program run on the proof. -/
def leanVmVerifier {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (program : LeanIsaProgram) (input : PublicInput) (proof : Proof) : m Bool :=
  leanVmArgument.verifier π (program, input) proof

/-! ### Knowledge soundness -/

/-- **A straight-line extractor**: from the statement (a program and a public input), the
adversary's transcript and the proof, an execution of the program, or none. It reads nothing
else: it neither queries `π` nor runs the adversary again. -/
abbrev StraightLineExtractor : Type :=
  Snark.StraightLineExtractor ProgramAndInput fun x ↦ Execution x.1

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

/-! ### Adaptive completeness

The choice an adversary makes, the prover then the verifier, and the bound of adaptive
completeness. The experiment and the statement, `LeanVM.adaptiveCompletenessExperiment` and
`LeanVM.AdaptiveCompleteness`, run the executable prover `LeanVM.Prover.prove`, and are
`executable`'s (`executable/Executable/Statement/AdaptiveCompleteness.lean`). -/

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
