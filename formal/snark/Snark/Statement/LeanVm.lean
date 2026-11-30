module

public import Snark.Statement.Prover.Prove
public import Common.Statement.Verifier.RoundByRound
public import Snark.Statement.Limits
public import Common.Statement.RandomPermutation
public import VCVio.EvalDist.ProbabilityNotation

/-!
# leanVM: knowledge soundness and completeness

A statement (a program and a public input), the verifier on it, and the end statements in the
random-permutation model (`RandomPermutation.lean`; `statement.tex`, *The setting*),
`LeanVM.KnowledgeSoundness` and `LeanVM.Completeness`, proved by `LeanVM.knowledgeSoundness_holds`
and `completeness_holds` (`statement.tex` says how they reach this model).

The verifier (`leanVmVerifier π`) and the honest prover are written over a permutation `π` in any
monad, Keccak-256 the sponge over `π` (`keccak256With π`); in the model `π` is
`Common.queryPermutation`, and with Keccak-f[1600] in `Id` they are the deployed ones. The
adversary (`RandomPermutationAdversary`) flips private coins and queries `π` and `π⁻¹`, every query
and its answer recorded in order (`Common.loggedOracles`, `Common.OracleQueryLog`), its coins not
counted (`Common.permutationCallCost`); a Keccak-256 evaluation is a sequence of forward queries,
which it makes itself. The experiment (`knowledgeSoundnessExperiment`) is one game: the adversary,
then the verifier on its statement and proof, run against the lazily sampled permutation from no
edge (`Common.runWithRandomPermutation`).

**Knowledge soundness** is stated for a straight-line extractor (`StraightLineExtractor`), which
reads the statement, the proof and the adversary's transcript, and nothing else;
`Snark.Statement.Theorems` (`Theorems.lean`) states it for the extractor a cost-machine program computes
(`LeanVM.extractorComputedBy`, `CostMachine.lean`). **Completeness** is stated for every honest
prover: a prover is a script of its moves against the verifier's program (`ProverScript`), honest
when the interactive run of the verifier program against it accepts for every choice of challenges
(`IsHonest`), and compiled by the standard Fiat-Shamir runner (`runProver`), which owns the
transcript, the Merkle commitments and the nonce search. The executable prover
`LeanVM.Prover.prove` (`Snark/Statement/Prover/Prove.lean`) is such a compiled script
(`ProveRunsExecutableScript`), and `Snark.Statement.Theorems` states its script honest. A proof is
the Rust verifier's `Proof`; its wire encoding is a compression layer, formalized in `snark`
(`statement.tex`).
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec
open Common
  (RandomPermutationOracles OracleQueryLog PermutationQuery PermutationEdges queryPermutation)
open scoped ENNReal

/-! ### The verifier on a statement -/

-- The bytecode the verifier reads (`bytecodeWords`) and the public input as it reads it
-- (`publicInputDigest`) are `LeanIsa.lean`'s, where the encoding is.

/-- **The leanVM verifier** over a permutation `π` in any monad `m`, Keccak-256 the sponge over
`π`: does `proof` show that `program` runs on `input`? -/
def leanVmVerifier {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (program : LeanIsaProgram) (input : PublicInput) (proof : Proof) : m Bool :=
  verifyWith π (bytecodeWords program) (publicInputDigest input) proof

/-- A statement: a program and a public input. -/
abbrev ProgramAndInput : Type := LeanIsaProgram × PublicInput

/-! ### The experiment -/

/-- An adversary in the random-permutation model: a computation with private coins and oracle
access to `π` and `π⁻¹` that outputs a statement and a proof. -/
abbrev RandomPermutationAdversary : Type :=
  OracleComp RandomPermutationOracles (ProgramAndInput × Proof)

/-- **An outcome of the experiment**: the statement and proof the adversary outputs, the
verifier's verdict, and the adversary's transcript. -/
structure ExperimentOutcome where
  /-- The adversary's program. -/
  program : LeanIsaProgram
  /-- Its public input. -/
  input : PublicInput
  /-- Its proof. -/
  proof : Proof
  /-- The verifier accepted the proof. -/
  accepted : Bool
  /-- The adversary's queries and their answers, in order. -/
  transcript : OracleQueryLog

/-- **The random-permutation experiment**: the adversary, its queries recorded
(`Common.loggedOracles`), then the verifier over `π` (`Common.queryPermutation`) on its statement
and proof, the whole game run against the lazily sampled permutation from no edge
(`Common.runWithRandomPermutation`). -/
noncomputable def knowledgeSoundnessExperiment (adversary : RandomPermutationAdversary) :
    ProbComp ExperimentOutcome :=
  Common.runWithRandomPermutation do
    let (((program, input), proof), transcript) ← (simulateQ Common.loggedOracles adversary).run []
    let accepted ← leanVmVerifier queryPermutation program input proof
    return ⟨program, input, proof, accepted, transcript⟩

/-! ### The extractor -/

/-- The permutation queries of a transcript and their answers, oldest first: its coins left out. -/
def permutationQueries (transcript : OracleQueryLog) : List
    (PermutationQuery KeccakState × KeccakState) :=
  transcript.filterMap fun
    | ⟨.inl _, _⟩ => none
    | ⟨.inr q, y⟩ => some (q, y)

/-- **A straight-line extractor**: from the statement (a program and a public input), the
adversary's transcript and the proof, an execution of the program, or none. It reads nothing
else: it neither queries `π` nor runs the adversary again. -/
abbrev StraightLineExtractor : Type :=
  (program : LeanIsaProgram) → PublicInput → OracleQueryLog → Proof → Option (Execution program)

/-! ### Knowledge soundness -/

/-- **The adversary breaks soundness** for the extractor `extractor`: the verifier accepts its
statement and proof, and the execution `extractor` extracts from the transcript and the proof is
not a valid execution of the program on the public input within leanVM's limits (`WithinLimits`; no
execution, `none`, is a break). -/
def BreaksKnowledgeSoundness (extractor : StraightLineExtractor) (outcome : ExperimentOutcome) :
    Prop :=
  outcome.accepted ∧ ¬ ∃ execution,
    extractor outcome.program outcome.input outcome.transcript outcome.proof = some execution ∧
      ValidExecution outcome.program outcome.input execution ∧ WithinLimits execution

/-- **Knowledge soundness in the random-permutation model**, for the extractor `extractor`: an
adversary of at most `Q` queries to `π` and `π⁻¹` (its coins free) breaks soundness with
probability at most `(Q + 2^14) · 2^-125 + 5 (Q + 2^14)² · 2^-256`, `2^-125` the round-by-round
error of every verifier message after its proof of work; `statement.tex` accounts for `2^14`. The
extractor must output some valid execution of the program on the input, not necessarily the one
the proof commits to. -/
def KnowledgeSoundness (extractor : StraightLineExtractor) : Prop :=
  ∀ (adversary : RandomPermutationAdversary) (Q : ℕ),
    Common.QueryCostAtMost adversary Common.permutationCallCost Q →
    Pr{let outcome ← knowledgeSoundnessExperiment adversary}[
        BreaksKnowledgeSoundness extractor outcome] ≤
      (Q + 2 ^ 14 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 125 +
        5 * (Q + 2 ^ 14 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256

/-! ### Completeness -/

/-- **A prover**: from a program, a public input, an execution and the rate exponent `ρ`, a script
of its moves against the verifier's program (`Prover.Script`): the scalars it sends, the words it
commits and its proofs of work, each a function of the challenges and opened rows so far. -/
abbrev ProverScript : Type :=
  (program : LeanIsaProgram) → PublicInput → Execution program → ℕ → Prover.Script Unit

/-- **An honest prover**: on every valid execution within leanVM's limits (`WithinLimits`) and the
verifier's size cap, at every rate exponent `1 ≤ ρ ≤ 4`, its script makes the interactive run of
leanVM's verifier program accept for every choice of the verifier's challenges
(`VerifierProgram.AlwaysAccepts`): perfect interactive completeness, a property of the script
against the verifier program alone. -/
def IsHonest (P : ProverScript) : Prop :=
  ∀ (program : LeanIsaProgram) (input : PublicInput) (execution : Execution program) (ρ : ℕ),
    ValidExecution program input execution → WithinLimits execution →
    execution.committedSize ≤ 2 ^ 30 → 1 ≤ ρ ∧ ρ ≤ 4 →
    (leanVmVerifierProgram (bytecodeWords program) (publicInputDigest input)).AlwaysAccepts
      (P program input execution ρ)

/-- **The prover `P` compiled by Fiat-Shamir**, over a permutation `π` in any monad `m`: the sponge
seeded with the statement (`spongeSeedWith`), then `P`'s script run against the verifier's program
(`Prover.runScript`), which draws every challenge from the sponge, commits every word by its Merkle
root, opens rows with their paths and searches the proof-of-work nonces, `fuel` per proof of work;
`none` if a search finds none. -/
def runProver {m : Type → Type} [Monad m] (P : ProverScript) (π : KeccakState → m KeccakState)
    (program : LeanIsaProgram) (input : PublicInput) (execution : Execution program)
    (ρ fuel : ℕ) : m (Option Proof) := do
  let seed ← spongeSeedWith π (bytecodeWords program) (publicInputDigest input)
  Prover.runScript π (leanVmVerifierProgram (bytecodeWords program) (publicInputDigest input))
    (P program input execution ρ) seed fuel

/-- **The completeness experiment in the random-permutation model**, for the prover `P`: its proof
(`runProver`, at the rate exponent `ρ`, trying `nonceAttemptsPerProofOfWork` nonces per proof of
work), then the verifier's verdict on it, both over `π`, run against the lazily sampled
permutation; no proof is a failure. -/
noncomputable def completenessExperiment (P : ProverScript) (program : LeanIsaProgram)
    (input : PublicInput) (execution : Execution program) (ρ nonceAttemptsPerProofOfWork : ℕ) :
    ProbComp Bool :=
  Common.runWithRandomPermutation do
    match ← runProver P queryPermutation program input execution ρ
        nonceAttemptsPerProofOfWork with
    | none => pure false
    | some proof => leanVmVerifier queryPermutation program input proof

/-- **Completeness for the prover `P`**: trying `2^35` nonces per proof of work, `P`'s proof of an
execution within leanVM's limits (`WithinLimits`) and the verifier's size cap is rejected with
probability at most `2^-256`. Within that cap the widest grind is the bus's, `busGrindingBits` of a
push tree of depth at most `30`, `27` bits, and `2^35 = 2^27 · 2^8` nonces miss a `27`-bit proof of
work with probability at most `2^-320`. -/
def CompletenessFor (P : ProverScript) : Prop :=
  ∀ (program : LeanIsaProgram) (input : PublicInput) (execution : Execution program) (ρ : ℕ),
    ValidExecution program input execution → WithinLimits execution →
    execution.committedSize ≤ 2 ^ 30 → 1 ≤ ρ ∧ ρ ≤ 4 →
    Pr{let v ← completenessExperiment P program input execution ρ (2 ^ 35)}[
        v = false] ≤
      (2 : ℝ≥0∞)⁻¹ ^ 256

/-- **Completeness in the random-permutation model**: Fiat-Shamir compilation keeps perfect
interactive completeness. Every honest prover (`IsHonest`), compiled (`runProver`), is complete
(`CompletenessFor`). -/
def Completeness : Prop :=
  ∀ P : ProverScript, IsHonest P → CompletenessFor P

/-- **The executable prover is a compiled script**: on a valid execution within the verifier's
size cap, at a rate exponent `1 ≤ ρ ≤ 4`, `LeanVM.Prover.prove` over any permutation in any monad
is `runProver` of its script `LeanVM.Prover.executableScript` (`Snark/Statement/Prover/Prove.lean`).
-/
def ProveRunsExecutableScript : Prop :=
  ∀ {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (program : LeanIsaProgram)
    (input : PublicInput) (execution : Execution program) (ρ fuel : ℕ),
    ValidExecution program input execution → execution.committedSize ≤ 2 ^ 30 → 1 ≤ ρ ∧ ρ ≤ 4 →
    Prover.prove π program input execution ρ fuel =
      runProver Prover.executableScript π program input execution ρ fuel

end LeanVM

end
