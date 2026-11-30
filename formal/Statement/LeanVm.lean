module

public import Statement.Prover.Prove
public import Statement.RandomPermutation
public import VCVio.EvalDist.ProbabilityNotation

/-!
# leanVM: knowledge soundness and completeness

A statement (a program and a public input), the verifier on it, and the end statements in the
random-permutation model (`RandomPermutation.lean`; `statement.tex`, *The setting*),
`LeanVM.KnowledgeSoundness`, `LeanVM.Completeness` and `LeanVM.AdaptiveCompleteness`, proved by
`LeanVM.knowledgeSoundness_holds`, `completeness_holds` and `adaptiveCompleteness_holds`
(`statement.tex` says how they reach this model). `AdaptiveCompleteness` lets an adversary querying
`π` and `π⁻¹` choose the statement, the execution and the rate; it implies `Completeness`
(`LeanVM.completeness_of_adaptiveCompleteness`).

The verifier (`leanVmVerifier π`) and the honest prover (`LeanVM.Prover.prove`) are written over a
permutation `π` in any monad: in the model `π` is `Common.queryPermutation`, and with
Keccak-f[1600] in `Id` they are the deployed ones. `Statement.Theorems` states knowledge soundness
for the extractor a cost-machine program computes (`LeanVM.extractorComputedBy`,
`CostMachine.lean`).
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

/-! ### The committed size -/

/-- **The committed size of an execution**: the number of cells the honest prover commits to, every
committed column at its table's height, the least power of two holding the table's rows (`1` for no
row), and at least `2^9` for the `KECCAK` table (`tableLogFloors`, `Verifier/Layout.lean`). The
memory has three columns of `2^κ` rows (its two limbs and its final counts), and the bytecode's
counts one of `2^logSize` rows (`columnKappas`). Each opcode has a table of one row per instruction
of that opcode the execution executes (`Execution.opcodeCount`), with `13, 13, 7, 14, 14, 28`
committed columns for `XOR`, `MUL_NATIVE`, `SET_CONSTANT`, `DEREF`, `JUMP`, `KECCAK` (of the
`KECCAK` table's `92` columns, the `25` input lanes and `14` more ride `q_keccak`'s slots and the
`25` output lanes are not committed); and `q_keccak` has `2^6` rows per row of the `KECCAK`
table. -/
noncomputable def Semantics.Execution.committedSize {program : LeanIsaProgram}
    (execution : Execution program) : ℕ :=
  let height (op : Opcode) : ℕ := 2 ^ Nat.clog 2 (execution.opcodeCount op)
  let keccakHeight : ℕ := 2 ^ max (Nat.clog 2 (execution.opcodeCount .keccak)) 9
  3 * 2 ^ execution.logMemorySize + 2 ^ program.logSize +
    13 * height .xor + 13 * height .mulNative + 7 * height .setConstant + 14 * height .deref +
    14 * height .jump + 28 * keccakHeight + 2 ^ 6 * keccakHeight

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
not a valid execution of the program on the public input (no execution, `none`, is a break). -/
def BreaksKnowledgeSoundness (extractor : StraightLineExtractor) (outcome : ExperimentOutcome) :
    Prop :=
  outcome.accepted ∧ ¬ ∃ execution,
    extractor outcome.program outcome.input outcome.transcript outcome.proof = some execution ∧
      ValidExecution outcome.program outcome.input execution

/-- **The knowledge-soundness bound** for `Q` queries to `π` and `π⁻¹`: `2^-125`, the round-by-round
error of every verifier message after its proof of work, for each query and each of the verifier's
own calls, and a quadratic term; `statement.tex` accounts for `2^14`. -/
noncomputable def knowledgeSoundnessBound (Q : ℕ) : ℝ≥0∞ :=
  (Q + 2 ^ 14 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 125 + 5 * (Q + 2 ^ 14 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256

/-- **Knowledge soundness in the random-permutation model**, for the extractor `extractor`: an
adversary of at most `Q` queries to `π` and `π⁻¹` (its coins free) breaks soundness with
probability at most `knowledgeSoundnessBound Q`. The extractor must output some valid execution
of the program on the input, not necessarily the one the proof commits to. -/
def KnowledgeSoundness (extractor : StraightLineExtractor) : Prop :=
  ∀ (adversary : RandomPermutationAdversary) (Q : ℕ),
    Common.QueryCostAtMost adversary Common.permutationCallCost Q →
    Pr{let outcome ← knowledgeSoundnessExperiment adversary}[
        BreaksKnowledgeSoundness extractor outcome] ≤
      knowledgeSoundnessBound Q

/-! ### Completeness -/

/-- **The completeness experiment in the random-permutation model**: the prover `prover`, then the
verifier's verdict on its proof of `program` on `input`, both over `π`, run against the lazily
sampled permutation; no proof is a failure. -/
noncomputable def completenessExperiment (program : LeanIsaProgram) (input : PublicInput)
    (prover : OracleComp RandomPermutationOracles (Option Proof)) : ProbComp Bool :=
  Common.runWithRandomPermutation do
    match ← prover with
    | none => pure false
    | some proof => leanVmVerifier queryPermutation program input proof

/-- **Completeness in the random-permutation model**: trying `2^35` nonces per proof of work, the
honest prover's (`LeanVM.Prover.prove`, `Statement/Prover/Prove.lean`) proof of an execution
within the verifier's size cap is rejected with probability at most `2^-256`. Within that cap the
widest grind is the bus's, `busGrindingBits` of a push tree of depth at most `30`, `27` bits, and
`2^35 = 2^27 · 2^8` nonces miss a `27`-bit proof of work with probability at most `2^-320`. -/
def Completeness : Prop :=
  ∀ (program : LeanIsaProgram) (input : PublicInput) (execution : Execution program) (ρ : ℕ),
    ValidExecution program input execution → execution.committedSize ≤ 2 ^ 30 → 1 ≤ ρ ∧ ρ ≤ 4 →
    Pr{let v ← completenessExperiment program input
        (Prover.prove queryPermutation program input execution ρ (2 ^ 35))}[v = false] ≤
      (2 : ℝ≥0∞)⁻¹ ^ 256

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
