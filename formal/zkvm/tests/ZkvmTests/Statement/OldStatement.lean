import Zkvm.Statement.Theorems
import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# leanVM's end statements before they were the generic argument's

`Zkvm/Statement/LeanVm.lean` states leanVM's knowledge soundness and completeness as the generic Fiat-Shamir argument's (`Snark.Argument`) at `LeanVM.leanVmArgument`. Here are the statements as they read before, verbatim, each name with an `Old` suffix: leanVM's own verifier, experiment, outcome, adversary and extractor shape. Each is proved equivalent to its new form, for every extractor and every prover; an extractor of the old, curried shape is one of the new through `uncurry` (and back through `curry`).
-/

namespace ZkvmTests.Statement.OldStatement

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol Iop Snark
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec
open Common
  (RandomPermutationOracles OracleQueryLog PermutationQuery PermutationEdges queryPermutation)
open scoped ENNReal

/-! ## The old statements, verbatim -/

/-- **The leanVM verifier** over a permutation `π` in any monad `m`, Keccak-256 the sponge over
`π`: does `proof` show that `program` runs on `input`? -/
def leanVmVerifierOld {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (program : LeanIsaProgram) (input : PublicInput) (proof : Proof) : m Bool :=
  verifyWith π (bytecodeWords program) (publicInputDigest input) proof

/-- An adversary in the random-permutation model: a computation with private coins and oracle
access to `π` and `π⁻¹` that outputs a statement and a proof. -/
abbrev RandomPermutationAdversaryOld : Type :=
  OracleComp RandomPermutationOracles (ProgramAndInput × Proof)

/-- **An outcome of the experiment**: the statement and proof the adversary outputs, the
verifier's verdict, and the adversary's transcript. -/
structure ExperimentOutcomeOld where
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
noncomputable def knowledgeSoundnessExperimentOld (adversary : RandomPermutationAdversaryOld) :
    ProbComp ExperimentOutcomeOld :=
  Common.runWithRandomPermutation do
    let (((program, input), proof), transcript) ← (simulateQ Common.loggedOracles adversary).run []
    let accepted ← leanVmVerifierOld queryPermutation program input proof
    return ⟨program, input, proof, accepted, transcript⟩

/-- **A straight-line extractor**: from the statement (a program and a public input), the
adversary's transcript and the proof, an execution of the program, or none. It reads nothing
else: it neither queries `π` nor runs the adversary again. -/
abbrev StraightLineExtractorOld : Type :=
  (program : LeanIsaProgram) → PublicInput → OracleQueryLog → Proof → Option (Execution program)

/-- **The adversary breaks soundness** for the extractor `extractor`: the verifier accepts its
statement and proof, and the execution `extractor` extracts from the transcript and the proof is
not a valid execution of the program on the public input within leanVM's limits (`WithinLimits`; no
execution, `none`, is a break). -/
def BreaksKnowledgeSoundnessOld (extractor : StraightLineExtractorOld)
    (outcome : ExperimentOutcomeOld) : Prop :=
  outcome.accepted ∧ ¬ ∃ execution,
    extractor outcome.program outcome.input outcome.transcript outcome.proof = some execution ∧
      ValidExecution outcome.program outcome.input execution ∧ WithinLimits execution

/-- **Knowledge soundness in the random-permutation model**, for the extractor `extractor`: an
adversary of at most `Q` queries to `π` and `π⁻¹` (its coins free) breaks soundness with
probability at most `knowledgeSoundnessBound Q`. The extractor must output some valid execution
of the program on the input, not necessarily the one the proof commits to. -/
def KnowledgeSoundnessOld (extractor : StraightLineExtractorOld) : Prop :=
  ∀ (adversary : RandomPermutationAdversaryOld) (Q : ℕ),
    Common.QueryCostAtMost adversary Common.permutationCallCost Q →
    Pr{let outcome ← knowledgeSoundnessExperimentOld adversary}[
        BreaksKnowledgeSoundnessOld extractor outcome] ≤
      knowledgeSoundnessBound Q

/-- **An honest prover**: on every valid execution within leanVM's limits (`WithinLimits`) and the
verifier's size cap, at every rate exponent `1 ≤ ρ ≤ 4`, its script makes the interactive run of
leanVM's verifier program accept for every choice of the verifier's challenges
(`VerifierProgram.AlwaysAccepts`): perfect interactive completeness, a property of the script
against the verifier program alone. -/
def IsHonestOld (P : ProverScript) : Prop :=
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
def runProverOld {m : Type → Type} [Monad m] (P : ProverScript) (π : KeccakState → m KeccakState)
    (program : LeanIsaProgram) (input : PublicInput) (execution : Execution program)
    (ρ fuel : ℕ) : m (Option Proof) := do
  let seed ← spongeSeedWith π (bytecodeWords program) (publicInputDigest input)
  Prover.runScript π (leanVmVerifierProgram (bytecodeWords program) (publicInputDigest input))
    (P program input execution ρ) seed fuel

/-- **The completeness experiment in the random-permutation model**: the prover `prover`, then the
verifier's verdict on its proof of `program` on `input`, both over `π`, run against the lazily
sampled permutation; no proof is a failure. -/
noncomputable def completenessExperimentOld (program : LeanIsaProgram) (input : PublicInput)
    (prover : OracleComp RandomPermutationOracles (Option Proof)) : ProbComp Bool :=
  Common.runWithRandomPermutation do
    match ← prover with
    | none => pure false
    | some proof => leanVmVerifierOld queryPermutation program input proof

/-- **Completeness for the prover `P`**: trying `2^35` nonces per proof of work, `P`'s proof of an
execution within leanVM's limits (`WithinLimits`) and the verifier's size cap is rejected with
probability at most `2^-256`. Within that cap the widest grind is the bus's, `busGrindingBits` of a
push tree of depth at most `30`, `27` bits, and `2^35 = 2^27 · 2^8` nonces miss a `27`-bit proof of
work with probability at most `2^-320`. -/
def CompletenessForOld (P : ProverScript) : Prop :=
  ∀ (program : LeanIsaProgram) (input : PublicInput) (execution : Execution program) (ρ : ℕ),
    ValidExecution program input execution → WithinLimits execution →
    execution.committedSize ≤ 2 ^ 30 → 1 ≤ ρ ∧ ρ ≤ 4 →
    Pr{let v ← completenessExperimentOld program input
        (runProverOld P queryPermutation program input execution ρ (2 ^ 35))}[v = false] ≤
      (2 : ℝ≥0∞)⁻¹ ^ 256

/-- **Completeness in the random-permutation model**: Fiat-Shamir compilation keeps perfect
interactive completeness. Every honest prover (`IsHonest`), compiled (`runProver`), is complete
(`CompletenessFor`). -/
def CompletenessOld : Prop :=
  ∀ P : ProverScript, IsHonestOld P → CompletenessForOld P

/-- **The executable prover is a compiled script**: on a valid execution within the verifier's
size cap, at a rate exponent `1 ≤ ρ ≤ 4`, `LeanVM.Prover.prove` over any permutation in any monad
is `runProver` of its script `LeanVM.Prover.executableScript` (`Zkvm/Statement/Prover/Prove.lean`).
-/
def ProveRunsExecutableScriptOld : Prop :=
  ∀ {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (program : LeanIsaProgram)
    (input : PublicInput) (execution : Execution program) (ρ fuel : ℕ),
    ValidExecution program input execution → execution.committedSize ≤ 2 ^ 30 → 1 ≤ ρ ∧ ρ ≤ 4 →
    Prover.prove π program input execution ρ fuel =
      runProverOld Prover.executableScript π program input execution ρ fuel

/-! ## The extractor shapes -/

/-- An old, curried extractor as a new one. -/
def uncurry (extractor : StraightLineExtractorOld) : StraightLineExtractor :=
  fun x transcript proof ↦ extractor x.1 x.2 transcript proof

/-- A new extractor as an old, curried one. -/
def curry (extractor : StraightLineExtractor) : StraightLineExtractorOld :=
  fun program input transcript proof ↦ extractor (program, input) transcript proof

theorem uncurry_curry (extractor : StraightLineExtractor) : uncurry (curry extractor) = extractor :=
  rfl

theorem curry_uncurry (extractor : StraightLineExtractorOld) :
    curry (uncurry extractor) = extractor :=
  rfl

/-! ## The equivalences -/

/-- The verifier is the old one. -/
theorem leanVmVerifier_eq {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (program : LeanIsaProgram) (input : PublicInput) (proof : Proof) :
    leanVmVerifier π program input proof = leanVmVerifierOld π program input proof :=
  rfl

/-- An outcome of the generic experiment as an old one. -/
def toOld (o : Snark.Outcome leanVmArgument.Statement) : ExperimentOutcomeOld :=
  ⟨o.statement.1, o.statement.2, o.proof, o.accepted, o.transcript⟩

/-- The lazy permutation's run of a mapped game is the mapped run. -/
theorem runWithRandomPermutation_map {α β : Type} (f : α → β)
    (G : OracleComp Common.RandomPermutationOracles α) :
    f <$> Common.runWithRandomPermutation G = Common.runWithRandomPermutation (f <$> G) := by
  simp only [Common.runWithRandomPermutation, simulateQ_map, StateT.run'_eq, StateT.run_map,
    Functor.map_map]

/-- The old experiment is the generic one's outcomes read as old ones. -/
theorem knowledgeSoundnessExperimentOld_eq (adversary : RandomPermutationAdversaryOld) :
    knowledgeSoundnessExperimentOld adversary =
      toOld <$> leanVmArgument.knowledgeExperiment adversary := by
  unfold knowledgeSoundnessExperimentOld Snark.Argument.knowledgeExperiment
  rw [runWithRandomPermutation_map]
  refine congrArg _ ?_
  simp only [map_bind, map_pure, toOld]
  rfl

/-- **Knowledge soundness is unchanged**, for every old extractor. -/
theorem knowledgeSoundness_iff (extractor : StraightLineExtractorOld) :
    KnowledgeSoundnessOld extractor ↔ KnowledgeSoundness (uncurry extractor) := by
  refine forall_congr' fun adversary ↦ forall_congr' fun Q ↦ imp_congr_right fun _ ↦ ?_
  rw [knowledgeSoundnessExperimentOld_eq, prEvent_map]
  rfl

/-- **Knowledge soundness is unchanged**, for every new extractor. -/
theorem knowledgeSoundness_iff' (extractor : StraightLineExtractor) :
    KnowledgeSoundness extractor ↔ KnowledgeSoundnessOld (curry extractor) :=
  (knowledgeSoundness_iff (curry extractor)).symm

/-- **Honesty is unchanged**, for every prover. -/
theorem isHonest_iff (P : ProverScript) : IsHonestOld P ↔ IsHonest P :=
  Iff.rfl

/-- **Completeness for a prover is unchanged**, for every prover. -/
theorem completenessFor_iff (P : ProverScript) : CompletenessForOld P ↔ CompletenessFor P :=
  Iff.rfl

/-- **Completeness is unchanged.** -/
theorem completeness_iff : CompletenessOld ↔ Completeness :=
  forall_congr' fun P ↦ imp_congr (isHonest_iff P) (completenessFor_iff P)

/-- **The executable prover's statement is unchanged.** -/
theorem proveRunsExecutableScript_iff :
    ProveRunsExecutableScriptOld ↔ ProveRunsExecutableScript :=
  Iff.rfl

/-- info: 'ZkvmTests.Statement.OldStatement.knowledgeSoundness_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms knowledgeSoundness_iff

/-- info: 'ZkvmTests.Statement.OldStatement.knowledgeSoundness_iff'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms knowledgeSoundness_iff'

/-- info: 'ZkvmTests.Statement.OldStatement.isHonest_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isHonest_iff

/-- info: 'ZkvmTests.Statement.OldStatement.completenessFor_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms completenessFor_iff

/-- info: 'ZkvmTests.Statement.OldStatement.completeness_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms completeness_iff

/-- info: 'ZkvmTests.Statement.OldStatement.proveRunsExecutableScript_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms proveRunsExecutableScript_iff

end ZkvmTests.Statement.OldStatement
