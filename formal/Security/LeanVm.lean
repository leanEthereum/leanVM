module

public import Spec.LeanVm
public import Security.Probability

/-!
# leanVM: knowledge soundness

A valid execution (`ValidExecution`) and the end statement on a statement and its verifier
(`Spec/LeanVm.lean`) in the random-permutation model (`Probability.lean`),
`LeanVM.KnowledgeSoundness`, proved as a field of `Security.Theorems` by `LeanVM.theorems_hold`.
It depends on no `Spec/Prover/` module: the honest prover enters only completeness
(`LeanVmCompleteness.lean`).

The verifier (`leanVmVerifier π`) is written over a permutation `π` in any monad: in the model `π`
is `Rpm.queryPermutation`. `Security.Theorems` states knowledge soundness for the extractor a
cost-machine program computes (`LeanVM.extractorComputedBy`, `CostMachine.lean`).
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash

/-! ### The experiment -/

/-- An adversary in the random-permutation model: a computation of the model (`Rpm.Comp`: coins,
`π` and `π⁻¹`) that outputs a statement and a proof. -/
abbrev RandomPermutationAdversary : Type := Rpm.Comp (ProgramAndInput × Proof)

structure ExperimentOutcome where
  program : LeanIsaProgram
  input : PublicInput
  proof : Proof
  /-- The verifier accepted the proof. -/
  accepted : Bool
  /-- The adversary's queries and their answers, in order (`Rpm.Log`). -/
  transcript : Rpm.Log

/-- **The random-permutation experiment**: the adversary, each of its queries recorded
(`Rpm.recordQuery`) from an empty transcript, then the verifier over `π` (`Rpm.queryPermutation`)
on its statement and proof. The game is run against the lazily sampled permutation from no edge
(`Rpm.run`). -/
def knowledgeSoundnessExperiment (adversary : RandomPermutationAdversary) :
    Rpm.Comp ExperimentOutcome := do
  let (((program, input), proof), transcript) ← (adversary.interp Rpm.recordQuery).run []
  let accepted ← leanVmVerifier Rpm.queryPermutation program input proof
  return ⟨program, input, proof, accepted, transcript⟩

/-! ### The extractor -/

/-- The permutation queries of a transcript and their answers, oldest first, its coins left out. -/
def permutationQueries (transcript : Rpm.Log) : List (Rpm.PermutationQuery × KeccakState) :=
  transcript.filterMap fun
    | ⟨.coin _, _⟩ => none
    | ⟨.permutation q, y⟩ => some (q, y)

/-- **A straight-line extractor**: from the statement (a program and a public input), the
adversary's transcript (`Rpm.Log`: its coins, its calls of `π` and `π⁻¹` and their answers) and
the proof, an execution of the program, or none. It reads nothing else: it neither queries `π` nor
runs the adversary again. -/
abbrev StraightLineExtractor : Type :=
  (program : LeanIsaProgram) → PublicInput → Rpm.Log → Proof → Option (Execution program)

/-! ### Knowledge soundness -/

/-- **A valid execution** of `program` on `input`: the memory holds the public input
(`HoldsPublicInput`, `Spec/LeanIsa.lean`) and `run` takes the initial registers to the final ones
in exactly `execution.stepCount` steps. -/
def Semantics.ValidExecution (program : LeanIsaProgram) (input : PublicInput)
    (execution : Execution program) : Prop :=
  HoldsPublicInput input execution ∧
    run program execution.memory execution.stepCount Registers.initial =
      some (Registers.final program)

/-- **The adversary breaks soundness** for the extractor `extractor`: the verifier accepts its
statement and proof, and the execution `extractor` extracts from the transcript and the proof is
not a valid execution of the program on the public input (no execution, `none`, is a break). -/
def BreaksKnowledgeSoundness (extractor : StraightLineExtractor) (outcome : ExperimentOutcome) :
    Prop :=
  outcome.accepted ∧ ¬ ∃ execution : Execution outcome.program,
    extractor outcome.program outcome.input outcome.transcript outcome.proof = some execution ∧
      ValidExecution outcome.program outcome.input execution

/-- **The knowledge-soundness bound** for `Q` queries to `π` and `π⁻¹`: `2^-128`, the round-by-round
error of every verifier message after its proof of work, for each query and each of the verifier's
own calls, and a quadratic term: `(Q + 2^14) / 2^128 + (Q + 2^14)² / 2^255`. -/
def knowledgeSoundnessBound (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 14) / 2 ^ 128 + ((Q : Rat) + 2 ^ 14) ^ 2 / 2 ^ 255

/-- **Knowledge soundness in the random-permutation model**, for the extractor `extractor`: an
adversary of at most `Q` queries to `π` and `π⁻¹` on every path (`Rpm.permutationCallCost`, its
coins free) breaks soundness, against the lazily sampled permutation, with probability at most
`knowledgeSoundnessBound Q`. The extractor must output some valid execution of the program on the
input, not necessarily the one the proof commits to. -/
def KnowledgeSoundness (extractor : StraightLineExtractor) : Prop :=
  ∀ (adversary : RandomPermutationAdversary) (Q : Nat),
    adversary.QueryCostAtMost Rpm.permutationCallCost Q →
    Rpm.Pr (Rpm.run (knowledgeSoundnessExperiment adversary))
        (BreaksKnowledgeSoundness extractor) ≤
      knowledgeSoundnessBound Q

end LeanVM

end
