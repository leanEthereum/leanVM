module

public import Statement.Prover.Prove
public import Statement.Probability

/-!
# leanVM: knowledge soundness and completeness

A statement (a program and a public input), the verifier on it, and the end statements in the
random-permutation model (`Probability.lean`), `LeanVM.KnowledgeSoundness` and
`LeanVM.Completeness`, proved as fields of `Statement.Theorems` by `LeanVM.theorems_hold`.
`Completeness` lets an adversary querying `π` and `π⁻¹` choose the statement, the execution and the
rate.

The verifier (`leanVmVerifier π`) and the honest prover (`LeanVM.Prover.prove`) are written over a
permutation `π` in any monad: in the model `π` is `Rpm.queryPermutation`, and with
Keccak-f[1600] in `Id` they are the deployed ones. `Statement.Theorems` states knowledge soundness
for the extractor a cost-machine program computes (`LeanVM.extractorComputedBy`,
`CostMachine.lean`).
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash

/-! ### The verifier on a statement -/

-- The bytecode the verifier reads (`bytecodeWords`) and the public input as it reads it
-- (`publicInputDigest`) are `LeanIsa.lean`'s, where the encoding is.

/-- **The leanVM verifier** over a permutation `π` in any monad `m`, Keccak-256 the sponge over
`π`: does `proof` show that `program` runs on `input`? -/
def leanVmVerifier {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (program : LeanIsaProgram) (input : PublicInput) (proof : Proof) : m Bool :=
  verifyWith π (bytecodeWords program) (publicInputDigest input) proof

abbrev ProgramAndInput : Type := LeanIsaProgram × PublicInput

/-! ### The committed size -/

/-- **The committed size of an execution**: the number of cells the honest prover commits to, every
committed column at its table's height, the least power of two holding the table's rows (`1` for no
row), and at least `2^9` for the `KECCAK` table (`tableLogFloors`, `Verifier/Layout.lean`). The
memory has three columns of `2^κ` rows (its two limbs and its final counts) and the bytecode's
counts one of `2^logSize` rows (`columnKappas`). Each opcode has a table of one row per instruction
of that opcode the execution executes (`Execution.opcodeCount`), with `13, 13, 7, 14, 14, 16`
committed columns for `XOR`, `MUL_NATIVE`, `SET_CONSTANT`, `DEREF`, `JUMP`, `KECCAK` (of the `KECCAK`
table's `30` committed columns, `14` ride `q_keccak`'s spare slots; its `25` input lanes are
`q_keccak`'s slots, and its output, previous-row and input words and its index are not committed);
and `q_keccak` has `2^6` rows per row of the `KECCAK` table. -/
noncomputable def Semantics.Execution.committedSize {program : LeanIsaProgram}
    (execution : Execution program) : Nat :=
  let height (op : Opcode) : Nat := 2 ^ log2Ceil (execution.opcodeCount op)
  let keccakHeight : Nat := 2 ^ max (log2Ceil (execution.opcodeCount .keccak)) 9
  3 * 2 ^ execution.logMemorySize + 2 ^ program.logSize +
    13 * height .xor + 13 * height .mulNative + 7 * height .setConstant + 14 * height .deref +
    14 * height .jump + 16 * keccakHeight + 2 ^ 6 * keccakHeight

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

/-- **The adversary breaks soundness** for the extractor `extractor`: the verifier accepts its
statement and proof, and the execution `extractor` extracts from the transcript and the proof is
not a valid execution of the program on the public input (no execution, `none`, is a break). -/
def BreaksKnowledgeSoundness (extractor : StraightLineExtractor) (outcome : ExperimentOutcome) :
    Prop :=
  outcome.accepted ∧ ¬ ∃ execution : Execution outcome.program,
    extractor outcome.program outcome.input outcome.transcript outcome.proof = some execution ∧
      ValidExecution outcome.program outcome.input execution

/-- **The knowledge-soundness bound** for `Q` queries to `π` and `π⁻¹`: `2^-125`, the round-by-round
error of every verifier message after its proof of work, for each query and each of the verifier's
own calls, and a quadratic term: `(Q + 2^14) / 2^125 + 5 (Q + 2^14)² / 2^256`. -/
def knowledgeSoundnessBound (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 14) / 2 ^ 125 + 5 * ((Q : Rat) + 2 ^ 14) ^ 2 / 2 ^ 256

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

/-! ### Completeness -/

structure CompletenessChoice where
  program : LeanIsaProgram
  input : PublicInput
  execution : Execution program
  /-- The commitment's rate exponent. -/
  ρ : Nat

/-- **A choice in scope**: a valid execution whose `KECCAK` table holds the run's steps alone,
within the verifier's size cap, at a valid rate. -/
def CompletenessChoice.Valid (c : CompletenessChoice) : Prop :=
  ValidExecution c.program c.input c.execution ∧ c.execution.KeccakRowsExact ∧
    c.execution.committedSize ≤ 2 ^ 30 ∧ 1 ≤ c.ρ ∧ c.ρ ≤ 4

/-- A completeness adversary in the random-permutation model: a computation of the model that
outputs its choice. -/
abbrev CompletenessAdversary : Type := Rpm.Comp CompletenessChoice

def proveAndVerify {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (program : LeanIsaProgram) (input : PublicInput) (prover : m (Option Proof)) : m Bool := do
  match ← prover with
  | none => pure false
  | some proof => leanVmVerifier π program input proof

/-- **The completeness experiment in the random-permutation model**: the adversary's choice, then
the honest prover (`LeanVM.Prover.prove`, `Statement/Prover/Prove.lean`, trying `2^35` nonces per
proof of work) on it and the verifier's verdict on its proof (`proveAndVerify`), all over the same
`π` (`Rpm.queryPermutation`). The outcome is the choice and the verdict. -/
def completenessExperiment (adversary : CompletenessAdversary) :
    Rpm.Comp (CompletenessChoice × Bool) := do
  let choice ← adversary
  let accepted ← proveAndVerify Rpm.queryPermutation choice.program choice.input
    (Prover.prove Rpm.queryPermutation choice.program choice.input choice.execution choice.ρ
      (2 ^ 35))
  return (choice, accepted)

/-- **The completeness bound** for `Q` queries to `π` and `π⁻¹`: `2^-320` for each query of the
adversary and each of the at most `2^52` calls of the honest prover and the verifier to Keccak-256
and Keccak-f[1600] (each may complete a proof of work whose `2^35` nonces all failed), and
`(Q + 2^82)^2 · 2^-508` for building Keccak-256 and Keccak-f[1600] from one permutation, over the
adversary's queries and the at most `2^82` permutation calls of the honest prover and the
verifier: `(Q + 2^52) / 2^320 + (Q + 2^82)² / 2^508`. It is at most `2^-256` at `Q = 0` and below
`1` for every `Q ≤ 2^252`. -/
def completenessBound (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 52) / 2 ^ 320 + ((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508

/-- **Completeness in the random-permutation model**: an adversary of at most `Q` queries to `π`
and `π⁻¹` on every path (its coins free) chooses a program, a public input, an execution and a
rate; against the lazily sampled permutation, the choice is in scope and yet the honest prover's
proof is rejected, or none is made, with probability at most `completenessBound Q` (`2^-256` for a
statement fixed in advance, `Q = 0`). The `2^35` nonces per proof of work cover the widest grind
within the cap, the bus's `27` bits (`busGrindingBits` at depth `30`), and miss it with probability
at most `2^-320`. -/
def Completeness : Prop :=
  ∀ (adversary : CompletenessAdversary) (Q : Nat),
    adversary.QueryCostAtMost Rpm.permutationCallCost Q →
    Rpm.Pr (Rpm.run (completenessExperiment adversary))
        (fun outcome ↦ outcome.1.Valid ∧ outcome.2 = false) ≤
      completenessBound Q

end LeanVM

end
