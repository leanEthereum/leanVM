module

public import Spec.Iop.Verifier.Program
public import Spec.Snark.Prover.Run
public import Security.Permutation
public import Spec.Zkvm.Limits
public import Security.CostMachine
public import Spec.Zkvm.Verifier.Announced

/-!
# The SNARK notion for leanISA

The third of `Security`'s four parts (leanISA, the permutation model, the SNARK notion for leanISA, the main theorem): what it means for an argument to be a SNARK for leanISA in the random-permutation model (`Security/Permutation.lean`), the notion the main theorem (`Security/LeanVm.lean`) says leanVM meets. Two sections: the generic notion, for any Fiat-Shamir argument (namespace `Snark`); and leanISA's statements, relation, limits and the extractor a cost-machine program computes (`Security/CostMachine.lean`).

**The argument.** A Fiat-Shamir argument (`Argument`) has statements `x`, a verifier program `program x` per statement (the verifier language, `Spec/Iop/Verifier/Program.lean`), and a seeding of the sponge from the statement (`Seeding`): the IV is Keccak-256 of the statement's preimage bytes, the seed the permutation of the IV and the statement's public digest. Over a permutation `π`, the verifier seeds the sponge and runs the program on the proof (`runProof`, every challenge squeezed from the sponge, every commitment a Merkle root, every opening authenticated); a script (`Prover.Script`) is compiled by the standard runner (`Prover.runScript`, `Spec/Snark/Prover/Run.lean`), which owns the transcript, the Merkle trees and the nonce searches.

**The model** is the random-permutation model (`Rpm`): the adversary flips coins and queries `π` and `π⁻¹`, its transcript recorded (`Rpm.Log`); the experiment runs it, then the verifier on its statement and proof (`Argument.knowledgeExperiment`), and the game is run against one lazily sampled permutation (`Rpm.run`), its probabilities in `Rat` (`Rpm.Pr`). Knowledge soundness (`Argument.KnowledgeSound`) is for a straight-line extractor, which reads the statement, the proof and the adversary's transcript (its permutation queries `permutationQueries`), nothing else. Completeness (`Argument.completenessExperiment`) compiles a script by the argument's prover and runs the verifier on its proof.
-/

@[expose] public section

namespace Snark

open Common.Parameters Common Common.Transcript Iop Common.Parameters
open Common.KeccakHash
open Iop.Prover (Script)

/-! ## The argument -/

/-- **The seeding of the sponge from a statement**: the IV is Keccak-256 of `ivPreimage x`, the
seed the permutation of the IV and `publicDigest x` (`seedInput`). -/
structure Seeding (X : Type) where
  /-- The bytes hashed to the IV. -/
  ivPreimage : X → Bytes
  /-- The digest absorbed beside the IV. -/
  publicDigest : X → Digest256

/-- The seed of `x` over the permutation `π`. -/
def Seeding.seedWith {X : Type} (σ : Seeding X) {m : Type → Type} [Monad m]
    (π : KeccakState → m KeccakState) (x : X) : m KeccakState := do
  let iv ← keccak256With π (σ.ivPreimage x)
  π (seedInput iv (σ.publicDigest x))

/-- **A Fiat-Shamir argument**: statements, their seeding, and a verifier program per statement. -/
structure Argument where
  /-- The statements. -/
  Statement : Type
  /-- The sponge's seeding from a statement. -/
  seeding : Seeding Statement
  /-- The verifier program of a statement. -/
  program : Statement → VerifierProgram Bool

namespace Argument

variable (A : Argument)

/-- **The verifier** over a permutation `π` in any monad: the seed, then the program on the
proof. -/
def verifier {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (x : A.Statement)
    (proof : Proof) : m Bool := do
  let seed ← A.seeding.seedWith π x
  runProof π (A.program x) seed proof

/-- **A script compiled** over a permutation `π`: the seed, then the script run against the
program (`Prover.runScript`), `fuel` nonces per proof of work; `none` if a search finds none. -/
def prover {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (script : Script Unit)
    (x : A.Statement) (fuel : Nat) : m (Option Proof) := do
  let seed ← A.seeding.seedWith π x
  Prover.runScript π (A.program x) script seed fuel

end Argument

/-! ## Knowledge soundness -/

/-- An adversary: a computation of the model (`Rpm.Comp`: coins, `π` and `π⁻¹`) that outputs a
statement and a proof. -/
abbrev Adversary (X : Type) : Type := Rpm.Comp (X × Proof)

/-- An outcome of the experiment: the statement and proof, the verdict, and the adversary's
transcript. -/
structure Outcome (X : Type) where
  /-- The adversary's statement. -/
  statement : X
  /-- Its proof. -/
  proof : Proof
  /-- The verifier accepted the proof. -/
  accepted : Bool
  /-- The adversary's queries and their answers, in order (`Rpm.Log`). -/
  transcript : Rpm.Log

/-- **A straight-line extractor**: from the statement, the adversary's transcript (`Rpm.Log`: its
coins, its calls of `π` and `π⁻¹` and their answers) and the proof, a witness, or none. -/
abbrev StraightLineExtractor (X : Type) (W : X → Type) : Type :=
  (x : X) → Rpm.Log → Proof → Option (W x)

/-- **An extractor returns only witnesses**: whatever it returns on a statement, on any transcript
and any proof, accepted or not, is a witness of `Relation` for the statement. -/
def ReturnsValidWitnesses {X : Type} {W : X → Type} (Relation : (x : X) → W x → Prop)
    (extractor : StraightLineExtractor X W) : Prop :=
  ∀ x transcript proof w, extractor x transcript proof = some w → Relation x w

/-- **The experiment**: the adversary, each of its queries recorded (`Rpm.recordQuery`) from an
empty transcript, then the verifier over `π` (`Rpm.queryPermutation`) on its statement and proof.
The game is run against the lazily sampled permutation from no edge (`Rpm.run`). -/
def Argument.knowledgeExperiment (A : Argument) (adversary : Adversary A.Statement) :
    Rpm.Comp (Outcome A.Statement) := do
  let ((x, proof), transcript) ← (adversary.interp Rpm.recordQuery).run []
  let accepted ← A.verifier Rpm.queryPermutation x proof
  return ⟨x, proof, accepted, transcript⟩

/-- **Knowledge soundness**, for the extractor `extractor` and the relation `Relation`: an
adversary of at most `Q` queries to `π` and `π⁻¹` on every path (`Rpm.permutationCallCost`, its
coins free) makes the verifier accept while the extractor returns no witness of the relation,
against the lazily sampled permutation, with probability at most `bound Q`. -/
def Argument.KnowledgeSound (A : Argument) {W : A.Statement → Type}
    (Relation : (x : A.Statement) → W x → Prop) (extractor : StraightLineExtractor A.Statement W)
    (bound : Nat → Rat) : Prop :=
  ∀ (adversary : Adversary A.Statement) (Q : Nat),
    adversary.QueryCostAtMost Rpm.permutationCallCost Q →
    Rpm.Pr (Rpm.run (A.knowledgeExperiment adversary)) (fun o ↦
        o.accepted ∧ ¬ ∃ w, extractor o.statement o.transcript o.proof = some w ∧
          Relation o.statement w) ≤
      bound Q

/-! ## Completeness -/

/-- **The completeness experiment** for the script `script` on the statement `x`: its compiled
proof, `fuel` nonces per proof of work, then the verifier's verdict on it, both over `π`
(`Rpm.queryPermutation`); no proof is a failure. It is run against the lazily sampled permutation
(`Rpm.run`). -/
def Argument.completenessExperiment (A : Argument) (script : Script Unit) (x : A.Statement)
    (fuel : Nat) : Rpm.Comp Bool := do
  match ← A.prover Rpm.queryPermutation script x fuel with
  | none => pure false
  | some proof => A.verifier Rpm.queryPermutation x proof

/-! ## The transcript's permutation queries -/

/-- The permutation queries of a transcript and their answers, oldest first, its coins left out. -/
def permutationQueries (transcript : Rpm.Log) : List (Rpm.PermutationQuery × KeccakState) :=
  transcript.filterMap fun
    | ⟨.coin _, _⟩ => none
    | ⟨.permutation q, y⟩ => some (q, y)

end Snark

end

/-!
## leanISA's SNARK: statements, relation and the extractor a program computes

A statement of leanVM's argument is a program and a public input (`ProgramAndInput`); a witness is
an execution of the program, valid on the input (`ValidExecution`, `Security/Isa.lean`)
and within leanVM's memory sizes (`WithinLimits`). A straight-line extractor
(`StraightLineExtractor`) reads the statement, the adversary's transcript and the proof, and
nothing else. Completeness also bounds the execution's committed size
(`Execution.committedSize`): at most `2^30` cells, the most the verifier admits.

The cost machine, its prices and the encodings of values, of leanISA's objects and of proofs are
`Security/CostMachine.lean`'s. This section adds the encoding of the transcript's permutation
queries, the extractor's input and the decoding of its output, and its budget.

**The extractor a program computes** (`LeanVM.extractorComputedBy P`, at the end): `P` run on the
encoded statement, transcript and proof within its budget, its size at most
`Cost.Machine.maxProgramSize`, its output parsed as an execution (`decodeExecution`). The guest decoder is a program of the same machine
(`apps/aggregation/Guest/Statement/LeanVmGuest.lean`).
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics Common

abbrev ProgramAndInput : Type := LeanIsaProgram × PublicInput

/-- **A straight-line extractor**: from the statement (a program and a public input), the
adversary's transcript and the proof, an execution of the program, or none. It reads nothing
else: it neither queries `π` nor runs the adversary again. -/
abbrev StraightLineExtractor : Type :=
  Snark.StraightLineExtractor ProgramAndInput fun x ↦ Execution x.1

/-- **An execution within leanVM's limits**: between `2^minLogMem` and `2^maxLogMem` memory
words. -/
def WithinLimits {program : LeanIsaProgram} (execution : Execution program) : Prop :=
  minLogMem ≤ execution.logMemorySize ∧ execution.logMemorySize ≤ maxLogMem

/-- **The committed size of an execution**: the number of cells the honest prover commits to, every
committed column at its table's height, the least power of two holding the table's rows (`1` for no
row), and at least `2^9` for the `KECCAK` table (`tableLogFloors`,
`Spec/Zkvm/Verifier/Layout.lean`). The memory has three columns of `2^κ` rows (its two limbs and its
final counts), and the bytecode's counts one of `2^logSize` rows (`columnKappas`). Each opcode has
a table of one row per instruction of that opcode the execution executes (`Execution.opcodeCount`),
with `13, 13, 7, 14, 14, 33` committed columns for `XOR`, `MUL_NATIVE`, `SET_CONSTANT`, `DEREF`,
`JUMP`, `KECCAK` (of the `KECCAK` table's `128` columns, the `25` input lanes and `14` more ride
`q_keccak`'s slots and the `35` output words and `21` input words are not committed); and
`q_keccak` has `2^6` rows per row of the `KECCAK` table. -/
noncomputable def Semantics.Execution.committedSize {program : LeanIsaProgram}
    (execution : Execution program) : Nat :=
  let height (op : Opcode) : Nat := 2 ^ log2Ceil (execution.opcodeCount op)
  let keccakHeight : Nat := 2 ^ max (log2Ceil (execution.opcodeCount .keccak)) 9
  3 * 2 ^ execution.logMemorySize + 2 ^ program.logSize +
    13 * height .xor + 13 * height .mulNative + 7 * height .setConstant + 14 * height .deref +
    14 * height .jump + 33 * keccakHeight + 2 ^ 6 * keccakHeight

end LeanVM

end

namespace LeanVM.CostMachine

open Cost.Machine

@[expose] public section

open LeanVM.Parameters LeanVM.Semantics Common LeanVM.Protocol.Compile Iop Snark Common.Parameters

variable {α : Type} [Encode α]

/-- A call of the permutation: `π x` as `0` then `x`, `π⁻¹ y` as `1` then `y`. -/
instance : Encode Rpm.PermutationQuery where
  encode
    | .forward x => 0 :: encode x
    | .inverse y => 1 :: encode y

def encodeLeanVmKnowledgeExtractorInput (program : Semantics.LeanIsaProgram) (input : PublicInput)
    (transcript : Rpm.Log) (proof : Proof) : List Nat :=
  encode program ++ encode input ++ encode (permutationQueries transcript) ++ encode proof

/-- **An execution from its encoding**: the memory's log-size `κ`, its `2^κ` words' limbs (each
modulo `2^64`), the steps; `none` on any other length. -/
def decodeExecution (program : Semantics.LeanIsaProgram) : List Nat → Option (Execution program)
  | κ :: rest =>
    if h : rest.length = 2 * 2 ^ κ + 1 then
      some ⟨κ, fun i ↦ E.ofLimbs (K.ofLane (rest[2 * i.val]'(by omega)).toUInt64)
        (K.ofLane (rest[2 * i.val + 1]'(by omega)).toUInt64), rest[2 * 2 ^ κ]'(by omega)⟩
    else none
  | [] => none

/-! ## The extractor's budget -/

def leanVmKnowledgeExtractorBudget (stackLog permutationQueryCount : Nat) : Nat :=
  2 ^ 35 + stackLog * 2 ^ (stackLog + 21) + 2 ^ 18 * permutationQueryCount

end

end LeanVM.CostMachine

/-! ## The extractor a program computes -/

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common

@[expose] public section

/-- **The extractor a program computes**: on a statement `x` (a program `x.1` and a public input
`x.2`), the program, of size at most `Cost.Machine.maxProgramSize` (`Cost.Machine.output`), run
on the encoded statement, transcript and proof (`encodeLeanVmKnowledgeExtractorInput`) within the
budget at the transcript's number of permutation queries and the stack size the proof announces
(`leanVmKnowledgeExtractorBudget`, `announcedStackLog`), its output parsed as an execution
(`decodeExecution`); `none` if the program is larger, or the run fails, exceeds its budget, or
outputs a list `decodeExecution` rejects, which an accepted proof makes a break of
`KnowledgeSoundness`. -/
def extractorComputedBy (knowledgeExtractorProgram : Cost.Machine.Program) : StraightLineExtractor :=
  fun x transcript proof ↦
    (Cost.Machine.output knowledgeExtractorProgram
        (CostMachine.leanVmKnowledgeExtractorBudget (CostMachine.announcedStackLog x.1 proof)
          (Snark.permutationQueries transcript).length)
        (CostMachine.encodeLeanVmKnowledgeExtractorInput x.1 x.2 transcript proof)).bind
          (CostMachine.decodeExecution x.1)

end

end LeanVM
