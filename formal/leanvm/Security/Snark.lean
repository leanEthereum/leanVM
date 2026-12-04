/-
  Snark.Statement.Compiler.Snark

  A Fiat-Shamir argument and its notions in the random-permutation model: statements, the seeding
  of the sponge from a statement and a verifier program per statement, its verifier and its prover
  over a permutation; an adversary's experiment, knowledge soundness for a straight-line extractor
  that reads the adversary's transcript, and completeness.
-/

module

public import Iop.Statement.Verifier.Program
public import Snark.Statement.Prover.Run
public import Common.Statement.RandomPermutation
public import VCVio.EvalDist.ProbabilityNotation

/-!
# A Fiat-Shamir argument in the random-permutation model

**The argument.** A Fiat-Shamir argument (`Argument`) has statements `x`, a verifier program `program x` per statement (the verifier language of `Iop.Statement.Verifier`), and a seeding of the sponge from the statement (`Seeding`): the IV is Keccak-256 of the statement's preimage bytes, the seed the permutation of the IV and the statement's public digest. Over a permutation `π`, the verifier seeds the sponge and runs the program on the proof (`runProof`, every challenge squeezed from the sponge, every commitment a Merkle root, every opening authenticated); a script (`Prover.Script`) is compiled by the standard runner (`Prover.runScript`), which owns the transcript, the Merkle trees and the nonce searches.

**The model** is the random-permutation model: the adversary flips coins and queries `π` and `π⁻¹`, its transcript recorded; the experiment runs it, then the verifier on its statement and proof, against one lazily sampled permutation (`Argument.knowledgeExperiment`). Knowledge soundness (`Argument.KnowledgeSound`) is for a straight-line extractor, which reads the statement, the proof and the adversary's transcript (its permutation queries `permutationQueries`), nothing else. Completeness (`Argument.completenessExperiment`) compiles a script by the argument's prover and runs the verifier on its proof.
-/

@[expose] public section

namespace Snark

open Common.Parameters Common Common.Transcript Iop Common.Parameters
open Common.KeccakHash
open Iop.Prover (Script)
open OracleComp OracleSpec
open Common (RandomPermutationOracles OracleQueryLog PermutationQuery queryPermutation)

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
    (x : A.Statement) (fuel : ℕ) : m (Option Proof) := do
  let seed ← A.seeding.seedWith π x
  Prover.runScript π (A.program x) script seed fuel

end Argument

/-! ## Knowledge soundness -/

/-- An adversary: a computation with private coins and access to `π` and `π⁻¹` that outputs a
statement and a proof. -/
abbrev Adversary (X : Type) : Type := OracleComp RandomPermutationOracles (X × Proof)

/-- An outcome of the experiment: the statement and proof, the verdict, and the adversary's
transcript. -/
structure Outcome (X : Type) where
  /-- The adversary's statement. -/
  statement : X
  /-- Its proof. -/
  proof : Proof
  /-- The verifier accepted the proof. -/
  accepted : Bool
  /-- The adversary's queries and their answers, in order. -/
  transcript : OracleQueryLog

/-- **A straight-line extractor**: from the statement, the adversary's transcript and the proof, a
witness, or none. -/
abbrev StraightLineExtractor (X : Type) (W : X → Type) : Type :=
  (x : X) → OracleQueryLog → Proof → Option (W x)

/-- **An extractor returns only witnesses**: whatever it returns on a statement, on any transcript
and any proof, accepted or not, is a witness of `Relation` for the statement. -/
def ReturnsValidWitnesses {X : Type} {W : X → Type} (Relation : (x : X) → W x → Prop)
    (extractor : StraightLineExtractor X W) : Prop :=
  ∀ x transcript proof w, extractor x transcript proof = some w → Relation x w

/-- **The experiment**: the adversary, its queries recorded, then the verifier over `π` on its
statement and proof, against the lazily sampled permutation from no edge. -/
noncomputable def Argument.knowledgeExperiment (A : Argument) (adversary : Adversary A.Statement) :
    ProbComp (Outcome A.Statement) :=
  Common.runWithRandomPermutation do
    let ((x, proof), transcript) ← (simulateQ Common.loggedOracles adversary).run []
    let accepted ← A.verifier queryPermutation x proof
    return ⟨x, proof, accepted, transcript⟩

/-- **Knowledge soundness**, for the extractor `extractor` and the relation `Relation`: an
adversary of at most `Q` queries to `π` and `π⁻¹` (its coins free) makes the verifier accept while
the extractor returns no witness of the relation with probability at most `bound Q`. -/
def Argument.KnowledgeSound (A : Argument) {W : A.Statement → Type}
    (Relation : (x : A.Statement) → W x → Prop) (extractor : StraightLineExtractor A.Statement W)
    (bound : ℕ → ENNReal) : Prop :=
  ∀ (adversary : Adversary A.Statement) (Q : ℕ),
    Common.QueryCostAtMost adversary Common.permutationCallCost Q →
    Pr{let o ← A.knowledgeExperiment adversary}[
        o.accepted ∧ ¬ ∃ w, extractor o.statement o.transcript o.proof = some w ∧
          Relation o.statement w] ≤
      bound Q

/-! ## Completeness -/

/-- **The completeness experiment** for the script `script` on the statement `x`: its compiled
proof, `fuel` nonces per proof of work, then the verifier's verdict on it, both over `π`, against
the lazily sampled permutation; no proof is a failure. -/
noncomputable def Argument.completenessExperiment (A : Argument) (script : Script Unit)
    (x : A.Statement) (fuel : ℕ) : ProbComp Bool :=
  Common.runWithRandomPermutation do
    match ← A.prover queryPermutation script x fuel with
    | none => pure false
    | some proof => A.verifier queryPermutation x proof

/-! ## The transcript's permutation queries -/

/-- The permutation queries of a transcript and their answers, oldest first: its coins left out. -/
def permutationQueries (transcript : OracleQueryLog) : List
    (PermutationQuery KeccakState × KeccakState) :=
  transcript.filterMap fun
    | ⟨.inl _, _⟩ => none
    | ⟨.inr q, y⟩ => some (q, y)

end Snark

end
