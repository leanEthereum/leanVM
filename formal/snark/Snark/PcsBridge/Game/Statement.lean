/-
  Snark.PcsBridge.Game.Statement

  The stacked polynomial commitment scheme's knowledge soundness as a game, in the two-oracle
  random-oracle model the end-to-end proof passes through: a consequence of the scheme's
  round-by-round contract (`Pcs.StackedOpeningSoundWith`, `Pcs/Statement/Scheme.lean`), not a
  statement of the specification.
-/

module

public import Pcs.Statement.Scheme
public import Snark.FiatShamir.Compile.Rom.Sound
public import VCVio.EvalDist.ProbabilityNotation

/-!
# The scheme's knowledge-soundness game

The statements of the specification are in the random-permutation model, and no `Statement/`
module holds a random oracle (`statement.tex`, *The setting*). This module states the stacked
commitment scheme's knowledge soundness on its own, in the model the end-to-end proof passes
through (`Snark/FiatShamir/Rom/Statement.lean`): Keccak-256 and Keccak-f[1600] are independent
lazily sampled random functions (`KeccakCalls`, answered by `KeccakCalls.randomOracle`). No
random-permutation form of it is stated.

* **A statement** (`Statement`): sizes `μ R` and evaluation claims `(point, value)`, "the stack's
  multilinear extension at `point` is `value`", the stack claim of weight `eq(point, ·)`
  (`EvalClaim.toStackClaim`). The game's claims are evaluation claims so that the seed can hash
  them: a stack claim's weight is a function.
* **The verifier** (`verifier`): the statement's program (`program`: the claims well formed, at most
  `maxStackedClaims` of them at points of `μ` coordinates, then `commitStack μ R` and
  `verifyStackedOpening μ R` on the claims) compiled with the hash and the permutation, seeded as
  the deployed verifier seeds its sponge (`seed`): an IV, the hash of a tag and the statement's
  bytes, then the permutation of the IV and a zero digest. The statement's bytes are the base-256
  digits of an injective numbering of the statement (`Encodable.ofCountable`), a minimal
  injective encoding standing in for an absorption of the claims.
* **The experiment** (`experiment`): the adversary, an oracle computation with at most `Q` queries,
  outputs a statement and a proof; the verifier runs on them against the same oracles. The outcome
  is the statement and proof, the verdict, and the oracles' answers at the end, to the adversary's
  queries and the verifier's.
* **The extractor** (`Extractor`) reads the statement, those answers and the proof, and returns a
  stack. **The adversary breaks the scheme** (`Breaks thr ext`) when the verifier accepts and the
  extracted stack is not a candidate, at the threshold `thr μ R`, of the word the proof's root
  commits to (`committedWord`, read off the answers) satisfying every claim.
* **Knowledge soundness** (`KnowledgeSound thr ext`): an adversary of at most `Q` queries breaks it
  with probability at most `(Q + V) · (2^-125 + 2^16/|E| + 5 (Q + V) / 2^256)`, `V = 10788` the
  verifier's queries (`verifierQueries`): per query, the round-by-round error `εmsg` of every
  verifier message after its grind, the batching challenge's lead `(J − 1)·L/|E| ≤ 2^16/|E|`
  (`batchLead`, drawn right after the root, where no grind covers it), and the collision term of the
  random-oracle theorem (`Rom.romSound_of_impG`).

`Snark/PcsBridge/Game/Sound.lean` proves `KnowledgeSound thr (extractorOf ext)` from
`StackedOpeningSoundWith thr listMax ext`, for the extractor that reads the contract's extractor on
the extracted history (`knowledgeSound_of`), and so `knowledgeSound_holds`.
-/

namespace LeanVM.Protocol.Pcs.Game

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier
  LeanVM.Protocol.EndToEnd LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd.Front (firstWordC)
open LeanVM.Protocol.Rom (romExperiment)
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/-! ## Statements and the verifier -/

/-- An evaluation claim: the stack's multilinear extension at `point` is `value`. -/
abbrev EvalClaim : Type := List E × E

/-- An evaluation claim as a stack claim: the weight `eq(point, ·)`. -/
def EvalClaim.toStackClaim (c : EvalClaim) : StackClaim := (fun x ↦ eqEval c.1 x, c.2)

/-- **A statement of the scheme**: the stack's variable count, the rate exponent, the claims. -/
structure Statement where
  /-- The stack's variable count. -/
  μ : ℕ
  /-- The rate exponent. -/
  R : ℕ
  /-- The evaluation claims. -/
  claims : List EvalClaim

/-- The statement's claims as stack claims. -/
def Statement.stackClaims (x : Statement) : List StackClaim :=
  x.claims.map EvalClaim.toStackClaim

/-- The statement is well formed: at most `maxStackedClaims` claims, each at a point of `μ`
coordinates. -/
def Statement.WellFormed (x : Statement) : Prop :=
  x.claims.length ≤ maxStackedClaims ∧ ∀ c ∈ x.claims, c.1.length = x.μ

instance (x : Statement) : Decidable x.WellFormed := by
  unfold Statement.WellFormed; infer_instance

/-- **The scheme's verifier program**: the statement well formed, the stack's root, the opening
of the claims; accept. -/
def program (x : Statement) : VerifierProgram Bool :=
  VerifierProgram.require x.WellFormed >>= fun _ ↦ commitStack x.μ x.R >>= fun _ ↦
    verifyStackedOpening x.μ x.R x.stackClaims >>= fun _ ↦ VerifierProgram.ret true

/-- The IV's tag. -/
def pcsTag : Bytes := "leanvm-pcs-v1".toUTF8.toList

/-- An injective numbering of the statements. -/
noncomputable def code (x : Statement) : ℕ :=
  @Encodable.encode _ (Encodable.ofCountable (ℕ × ℕ × List EvalClaim)) (x.μ, x.R, x.claims)

/-- The statement's bytes: the base-256 digits of its number. -/
noncomputable def statementBytes (x : Statement) : Bytes :=
  (Nat.digits 256 (code x)).map UInt8.ofNat

/-- **The seed**: the IV, the hash of the tag and the statement's bytes, then the permutation of
the IV and a zero digest (as `spongeSeedWith` seeds the deployed sponge). -/
noncomputable def seed (x : Statement) : Seed where
  hs := [fun _ ↦ pcsTag ++ statementBytes x]
  fin ds := seedInput (ds.getD 0 default) default

/-- **The compiled verifier**: the seed, then the program run on the proof, every hash and
permutation a query. -/
noncomputable def verifier (x : Statement) (π : Proof) : OracleComp KeccakCalls Bool :=
  verifierComp (seed x) (program x) π

/-! ## The experiment -/

/-- An adversary: an oracle computation that outputs a statement and a proof. -/
abbrev Adversary : Type := OracleComp KeccakCalls (Statement × Proof)

/-- An outcome: the statement and proof, the verdict, and the oracles' answers at the end. -/
abbrev Outcome : Type := ((Statement × Proof) × Bool) × KeccakCalls.QueryCache

/-- **The experiment**: the adversary, then the verifier on its statement and proof, against one
lazily sampled pair of random oracles. -/
noncomputable def experiment (A : Adversary) : ProbComp Outcome :=
  romExperiment A fun z ↦ verifier z.1 z.2

/-- The word the proof's root commits to, under the answers `c`: the first commitment of the
history extracted from the verifier's run (`extractedHistory`). -/
noncomputable def committedWord (x : Statement) (c : KeccakCalls.QueryCache) (π : Proof) :
    Option Word :=
  firstWordC (commits (extractedHistory (fun y ↦ c (.inl y)) (fun s ↦ c (.inr s)) (seed x)
    (program x) π))

/-- An extractor: from the statement, the oracles' answers and the proof, a stack. -/
abbrev Extractor : Type :=
  (x : Statement) → KeccakCalls.QueryCache → Proof → Option (Column x.μ)

/-- **The adversary breaks the scheme** for the extractor `ext` at the threshold `thr`: the
verifier accepts, and the extracted stack is not a candidate of the committed word at the
threshold satisfying every claim. -/
def Breaks (thr : ℕ → ℕ → ℕ) (ext : Extractor) (z : Outcome) : Prop :=
  z.1.2 = true ∧ ¬ ∃ W q, committedWord z.1.1.1 z.2 z.1.1.2 = some W ∧
    ext z.1.1.1 z.2 z.1.1.2 = some q ∧
    q ∈ Candidates z.1.1.1.μ z.1.1.1.R (thr z.1.1.1.μ z.1.1.1.R) W ∧
    ∀ c ∈ z.1.1.1.claims, StackClaim.Holds z.1.1.1.μ c.toStackClaim q

/-! ## Knowledge soundness -/

/-- The batching challenge's lead, `(J − 1)·L/|E| ≤ 2^(g+3)/|E|`, `g = Whir.batchGrindingBits`
(`Pcs.StackedOpeningSoundWith.lambda_row`). -/
noncomputable def batchLead : ℝ≥0∞ :=
  ((2 ^ (Whir.batchGrindingBits + 3) : ℕ) : ℝ≥0∞) / Fintype.card E

/-- The verifier's queries: the IV's hash, the seed's permutation, and the program's. -/
def verifierQueries : ℕ := 10788

/-- **The knowledge-soundness error** for `Q` adversary queries. -/
noncomputable def soundnessError (Q : ℕ) : ℝ≥0∞ :=
  ((Q + verifierQueries : ℕ) : ℝ≥0∞) *
    (εmsg + batchLead + ((5 * (Q + verifierQueries) : ℕ) : ℝ≥0∞) / 2 ^ 256)

/-- **Knowledge soundness of the scheme** for the extractor `ext` at the threshold `thr`: an
adversary of at most `Q` queries breaks it with probability at most `soundnessError Q`. -/
def KnowledgeSound (thr : ℕ → ℕ → ℕ) (ext : Extractor) : Prop :=
  ∀ (A : Adversary) (Q : ℕ), IsTotalQueryBound A Q →
    Pr{let z ← experiment A}[Breaks thr ext z] ≤ soundnessError Q

/-- The extractor of the game from an opening extractor: the opening's extractor on the history
extracted from the verifier's run, split after the stack's root. -/
noncomputable def extractorOf (ext : OpeningExtractor) : Extractor := fun x c π ↦
  let hist := extractedHistory (fun y ↦ c (.inl y)) (fun s ↦ c (.inr s)) (seed x) (program x) π
  ext x.μ x.R x.stackClaims (hist.take 1) (hist.drop 1)

end
end LeanVM.Protocol.Pcs.Game
