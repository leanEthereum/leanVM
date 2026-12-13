/-
  Theory.Snark.Compiler.Snark

  The terms of the Fiat-Shamir transform's generic theorems: a valid seeding, a verifier program's
  resources, the errors, the extractor of a program cut, and the SNARK of a polynomial IOP and a
  polynomial commitment scheme.
-/

module

public import Theory.Snark.Vcv
public import Theory.Snark.Compiler.Iop
public import Theory.Snark.Compiler.Transcript
public import Theory.Snark.Compiler.Cost

/-!
# The Fiat-Shamir transform: the SNARK of a polynomial IOP, the extractor of a cut, the errors

The generic BCS theorems' terms for a Fiat-Shamir argument (`Security/Snark.lean`): its seeding's validity (`Seeding.Valid`), a verifier program's resources, the SNARK of a polynomial IOP, the extractor of a cut and the errors.

**The SNARK of a polynomial IOP.** A polynomial IOP made a SNARK's (`SnarkPiop`) gives, per statement, a program announcing sizes, and at an announcement `a` a claim reduction from no statement on a stack of `stackLog x a` variables at rate `rate x a` fitting `lanes x a` lanes, returning stack claims and data the verifier checks after the opening (`check x a`, failing or returning; its claims part `lsi x a` is a linear Σ-IOP, `LinearSigmaIop Unit`), a relation `Valid x a` on stacks and a decoder of witnesses from stacks. Its program with a polynomial commitment scheme `C` (`SnarkPiop.program`) is the announcement, then the compiled IOP with the check after the opening (`compileChecked`, `Compiler/Iop.lean`), accepting where it returns. It is an IOP (`SnarkPiop.toIop`, `Compiler/SnarkIop.lean`), and its argument is the BCS transformation of that IOP (`Compiler/Bcs.lean`), whose theorems state its knowledge soundness and completeness.

**The extractor of a cut** (`cutExtractor`) reads the transcript (`Compiler/Transcript.lean`): the Keccak-256 evaluations its forward chains hold and the answers of the forward queries the simulator answers with `F` (`RpmVcv.fwdF0`); it seeds the sponge on them, replays a cut of the program (`replayU`), inverts every root the cut read through the evaluations (`committedWordC`) and runs an extractor on the cut's data and the words.

**The errors.** Knowledge soundness is bounded by `fsKnowledgeError ε δ n Q` for an adversary of `Q` queries to `π` and `π⁻¹`, programs of cost `n` quarters of a call (`Resources`) and a valid seeding (`Seeding.Valid`: the IV's preimage and the public digest name the statement, and the preimage has at most `2^37 + 9` bytes): `(Q + V)·(ε + 5(Q + V)/2^256) + δ + V·(n/2)/2^256 + (Q + V·2^30)²/2^508`, with `V = 2 + n/4` the verifier's calls (`fsVerifierCalls`):

* `(Q + V)·ε`: some query of the adversary or the verifier leaves the invalid state, round by round;
* `5(Q + V)²/2^256`: a fresh answer collides with or predicts one the log refers to;
* `δ`: the verifier accepts a proof on whose transcript the cut does not replay (`Argument.CutAvailable`), an assumption on the argument and the cut;
* `V·(n/2)/2^256`: a verifier's fresh hash answer is one of the at most `n/2` roots the replay reads;
* `(Q + V·2^30)²/2^508`: the sponge over one random permutation in place of two independent random functions, for the adversary's `Q` calls and the verifier's at most `V·2^30` permutation calls (every hash input of at most `2^37 + 9` bytes, every commitment at most `128` words wide).

Completeness is bounded by `fsCompletenessError height n bits fuel`: `Q (1 - 2^-bits (1 - 2^-64))^fuel + (Q·2^30)²/2^508`, `Q` the prover's and the verifier's calls together (`fsCompletenessCalls`), for a script compiled with a fuel of at most `2^64` nonces per proof of work.
-/

@[expose] public section

namespace Snark

open Common.Parameters Common Common.Transcript Iop Common.Parameters
open Common.KeccakHash
open Iop.Prover (Script)
open OracleComp OracleSpec
open Common (RandomPermutationOracles OracleQueryLog queryPermutation)

/-! ## The seeding -/

/-- **A valid seeding**: the preimage and the digest name the statement, and the preimage has at
most `2^37 + 9` bytes (`2^30` blocks). The generic theorems assume it. -/
structure Seeding.Valid {X : Type} (σ : Seeding X) : Prop where
  /-- The preimage and the digest name the statement. -/
  injective : ∀ x x', σ.ivPreimage x = σ.ivPreimage x' → σ.publicDigest x = σ.publicDigest x' →
    x = x'
  /-- The preimage has at most `2^37 + 9` bytes. -/
  short : ∀ x, (σ.ivPreimage x).length ≤ 2 ^ 37 + 9

/-- The seed of `x` on partial answers: `H` the hash's, `F` the permutation's. -/
def Seeding.seedOn {X : Type} (σ : Seeding X) (H : Bytes → Option Digest256)
    (F : KeccakState → Option KeccakState) (x : X) : Option KeccakState :=
  (H (σ.ivPreimage x)).bind fun iv ↦ F (seedInput iv (σ.publicDigest x))

/-! ## Resources -/

/-- **What a verifier program costs**: every run costs at most `n` quarters of a call with
commitments of height at most `height` (`CostLE`), every commitment is at most `128` words wide,
and every proof of work asks at most `bits` bits and is followed at once by a challenge. -/
structure Resources (p : VerifierProgram Bool) (height n bits : ℕ) : Prop where
  /-- The cost. -/
  cost : p.CostLE height n
  /-- The widths. -/
  widths : ∀ h ht w r k, p.after h = some (.commit ht w r k) → w ≤ 128
  /-- Every commitment's rows fit its leaves: a proof carries at most `width` words of a leaf. -/
  rows : ∀ h ht w r k, p.after h = some (.commit ht w r k) → r ≤ w
  /-- A challenge follows every proof of work. -/
  grindThenSample : ∀ h b k, p.after h = some (.grind b k) → ∃ k', k = .sample k'
  /-- The proofs of work's bits. -/
  grindBits : ∀ h b k, p.after h = some (.grind b k) → b ≤ bits

/-- The verifier's calls, at most, for a program of cost `n`: the seed's hash and permutation, and
`n / 4` (`Snark/Rom/Cost.lean`). -/
def fsVerifierCalls (n : ℕ) : ℕ := 2 + n / 4

/-- **The knowledge-soundness error** of the transform, for a round-by-round error `ε`, the cut's
availability `δ` (`Argument.CutAvailable`), programs of cost `n` and an adversary of `Q` queries (module docstring). -/
noncomputable def fsKnowledgeError (ε δ : ENNReal) (n Q : ℕ) : ENNReal :=
  ((Q + fsVerifierCalls n : ℕ) : ENNReal) *
      (ε + ((5 * (Q + fsVerifierCalls n) : ℕ) : ENNReal) / 2 ^ 256) +
    δ + (fsVerifierCalls n : ENNReal) * ((n / 2 : ℕ) * (2 ^ 256 : ENNReal)⁻¹) +
    ((Q + fsVerifierCalls n * 2 ^ 30 : ℕ) : ENNReal) ^ 2 / 2 ^ 508

/-- The calls of the honest prover and the verifier together, at most: the prover's seed, then per
quarter of the program's cost one Merkle tree of at most `2^(height + 1)` hashes or one search of
`fuel` nonces at two calls each; the verifier's `fsVerifierCalls n`. -/
def fsCompletenessCalls (height n fuel : ℕ) : ℕ :=
  2 + n * (2 ^ (height + 1) + 2 * fuel + 2) + fsVerifierCalls n

/-- **The completeness error** of the transform at a fuel of `fuel` nonces per proof of work:
every call may complete a proof of work all of whose nonces failed, each failing a proof of work
of at most `bits` bits with probability at most `1 - 2^-bits (1 - 2^-64)`; then the sponge over
one random permutation. -/
noncomputable def fsCompletenessError (height n bits fuel : ℕ) : ENNReal :=
  (fsCompletenessCalls height n fuel : ENNReal) *
      (1 - (2 : ENNReal)⁻¹ ^ bits * (1 - (2 : ENNReal)⁻¹ ^ 64)) ^ fuel +
    ((fsCompletenessCalls height n fuel * 2 ^ 30 : ℕ) : ENNReal) ^ 2 / 2 ^ 508

/-! ## The extractor of a cut -/

/-- **The extractor on answers**: the seed on `H` and `F`, the replay of the cut on `F`, the words
under the roots it read, inverted through `H` on the keys, and `extract` on the cut's data and the
words. -/
def cutExtractOn {X : Type} {W : X → Type} {D : Type} (σ : Seeding X)
    (cut : X → VerifierProgram (D × VerifierProgram Unit))
    (extract : (x : X) → D → List (ℕ × ℕ × Word) → Option (W x)) (x : X)
    (H : Bytes → Option Digest256) (keys : List Bytes) (F : KeccakState → Option KeccakState)
    (proof : Proof) : Option (W x) :=
  (σ.seedOn H F x).bind fun seed ↦
    (replayU F (cut x) ⟨⟨seed, [], none⟩, proof, [], {}⟩).bind fun r ↦
      extract x r.1.1 (r.2.roots.map fun c ↦
        (c.2.1, c.2.2.1, Extraction.committedWordC H keys c.1 c.2.1 c.2.2.1))

/-- **The straight-line extractor of a cut**: `cutExtractOn` on the transcript's Keccak-256
evaluations (their messages the keys) and the answers of the forward queries the simulator answers
with `F` (`RpmVcv.fwdF0`). -/
def cutExtractor {X : Type} {W : X → Type} {D : Type} (σ : Seeding X)
    (cut : X → VerifierProgram (D × VerifierProgram Unit))
    (extract : (x : X) → D → List (ℕ × ℕ × Word) → Option (W x)) :
    StraightLineExtractorVcv X W := fun x transcript proof ↦
  let evaluations := keccakEvaluationsOfTranscript (permutationQueriesVcv transcript)
  cutExtractOn σ cut extract x (lookupEvaluation evaluations) (evaluations.map (·.1))
    (RpmVcv.fwdF0 (permutationQueriesVcv transcript)) proof

/-- **The cut replays on answers**: the seed on `H` and `F`, then the replay of the cut on `F`,
return; what the extractor of the cut reads before its words. -/
def cutReplaysOn {X : Type} {D : Type} (σ : Seeding X)
    (cut : X → VerifierProgram (D × VerifierProgram Unit)) (x : X)
    (H : Bytes → Option Digest256) (F : KeccakState → Option KeccakState) (proof : Proof) : Bool :=
  ((σ.seedOn H F x).bind fun seed ↦
    replayU F (cut x) ⟨⟨seed, [], none⟩, proof, [], {}⟩).isSome

/-- **The cut replays on a transcript**: on its Keccak-256 evaluations and its `F` answers
(`RpmVcv.fwdF0`), as `cutExtractor` reads them. -/
def cutReplays {X : Type} {D : Type} (σ : Seeding X)
    (cut : X → VerifierProgram (D × VerifierProgram Unit)) (x : X) (transcript : Common.OracleQueryLog)
    (proof : Proof) : Bool :=
  cutReplaysOn σ cut x
    (lookupEvaluation (keccakEvaluationsOfTranscript (permutationQueriesVcv transcript)))
    (RpmVcv.fwdF0 (permutationQueriesVcv transcript)) proof

/-- **The cut is available within `δ`**: an adversary of at most `Q` queries to `π` and `π⁻¹` makes
the verifier accept a proof on whose transcript the cut does not replay with probability at most
`δ`. A proof carries no positions of its openings, so this is the argument's to show: the generic
theorems take it as an assumption. -/
def Argument.CutAvailable (A : Argument) {D : Type}
    (cut : A.Statement → VerifierProgram (D × VerifierProgram Unit)) (δ : ENNReal) : Prop :=
  ∀ (adversary : AdversaryVcv A.Statement) (Q : ℕ),
    Common.QueryCostAtMost adversary Common.permutationCallCost Q →
    Pr{let o ← A.knowledgeExperimentVcv adversary}[
        o.accepted ∧ cutReplays A.seeding cut o.statement o.transcript o.proof = false] ≤ δ

/-! ## The SNARK of a polynomial IOP -/

/-- **A polynomial IOP made a SNARK's**: statements with witnesses and a relation, the seeding,
and per statement an announcement program, and at an announcement `a` a linear Σ-IOP from no
statement on a stack of `stackLog x a` variables at rate `rate x a` fitting `lanes x a` lanes,
returning stack claims and data checked after the opening, a relation on stacks and a decoder of
witnesses. -/
structure SnarkPiop where
  /-- The statements. -/
  Statement : Type
  /-- The witnesses of a statement. -/
  Witness : Statement → Type
  /-- The relation. -/
  Relation : (x : Statement) → Witness x → Prop
  /-- The sponge's seeding from a statement. -/
  seeding : Seeding Statement
  /-- What the prover announces first (sizes). -/
  Announcement : Type
  /-- The announcement's program. -/
  announce : Statement → VerifierProgram Announcement
  /-- The stack's variables at an announcement. -/
  stackLog : Statement → Announcement → ℕ
  /-- The commitment's rate parameter at an announcement. -/
  rate : Statement → Announcement → ℕ
  /-- The lanes the stack fits at an announcement (`PolyCommitment.FitsLanes`). -/
  lanes : Statement → Announcement → ℕ
  /-- What the reduction defers to the check after the opening. -/
  Deferred : Type
  /-- The reduction at an announcement: stack claims, and the data checked after the opening. -/
  reduction : Statement → Announcement → ClaimReduction Unit (List StackClaim × Deferred)
  /-- The check after the opening, on the reduction's data: it fails or returns. -/
  check : Statement → Announcement → Deferred → VerifierProgram Unit
  /-- The stacks the reduction is knowledge sound for. -/
  Valid : (x : Statement) → (a : Announcement) → Column (stackLog x a) → Prop
  /-- The witness of a stack. -/
  decode : (x : Statement) → (a : Announcement) → Column (stackLog x a) → Option (Witness x)

namespace SnarkPiop

variable (S : SnarkPiop) (C : PolyCommitment)

/-- **The linear Σ-IOP** at an announcement: the reduction's stack claims. -/
def lsi (x : S.Statement) (a : S.Announcement) : LinearSigmaIop Unit :=
  (S.reduction x a).comp (ClaimReduction.pure Prod.fst)

/-- **The verifier program** with the scheme `C`: the announcement, then the compiled IOP with the
check after the opening; accept where it returns. -/
def program (x : S.Statement) : VerifierProgram Bool := do
  let a ← S.announce x
  compileChecked C (S.reduction x a) (S.check x a) (S.stackLog x a) (S.rate x a) (S.lanes x a)
  return true

/-- **The argument** of the IOP with the scheme `C`. -/
def argument : Argument := ⟨S.Statement, S.seeding, S.program C⟩

/-- **The IOP is SNARK-ready for `C` with error `ε`**: at every announcement the program returns,
the scheme is admissible, the linear Σ-IOP is sound as a claim reduction
from `Valid` to its claims holding after a commitment (`ClaimReduction.Sound`), with error `ε`, an
entry error `L ≤ ε` and the opening's entry error for `C.maxClaims` claims as continuation error,
it returns fewer than `C.maxClaims` claims with multiaffine weights, every valid stack decodes
to a witness of the relation, and the check after the opening fails or returns. -/
structure Sound (ε : ENNReal) : Prop where
  /-- The scheme is admissible at an announcement. -/
  admissible : ∀ {x l a}, (S.announce x).after l = some (.ret a) →
    C.Admissible (S.stackLog x a) (S.rate x a)
  /-- The linear Σ-IOP is knowledge sound. -/
  reduction : ∀ {x l a}, (S.announce x).after l = some (.ret a) → ∃ L ≤ ε,
    (S.lsi x a).Sound (fun h ↦ commits h ≠ []) (fun _ q ↦ S.Valid x a q)
      (StackClaims (S.stackLog x a)) L ε (C.entryError (S.stackLog x a) (S.rate x a) C.maxClaims)
  /-- The linear Σ-IOP returns fewer than `C.maxClaims` claims, with multiaffine weights. -/
  shape : ∀ {x l a}, (S.announce x).after l = some (.ret a) → ∀ l' cs,
    ((S.lsi x a).prog ()).after l' = some (.ret cs) →
    cs.length < C.maxClaims ∧ ∀ c ∈ cs, IsMultiaffine (S.stackLog x a) c.1
  /-- A valid stack decodes to a witness. -/
  decode : ∀ {x l a} (q : Column (S.stackLog x a)), (S.announce x).after l = some (.ret a) →
    S.Valid x a q → ∃ w, S.decode x a q = some w ∧ S.Relation x w
  /-- The check after the opening fails or returns: it reads, draws, commits and opens nothing. -/
  checkDecides : ∀ x a d, S.check x a d = .ret () ∨ S.check x a d = .fail

end SnarkPiop

end Snark

end
