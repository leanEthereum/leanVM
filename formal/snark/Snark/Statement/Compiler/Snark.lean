/-
  Snark.Statement.Compiler.Snark

  The Fiat-Shamir transform of a compiled polynomial IOP, in the random-permutation model: the
  non-interactive argument of a polynomial IOP and a polynomial commitment scheme, its knowledge
  soundness for a straight-line extractor that reads the adversary's transcript, and the
  completeness of every honest script.
-/

module

public import Snark.Statement.Compiler.Iop
public import Snark.Statement.Compiler.Transcript
public import Snark.Statement.Compiler.Cost
public import Snark.Statement.Prover.Run
public import VCVio.EvalDist.ProbabilityNotation

/-!
# The Fiat-Shamir transform

**The argument.** A Fiat-Shamir argument (`Argument`) has statements `x`, a verifier program
`program x` per statement (the verifier language of `Common.Statement.Verifier`), and a seeding
of the sponge from the statement (`Seeding`): the IV is Keccak-256 of the statement's preimage
bytes, the seed the permutation of the IV and the statement's public digest. Over a permutation
`π`, the verifier seeds the sponge and runs the program on the proof (`runProof`, every challenge
squeezed from the sponge, every commitment a Merkle root, every opening authenticated); a script
(`Prover.Script`) is compiled by the standard runner (`Prover.runScript`), which owns the
transcript, the Merkle trees and the nonce searches.

**The model** is leanVM's (`LeanVm.lean`): the adversary flips coins and queries `π` and `π⁻¹`,
its transcript recorded; the experiment runs it, then the verifier on its statement and proof,
against one lazily sampled permutation (`Argument.knowledgeExperiment`). Knowledge soundness
(`Argument.KnowledgeSound`) is for a straight-line extractor, which reads the statement, the
proof and the adversary's transcript, nothing else.

**The SNARK of a polynomial IOP.** A polynomial IOP made a SNARK's (`SnarkPiop`) gives, per
statement, a program announcing sizes, and at an announcement `a` a reduction (`Reduction`) on a
stack of `stackLog x a` variables at rate `rate x a`, a relation `Valid x a` on stacks and a
decoder of witnesses from stacks. Its program with a polynomial commitment scheme `C`
(`SnarkPiop.program`) is the announcement, then the compiled IOP (`compile`, `Compiler/Iop.lean`),
accepting where it returns. Its extractor (`SnarkPiop.extractor`) reads the transcript
(`Compiler/Transcript.lean`): the Keccak-256 evaluations its forward chains hold and the answers
of its first forward queries; seeds the sponge on them, replays the program cut before the
opening's final query (`SnarkPiop.cut`, `replayU`), inverts every root it read through the
evaluations (`committedWordC`), runs the scheme's extractor on the cut's data and the words
(`OpeningCut.extract`) and decodes the stack (`SnarkPiop.decode`).

**The opening's final query** (`OpeningCut`, `FinalQuery`): the opening is a cut, returning the
extractor's data and the program left, followed by that program, which is a proof of work of
`bits` bits, a challenge `c`, and then a first opening at positions beginning with `pos c`. A
proof fixes its openings' positions, so a uniform answer to the proof of work's permutation that
the adversary never queried passes it with probability at most `δ`
(`2^-min(bits, 64)` times the chance that `pos c` is a prefix of given positions). This is what
lets the extractor read the adversary's transcript alone: if the transcript misses a permutation
the cut runs through, then the final proof of work's permutation is the verifier's, fresh.

**Knowledge soundness** (`GenericKnowledgeSound`). For a sound scheme with a final query of error
`δ` (`OpeningCut.Sound`) and a SNARK-ready IOP whose reductions are round-by-round knowledge sound
with error `ε ≥ C.err` (`SnarkPiop.Sound`), a seeding with IV preimages of at most `2^37 + 9`
bytes, and programs of cost `n` quarters of a call (`Resources`), an adversary of `Q` queries to
`π` and `π⁻¹` makes the verifier accept while the extractor returns no witness of the relation
with probability at most (`fsKnowledgeError ε δ n Q`)
`(Q + V)·(ε + 5(Q + V)/2^256) + δ + V·(n/2)/2^256 + (Q + V·2^30)²/2^508`, with
`V = 2 + n/4` the verifier's calls (`fsVerifierCalls`):

* `(Q + V)·ε`: some query of the adversary or the verifier escapes doom, round by round;
* `5(Q + V)²/2^256`: a fresh answer collides with or predicts one the log refers to;
* `δ`: the verifier's fresh answer passes the final query's proof of work, once in all;
* `V·(n/2)/2^256`: a verifier's fresh hash answer is one of the at most `n/2` roots the replay
  reads;
* `(Q + V·2^30)²/2^508`: the sponge over one random permutation in place of two independent random
  functions, for the adversary's `Q` calls and the verifier's at most `V·2^30` permutation calls
  (every hash input of at most `2^37 + 9` bytes, every commitment at most `128` words wide).

**Completeness** (`GenericComplete`). For every argument whose program reads first, of cost `n`,
grinding at most `bits ≤ 64` bits, every script that wins the interactive run of the program for
every choice of the challenges (`VerifierProgram.AlwaysAccepts`), compiled with a fuel of at most
`2^64` nonces per proof of work, is rejected with probability at most
`fsCompletenessError height n bits fuel`: `Q (1 - 2^-bits (1 - 2^-64))^fuel + (Q·2^30)²/2^508`, `Q`
the prover's and the verifier's calls together (`fsCompletenessCalls`).

leanVM is an instance of both: `Snark/Statement/LeanVm.lean`'s verifier is the argument of leanVM's
polynomial IOP with stacked WHIR, and its `KnowledgeSoundness` and `Completeness` follow
(`Snark/EndToEnd/Instance.lean`, `Snark/Prover/Complete.lean`).
-/

@[expose] public section

namespace LeanVM.Protocol.Compiler

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakHash
open LeanVM.Prover (Script)
open OracleComp OracleSpec
open Common (RandomPermutationOracles OracleQueryLog queryPermutation)

/-! ## The argument -/

/-- **The seeding of the sponge from a statement**: the IV is Keccak-256 of `ivPreimage x`, the
seed the permutation of the IV and `publicDigest x` (`seedInput`). The pair names the statement,
and the preimage has at most `2^37 + 9` bytes (`2^30` blocks). -/
structure Seeding (X : Type) where
  /-- The bytes hashed to the IV. -/
  ivPreimage : X → Bytes
  /-- The digest absorbed beside the IV. -/
  publicDigest : X → Digest256
  /-- The preimage and the digest name the statement. -/
  injective : ∀ x x', ivPreimage x = ivPreimage x' → publicDigest x = publicDigest x' → x = x'
  /-- The preimage has at most `2^37 + 9` bytes. -/
  short : ∀ x, (ivPreimage x).length ≤ 2 ^ 37 + 9

/-- The seed of `x` over the permutation `π`. -/
def Seeding.seedWith {X : Type} (σ : Seeding X) {m : Type → Type} [Monad m]
    (π : KeccakState → m KeccakState) (x : X) : m KeccakState := do
  let iv ← keccak256With π (σ.ivPreimage x)
  π (seedInput iv (σ.publicDigest x))

/-- The seed of `x` on partial answers: `H` the hash's, `F` the permutation's. -/
def Seeding.seedOn {X : Type} (σ : Seeding X) (H : Bytes → Option Digest256)
    (F : KeccakState → Option KeccakState) (x : X) : Option KeccakState :=
  (H (σ.ivPreimage x)).bind fun iv ↦ F (seedInput iv (σ.publicDigest x))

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

/-! ## Resources -/

/-- **What a verifier program costs**: every run costs at most `n` quarters of a call with
commitments of height at most `height` (`CostLE`), every commitment is at most `128` words wide,
and every proof of work asks at most `bits` bits and is followed at once by a challenge. -/
structure Resources (p : VerifierProgram Bool) (height n bits : ℕ) : Prop where
  /-- The cost. -/
  cost : p.CostLE height n
  /-- The widths. -/
  widths : ∀ h ht w k, p.after h = some (.commit ht w k) → w ≤ 128
  /-- A challenge follows every proof of work. -/
  grindThenSample : ∀ h b k, p.after h = some (.grind b k) → ∃ k', k = .sample k'
  /-- The proofs of work's bits. -/
  grindBits : ∀ h b k, p.after h = some (.grind b k) → b ≤ bits

/-- The verifier's calls, at most, for a program of cost `n`: the seed's hash and permutation, and
`n / 4` (`Snark/FiatShamir/Compile/Cost.lean`). -/
def fsVerifierCalls (n : ℕ) : ℕ := 2 + n / 4

/-- **The knowledge-soundness error** of the transform, for a round-by-round error `ε`, a final
query's error `δ`, programs of cost `n` and an adversary of `Q` queries (module docstring). -/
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
    (replayU F (cut x) ⟨⟨seed, [], none⟩, proof.stream, proof.openings, []⟩).bind fun r ↦
      extract x r.1.1 (r.2.roots.map fun c ↦
        (c.2.1, c.2.2, Extraction.committedWordC H keys c.1 c.2.1 c.2.2))

/-- **The straight-line extractor of a cut**: `cutExtractOn` on the transcript's Keccak-256
evaluations (their messages the keys) and the answers of its first forward queries. -/
def cutExtractor {X : Type} {W : X → Type} {D : Type} (σ : Seeding X)
    (cut : X → VerifierProgram (D × VerifierProgram Unit))
    (extract : (x : X) → D → List (ℕ × ℕ × Word) → Option (W x)) :
    StraightLineExtractor X W := fun x transcript proof ↦
  let evaluations := keccakEvaluationsOfTranscript (permutationQueries transcript)
  cutExtractOn σ cut extract x (lookupEvaluation evaluations) (evaluations.map (·.1))
    (Rpm.firstForward (permutationQueries transcript)) proof

/-! ## The opening's final query -/

/-- **The first opening of a program is at positions beginning with `T`**, on every path: before
it the program reads, draws challenges and checks proofs of work, but neither returns nor
commits. -/
inductive OpensFirstAt (T : List ℕ) {α : Type} : VerifierProgram α → Prop where
  | fail : OpensFirstAt T .fail
  | read {k : E → VerifierProgram α} : (∀ x, OpensFirstAt T (k x)) → OpensFirstAt T (.read k)
  | sample {k : E → VerifierProgram α} : (∀ c, OpensFirstAt T (k c)) → OpensFirstAt T (.sample k)
  | grind {b : ℕ} {k : VerifierProgram α} : OpensFirstAt T k → OpensFirstAt T (.grind b k)
  | query {i : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram α} :
      T <+: ps → OpensFirstAt T (.query i ps k)

open Classical in
/-- **A final query of error `δ`**: the program is a proof of work of `bits` bits, then a challenge
`c`, after which its first opening is at positions beginning with `pos c`; and for any positions
`L`, `2^-min(bits, 64)` times the probability that a uniform challenge's `pos c` is a prefix of `L`
is at most `δ`. -/
def FinalQuery (δ : ENNReal) (t : VerifierProgram Unit) : Prop :=
  ∃ (bits : ℕ) (pos : E → List ℕ) (k : E → VerifierProgram Unit),
    t = .grind bits (.sample k) ∧ (∀ c, OpensFirstAt (pos c) (k c)) ∧
    ∀ L : List ℕ, (2 : ENNReal)⁻¹ ^ min bits 64 *
      (((Finset.univ.filter fun c : E ↦ pos c <+: L).card : ENNReal) / Fintype.card E) ≤ δ

/-- **The opening cut before its final query**, of the scheme `C`: the cut of the opening of
claims at sizes `(μ, R)`, returning the extractor's data and the program left, and the extractor
from the data and the words committed up to the cut. -/
structure OpeningCut (C : PolyCommitment) where
  /-- What the extractor keeps of the cut's run. -/
  Data : Type
  /-- The opening up to its final query. -/
  cut : ℕ → ℕ → List StackClaim → VerifierProgram (Data × VerifierProgram Unit)
  /-- The extractor on the cut's data and the words committed up to it. -/
  extract : (μ R : ℕ) → Data → List (ℕ × ℕ × Word) → Option (Column μ)

/-- **The cut is the opening's**, with a final query of error `δ` left, and the scheme's extractor
reads only what the cut returns: the opening is the cut then the program it returns; at admissible
sizes that program is a final query of error `δ`; and on a run of the cut returning `d` then of
`d`'s program, the scheme's extractor (`PolyCommitment.ext`) is `extract` on `d` and the words
committed up to the cut. -/
structure OpeningCut.Sound {C : PolyCommitment} (K : OpeningCut C) (δ : ENNReal) : Prop where
  /-- The opening is the cut, then the program left. -/
  opening_eq : ∀ μ R claims, C.opening μ R claims = (K.cut μ R claims).bind fun d ↦ d.2
  /-- The program left is a final query. -/
  finalQuery : ∀ {μ R : ℕ} {claims : List StackClaim} {l : List Ev}
    {d : K.Data × VerifierProgram Unit}, C.Admissible μ R →
    (K.cut μ R claims).after l = some (.ret d) → FinalQuery δ d.2
  /-- The scheme's extractor reads the cut's data and the words up to the cut. -/
  extract_eq : ∀ {μ R : ℕ} {claims : List StackClaim} {h₀ l₁ l₂ : List Ev}
    {d : K.Data × VerifierProgram Unit}, C.Admissible μ R →
    (K.cut μ R claims).after l₁ = some (.ret d) → d.2.after l₂ = some (.ret ()) →
    C.ext μ R claims h₀ (l₁ ++ l₂) = K.extract μ R d.1 (commits (h₀ ++ l₁))

/-! ## The SNARK of a polynomial IOP -/

/-- **A polynomial IOP made a SNARK's**: statements with witnesses and a relation, the seeding,
and per statement an announcement program, and at an announcement `a` a reduction on a stack of
`stackLog x a` variables at rate `rate x a`, a relation on stacks and a decoder of witnesses. -/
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
  /-- The reduction at an announcement. -/
  reduction : Statement → Announcement → Reduction
  /-- The stacks the reduction is knowledge sound for. -/
  Valid : (x : Statement) → (a : Announcement) → Column (stackLog x a) → Prop
  /-- The witness of a stack. -/
  decode : (x : Statement) → (a : Announcement) → Column (stackLog x a) → Option (Witness x)

namespace SnarkPiop

variable (S : SnarkPiop) (C : PolyCommitment)

/-- **The verifier program** with the scheme `C`: the announcement, then the compiled IOP;
accept where it returns. -/
def program (x : S.Statement) : VerifierProgram Bool := do
  let a ← S.announce x
  compile C (S.reduction x a) (S.stackLog x a) (S.rate x a)
  return true

/-- **The argument** of the IOP with the scheme `C`. -/
def argument : Argument := ⟨S.Statement, S.seeding, S.program C⟩

/-- **The program cut before the opening's final query**: the announcement, the compiled IOP up
to the opening, the opening's cut; the announcement and the cut's data, and the final query
left. -/
def cut {C : PolyCommitment} (K : OpeningCut C) (x : S.Statement) :
    VerifierProgram ((S.Announcement × K.Data) × VerifierProgram Unit) := do
  let a ← S.announce x
  let claims ← openingClaims C (S.reduction x a) (S.stackLog x a) (S.rate x a)
  let d ← K.cut (S.stackLog x a) (S.rate x a) claims
  return ((a, d.1), d.2)

/-- **The extractor of the SNARK**: the extractor of the cut (`cutExtractor`), the scheme's
extractor on the cut's data and words, then the witness the stack decodes to. -/
def extractor {C : PolyCommitment} (K : OpeningCut C) :
    StraightLineExtractor S.Statement S.Witness :=
  cutExtractor S.seeding (S.cut K) fun x d words ↦
    (K.extract (S.stackLog x d.1) (S.rate x d.1) d.2 words).bind (S.decode x d.1)

/-- **The IOP is SNARK-ready for `C` with error `ε`**: at every announcement the program returns,
the scheme is admissible, nothing was committed, the reduction is round-by-round knowledge sound
for `Valid` with error `ε`, a lead `L ≤ ε` and the opening's lead for `C.maxClaims` claims after
it (`Reduction.Sound`), and every valid stack decodes to a witness of the relation. -/
structure Sound (ε : ENNReal) : Prop where
  /-- The scheme is admissible at an announcement. -/
  admissible : ∀ {x l a}, (S.announce x).after l = some (.ret a) →
    C.Admissible (S.stackLog x a) (S.rate x a)
  /-- The announcement commits nothing. -/
  commits_nil : ∀ {x l a}, (S.announce x).after l = some (.ret a) → commits l = []
  /-- The reduction is knowledge sound. -/
  reduction : ∀ {x l a}, (S.announce x).after l = some (.ret a) → ∃ L ≤ ε,
    (S.reduction x a).Sound C.maxClaims (S.stackLog x a) (S.Valid x a) ε L
      (C.lead (S.stackLog x a) (S.rate x a) C.maxClaims)
  /-- A valid stack decodes to a witness. -/
  decode : ∀ {x l a} (q : Column (S.stackLog x a)), (S.announce x).after l = some (.ret a) →
    S.Valid x a q → ∃ w, S.decode x a q = some w ∧ S.Relation x w

end SnarkPiop

/-! ## The theorems -/

/-- **The Fiat-Shamir SNARK of a polynomial IOP is knowledge sound** in the random-permutation
model, for its straight-line extractor: for a sound scheme `C` whose opening's cut leaves a final
query of error `δ`, an IOP SNARK-ready for `C` with error `ε ≥ C.err`, and programs of cost `n`
grinding at most `64` bits, an adversary of `Q` queries breaks it with probability at most
`fsKnowledgeError ε δ n Q`. -/
def GenericKnowledgeSound : Prop :=
  ∀ (C : PolyCommitment) (K : OpeningCut C) (S : SnarkPiop) (ε δ : ENNReal) (height n : ℕ),
    C.Sound → K.Sound δ → C.err ≤ ε → S.Sound C ε →
    (∀ x, Resources (S.program C x) height n 64) →
    (S.argument C).KnowledgeSound S.Relation (S.extractor K) (fsKnowledgeError ε δ n)

/-- **Fiat-Shamir compilation keeps perfect interactive completeness**: for every argument whose
program reads first, of cost `n` and grinding at most `bits ≤ 64` bits, every script that always
wins the program's interactive run, compiled with at most `2^64` nonces per proof of work, is
rejected with probability at most `fsCompletenessError height n bits fuel`. -/
def GenericComplete : Prop :=
  ∀ (A : Argument) (height n bits : ℕ), bits ≤ 64 → ∀ x, (∃ k, A.program x = .read k) →
    Resources (A.program x) height n bits → ∀ script : Script Unit,
    (A.program x).AlwaysAccepts script → ∀ fuel ≤ 2 ^ 64,
    Pr{let v ← A.completenessExperiment script x fuel}[v = false] ≤
      fsCompletenessError height n bits fuel

end LeanVM.Protocol.Compiler

end
