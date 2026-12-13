module

public import Guest.Statement.LeanVmGuestBatching
public import LeanXmss.Statement.LeanXmss
public import Sphincs.Statement.LeanSphincs
public import LeanDa.Statement.LeanDa
public import Guest.Statement.Data.Bytecode
public import Spec.Zkvm.Encoding
public import Security.CostMachine
public import Spec.Zkvm.Limits
public import Security.Snark

/-!
# The leanISA guest program: what a node proves

A node of the aggregation has claims (`NodeStatement`: leanXMSS and leanSPHINCS claims, a DA
digest, and a claim it defers on the guest program's bytecode) and witnesses (`NodeWitness`: raw
signatures, a blob matrix, children carrying proofs, the batching's hints). What a valid execution
of the guest program establishes is that the witnesses hold the claims, `NodeRelation`: its
signatures, its DA digest, its children's proofs, and its deferred claim, the batching of its
children's.

The node's public input is its statement's digest under an IV (`statementDigest`). After the
relation: the binding of the statement's digest (`StatementDigestBinds`), the batching's soundness
(`BatchingSound`), and the guest decoder a program computes, with what its decoding explains
(`ExplainsPublicInput`) and **`GuestKnowledgeSoundness`**. The batching (`batch`) is
`LeanVmGuestBatching.lean`'s; the completeness side is `LeanVmGuestCompleteness.lean`.

The guest program is `guests/lean_ethereum.py`, cited by its items' names. The signature schemes
are `LeanXmss.lean`'s and `Sphincs/Statement/LeanSphincs.lean`'s with Keccak-256 as their hash; LeanDA is
`LeanDa.lean`'s.
-/

@[expose] public section

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Common.KeccakHash Common Common.Parameters
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## The claims -/

/-- A leanXMSS key and a message it signed, at a leaf index the claim does not record. -/
abbrev LeanXmssClaim : Type := LeanXmss.PublicKey × HashSig.Message

abbrev LeanSphincsClaim : Type := Sphincs.PublicKey × HashSig.Message

/-- **A DA claim**: a blob matrix's commitment and the membership challenge whose dual codeword
its rows are orthogonal to. A statement carries the claim's digest (`daClaimDigest`). -/
structure DaClaim where
  daRoot : Digest256
  /-- The membership challenge `z`, which the guest program reads as a hint (`da_challenge`,
  `lean_ethereum.py`); the deployed outer verifier derives it from the root
  (`LeanDa.membershipChallengeWith`). -/
  membershipChallenge : E
  deriving DecidableEq, Inhabited

/-- A node's claims: leanXMSS claims, leanSPHINCS claims, and its DA digest: a DA claim's
`daClaimDigest`, or `zeroDigest` without one. -/
structure NodeClaims where
  xmss : List LeanXmssClaim
  sphincs : List LeanSphincsClaim
  daDigest : Digest256

structure NodeStatement where
  claims : NodeClaims
  /-- The claim on the bytecode it defers to its parent: its value at a point. -/
  deferredClaim : BytecodeClaim

/-! ## The statement's digest

Each digest is Keccak-256 of its preimage; the preimages are also the inputs of the candidate
collisions (`collisionCandidates`, below). -/

/-- **A claim as the `80` bytes its list hashes**, from its key's `P` and root (`18` bytes each)
and its message `m` (`36`): the root's bytes `12` and `13`, `P`, the root's first `12` bytes,
`m`'s first `32` bytes from byte `s` then up to byte `s`, `m`'s last `4`, the root's last `4`,
then eight zero bytes. -/
def claimBytes (P root : List UInt8) (s : Nat) (message : HashSig.Message) : List UInt8 :=
  let m := message.bytes.toList
  (root.drop 12).take 2 ++ P ++ root.take 12 ++ (m.take 32).drop s ++ m.take s ++ m.drop 32 ++
    root.drop 14 ++ List.replicate 8 0

/-- A leanXMSS claim's bytes, its key `root ‖ P`: its message split at byte `30`. -/
def LeanXmssClaim.bytes (claim : LeanXmssClaim) : List UInt8 :=
  claimBytes (claim.1.bytes.toList.drop 18) (claim.1.bytes.toList.take 18) 30 claim.2

/-- A leanSPHINCS claim's bytes, its key `P ‖ root`: its message split at byte `32`. -/
def LeanSphincsClaim.bytes (claim : LeanSphincsClaim) : List UInt8 :=
  claimBytes (claim.1.bytes.toList.take 18) (claim.1.bytes.toList.drop 18) 32 claim.2

def claimListPreimage {Claim : Type} (claimBytes : Claim → List UInt8) (claims : List Claim) :
    List UInt8 :=
  claims.flatMap claimBytes

/-- The digest of a list of leanXMSS claims (`claimBytes = LeanXmssClaim.bytes`) or of
leanSPHINCS claims (`LeanSphincsClaim.bytes`) (the guest program's `claim_list_digest`,
`lean_ethereum.py`). -/
def claimListDigest {Claim : Type} (claimBytes : Claim → List UInt8) (claims : List Claim) :
    Digest256 :=
  keccak256 (claimListPreimage claimBytes claims)

/-- A DA claim's digest, which a statement carries: Keccak-256 of the root, then the challenge as
its two limbs and two zero words, little-endian (the guest program's
`keccak([root_0, root_1], [z, 0])`, `lean_ethereum.py`). -/
def daClaimDigest (claim : DaClaim) : Digest256 :=
  keccak256 (digestBytes claim.daRoot ++ E.toBytes claim.membershipChallenge ++ List.replicate 16 0)

/-- The DA digest of a statement without a DA claim: zeros (`own_da`'s zero cells,
`lean_ethereum.py`). -/
def zeroDigest : Digest256 := Vector.replicate 4 0

/-- The bytes `statementDigest iv statement` hashes: the IV, the leanXMSS and leanSPHINCS
claims' digests, the DA digest, then the deferred claim's words (`BytecodeClaim.toWords`), each
as its two lanes. Each list's digest binds its length through Keccak's padding. -/
def statementPreimage (iv : Digest256) (statement : NodeStatement) : List UInt8 :=
  digestBytes iv ++
    digestBytes (claimListDigest LeanXmssClaim.bytes statement.claims.xmss) ++
    digestBytes (claimListDigest LeanSphincsClaim.bytes statement.claims.sphincs) ++
    digestBytes statement.claims.daDigest ++
    statement.deferredClaim.toWords.flatMap E.toBytes

/-- **The statement's digest under `iv`**, a node's public input (`statement_digest`,
`lean_ethereum.py`). -/
def statementDigest (iv : Digest256) (statement : NodeStatement) : Digest256 :=
  keccak256 (statementPreimage iv statement)

end LeanVM.Node

/-! ## The witnesses -/

namespace LeanVM.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Common.KeccakHash Common Common.Parameters

/-- What holds a DA claim: a matrix of codewords. -/
structure MatrixWitness where
  rows : List (List E)

/-- **The matrix opens the DA claim `⟨root, z⟩`** (`da_verify`, `lean_ethereum.py`): `1` to
`LeanDa.maxRows` codewords of `2^14` symbols commit to `root` (the commitment to the matrix they
form, `LeanDa.commitCells`, over Keccak-f[1600]), and each is orthogonal to the dual codeword of
`z`, `L(x) = ∏_j (1 + z^(2^j) Ŵ_j(x))` (`LeanDa.dualCodewordAt`, which the guest program builds
from `z`: `da_vector`, `lean_ethereum.py`). Only where `z` is the root's membership challenge, as
the deployed outer verifier derives it (no end statement here assumes it), does this imply
LeanDA's relation (`LeanDa.relationWith`, at the deployed Keccak-f[1600]);
`LeanDa.LeanDaMembershipSound` makes such rows codewords over the model's permutation, and no
statement composes the two. -/
def MatrixWitness.Opens (root : Digest256) (z : E) (witness : MatrixWitness) : Prop :=
  1 ≤ witness.rows.length ∧ witness.rows.length ≤ LeanDa.maxRows ∧
    (∀ row ∈ witness.rows, row.length = 2 ^ LeanDa.logM) ∧
    LeanDa.commitCells keccakF1600 (LeanDa.cellsOfRows witness.rows) = root ∧
    ∀ row ∈ witness.rows, LeanDa.innerProduct (LeanDa.dualCodewordAt z) (fun b ↦ row.getD b 0) = 0

end LeanVM.Da

namespace LeanVM.Protocol.Verifier.BytecodeClaim

open Common.Parameters

/-- What a leaf defers: the bytecode at the all-zero point (`main`'s leaf branch,
`lean_ethereum.py`). The value is the outer verifier's to check. -/
def HasZeroPoint (bytecode : List K) (claim : BytecodeClaim) : Prop :=
  claim.bytecodePoint = List.replicate (Nat.log2 bytecode.length) 0

end LeanVM.Protocol.Verifier.BytecodeClaim

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Common.KeccakHash Common Common.Parameters
open LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier

structure Child where
  statement : NodeStatement
  /-- The claim on the bytecode its proof makes. -/
  freshClaim : BytecodeClaim
  proof : Proof

structure NodeWitness where
  children : List Child
  xmssSignatures : List (LeanXmssClaim × LeanXmss.Signature)
  sphincsSignatures : List (LeanSphincsClaim × Sphincs.Signature)
  /-- The blob matrix the node checks directly, with the DA claim it opens. -/
  daMatrix : Option (DaClaim × Da.MatrixWitness)
  batchingHints : BatchingHints

/-- What the node batches of each child under `iv`: its public input (its statement's digest),
its proof's claim and its statement's deferred claim. -/
def NodeWitness.childClaims (witness : NodeWitness) (iv : Digest256) : List ChildClaims :=
  witness.children.map fun child ↦
    ⟨statementDigest iv child.statement, child.freshClaim, child.statement.deferredClaim⟩

/-! ## What the guest program proves

Each of `NodeRelation`'s conditions, with what it reads, then the relation. -/

/-- `l₁` is a sub-multiset of `l₂`: some permutation of `l₁` is a sublist of `l₂`. -/
def IsSubMultiset {α : Type} (l₁ l₂ : List α) : Prop := ∃ l : List α, l.Perm l₁ ∧ l.Sublist l₂

/-- **Every signature claim is held**: every raw signature verifies its claim (at any leaf
index), and the declared leanXMSS claims are a sub-multiset (`IsSubMultiset`) of the raw signatures'
claims and the entries of the children's statements' lists: a claim declared `n` times is held `n`
times, each raw signature or child's entry holding one (`main`, `child_claims`,
`child_claims_mono`, `lean_ethereum.py`: each declared claim has a coverage slot of its own, written
once, and each holder writes one slot); likewise for leanSPHINCS. -/
def SignatureClaimsHeld (statement : NodeStatement) (witness : NodeWitness) : Prop :=
  (∀ raw ∈ witness.xmssSignatures, LeanXmss.verifyWithKeccak raw.1.1 raw.1.2 raw.2 = true) ∧
  (∀ raw ∈ witness.sphincsSignatures, Sphincs.verifyWithKeccak raw.1.1 raw.1.2 raw.2 = true) ∧
  IsSubMultiset statement.claims.xmss (witness.xmssSignatures.map (·.1) ++
    (witness.children.map (·.statement.claims.xmss)).flatten) ∧
  IsSubMultiset statement.claims.sphincs (witness.sphincsSignatures.map (·.1) ++
    (witness.children.map (·.statement.claims.sphincs)).flatten)

/-- **The DA digest is held**: it is the digest of the DA claim that the matrix checked here
opens; without such a matrix, zero or some child's DA digest (`da_pick`,
`lean_ethereum.py`). -/
def DaDigestHeld (statement : NodeStatement) (witness : NodeWitness) : Prop :=
  match witness.daMatrix with
  | some (claim, matrix) =>
    statement.claims.daDigest = daClaimDigest claim ∧
      LeanVM.Da.MatrixWitness.Opens claim.daRoot claim.membershipChallenge matrix
  | none =>
    statement.claims.daDigest = zeroDigest ∨
      ∃ child ∈ witness.children, child.statement.claims.daDigest = statement.claims.daDigest

/-- **Every child is proven**: the deferring verifier (`verifyDeferred`, the guest program's
`verify_sub`) accepts its proof with its `freshClaim` for its statement's digest under the same
IV. The batching folds the fresh claims into the node's deferred claim. -/
def ChildrenProven (bytecode : List K) (iv : Digest256) (witness : NodeWitness) : Prop :=
  ∀ child ∈ witness.children,
    verifyDeferred bytecode iv (statementDigest iv child.statement) child.freshClaim
      child.proof = true

/-- **The deferred claim batches the children's**: the zero point without children, else `batch`'s
output on their claims. -/
def DeferredClaimBatched (bytecode : List K) (iv : Digest256) (statement : NodeStatement)
    (witness : NodeWitness) : Prop :=
  if witness.children = [] then statement.deferredClaim.HasZeroPoint bytecode
  else Guest.Batch.batch (Nat.log2 bytecode.length) (witness.childClaims iv)
    witness.batchingHints = some statement.deferredClaim

/-- **What the witness `witness` establishes of the statement `statement`**, for the guest
program's bytecode `bytecode` and under the IV `iv`: the witnesses cover the claims (the four
conditions above). -/
def NodeRelation (bytecode : List K) (iv : Digest256) (statement : NodeStatement)
    (witness : NodeWitness) : Prop :=
  SignatureClaimsHeld statement witness ∧ DaDigestHeld statement witness ∧
    ChildrenProven bytecode iv witness ∧ DeferredClaimBatched bytecode iv statement witness

/-! ## What a proof of the guest program establishes, its witness named -/

/-- What a decoder names on an execution: an IV, a statement and a witness. -/
structure Decoding where
  /-- The IV of the statement's digest. -/
  iv : Digest256
  statement : NodeStatement
  witness : NodeWitness

/-- **The candidate collisions** of two statements' digests: the pairs of inputs of the three
hashes the digests compute, the outer one and the two claim lists'. The DA digest enters the
preimage as it is. -/
def collisionCandidates (iv : Digest256) (statement : NodeStatement) (iv' : Digest256)
    (statement' : NodeStatement) : List (List UInt8 × List UInt8) :=
  [(statementPreimage iv statement, statementPreimage iv' statement'),
    (claimListPreimage LeanXmssClaim.bytes statement.claims.xmss,
      claimListPreimage LeanXmssClaim.bytes statement'.claims.xmss),
    (claimListPreimage LeanSphincsClaim.bytes statement.claims.sphincs,
      claimListPreimage LeanSphincsClaim.bytes statement'.claims.sphincs)]

def Collides (input input' : List UInt8) : Prop :=
  input ≠ input' ∧ keccak256 input = keccak256 input'

/-- **The statement's digest binds the IV and the statement**: two statements whose digests
(under two IVs) are equal are the same statement under the same IV, or one of the candidate pairs
is a Keccak-256 collision. Proved by `LeanVM.Guest.Binding.digest_binds`. -/
def StatementDigestBinds : Prop :=
  ∀ (iv iv' : Digest256) (statement statement' : NodeStatement),
    statementDigest iv statement = statementDigest iv' statement' →
    (iv = iv' ∧ statement = statement') ∨
      ∃ p ∈ collisionCandidates iv statement iv' statement', Collides p.1 p.2

abbrev deployedIv (guest : LeanIsaProgram) : Digest256 := fiatShamirIv (bytecodeWords guest)

end LeanVM.Node

namespace LeanVM.Guest

/-- The deployed guest's instructions from pc `0`, in order: the generated `Guest/Statement/Data/`'s
blocks, joined. Irreducible, so that elaboration never unfolds the whole code. -/
@[irreducible] def guestCode : Array LeanVM.Semantics.LeanIsaInstruction :=
  Data.blocks.flatten.toArray

/-- **The deployed leanISA guest program**: `2^19` slots, the guest's instructions from pc `0`, then
the padding `SET fp[0] = 0`. -/
def guestProgram : LeanVM.Semantics.LeanIsaProgram :=
  ⟨19, by decide, fun i ↦ guestCode.getD i.val (.setConstant (Data.a 0) (Data.k 0 0))⟩

/-- **The deployed guest's Fiat-Shamir IV**, as the Rust computes it for the deployed guest and
pins it with its protocol version (`protocol_version_pins_the_guest`,
`crates/aggregation/src/tests.rs`): the 32 bytes
`822830197f9d8f4c0552376925e2a89c3c5e46bb8f7860cb7effa3842cf1cc56`, as four little-endian lanes.
`scripts/regen-guest.sh` fails (`guest-export`, with and without `--check`) when the generated
guest's IV is another, naming it. -/
def expectedGuestIv : Common.Digest256 :=
  #v[0x4c8f9d7f19302882, 0x9ca8e22569375205, 0xcb60788fbb465e3c, 0x56ccf12c84a3ff7e]

end LeanVM.Guest

/-! ## The batching on its own -/

namespace LeanVM.Guest.Batch

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Node
  Common.Parameters

def ChildBytecodeClaimsHold (bytecode : List K) (children : List ChildClaims) : Prop :=
  ∀ child ∈ children, child.freshClaim.Holds bytecode ∧ child.carriedClaim.Holds bytecode

/-- A batching adversary: a computation of the model (`Rpm.Comp`) that outputs children and
hints. -/
abbrev BatchingAdversary : Type := Rpm.Comp (List ChildClaims × BatchingHints)

def batchingGame (adversary : BatchingAdversary) :
    Rpm.Comp (List ChildClaims × Option BytecodeClaim) := do
  let (children, hints) ← adversary
  let deferred ← batchWith Rpm.queryPermutation (Nat.log2 (bytecodeWords guestProgram).length)
    children hints
  pure (children, deferred)

/-- **The batching in the random-permutation model**: for an adversary of at most `Q` queries to `π`
and `π⁻¹` on every path (`Rpm.permutationCallCost`, its coins free), against the lazily sampled
permutation, the batching defers a claim that holds of the guest program's bytecode while a child's
claim is false with probability at most `(Q + 2^9) / 2^125 + 5 (Q + 2^9)² / 2^256`. -/
def BatchingSound : Prop :=
  let bytecode := bytecodeWords guestProgram
  ∀ (adversary : BatchingAdversary) (Q : Nat),
    adversary.QueryCostAtMost Rpm.permutationCallCost Q →
    Rpm.Pr (Rpm.run (batchingGame adversary))
        (fun (children, deferred) ↦ (∃ claim ∈ deferred, claim.Holds bytecode) ∧
          ¬ ChildBytecodeClaimsHold bytecode children) ≤
      ((Q : Rat) + 2 ^ 9) / 2 ^ 125 + 5 * ((Q : Rat) + 2 ^ 9) ^ 2 / 2 ^ 256

end LeanVM.Guest.Batch

/-! ## The guest decoder a program computes

The decoder that names the witness is a program of the cost machine (`Security/CostMachine.lean`),
as the extractor is (`LeanVM.extractorComputedBy`); `GuestKnowledgeSoundness` says what it must
output. -/

namespace LeanVM.CostMachine

open Cost.Machine

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

/-! ### How the decoder's output is encoded: each structure as the tuple of its fields -/

instance : Encode HashSig.Message := .via (·.bytes)
instance : Encode LeanXmss.PublicKey := .via (·.bytes)
instance : Encode Sphincs.PublicKey := .via (·.bytes)
instance : Encode LeanXmss.Signature := .via (·.bytes)
instance : Encode Sphincs.Signature := .via (·.bytes)
instance : Encode BytecodeClaim := .via fun c ↦ (c.bytecodePoint, c.bytecodeValue)
instance : Encode DaClaim := .via fun c ↦ (c.daRoot, c.membershipChallenge)
instance : Encode Da.MatrixWitness := .via (·.rows)
instance : Encode NodeClaims := .via fun c ↦ (c.xmss, c.sphincs, c.daDigest)
instance : Encode NodeStatement := .via fun s ↦ (s.claims, s.deferredClaim)
instance : Encode Child := .via fun c ↦ (c.statement, c.freshClaim, c.proof)
instance : Encode BatchingHints :=
  .via fun h ↦ (h.lambdaGrindNonce, h.sumcheckMessages, h.finalBytecodeValue)
instance : Encode NodeWitness := .via fun w ↦
  (w.children, w.xmssSignatures, w.sphincsSignatures, w.daMatrix, w.batchingHints)
instance : Encode Decoding := .via fun d ↦ (d.iv, d.statement, d.witness)

def encodeGuestWitnessDecoderInput (program : Semantics.LeanIsaProgram)
    (execution : Execution program) : List Nat :=
  encode program ++ encode execution

end LeanVM.CostMachine

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics

/-! ### The guest decoder's budget -/

/-- **The decoding explains the public input `input`**: its IV and statement have the input's
digest (the statement is the one the input commits to), and its witness holds that statement's
claims for the guest program (`NodeRelation`). -/
def ExplainsPublicInput (input : PublicInput) (decoding : Decoding) : Prop :=
  statementDigest decoding.iv decoding.statement = publicInputDigest input ∧
    NodeRelation (bytecodeWords Guest.guestProgram) decoding.iv decoding.statement
      decoding.witness

/-- The decoder's budget, with the deployed guest's constants: `program` is only ever
`Guest.guestProgram`. -/
def guestWitnessDecoderBudget {program : LeanIsaProgram} (execution : Execution program) : Nat :=
  2 ^ 18 * execution.stepCount + 2 ^ 24 * 2 ^ execution.logMemorySize + 2 ^ 36

/-- **Knowledge soundness of the leanISA guest program, its witness named**: on every valid
execution of `LeanVM.Guest.guestProgram` on a public input within leanVM's limits
(`WithinLimits`), the decoder program `guestWitnessDecoder`, of size at most
`Cost.Machine.maxProgramSize` (`Cost.Machine.output`), run on the encoded program and execution
within its budget, outputs the encoding of a decoding that explains the input
(`ExplainsPublicInput`: an IV, the node statement the input commits to under it, and a witness
holding it). -/
def GuestKnowledgeSoundness (guestWitnessDecoder : Cost.Machine.Program) : Prop :=
  ∀ (input : PublicInput) (execution : Execution Guest.guestProgram),
    ValidExecution Guest.guestProgram input execution → WithinLimits execution →
    ∃ decoding : Decoding,
      Cost.Machine.output guestWitnessDecoder (guestWitnessDecoderBudget execution)
          (CostMachine.encodeGuestWitnessDecoderInput Guest.guestProgram execution) =
        some (Cost.Machine.encode decoding) ∧
      ExplainsPublicInput input decoding

end LeanVM.Node

end
