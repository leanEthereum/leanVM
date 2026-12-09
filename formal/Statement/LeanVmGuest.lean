module

public import Statement.LeanVmGuestBatching
public import Statement.LeanXmss
public import Statement.LeanSphincs
public import Statement.LeanDa
public import Statement.Data.Bytecode
public import Statement.CostMachine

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
are `LeanXmss.lean`'s and `LeanSphincs.lean`'s with Keccak-256 as their hash; LeanDA is
`LeanDa.lean`'s.
-/

@[expose] public section

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## The claims -/

/-- A leanXMSS key and a message it signed, at a leaf index the claim does not record: a raw
signature's claim, its key whole. -/
abbrev LeanXmssClaim : Type := LeanXmss.PublicKey × HashSig.Message

abbrev LeanSphincsClaim : Type := Sphincs.PublicKey × HashSig.Message

/-- **A claim's eight cells**, either scheme's, from its public parameter `p` (`18` bytes), its
message digest's input `x` (at most a block, the randomizer zero) and the first of its message's
three lane pairs `m`: `p` as the cells `(0, p[0…8))` and `(p[8…16), p[16…18))`, the limbs a hash
input's odd layout reads it in, then `x`'s first block (`padBlock`ed if shorter than a block) as its
lanes `2` to `7` and `m` to `m + 5`, two a cell, a lane past the block zero; the other lanes are the
same for every claim of a scheme, and the guest program reads them as constants
(`lean_ethereum.py`). -/
def packedClaimCells (p x : List UInt8) (m : Nat) : List E :=
  let block := if x.length < rate then padBlock x else x
  let lane (l : Nat) : K := K.ofLane (littleEndianLane block l)
  let pLane (l : Nat) : K := K.ofLane (littleEndianLane p l)
  [E.ofLimbs 0 (pLane 0), E.ofLimbs (pLane 1) (pLane 2), E.ofLimbs (lane 2) (lane 3),
    E.ofLimbs (lane 4) (lane 5), E.ofLimbs (lane 6) (lane 7), E.ofLimbs (lane m) (lane (m + 1)),
    E.ofLimbs (lane (m + 2)) (lane (m + 3)), E.ofLimbs (lane (m + 4)) (lane (m + 5))]

/-- **A claim as a statement carries it**: the Keccak-256 digest of its eight cells' bytes
(`packedClaimCells`), two cells. A statement names a key and a message up to a Keccak-256 collision
of the cells. -/
abbrev Claim : Type := Digest256

/-- A leanXMSS claim's cells: from the key's public parameter and the message digest's input
`R ‖ P ‖ root ‖ M' ‖ BE_32(e)` with `R` and the leaf index `e` zero (`LeanXmss.claimDigestInput`),
its message's lanes from `10`: a claim holds no leaf index. -/
def LeanXmssClaim.cells (claim : LeanXmssClaim) : List E :=
  let f := claim.1.fields
  packedClaimCells (HashSig.littleEndianBytes 18 f.parameter)
    (LeanXmss.claimDigestInput f claim.2) 10

/-- A leanSPHINCS claim's cells: from the key's `P` (its first 18 bytes, the root the rest) and the
message digest's input with the randomizer zero (`Sphincs.messageDigestInput`), its message's lanes
from `12`. -/
def LeanSphincsClaim.cells (claim : LeanSphincsClaim) : List E :=
  let pk := claim.1.bytes.toList
  packedClaimCells (pk.take 18)
    (Sphincs.messageDigestInput (List.replicate 18 0) (pk.take 18) (pk.drop 18)
      claim.2.bytes.toList) 12

/-- The digest of cells' bytes, as the guest program hashes a claim's cells (`keccak_cells`,
`lean_ethereum.py`). -/
def cellsDigest (cells : List E) : Claim :=
  keccak256 (cells.flatMap E.toBytes)

/-- A raw leanXMSS claim as a statement carries it: the digest of its cells. -/
def LeanXmssClaim.toClaim (claim : LeanXmssClaim) : Claim :=
  cellsDigest claim.cells

/-- A raw leanSPHINCS claim as a statement carries it: the digest of its cells. -/
def LeanSphincsClaim.toClaim (claim : LeanSphincsClaim) : Claim :=
  cellsDigest claim.cells

/-- **Cells no leanXMSS claim has**: the guest program hashes a signature's hinted claim cells
without checking that they are a claim's (`verify_lean_xmss`, `lean_ethereum.py`), and a digest of
such cells names no key and message. -/
def LeanXmssClaim.NoneHas (cells : List E) : Prop :=
  ∀ claim : LeanXmssClaim, claim.cells ≠ cells

/-- Cells no leanSPHINCS claim has (`verify_lean_sphincs`, `lean_ethereum.py`). -/
def LeanSphincsClaim.NoneHas (cells : List E) : Prop :=
  ∀ claim : LeanSphincsClaim, claim.cells ≠ cells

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
  xmss : List Claim
  sphincs : List Claim
  daDigest : Digest256

structure NodeStatement where
  claims : NodeClaims
  /-- The claim on the bytecode it defers to its parent: its value at a point. -/
  deferredClaim : BytecodeClaim

/-! ## The statement's digest

Each digest is Keccak-256 of its preimage; the preimages are also the inputs of the candidate
collisions (`collisionCandidates`, below). -/

/-- A claim as the `32` bytes its list hashes: its digest's. -/
def claimBytes (claim : Claim) : List UInt8 := digestBytes claim

def claimListPreimage (claims : List Claim) : List UInt8 :=
  claims.flatMap claimBytes

/-- The digest of a list of claims, leanXMSS's or leanSPHINCS's (the guest program's
`claim_list_digest`, `lean_ethereum.py`). -/
def claimListDigest (claims : List Claim) : Digest256 :=
  keccak256 (claimListPreimage claims)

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
    digestBytes (claimListDigest statement.claims.xmss) ++
    digestBytes (claimListDigest statement.claims.sphincs) ++
    digestBytes statement.claims.daDigest ++
    statement.deferredClaim.toWords.flatMap E.toBytes

/-- **The statement's digest under `iv`**, a node's public input (`statement_digest`,
`lean_ethereum.py`). -/
def statementDigest (iv : Digest256) (statement : NodeStatement) : Digest256 :=
  keccak256 (statementPreimage iv statement)

end LeanVM.Node

/-! ## The witnesses -/

namespace LeanVM.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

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

open LeanVM.Parameters

/-- What a leaf defers: the bytecode at the all-zero point (`main`'s leaf branch,
`lean_ethereum.py`). The value is the outer verifier's to check. -/
def HasZeroPoint (bytecode : List K) (claim : BytecodeClaim) : Prop :=
  claim.bytecodePoint = List.replicate (Nat.log2 bytecode.length) 0

end LeanVM.Protocol.Verifier.BytecodeClaim

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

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
  /-- Claim cells the node hashed for a leanXMSS claim that no leanXMSS claim has
  (`LeanXmssClaim.NoneHas`). -/
  xmssOtherCells : List (List E) := []
  /-- Claim cells the node hashed for a leanSPHINCS claim that no leanSPHINCS claim has. -/
  sphincsOtherCells : List (List E) := []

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
index), every other cells are no claim's (`NoneHas`), and the declared leanXMSS claims are a
sub-multiset (`IsSubMultiset`) of the raw signatures' claims (`LeanXmssClaim.toClaim`), the other
cells' digests (`cellsDigest`) and the entries of the children's statements' lists: a claim
declared `n` times is held `n` times, each raw signature, other cells or child's entry holding one
(`main`, `child_claims`, `child_claims_mono`, `lean_ethereum.py`: each declared claim has a
coverage slot of its own, written once, and each holder writes one slot); likewise for
leanSPHINCS.

A declared claim `(pk, m).toClaim` is so held by a signature verifying `(pk, m)`, or by a raw
signature or other cells whose cells differ from `(pk, m).cells` and have the same digest, a
Keccak-256 collision, or by a child's entry. A declared claim no claim's cells hash to says nothing
of any key and message. -/
def SignatureClaimsHeld (statement : NodeStatement) (witness : NodeWitness) : Prop :=
  (∀ raw ∈ witness.xmssSignatures, LeanXmss.verifyWithKeccak raw.1.1 raw.1.2 raw.2 = true) ∧
  (∀ raw ∈ witness.sphincsSignatures, Sphincs.verifyWithKeccak raw.1.1 raw.1.2 raw.2 = true) ∧
  (∀ cells ∈ witness.xmssOtherCells, LeanXmssClaim.NoneHas cells) ∧
  (∀ cells ∈ witness.sphincsOtherCells, LeanSphincsClaim.NoneHas cells) ∧
  IsSubMultiset statement.claims.xmss (witness.xmssSignatures.map (·.1.toClaim) ++
    witness.xmssOtherCells.map cellsDigest ++
    (witness.children.map (·.statement.claims.xmss)).flatten) ∧
  IsSubMultiset statement.claims.sphincs (witness.sphincsSignatures.map (·.1.toClaim) ++
    witness.sphincsOtherCells.map cellsDigest ++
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

/-- **The candidate collisions** of two statements' digests: the pairs of inputs of the hashes the
digests compute, the outer one and the two claim lists'. The DA digest enters the preimage as it
is. -/
def collisionCandidates (iv : Digest256) (statement : NodeStatement) (iv' : Digest256)
    (statement' : NodeStatement) : List (List UInt8 × List UInt8) :=
  [(statementPreimage iv statement, statementPreimage iv' statement'),
    (claimListPreimage statement.claims.xmss, claimListPreimage statement'.claims.xmss),
    (claimListPreimage statement.claims.sphincs, claimListPreimage statement'.claims.sphincs)]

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

/-- The deployed guest's instructions from pc `0`, in order: the generated `Statement/Data/`'s
blocks, joined. Irreducible, so that elaboration never unfolds the whole code. -/
@[irreducible] def guestCode : Array LeanVM.Semantics.LeanIsaInstruction :=
  Data.blocks.flatten.toArray

/-- **The deployed leanISA guest program**: `2^19` slots, the guest's instructions from pc `0`, then
the padding `SET fp[0] = 0`. -/
def guestProgram : LeanVM.Semantics.LeanIsaProgram :=
  ⟨19, by decide, fun i ↦ guestCode.getD i.val (.setConstant (Data.a 0) (Data.k 0 0))⟩

end LeanVM.Guest

/-! ## The batching on its own -/

namespace LeanVM.Guest.Batch

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Node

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

The decoder that names the witness is a program of the cost machine (`CostMachine.lean`), as the
extractor is (`LeanVM.extractorComputedBy`); `GuestKnowledgeSoundness` says what it must output. -/

namespace LeanVM.CostMachine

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
  (w.children, w.xmssSignatures, w.sphincsSignatures, w.daMatrix, w.batchingHints,
    w.xmssOtherCells, w.sphincsOtherCells)
instance : Encode Decoding := .via fun d ↦ (d.iv, d.statement, d.witness)

/-- The guest decoder's input: the program, then the execution's memory log-size, memory, steps
and `KECCAK` rows. The rows carry the hinted values (`KeccakFree`), which hold signature data that
memory does not. -/
def encodeGuestWitnessDecoderInput (program : Semantics.LeanIsaProgram)
    (execution : Execution program) : List Nat :=
  encode program ++ encode execution.logMemorySize ++ encode execution.memory ++
    encode execution.stepCount ++ encode execution.keccakRows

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
  2 ^ 18 * (execution.stepCount + execution.keccakRows.length) +
    2 ^ 24 * 2 ^ execution.logMemorySize + 2 ^ 36

/-- **Knowledge soundness of the leanISA guest program, its witness named**: on every valid
execution of `LeanVM.Guest.guestProgram` on a public input, the decoder program
`guestWitnessDecoder`, of size at most `CostMachine.maxProgramSize` (`CostMachine.output`), run
on the encoded program and execution within its budget, outputs the encoding of a decoding that
explains the input (`ExplainsPublicInput`: an IV, the node statement the input commits to under it,
and a witness holding it). -/
def GuestKnowledgeSoundness (guestWitnessDecoder : CostMachine.Program) : Prop :=
  ∀ (input : PublicInput) (execution : Execution Guest.guestProgram),
    ValidExecution Guest.guestProgram input execution →
    ∃ decoding : Decoding,
      CostMachine.output guestWitnessDecoder (guestWitnessDecoderBudget execution)
          (CostMachine.encodeGuestWitnessDecoderInput Guest.guestProgram execution) =
        some (CostMachine.encode decoding) ∧
      ExplainsPublicInput input decoding

end LeanVM.Node

end
