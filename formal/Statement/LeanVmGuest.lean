module

public import Statement.LeanVmGuestBatching
public import Statement.LeanXmss
public import Statement.LeanSphincs
public import Statement.LeanDa
public import Statement.Data.Bytecode
public import Statement.CostMachine

open EthLib.Cryptography.Hash.Keccak (State keccakF Lanes2 Lanes4 toLEBytes keccak256ToLanes)

/-!
# The leanISA guest program: what a node proves

A node of the aggregation has claims (`NodeStatement`: leanXMSS and leanSPHINCS claims, a DA
digest, and a claim it defers on the guest program's bytecode) and witnesses (`NodeWitness`: raw
signatures, a blob matrix, children carrying proofs, the batching's hints). What a valid execution
of the guest program establishes is that the witnesses hold the claims, `NodeRelation`: its
signatures, its DA digest, its children's proofs, and its deferred claim, the batching of its
children's.

The node's public input is its statement's digest under a seed (`statementDigest`). After the
relation: the binding of the statement's digest (`StatementDigestBinds`), the batching's soundness
(`BatchingSound`), and the guest decoder a program computes, with what its decoding explains
(`ExplainsPublicInput`) and **`GuestKnowledgeSoundness`**. The batching (`batch`) is
`LeanVmGuestBatching.lean`'s; the completeness side is `LeanVmGuestCompleteness.lean`.

The guest program is `guests/lean_ethereum.py`, cited by its items' names. The signature schemes
are `LeanXmss.lean`'s and `LeanSphincs.lean`'s (both EthLib's) with Keccak-256 as their hash; LeanDA is
`LeanDa.lean`'s.
-/

@[expose] public section

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## The claims -/

/-- A leanXMSS key and a message it signed, at a leaf index the claim does not record. -/
abbrev LeanXmssClaim : Type := EthLib.Cryptography.Xmss.PublicKey × HashSig.Message

/-- A leanSPHINCS key and a message it signed. -/
abbrev LeanSphincsClaim : Type := EthLib.Cryptography.Sphincs.PublicKey × HashSig.Message

/-- **A DA claim**: a blob matrix's commitment and the membership challenge whose dual codeword
its rows are orthogonal to. A statement carries the claim's digest (`daClaimDigest`). -/
structure DaClaim where
  /-- The commitment to the matrix's codewords. -/
  daRoot : Lanes4
  /-- The membership challenge `z`, which the guest program reads as a hint (`da_challenge`,
  `lean_ethereum.py`); the deployed outer verifier derives it from the root
  (`LeanDa.membershipChallengeWith`). -/
  membershipChallenge : E
  deriving DecidableEq, Inhabited

/-- A node's claims: leanXMSS claims, leanSPHINCS claims, and its DA digest: a DA claim's
`daClaimDigest`, or `zeroDigest` without one. -/
structure NodeClaims where
  /-- The leanXMSS claims. -/
  xmss : List LeanXmssClaim
  /-- The leanSPHINCS claims. -/
  sphincs : List LeanSphincsClaim
  /-- The DA digest. -/
  daDigest : Lanes4

/-- A node's statement: its claims and its deferred claim. -/
structure NodeStatement where
  /-- Its signature and DA claims. -/
  claims : NodeClaims
  /-- The claim on the bytecode it defers to its parent: its value at a point. -/
  deferredClaim : BytecodeClaim

/-! ## The statement's digest

Each digest is Keccak-256 of its preimage; the preimages are also the inputs of the candidate
collisions (`collisionCandidates`, below). -/

/-- A leanXMSS key's `32` bytes, its root then its parameter. -/
def xmssPublicKeyBytes (publicKey : EthLib.Cryptography.Xmss.PublicKey) : List UInt8 :=
  publicKey.root.bytes.toList ++ publicKey.publicParam.bytes.toList

/-- A leanSPHINCS key's `32` bytes, `PK.seed ‖ PK.root`, as EthLib serializes it
(`encodePublicKey`). -/
def sphincsPublicKeyBytes (publicKey : EthLib.Cryptography.Sphincs.PublicKey) : List UInt8 :=
  (EthLib.Cryptography.Sphincs.encodePublicKey publicKey).toList

/-- A claim as the `64` bytes its list hashes: the key's bytes (`publicKeyBytes`), then the
message. -/
def claimBytes {PublicKey : Type} (publicKeyBytes : PublicKey → List UInt8)
    (claim : PublicKey × HashSig.Message) : List UInt8 :=
  publicKeyBytes claim.1 ++ HashSig.littleEndianBytes 32 claim.2

/-- The bytes `claimListDigest publicKeyBytes claims` hashes: the claims' bytes one after the
other. -/
def claimListPreimage {PublicKey : Type} (publicKeyBytes : PublicKey → List UInt8)
    (claims : List (PublicKey × HashSig.Message)) : List UInt8 :=
  claims.flatMap (claimBytes publicKeyBytes)

/-- The digest of a list of leanXMSS claims (`publicKeyBytes = xmssPublicKeyBytes`) or of
leanSPHINCS claims (`sphincsPublicKeyBytes`) (the guest program's `claim_list_digest`,
`lean_ethereum.py`). -/
def claimListDigest {PublicKey : Type} (publicKeyBytes : PublicKey → List UInt8)
    (claims : List (PublicKey × HashSig.Message)) : Lanes4 :=
  keccak256ToLanes ⟨(claimListPreimage publicKeyBytes claims).toArray⟩

/-- A DA claim's digest, which a statement carries: Keccak-256 of the root, then the challenge as
its two limbs and two zero words, little-endian (the guest program's
`keccak([root_0, root_1], [z, 0])`, `lean_ethereum.py`). -/
def daClaimDigest (claim : DaClaim) : Lanes4 :=
  keccak256ToLanes ⟨(claim.daRoot.bytes.toList ++ E.toBytes claim.membershipChallenge ++
      List.replicate 16 0).toArray⟩

/-- The DA digest of a statement without a DA claim: zeros (`own_da`'s zero cells,
`lean_ethereum.py`). -/
def zeroDigest : Lanes4 := ⟨0, 0, 0, 0⟩

/-- The bytes `statementDigest seed statement` hashes: the seed, the leanXMSS and leanSPHINCS
claims' digests, the DA digest, then the deferred claim's cells, each as its two lanes. Each list's
digest binds its length through Keccak's padding. -/
def statementPreimage (seed : Lanes4) (statement : NodeStatement) : List UInt8 :=
  seed.bytes.toList ++
    (claimListDigest xmssPublicKeyBytes statement.claims.xmss).bytes.toList ++
    (claimListDigest sphincsPublicKeyBytes statement.claims.sphincs).bytes.toList ++
    statement.claims.daDigest.bytes.toList ++
    statement.deferredClaim.cells.flatMap E.toBytes

/-- **The statement's digest under `seed`**, a node's public input (`statement_digest`,
`lean_ethereum.py`). The cells carry no lengths: the digest tells two deferred claims apart only
at one shape. -/
def statementDigest (seed : Lanes4) (statement : NodeStatement) : Lanes4 :=
  keccak256ToLanes ⟨(statementPreimage seed statement).toArray⟩

end LeanVM.Node

/-! ## The witnesses -/

namespace LeanVM.Da

open LeanVM.Parameters

/-- What holds a DA claim: a matrix of codewords. -/
structure MatrixWitness where
  /-- The codewords, one per row, their symbols in `E`. -/
  rows : List (List E)

end LeanVM.Da

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- A child of a node: its statement, its proof, and what the proof claims of the bytecode. -/
structure Child where
  /-- The child's node statement. -/
  statement : NodeStatement
  /-- The claim on the bytecode its proof makes. -/
  freshClaim : BytecodeClaim
  /-- Its proof. -/
  proof : Proof

/-- What a node holds its statement by: its children, its raw signatures with the claims they
sign, the blob matrix it checks directly with the DA claim it opens (if any), and the batching's
hints. -/
structure NodeWitness where
  /-- The children. -/
  children : List Child
  /-- The raw leanXMSS signatures, each with the claim it signs. -/
  xmssSignatures : List (LeanXmssClaim × EthLib.Cryptography.Xmss.Signature)
  /-- The raw leanSPHINCS signatures, each with the claim it signs. -/
  sphincsSignatures : List (LeanSphincsClaim × EthLib.Cryptography.Sphincs.Signature)
  /-- The blob matrix the node checks directly, with the DA claim it opens. -/
  daMatrix : Option (DaClaim × Da.MatrixWitness)
  /-- The prover's part of the batching of the children's deferred claims. -/
  batchingHints : BatchingHints

/-- What the node batches of each child under `seed`: its public input, its proof's claim and its
statement's deferred claim. -/
def NodeWitness.childClaims (witness : NodeWitness) (seed : Lanes4) : List ChildClaims :=
  witness.children.map fun child ↦
    ⟨statementDigest seed child.statement, child.freshClaim, child.statement.deferredClaim⟩

/-- What a leaf defers: the bytecode at the all-zero point (`main`'s leaf branch,
`lean_ethereum.py`). The value is the outer verifier's to check. -/
def _root_.LeanVM.Protocol.Verifier.BytecodeClaim.HasZeroPoint (bytecode : List K)
    (claim : BytecodeClaim) : Prop :=
  claim.bytecodePoint = List.replicate (Nat.log2 bytecode.length) 0

/-- **The deferred claim is true** of the bytecode `bytecode`: the bytecode has `2 ^ len` words,
`len` the point's length (so the point has `log₂` of its length coordinates), and the value
is the bytecode's multilinear extension at the point. The deployed outer verifier checks it of
the root's deferred claim. -/
def _root_.LeanVM.Protocol.Verifier.BytecodeClaim.HoldsWithShape (bytecode : List K)
    (claim : BytecodeClaim) : Prop :=
  2 ^ claim.bytecodePoint.length = bytecode.length ∧
    multilinearEval (bytecode.map ofK) claim.bytecodePoint = claim.bytecodeValue

/-! ## What the guest program proves

Each of `NodeRelation`'s conditions, with what it reads, then the relation. -/

/-- **Every signature claim is held**: every raw signature verifies its claim (at any leaf
index), and the declared leanXMSS claims are a sub-multiset (`List.Subperm`) of the raw signatures'
claims and the entries of the children's statements' lists: a claim declared `n` times is held `n`
times, each raw signature or child's entry holding one (`main`, `child_claims`,
`child_claims_mono`, `lean_ethereum.py`: each declared claim has a coverage slot of its own, written
once, and each holder writes one slot); likewise for leanSPHINCS. -/
def SignatureClaimsHeld (statement : NodeStatement) (witness : NodeWitness) : Prop :=
  (∀ raw ∈ witness.xmssSignatures,
    LeanXmss.verifyWithKeccak raw.1.1 (LeanXmss.lanesOfBits raw.1.2) raw.2 = true) ∧
  (∀ raw ∈ witness.sphincsSignatures, LeanSphincs.verifyWithKeccak raw.1.1 raw.1.2 raw.2 = true) ∧
  statement.claims.xmss.Subperm (witness.xmssSignatures.map (·.1) ++
    (witness.children.map (·.statement.claims.xmss)).flatten) ∧
  statement.claims.sphincs.Subperm (witness.sphincsSignatures.map (·.1) ++
    (witness.children.map (·.statement.claims.sphincs)).flatten)

/-- **The matrix opens the DA claim `⟨root, z⟩`** (`da_verify`, `lean_ethereum.py`): `1` to
`LeanDa.maxRows` codewords of `2^14` symbols commit to `root` (the commitment to the matrix they
form, `LeanDa.commitCells`, over Keccak-f[1600]), and each is orthogonal to the dual codeword of
`z`, `L(x) = ∏_j (1 + z^(2^j) Ŵ_j(x))` (`LeanDa.dualCodewordAt`, which the guest program builds
from `z`: `da_vector`, `lean_ethereum.py`). Only where `z` is the root's membership challenge, as
the deployed outer verifier derives it (no end statement here assumes it), does this imply
LeanDA's relation (`LeanDa.relationWith`, at the deployed Keccak-f[1600]);
`LeanDa.LeanDaMembershipSound` makes such rows codewords over the model's permutation, and no
statement composes the two. -/
def _root_.LeanVM.Da.MatrixWitness.Opens (root : Lanes4) (z : E)
    (witness : LeanVM.Da.MatrixWitness) : Prop :=
  1 ≤ witness.rows.length ∧ witness.rows.length ≤ LeanDa.maxRows ∧
    (∀ row ∈ witness.rows, row.length = 2 ^ LeanDa.logM) ∧
    LeanDa.commitCells keccakF (LeanDa.cellsOfRows witness.rows) = root ∧
    ∀ row ∈ witness.rows, LeanDa.innerProduct (LeanDa.dualCodewordAt z) (fun b ↦ row.getD b 0) = 0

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
seed. The batching folds the fresh claims into the node's deferred claim. -/
def ChildrenProven (bytecode : List K) (seed : Lanes4) (witness : NodeWitness) : Prop :=
  ∀ child ∈ witness.children,
    verifyDeferred bytecode seed (statementDigest seed child.statement) child.freshClaim
      child.proof = true

/-- **The deferred claim batches the children's**: the zero point without children, else `batch`'s
output on the children's claims, with points of `log₂ |bytecode|` coordinates. -/
def DeferredClaimBatched (bytecode : List K) (seed : Lanes4) (statement : NodeStatement)
    (witness : NodeWitness) : Prop :=
  if witness.children = [] then statement.deferredClaim.HasZeroPoint bytecode
  else Guest.Batch.batch (Nat.log2 bytecode.length) (witness.childClaims seed)
    witness.batchingHints = some statement.deferredClaim

/-- **What the witness `witness` establishes of the statement `statement`**, for the guest
program's bytecode `bytecode` and under the seed `seed`: the witnesses cover the claims (the four
conditions above). -/
def NodeRelation (bytecode : List K) (seed : Lanes4) (statement : NodeStatement)
    (witness : NodeWitness) : Prop :=
  SignatureClaimsHeld statement witness ∧ DaDigestHeld statement witness ∧
    ChildrenProven bytecode seed witness ∧ DeferredClaimBatched bytecode seed statement witness

/-! ## What a proof of the guest program establishes, its witness named -/

/-- What a decoder names on an execution: a seed, a statement and a witness. -/
structure Decoding where
  /-- The seed of the statement's digest. -/
  seed : Lanes4
  /-- The node statement. -/
  statement : NodeStatement
  /-- Its witness. -/
  witness : NodeWitness

/-- **The candidate collisions** of two statements' digests: the pairs of inputs of the three
hashes the digests compute, the outer one and the two claim lists'. The DA digest enters the
preimage as it is. -/
def collisionCandidates (seed : Lanes4) (statement : NodeStatement) (seed' : Lanes4)
    (statement' : NodeStatement) : List (List UInt8 × List UInt8) :=
  [(statementPreimage seed statement, statementPreimage seed' statement'),
    (claimListPreimage xmssPublicKeyBytes statement.claims.xmss,
      claimListPreimage xmssPublicKeyBytes statement'.claims.xmss),
    (claimListPreimage sphincsPublicKeyBytes statement.claims.sphincs,
      claimListPreimage sphincsPublicKeyBytes statement'.claims.sphincs)]

/-- **A Keccak-256 collision**: two different inputs with one digest. -/
def Collides (input input' : List UInt8) : Prop := input ≠ input' ∧
    keccak256ToLanes ⟨input.toArray⟩ =
      keccak256ToLanes ⟨input'.toArray⟩

/-- **The statement's digest binds the seed and the statement**: two statements whose deferred
claims' points have the same length and whose digests (under two seeds) are equal are the same
statement under the same seed, or one of the candidate pairs is a Keccak-256 collision. The
digest does not record the point's length. Proved by `LeanVM.Guest.Binding.digest_binds`. -/
def StatementDigestBinds : Prop :=
  ∀ (seed seed' : Lanes4) (statement statement' : NodeStatement),
    statement.deferredClaim.bytecodePoint.length = statement'.deferredClaim.bytecodePoint.length →
    statementDigest seed statement = statementDigest seed' statement' →
    (seed = seed' ∧ statement = statement') ∨
      ∃ p ∈ collisionCandidates seed statement seed' statement', Collides p.1 p.2

/-- The guest program's deployed seed: its Fiat-Shamir IV. -/
abbrev deployedSeed (guest : LeanIsaProgram) : Lanes4 := fiatShamirIv (bytecodeWords guest)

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
open scoped ENNReal

/-- The children's claims hold. -/
def ChildClaimsHold (bytecode : List K) (children : List ChildClaims) : Prop :=
  ∀ child ∈ children, child.freshClaim.HoldsWithShape bytecode ∧ child.carriedClaim.HoldsWithShape bytecode

/-- A batching adversary: children and hints. -/
abbrev BatchingAdversary : Type :=
  OracleComp Common.RandomPermutationOracles (List ChildClaims × BatchingHints)

/-- **The batching game**: the adversary's children and hints, then `batchWith` over `π` on them,
for the guest program's bytecode; the children and the claim deferred. -/
def batchingGame (adversary : BatchingAdversary) :
    OracleComp Common.RandomPermutationOracles (List ChildClaims × Option BytecodeClaim) := do
  let (children, hints) ← adversary
  let deferred ← batchWith Common.queryPermutation (Nat.log2 (bytecodeWords guestProgram).length)
    children hints
  pure (children, deferred)

/-- **The batching in the random-permutation model**: for an adversary of at most `Q` queries to `π`
and `π⁻¹` (its coins free), the batching defers a claim that holds of the guest program's bytecode
while a child's claim is false with probability at most
`(Q + 2^9) · 2^-125 + 5 (Q + 2^9)² · 2^-256`. -/
def BatchingSound : Prop :=
  let bytecode := bytecodeWords guestProgram
  ∀ (adversary : BatchingAdversary) (Q : ℕ),
    Common.QueryCostAtMost adversary Common.permutationCallCost Q →
    Pr{let (children, deferred) ← Common.runWithRandomPermutation (batchingGame adversary)}[
      (∃ claim ∈ deferred, claim.HoldsWithShape bytecode) ∧ ¬ ChildClaimsHold bytecode children] ≤
      (Q + 2 ^ 9 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 125 +
        5 * (Q + 2 ^ 9 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256

end LeanVM.Guest.Batch

/-! ## The guest decoder a program computes

The decoder that names the witness is a program of the cost machine (`CostMachine.lean`), as the
extractor is (`LeanVM.extractorComputedBy`); `GuestKnowledgeSoundness` says what it must output. -/

namespace LeanVM.CostMachine

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

/-! ### The encodings of a decoding: each structure the tuple of its fields, two lanes and a byte
vector each one number -/

/-- Two lanes (a leanXMSS digest, parameter or randomizer): the number `lo + 2^64 · hi`, which their
`16` little-endian bytes encode. -/
instance : Encode EthLib.Cryptography.Hash.Keccak.Lanes2 :=
  .via fun w ↦ w.lo.toNat + 2 ^ 64 * w.hi.toNat
/-- Bytes (a leanSPHINCS digest, `PK.seed` or randomizer): the number their little-endian bytes
encode. -/
instance (priority := high) {n : ℕ} : Encode (Vector UInt8 n) :=
  .via fun v ↦ v.toList.foldr (fun b acc ↦ b.toNat + 256 * acc) 0
instance : Encode EthLib.Cryptography.Xmss.PublicKey := .via fun k ↦ (k.root, k.publicParam)
instance : Encode EthLib.Cryptography.Sphincs.PublicKey := .via fun k ↦ (k.pkSeed, k.root)
instance : Encode EthLib.Cryptography.Xmss.LayerSignature :=
  .via fun σ ↦ (σ.randomizer, σ.chainValues, σ.path)
/-- A signature: its leaf index, then its layers' signatures, bottom first. -/
instance : Encode EthLib.Cryptography.Xmss.Signature := .via fun σ ↦ (σ.leafIndex, σ.bottom, σ.top)
instance : Encode EthLib.Cryptography.Sphincs.TreeOpening := .via fun o ↦ (o.secret, o.path)
instance (layer : EthLib.Cryptography.Sphincs.Layer) :
    Encode (EthLib.Cryptography.Sphincs.LayerSignature layer) :=
  .via fun σ ↦ (σ.counter, σ.chainValues, σ.path)
/-- A signature: its randomizer, its FORS openings, then its layers' signatures, bottom first. -/
instance : Encode EthLib.Cryptography.Sphincs.Signature :=
  .via fun σ ↦ (σ.randomizer, σ.fors, σ.bottom, σ.middle, σ.top)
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
instance : Encode Decoding := .via fun d ↦ (d.seed, d.statement, d.witness)

/-- **The decoder's input**: the program and its execution (the memory's log-size `κ`, its `2^κ`
words, the steps). -/
def encodeGuestWitnessDecoderInput (program : Semantics.LeanIsaProgram)
    (execution : Execution program) : List ℕ :=
  encode program ++ encode execution

end LeanVM.CostMachine

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics

/-! ### The guest decoder's size bound and budget -/

/-- **The bound on the guest decoder program's size** (`CostMachine.Program.size`): a bound on
the compiled decoder's size (`LeanVM.Ram.End.decoderProgram_size`), with room to spare. -/
def guestWitnessDecoderSizeBound : ℕ := 165890

/-- **The decoding explains the public input `input`**: its seed and statement have the input's
digest (the statement is the one the input commits to), and its witness holds that statement's
claims for the guest program (`NodeRelation`). -/
def ExplainsPublicInput (input : PublicInput) (decoding : Decoding) : Prop :=
  statementDigest decoding.seed decoding.statement = publicInputDigest input ∧
    NodeRelation (bytecodeWords Guest.guestProgram) decoding.seed decoding.statement
      decoding.witness

/-- **The guest decoder's budget** on an execution of `steps` steps on a memory of `2^κ` words:
the most the decoder's run may cost, in the machine's price, `2^18·steps + 2^22·2^κ + 2^35`. Its
constants are the deployed guest program's, and `program` is only ever
`LeanVM.Guest.guestProgram`. -/
def guestWitnessDecoderBudget {program : LeanIsaProgram} (execution : Execution program) : ℕ :=
  2 ^ 18 * execution.stepCount + 2 ^ 22 * 2 ^ execution.logMemorySize + 2 ^ 35

/-- **Knowledge soundness of the leanISA guest program, its witness named**: on every valid
execution of `LeanVM.Guest.guestProgram` on a public input, the decoder program
`guestWitnessDecoder`, of size at most `guestWitnessDecoderSizeBound`, run on the encoded program
and execution within its budget, outputs the encoding of a decoding that explains the input
(`ExplainsPublicInput`: a seed, the node statement the input commits to under it, and a witness
holding it). -/
def GuestKnowledgeSoundness (guestWitnessDecoder : CostMachine.Program) : Prop :=
  ∀ input (execution : Execution Guest.guestProgram),
    ValidExecution Guest.guestProgram input execution →
    ∃ decoding : Decoding,
      CostMachine.outputWithin guestWitnessDecoder guestWitnessDecoderSizeBound
          (guestWitnessDecoderBudget execution)
          (CostMachine.encodeGuestWitnessDecoderInput Guest.guestProgram execution) =
        some (CostMachine.encode decoding) ∧
      ExplainsPublicInput input decoding

end LeanVM.Node

end
