module

public import Aggregation.Statement.LeanVmGuestBatching
public import LeanXmss.Statement.LeanXmss
public import Sphincs.Statement.LeanSphincs
public import LeanDa.Statement.LeanDa
public import Aggregation.Statement.Data.Bytecode
public import Snark.Statement.CostMachine
public import Snark.Statement.Limits
public import Aggregation.Statement.OffsetInstruction

/-!
# The leanISA guest program: what a node proves

A node of the aggregation has claims (`NodeStatement`: leanXMSS and leanSPHINCS claims, a DA
digest, and a claim it defers on the guest program's bytecode) and witnesses (`NodeWitness`: raw
signatures, a blob matrix, children carrying proofs, the batching's hints). What a valid execution
of the guest program establishes is that the witnesses hold the claims, `NodeRelation`: its
signatures, its DA digest, its children's proofs, and its deferred claim, the batching of its
children's.

The node's public input is its statement's digest under a seed (`statementDigest`). After the
relation: what a decoding of an execution explains (`ExplainsPublicInput`), the binding of the
statement's digest (`StatementDigestBinds`), the batching's soundness (`BatchingSound`), and the
guest decoder a program computes, with **`GuestKnowledgeSoundness`**. The batching (`batch`) is
`LeanVmGuestBatching.lean`'s; the completeness side is `LeanVmGuestCompleteness.lean`.

Transcribed from leanVM's `crates/aggregation/src/` (the statement, its digest, the batching) and
`guests/lean_ethereum.py` (the guest program), cited by their items' names. The signature schemes
are `LeanXmss.lean`'s and `LeanSphincs.lean`'s with Keccak-256 as their hash; LeanDA is
`LeanDa.lean`'s. `statement.tex` says why the witness is named by a decoder program, and what a
claim held through a child does not give.
-/

@[expose] public section

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## The claims -/

/-- A leanXMSS key and a message it signed, at a leaf index the claim does not record
(`LeanXmssClaim`, `crates/aggregation/src/lib.rs`). -/
abbrev LeanXmssClaim : Type := HashSig.PublicKey × HashSig.Message

/-- A leanSPHINCS key and a message it signed (`LeanSphincsClaim`,
`crates/aggregation/src/lib.rs`). -/
abbrev LeanSphincsClaim : Type := Sphincs.PublicKey × HashSig.Message

/-- **A DA claim**: a blob matrix's commitment (an aggregate's claims' `da_commitment`,
`crates/aggregation/src/proof.rs`) and the membership challenge whose dual codeword its rows are
orthogonal to. A statement carries the claim's digest (`daClaimDigest`). -/
structure DaClaim where
  /-- The commitment to the matrix's codewords. -/
  daRoot : Digest
  /-- The membership challenge `z`, which the guest program reads as a hint (`da_challenge`,
  `lean_ethereum.py`); the deployed outer verifier derives it from the root
  (`membership_challenge`, `crates/verifier/src/da.rs`). -/
  membershipChallenge : E
  deriving DecidableEq, Inhabited

/-- A node's claims: leanXMSS claims, leanSPHINCS claims, and its DA digest: a DA claim's
`daClaimDigest`, or `zeroDigest` without one (`verifier::da::digest`,
`crates/verifier/src/da.rs`). -/
structure NodeClaims where
  /-- The leanXMSS claims. -/
  xmss : List LeanXmssClaim
  /-- The leanSPHINCS claims. -/
  sphincs : List LeanSphincsClaim
  /-- The DA digest. -/
  daDigest : Digest

/-- A node's statement: its claims and its deferred claim. -/
structure NodeStatement where
  /-- Its signature and DA claims. -/
  claims : NodeClaims
  /-- The claim on the bytecode it defers to its parent. -/
  deferredClaim : DeferredBytecodeClaim

/-! ## The statement's digest

Each digest is Keccak-256 of its preimage; the preimages are also the inputs of the candidate
collisions (`collisionCandidates`, below). -/

/-- A leanXMSS key's `32` bytes, its root then its parameter (`LeanXmssPublicKey::to_bytes`,
`crates/lean_xmss/src/scheme.rs`); a leanSPHINCS key's are `PK.seed ‖ PK.root`
(`Sphincs.PublicKey.toBytes`). -/
def xmssPublicKeyBytes (publicKey : HashSig.PublicKey) : List UInt8 :=
  HashSig.littleEndianBytes 16 publicKey.root ++ HashSig.littleEndianBytes 16 publicKey.parameter

/-- A claim as the `64` bytes its list hashes: the key's bytes (`to_bytes`, by `publicKeyBytes`),
then the message (`claim_cells`, `lean_xmss_claim_cells`, `lean_sphincs_claim_cells`,
`crates/aggregation/src/statement.rs`). -/
def claimBytes {PublicKey : Type} (publicKeyBytes : PublicKey → List UInt8)
    (claim : PublicKey × HashSig.Message) : List UInt8 :=
  publicKeyBytes claim.1 ++ HashSig.littleEndianBytes 32 claim.2

/-- The bytes `claimListDigest publicKeyBytes claims` hashes: the claims' bytes one after the
other. -/
def claimListPreimage {PublicKey : Type} (publicKeyBytes : PublicKey → List UInt8)
    (claims : List (PublicKey × HashSig.Message)) : List UInt8 :=
  claims.flatMap (claimBytes publicKeyBytes)

/-- The digest of a list of leanXMSS claims (`publicKeyBytes = xmssPublicKeyBytes`) or of
leanSPHINCS claims (`Sphincs.PublicKey.toBytes`) (`claim_list_digest`,
`crates/aggregation/src/statement.rs`, `lean_ethereum.py`). -/
def claimListDigest {PublicKey : Type} (publicKeyBytes : PublicKey → List UInt8)
    (claims : List (PublicKey × HashSig.Message)) : Digest :=
  keccak256 (claimListPreimage publicKeyBytes claims)

/-- A DA claim's digest, which a statement carries: Keccak-256 of the root, then the challenge as
its two limbs and two zero words, little-endian (`digest`, `crates/verifier/src/da.rs`; the
guest program's `keccak([root_0, root_1], [z, 0])`, `lean_ethereum.py`). -/
def daClaimDigest (claim : DaClaim) : Digest :=
  keccak256 (digestBytes claim.daRoot ++ E.toBytes claim.membershipChallenge ++ List.replicate 16 0)

/-- The DA digest of a statement without a DA claim: zeros (`digest(None)`,
`crates/verifier/src/da.rs`; `own_da`'s zero cells, `lean_ethereum.py`). -/
def zeroDigest : Digest := Vector.replicate 4 0

/-- The bytes `statementDigest seed statement` hashes: the seed, the leanXMSS and leanSPHINCS
claims' digests, the DA digest, then the deferred claim's cells, each as its two lanes. Each list's
digest binds its length through Keccak's padding. -/
def statementPreimage (seed : Digest) (statement : NodeStatement) : List UInt8 :=
  digestBytes seed ++ digestBytes (claimListDigest xmssPublicKeyBytes statement.claims.xmss) ++
    digestBytes (claimListDigest Sphincs.PublicKey.toBytes statement.claims.sphincs) ++
    digestBytes statement.claims.daDigest ++
    statement.deferredClaim.cells.flatMap E.toBytes

/-- **The statement's digest under `seed`**, a node's public input (`statement_digest`,
`crates/aggregation/src/statement.rs`, `lean_ethereum.py`). The cells carry no lengths: the
digest tells two deferred claims apart only at one shape. -/
def statementDigest (seed : Digest) (statement : NodeStatement) : Digest :=
  keccak256 (statementPreimage seed statement)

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
  xmssSignatures : List (LeanXmssClaim × LeanXmss.Signature)
  /-- The raw leanSPHINCS signatures, each with the claim it signs. -/
  sphincsSignatures : List (LeanSphincsClaim × Sphincs.Signature)
  /-- The blob matrix the node checks directly, with the DA claim it opens. -/
  daMatrix : Option (DaClaim × Da.MatrixWitness)
  /-- The prover's part of the batching of the children's deferred claims. -/
  batchingHints : BatchingHints

/-- What the node batches of each child under `seed`: its public input, its proof's claim and its
statement's deferred claim. -/
def NodeWitness.childClaims (witness : NodeWitness) (seed : Digest) : List ChildClaims :=
  witness.children.map fun child ↦
    ⟨statementDigest seed child.statement, child.freshClaim, child.statement.deferredClaim⟩

/-- What a leaf defers: the bytecode at the all-zero point (`DeferredBytecodeClaim::leaf`,
`crates/aggregation/src/deferred.rs`; `main`'s leaf branch, `lean_ethereum.py`). The value is
the outer verifier's to check. -/
def DeferredBytecodeClaim.HasZeroPoint (bytecode : List K) (claim : DeferredBytecodeClaim) : Prop :=
  claim.bytecodePoint = List.replicate (Nat.log2 bytecode.length) 0

/-- **The deferred claim is true** of the bytecode `bytecode`: the bytecode has `2 ^ len` words,
`len` the point's length (so the point has `log₂` of its length coordinates), and the value
is the bytecode's multilinear extension at the point (`DeferredBytecodeClaim::recompute`,
`crates/aggregation/src/deferred.rs`). Stronger than `BytecodeClaim.Holds` (the value only). The
deployed outer verifier checks it of the root's deferred claim (`AggregateProof::verify`,
`crates/aggregation/src/proof.rs`). -/
def DeferredBytecodeClaim.HoldsWithShape (bytecode : List K) (claim : DeferredBytecodeClaim) : Prop :=
  2 ^ claim.bytecodePoint.length = bytecode.length ∧
    multilinearEval (bytecode.map ofK) claim.bytecodePoint = claim.bytecodeValue

/-! ## What the guest program proves

`NodeRelation` first, then each of its conditions with what it reads. (A `mutual` block only so
that the relation reads before its parts: nothing in it is recursive.) -/

mutual

/-- **What the witness `witness` establishes of the statement `statement`**, for the guest
program's bytecode `bytecode` and under the seed `seed`: the witnesses cover the claims (the four
conditions below). -/
def NodeRelation (bytecode : List K) (seed : Digest) (statement : NodeStatement)
    (witness : NodeWitness) : Prop :=
  SignatureClaimsHeld statement witness ∧ DaDigestHeld statement witness ∧
    ChildrenProven bytecode seed witness ∧ DeferredClaimBatched bytecode seed statement witness

/-- **Every signature claim is held**: every raw signature verifies its claim (at any leaf
index), and the declared leanXMSS claims are a sub-multiset (`List.Subperm`) of the raw signatures'
claims and the entries of the children's statements' lists: a claim declared `n` times is held `n`
times, each raw signature or child's entry holding one (`main`, `child_claims`,
`child_claims_mono`, `lean_ethereum.py`: each declared claim has a coverage slot of its own, written
once, and each holder writes one slot); likewise for leanSPHINCS. -/
def SignatureClaimsHeld (statement : NodeStatement) (witness : NodeWitness) : Prop :=
  (∀ raw ∈ witness.xmssSignatures, LeanXmss.verifyWithKeccak raw.1.1 raw.1.2 raw.2 = true) ∧
  (∀ raw ∈ witness.sphincsSignatures, Sphincs.verifyWithKeccak raw.1.1 raw.1.2 raw.2 = true) ∧
  statement.claims.xmss.Subperm (witness.xmssSignatures.map (·.1) ++
    (witness.children.map (·.statement.claims.xmss)).flatten) ∧
  statement.claims.sphincs.Subperm (witness.sphincsSignatures.map (·.1) ++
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

/-- **The matrix opens the DA claim `⟨root, z⟩`** (`da_verify`, `lean_ethereum.py`):
`1` to `LeanDa.maxRows` codewords of `2^14` symbols commit to `root` (the commitment to the matrix they
form, `LeanDa.commitCells`, over Keccak-f[1600]), and each is
orthogonal to the dual codeword of `z`, `L(x) = ∏_j (1 + z^(2^j) Ŵ_j(x))` (`LeanDa.dualCodewordAt`,
which the guest program builds from `z`: `da_vector`, `lean_ethereum.py`). Only where
`z` is the root's membership challenge, as the deployed outer verifier derives it (no end statement
here assumes it), does this imply LeanDA's relation (`LeanDa.relationWith`, at the deployed
Keccak-f[1600]); `LeanDa.LeanDaMembershipSound` makes such rows codewords over the model's
permutation, and no statement composes the two. -/
def _root_.LeanVM.Da.MatrixWitness.Opens (root : Digest) (z : E)
    (witness : LeanVM.Da.MatrixWitness) : Prop :=
  1 ≤ witness.rows.length ∧ witness.rows.length ≤ LeanDa.maxRows ∧
    (∀ row ∈ witness.rows, row.length = 2 ^ LeanDa.logM) ∧
    LeanDa.commitCells keccakF1600 (LeanDa.cellsOfRows witness.rows) = root ∧
    ∀ row ∈ witness.rows, LeanDa.innerProduct (LeanDa.dualCodewordAt z) (fun b ↦ row.getD b 0) = 0

/-- **Every child is proven**: the deferring verifier (`verifyDeferred`, the guest program's
`verify_sub`) accepts its proof for its statement's digest under the same seed. It reads the
bytecode only through its length, taking the bytecode's value at the child's point from the witness
(`freshClaim`), which the batching folds into the node's deferred claim. -/
def ChildrenProven (bytecode : List K) (seed : Digest) (witness : NodeWitness) : Prop :=
  ∀ child ∈ witness.children,
    verifyDeferred bytecode seed (statementDigest seed child.statement) child.freshClaim
      child.proof = true

/-- **The deferred claim batches the children's**: the zero point without children, else `batch`'s
output on the children's claims, with points of `log₂ |bytecode|` coordinates. -/
def DeferredClaimBatched (bytecode : List K) (seed : Digest) (statement : NodeStatement)
    (witness : NodeWitness) : Prop :=
  if witness.children = [] then statement.deferredClaim.HasZeroPoint bytecode
  else Guest.Batch.batch (Nat.log2 bytecode.length) (witness.childClaims seed)
    witness.batchingHints = some statement.deferredClaim

end

/-! ## What a proof of the guest program establishes, its witness named -/

/-- What a decoder names on an execution: a seed, a statement and a witness. -/
structure SeedStatementAndWitness where
  /-- The seed of the statement's digest. -/
  seed : Digest
  /-- The node statement. -/
  statement : NodeStatement
  /-- Its witness. -/
  witness : NodeWitness

/-- **The decoding explains the public input `input`**: its seed and statement have the input's
digest (the statement is the one the input commits to), and its witness holds that statement's
claims (`NodeRelation`). `GuestKnowledgeSoundness` (below) says this of what the decoder
program outputs on every valid execution. -/
def ExplainsPublicInput (guest : LeanIsaProgram) (input : PublicInput)
    (decoding : SeedStatementAndWitness) : Prop :=
  statementDigest decoding.seed decoding.statement = publicInputDigest input ∧
    NodeRelation (bytecodeWords guest) decoding.seed decoding.statement decoding.witness

/-- **The candidate collisions** of two statements' digests: the pairs of inputs of the three
hashes the digests compute, the outer one and the two claim lists'. The DA digest enters the
preimage as it is. -/
def collisionCandidates (seed : Digest) (statement : NodeStatement) (seed' : Digest)
    (statement' : NodeStatement) : List (List UInt8 × List UInt8) :=
  [(statementPreimage seed statement, statementPreimage seed' statement'),
    (claimListPreimage xmssPublicKeyBytes statement.claims.xmss,
      claimListPreimage xmssPublicKeyBytes statement'.claims.xmss),
    (claimListPreimage Sphincs.PublicKey.toBytes statement.claims.sphincs,
      claimListPreimage Sphincs.PublicKey.toBytes statement'.claims.sphincs)]

/-- **A collision**: a pair of different inputs with the same Keccak-256 digest, among
`pairs`. -/
def HasCollision (pairs : List (List UInt8 × List UInt8)) : Prop :=
  ∃ p ∈ pairs, p.1 ≠ p.2 ∧ keccak256 p.1 = keccak256 p.2

/-- **The statement's digest binds the seed and the statement**: two statements whose deferred
claims' points have the same length and whose digests (under two seeds) are equal are the same
statement under the same seed, or one of the candidate pairs is a Keccak-256 collision. The
digest does not record the point's length. Proved by `LeanVM.Guest.Binding.digest_binds`. -/
def StatementDigestBinds : Prop :=
  ∀ (seed seed' : Digest) (statement statement' : NodeStatement),
    statement.deferredClaim.bytecodePoint.length = statement'.deferredClaim.bytecodePoint.length →
    statementDigest seed statement = statementDigest seed' statement' →
    (seed = seed' ∧ statement = statement') ∨
      HasCollision (collisionCandidates seed statement seed' statement')

/-- The guest program's deployed seed: its Fiat-Shamir IV (`fs_seed`,
`crates/aggregation/src/guest.rs`). -/
abbrev deployedSeed (guest : LeanIsaProgram) : Digest := fiatShamirIv (bytecodeWords guest)

end LeanVM.Node

namespace LeanVM.Guest

/-- The deployed guest's instructions from pc `0`, in order: the generated `Aggregation/Statement/Data/`'s
blocks, joined. Irreducible, so that elaboration never unfolds the whole code. -/
@[irreducible] def guestCode : Array OffsetInstruction := Data.blocks.flatten.toArray

/-- **The deployed leanISA guest program**: `2^19` slots, the guest's instructions from pc `0`, then
the padding `SET fp[0] = 0`. -/
def guestProgram : LeanVM.Semantics.LeanIsaProgram :=
  ⟨19, by decide, fun i ↦ (guestCode.getD i.val .padding).toLeanIsaInstruction⟩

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
    OracleComp Common.RandomPermutationOracles (List ChildClaims × Option DeferredBytecodeClaim) := do
  let (children, hints) ← adversary
  let deferred ← batchWith Common.queryPermutation (Nat.log2 (bytecodeWords guestProgram).length)
    children hints
  pure (children, deferred)

/-- **The batching in the random-permutation model**: for an adversary of at most `Q` queries to `π`
and `π⁻¹` (its coins free), the batching defers a claim that holds of the guest program's bytecode
while a child's claim is false with probability at most
`(Q + 2^9) · 2^-125 + 5 (Q + 2^9)² · 2^-256` (`statement.tex` accounts for `2^9`). -/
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

`GuestKnowledgeSoundness` takes the decoder that names the witness as a program `D` of the cost
machine (`CostMachine.lean`), as `KnowledgeSoundness` takes the extractor: `D`, of size at most
`guestWitnessDecoderSizeBound`, is run on the encoded program and execution
(`encodeGuestWitnessDecoderInput`) within `guestWitnessDecoderBudget`, and its output is the
encoding (`encodeValue`) of a decoding that explains the public input. -/

namespace LeanVM.Cost

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

/-! ### The encodings of a decoding: a constructor of tag `0` for each structure, its fields in
order -/

instance : MachineEncoding HashSig.PublicKey :=
  ⟨fun k ↦ .constructor 0 [encodeValue k.root, encodeValue k.parameter]⟩

instance : MachineEncoding Sphincs.PublicKey :=
  ⟨fun k ↦ .constructor 0 [encodeValue k.publicSeed, encodeValue k.root]⟩

instance : MachineEncoding LeanXmss.LayerSignature :=
  ⟨fun σ ↦ .constructor 0 [encodeValue σ.randomizer, encodeValue σ.chainValues,
    encodeValue σ.authenticationPath]⟩

instance : MachineEncoding LeanXmss.Signature :=
  ⟨fun σ ↦ .constructor 0 [encodeValue σ.leafIndex, encodeValue σ.layers]⟩

instance : MachineEncoding Sphincs.ForsTreeOpening :=
  ⟨fun o ↦ .constructor 0 [encodeValue o.secret, encodeValue o.path]⟩

instance (layer : Sphincs.Layer) : MachineEncoding (Sphincs.LayerSignature layer) :=
  ⟨fun σ ↦ .constructor 0 [encodeValue σ.counter, encodeValue σ.chainValues,
    encodeValue σ.authenticationPath]⟩

/-- A signature; its layers, a dependent function of the layer, as the array of their values,
bottom first. -/
instance : MachineEncoding Sphincs.Signature :=
  ⟨fun σ ↦ .constructor 0 [encodeValue σ.randomizer, encodeValue σ.forsOpening,
    .array (Array.ofFn fun layer ↦ encodeValue (σ.layers layer))]⟩

instance : MachineEncoding BytecodeClaim :=
  ⟨fun c ↦ .constructor 0 [encodeValue c.bytecodePoint, encodeValue c.bytecodeValue]⟩

instance : MachineEncoding DaClaim :=
  ⟨fun c ↦ .constructor 0 [encodeValue c.daRoot, encodeValue c.membershipChallenge]⟩

instance : MachineEncoding Da.MatrixWitness :=
  ⟨fun m ↦ .constructor 0 [encodeValue m.rows]⟩

instance : MachineEncoding NodeClaims :=
  ⟨fun c ↦ .constructor 0 [encodeValue c.xmss, encodeValue c.sphincs, encodeValue c.daDigest]⟩

instance : MachineEncoding NodeStatement :=
  ⟨fun s ↦ .constructor 0 [encodeValue s.claims, encodeValue s.deferredClaim]⟩

instance : MachineEncoding Child :=
  ⟨fun c ↦ .constructor 0 [encodeValue c.statement, encodeValue c.freshClaim, encodeValue c.proof]⟩

instance : MachineEncoding BatchingHints :=
  ⟨fun h ↦ .constructor 0 [encodeValue h.lambdaGrindNonce, encodeValue h.sumcheckMessages,
    encodeValue h.finalBytecodeValue]⟩

instance : MachineEncoding NodeWitness :=
  ⟨fun w ↦ .constructor 0 [encodeValue w.children, encodeValue w.xmssSignatures,
    encodeValue w.sphincsSignatures, encodeValue w.daMatrix, encodeValue w.batchingHints]⟩

instance : MachineEncoding SeedStatementAndWitness :=
  ⟨fun decoding ↦ .constructor 0 [encodeValue decoding.seed, encodeValue decoding.statement,
    encodeValue decoding.witness]⟩

/-- **The decoder's input**: the program and its execution (the memory's log-size `κ`, its `2^κ`
words, the steps). -/
def encodeGuestWitnessDecoderInput (program : Semantics.LeanIsaProgram)
    (execution : Execution program) : MachineValue :=
  .constructor 0 [encodeValue program, encodeValue execution]

end LeanVM.Cost

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics

/-! ### The guest decoder's size bound and budget (`statement.tex` derives both) -/

/-- **The bound on the guest decoder program's size** (`MachineProgram.size`): the compiled
decoder's size and a slack of `430`, less than two leanXMSS signatures' encodings. -/
def guestWitnessDecoderSizeBound : ℕ := 237007

/-- **The guest decoder's budget** on an execution of `steps` steps on a memory of `2^κ` words:
the most the decoder's run may cost, in the machine's price, with `lg = log₂(steps + 1)`,
`(steps + 1)·(2^21 + 2^13·lg) + (70κ + 374 + 2^23 + 2^14·lg)·2^κ + 2^37·(lg + 16)`. Its constants
are the deployed guest program's, and `program` is only ever `LeanVM.Guest.guestProgram`. -/
def guestWitnessDecoderBudget {program : LeanIsaProgram} (execution : Execution program) : ℕ :=
  (execution.stepCount + 1) * (2 ^ 21 + 2 ^ 13 * Nat.log2 (execution.stepCount + 1)) +
    (70 * execution.logMemorySize + 374 + 2 ^ 23 + 2 ^ 14 * Nat.log2 (execution.stepCount + 1)) *
      2 ^ execution.logMemorySize +
    2 ^ 37 * (Nat.log2 (execution.stepCount + 1) + 16)

/-- **Knowledge soundness of the leanISA guest program, its witness named**: on every valid
execution of `LeanVM.Guest.guestProgram` on a public input within leanVM's limits
(`WithinLimits`), the decoder program `guestWitnessDecoder`, of size at most
`guestWitnessDecoderSizeBound`, run on the encoded program and execution within its budget,
outputs the encoding of a decoding that explains the input (`ExplainsPublicInput`: a seed, the
node statement the input commits to under it, and a witness holding it). A larger program, or a
run that fails or exceeds its budget, outputs nothing, which fails the statement. -/
def GuestKnowledgeSoundness (guestWitnessDecoder : Cost.MachineProgram) : Prop :=
  ∀ input (execution : Execution Guest.guestProgram),
    ValidExecution Guest.guestProgram input execution → WithinLimits execution →
    ∃ decoding : SeedStatementAndWitness,
      Cost.outputWithin guestWitnessDecoder guestWitnessDecoderSizeBound
          (guestWitnessDecoderBudget execution)
          (Cost.encodeGuestWitnessDecoderInput Guest.guestProgram execution) =
        some (Cost.encodeValue decoding) ∧
      ExplainsPublicInput Guest.guestProgram input decoding

end LeanVM.Node

end
