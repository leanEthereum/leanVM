module

public import Functional.LeanVmGuest
public import Security.CostMachine

/-!
# The leanISA guest program: what a node proves

What a valid execution of the guest program establishes of a node's statement and witness
(`Functional/LeanVmGuest.lean`) is that the witnesses hold the claims, `NodeRelation`: its
signatures, its DA digest, its children's proofs, and its deferred claim, the batching of its
children's.

After the relation: the binding of the statement's digest (`StatementDigestBinds`), the batching's
soundness (`BatchingSound`), and the guest decoder a program computes, with what its decoding
explains (`ExplainsPublicInput`) and **`GuestKnowledgeSoundness`**. The completeness side is
`LeanVmGuestCompleteness.lean`.

The guest program is `guests/lean_ethereum.py`, cited by its items' names.
-/

@[expose] public section

namespace LeanVM.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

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

/-! ## What the guest program proves

Each of `NodeRelation`'s conditions, with what it reads, then the relation. -/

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
    (claimListPreimage HashSig.PublicKey.toBytes statement.claims.xmss,
      claimListPreimage HashSig.PublicKey.toBytes statement'.claims.xmss),
    (claimListPreimage Sphincs.PublicKey.toBytes statement.claims.sphincs,
      claimListPreimage Sphincs.PublicKey.toBytes statement'.claims.sphincs)]

def Collides (input input' : List UInt8) : Prop := input ≠ input' ∧ keccak256 input = keccak256 input'

/-- **The statement's digest binds the IV and the statement**: two statements whose deferred
claims' points have the same length and whose digests (under two IVs) are equal are the same
statement under the same IV, or one of the candidate pairs is a Keccak-256 collision. The
digest does not record the point's length. Proved by `LeanVM.Guest.Binding.digest_binds`. -/
def StatementDigestBinds : Prop :=
  ∀ (iv iv' : Digest256) (statement statement' : NodeStatement),
    statement.deferredClaim.bytecodePoint.length = statement'.deferredClaim.bytecodePoint.length →
    statementDigest iv statement = statementDigest iv' statement' →
    (iv = iv' ∧ statement = statement') ∨
      ∃ p ∈ collisionCandidates iv statement iv' statement', Collides p.1 p.2

end LeanVM.Node

/-! ## The batching on its own -/

namespace LeanVM.Guest.Batch

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Node
open scoped ENNReal

def ChildBytecodeClaimsHold (bytecode : List K) (children : List ChildClaims) : Prop :=
  ∀ child ∈ children, child.freshClaim.Holds bytecode ∧ child.carriedClaim.Holds bytecode

/-- A batching adversary in the random-permutation model: a computation with private coins and
oracle access to `π` and `π⁻¹` that outputs children's claims and the batching's hints. -/
abbrev BatchingAdversary : Type :=
  OracleComp Common.RandomPermutationOracles (List ChildClaims × BatchingHints)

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
      (∃ claim ∈ deferred, claim.Holds bytecode) ∧ ¬ ChildBytecodeClaimsHold bytecode children] ≤
      (Q + 2 ^ 9 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 125 +
        5 * (Q + 2 ^ 9 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256

end LeanVM.Guest.Batch

/-! ## The guest decoder a program computes

The decoder that names the witness is a program of the cost machine (`CostMachine.lean`), as the
extractor is (`LeanVM.extractorComputedBy`); `GuestKnowledgeSoundness` says what it must output. -/

namespace LeanVM.CostMachine

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

/-! ### How the decoder's output is encoded: each structure as the tuple of its fields -/

instance : Encode HashSig.PublicKey := .via fun k ↦ (k.root, k.parameter)
instance : Encode Sphincs.PublicKey := .via fun k ↦ (k.publicSeed, k.root)
instance : Encode LeanXmss.LayerSignature :=
  .via fun σ ↦ (σ.randomizer, σ.chainValues, σ.authenticationPath)
instance : Encode LeanXmss.Signature := .via fun σ ↦ (σ.leafIndex, σ.layers)
instance : Encode Sphincs.ForsTreeOpening := .via fun o ↦ (o.secret, o.path)
instance (layer : Sphincs.Layer) : Encode (Sphincs.LayerSignature layer) :=
  .via fun σ ↦ (σ.counter, σ.chainValues, σ.authenticationPath)
/-- A signature; its layers, a dependent function of the layer, bottom first. -/
instance : Encode Sphincs.Signature :=
  ⟨fun σ ↦ encode (σ.randomizer, σ.forsOpening) ++ (List.ofFn fun l ↦ encode (σ.layers l)).flatten⟩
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
    (execution : Execution program) : List ℕ :=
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
def guestWitnessDecoderBudget {program : LeanIsaProgram} (execution : Execution program) : ℕ :=
  2 ^ 18 * execution.stepCount + 2 ^ 22 * 2 ^ execution.logMemorySize + 2 ^ 35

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
