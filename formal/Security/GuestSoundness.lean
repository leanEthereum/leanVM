module

public import Spec.Guest.Node
public import Security.CostMachine

/-!
# The leanISA guest program: what a node proves

What a valid execution of the guest program establishes of a node's statement and witness
(`Spec/Guest/Node.lean`) is that the witnesses hold the claims, `NodeRelation`: its signatures, its
leanPCS statements, its DA digest, its children's proofs, and its deferred claim, the batching of
its children's.

After the relation: the binding of the statement's digest (`StatementDigestBinds`), the batching's
soundness (`BatchingSound`), and the guest decoder a program computes, with what its decoding
explains (`ExplainsPublicInput`) and **`GuestKnowledgeSoundness`**. The completeness side is
`GuestCompleteness.lean`.

The guest program is `formal/Proofs/lean_vm/LeanVM/Guest/Program/`, cited by its items' names.
-/

@[expose] public section

namespace LeanVM.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- **The matrix opens the DA claim `⟨root, z⟩`** (`da_verify`, `formal/Proofs/lean_vm/LeanVM/Guest/Program/`): `1` to
`LeanDa.maxRows` codewords of `2^14` symbols commit to `root` (the commitment to the matrix they
form, `LeanDa.commitCells`, over Keccak-f[1600]), and each is orthogonal to the dual codeword of
`z`, `L(x) = ∏_j (1 + z^(2^j) Ŵ_j(x))` (`LeanDa.dualCodewordAt`, which the guest program builds
from `z`: `da_vector`, `formal/Proofs/lean_vm/LeanVM/Guest/Program/`). Only where `z` is the root's membership challenge, as
the deployed outer verifier derives it (`LeanDa.membershipChallenge`; no end statement here
assumes it), is this LeanDA's membership test on the root's challenge; that such rows are then
codewords is LeanDA's security, which no statement here states. -/
def MatrixWitness.Opens (root : Digest256) (z : E) (witness : MatrixWitness) : Prop :=
  1 ≤ witness.rows.length ∧ witness.rows.length ≤ LeanDa.maxRows ∧
    (∀ row ∈ witness.rows, row.length = 2 ^ LeanDa.logM) ∧
    LeanDa.commitCells keccakF1600 (LeanDa.cellsOfRows witness.rows) = root ∧
    ∀ row ∈ witness.rows, LeanDa.innerProduct (LeanDa.dualCodewordAt z) (fun b ↦ row.getD b 0) = 0

end LeanVM.Da

namespace LeanVM.Protocol.Verifier.BytecodeClaim

open LeanVM.Parameters

/-- What a leaf defers: the bytecode at the all-zero point (`main`'s leaf branch,
`formal/Proofs/lean_vm/LeanVM/Guest/Program/`). The value is the outer verifier's to check. -/
def HasZeroPoint (bytecode : List K) (claim : BytecodeClaim) : Prop :=
  claim.bytecodePoint = List.replicate (Nat.log2 bytecode.length) 0

end LeanVM.Protocol.Verifier.BytecodeClaim

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## What the guest program proves

Each of `NodeRelation`'s conditions, with what it reads, then the relation. -/

/-- `l₁` is a sub-multiset of `l₂`: some permutation of `l₁` is a sublist of `l₂`. -/
def IsSubMultiset {α : Type} (l₁ l₂ : List α) : Prop := ∃ l : List α, l.Perm l₁ ∧ l.Sublist l₂

/-- **Every signature claim is held**: every raw signature verifies its claim, and the declared
leanXMSS claims are a sub-multiset (`IsSubMultiset`) of the raw signatures' claims and the entries
of the children's statements' lists: a claim declared `n` times is held `n` times, each raw
signature or child's entry holding one (`main`, `child_claims`, `child_claims_mono`,
`formal/Proofs/lean_vm/LeanVM/Guest/Program/`: each declared claim has a coverage slot of its own, written
once, and each holder writes one slot); likewise for leanSPHINCS. -/
def SignatureClaimsHeld (statement : NodeStatement) (witness : NodeWitness) : Prop :=
  (∀ raw ∈ witness.xmssSignatures, LeanXmss.verify raw.1.1 raw.1.2 raw.2 = true) ∧
  (∀ raw ∈ witness.sphincsSignatures, Sphincs.verify raw.1.1 raw.1.2 raw.2 = true) ∧
  IsSubMultiset statement.claims.xmss (witness.xmssSignatures.map (·.1) ++
    (witness.children.map (·.statement.claims.xmss)).flatten) ∧
  IsSubMultiset statement.claims.sphincs (witness.sphincsSignatures.map (·.1) ++
    (witness.children.map (·.statement.claims.sphincs)).flatten)

/-- **Every leanPCS statement is held**: the opening proof of each of the witness's claims is
accepted (`LeanPcs.verify`); the statements the witness merges are entries of the children's lists,
each that of its claim hashes (`LeanPcs.statementOfHashes`), and their claims make a statement
together; and the declared statements are a sub-multiset (`IsSubMultiset`) of the raw statement, the
merged one and the entries of the children's lists. The raw statement is that of the witness's
claims, in order (`LeanPcs.statement`), the merged one that of the merged statements' claims, the
first's then the second's (`NodeWitness.mergedLeanPcs`): each none unless there are `1` to
`LeanPcs.maxClaimsPerStatement` claims. -/
def LeanPcsStatementsHeld (statement : NodeStatement) (witness : NodeWitness) : Prop :=
  let entries := (witness.children.map (·.statement.claims.leanPcs)).flatten
  (∀ opened ∈ witness.leanPcsClaims, LeanPcs.verify opened.claim opened.openingProof = true) ∧
  (∀ merge ∈ witness.leanPcsMerge, witness.mergedLeanPcs.isSome ∧
    ∀ hashes ∈ [merge.1, merge.2],
      ∃ s ∈ entries, LeanPcs.statementOfHashes hashes = some s) ∧
  IsSubMultiset statement.claims.leanPcs
    ((LeanPcs.statement (witness.leanPcsClaims.map (·.claim))).toList ++
      witness.mergedLeanPcs.toList ++ entries)

/-- **The DA digest is held**: it is the digest of the DA claim that the matrix checked here
opens; without such a matrix, zero or some child's DA digest (`da_pick`,
`formal/Proofs/lean_vm/LeanVM/Guest/Program/`). -/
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
program's bytecode `bytecode` and under the IV `iv`: the witnesses cover the claims (the five
conditions above). -/
def NodeRelation (bytecode : List K) (iv : Digest256) (statement : NodeStatement)
    (witness : NodeWitness) : Prop :=
  SignatureClaimsHeld statement witness ∧ LeanPcsStatementsHeld statement witness ∧
    DaDigestHeld statement witness ∧
    ChildrenProven bytecode iv witness ∧ DeferredClaimBatched bytecode iv statement witness

/-! ## What a proof of the guest program establishes, its witness named -/

/-- What a decoder names on an execution: an IV, a statement and a witness. -/
structure Decoding where
  /-- The IV of the statement's digest. -/
  iv : Digest256
  statement : NodeStatement
  witness : NodeWitness

/-- **The candidate collisions** of two statements' digests: the pairs of inputs of the four
hashes the digests compute, the outer one and the three lists'. The DA digest enters the
preimage as it is. -/
def collisionCandidates (iv : Digest256) (statement : NodeStatement) (iv' : Digest256)
    (statement' : NodeStatement) : List (List UInt8 × List UInt8) :=
  [(statementPreimage iv statement, statementPreimage iv' statement'),
    (claimListPreimage LeanXmssClaim.bytes statement.claims.xmss,
      claimListPreimage LeanXmssClaim.bytes statement'.claims.xmss),
    (claimListPreimage LeanSphincsClaim.bytes statement.claims.sphincs,
      claimListPreimage LeanSphincsClaim.bytes statement'.claims.sphincs),
    (claimListPreimage leanPcsStatementBytes statement.claims.leanPcs,
      claimListPreimage leanPcsStatementBytes statement'.claims.leanPcs)]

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

end LeanVM.Node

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
claim is false with probability at most `(Q + 2^9) / 2^186 + (Q + 2^9)² / 2^255`: each of its
challenges escapes with probability at most `(2 · maxRecursions - 1) / |E| ≤ 2^-186`. -/
def BatchingSound : Prop :=
  let bytecode := bytecodeWords guestProgram
  ∀ (adversary : BatchingAdversary) (Q : Nat),
    adversary.QueryCostAtMost Rpm.permutationCallCost Q →
    Rpm.Pr (Rpm.run (batchingGame adversary))
        (fun (children, deferred) ↦ (∃ claim ∈ deferred, claim.Holds bytecode) ∧
          ¬ ChildBytecodeClaimsHold bytecode children) ≤
      ((Q : Rat) + 2 ^ 9) / 2 ^ 186 + ((Q : Rat) + 2 ^ 9) ^ 2 / 2 ^ 255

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
instance : Encode LeanDa.Symbol := .via fun s ↦ (s.lo, s.hi)
instance : Encode Da.MatrixWitness := .via (·.rows)
instance : Encode NodeClaims := .via fun c ↦ (c.xmss, c.sphincs, c.leanPcs, c.daDigest)
instance : Encode NodeStatement := .via fun s ↦ (s.claims, s.deferredClaim)
instance : Encode Child := .via fun c ↦ (c.statement, c.freshClaim, c.proof)
instance : Encode BatchingHints := .via fun h ↦ (h.sumcheckMessages, h.finalBytecodeValue)
instance : Encode OpenedLeanPcsClaim := .via fun c ↦ (c.claim, c.openingProof)
instance : Encode NodeWitness := .via fun w ↦
  (w.children, w.xmssSignatures, w.sphincsSignatures, w.leanPcsClaims, w.leanPcsMerge, w.daMatrix,
    w.batchingHints)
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
  2 ^ 18 * execution.stepCount + 2 ^ 24 * 2 ^ execution.logMemorySize + 2 ^ 37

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
