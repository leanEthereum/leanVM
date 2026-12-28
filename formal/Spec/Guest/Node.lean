module

public import Spec.Guest.Batching
public import Spec.Schemes.LeanXmss
public import Spec.Schemes.LeanSphincs
public import Spec.Schemes.LeanDa
public import Spec.Schemes.LeanPcsVerifier
public import Spec.Data.Bytecode

/-!
# The leanISA guest program: a node's statement and witness

A node of the aggregation has claims (`NodeStatement`: leanXMSS and leanSPHINCS claims, leanPCS
statements, a DA digest, and a claim it defers on the guest program's bytecode) and witnesses
(`NodeWitness`: raw signatures, the claims of one raw leanPCS statement with their opening proofs,
the claim hashes of two of its children's leanPCS statements it merges, a blob matrix, children
carrying proofs, the batching's hints). Its public input is its statement's digest under an IV
(`statementDigest`). The batching (`batch`) is `Batching.lean`'s, and the deployed guest program is
`guestProgram`. What a valid execution of the guest program establishes, `NodeRelation`, and what a
proof of it names, are `Security/GuestSoundness.lean`'s.

The guest program is `formal/Proofs/lean_vm/LeanVM/Guest/Program/`, cited by its items' names. The signature schemes
are `Spec/Schemes/LeanXmss.lean`'s and `LeanSphincs.lean`'s with Keccak-256 as their hash; LeanDA is
`LeanDa.lean`'s, and leanPCS `LeanPcsVerifier.lean`'s.

A function of the guest program is cited by its Lean name in snake case (`da_vector` is `daVector`), a
hint by its stream's name.
-/

@[expose] public section

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## The claims -/

/-- A leanXMSS key and a message it signed; the leaf index is the signature's, which the claim does
not record. -/
abbrev LeanXmssClaim : Type := LeanXmss.PublicKey × HashSig.Message

abbrev LeanSphincsClaim : Type := Sphincs.PublicKey × HashSig.Message

/-- **A DA claim**: a blob matrix's commitment and the membership challenge whose dual codeword
its rows are orthogonal to. A statement carries the claim's digest (`daClaimDigest`). -/
structure DaClaim where
  daRoot : Digest256
  /-- The membership challenge `z`, which the guest program reads as a hint (`da_challenge`,
  `formal/Proofs/lean_vm/LeanVM/Guest/Program/`); the deployed outer verifier derives it from the root
  (`LeanDa.membershipChallenge`). -/
  membershipChallenge : E
  deriving DecidableEq, Inhabited

/-- A node's claims: leanXMSS claims, leanSPHINCS claims, leanPCS statements, and its DA digest: a
DA claim's `daClaimDigest`, or `zeroDigest` without one. -/
structure NodeClaims where
  xmss : List LeanXmssClaim
  sphincs : List LeanSphincsClaim
  /-- The statements of lists of leanPCS claims (`LeanPcs.statement`). -/
  leanPcs : List LeanPcs.Statement
  daDigest : Digest256

structure NodeStatement where
  claims : NodeClaims
  /-- The claim on the bytecode it defers to its parent: its value at a point. -/
  deferredClaim : BytecodeClaim

/-! ## The statement's digest

Each digest is Keccak-256 of its preimage; the preimages are also the inputs of the candidate
collisions (`collisionCandidates`, below). -/

/-- **A claim as the `80` bytes its list hashes**: its key's root and `P` (`20` bytes each), then
its message (`40`). -/
def claimBytes (root P : List UInt8) (message : HashSig.Message) : List UInt8 :=
  root ++ P ++ message.bytes.toList

/-- A leanXMSS claim's bytes, its key `P ‖ root`. -/
def LeanXmssClaim.bytes (claim : LeanXmssClaim) : List UInt8 :=
  claimBytes (claim.1.bytes.toList.drop 20) (claim.1.bytes.toList.take 20) claim.2

/-- A leanSPHINCS claim's bytes, its key `P ‖ root`. -/
def LeanSphincsClaim.bytes (claim : LeanSphincsClaim) : List UInt8 :=
  claimBytes (claim.1.bytes.toList.drop 20) (claim.1.bytes.toList.take 20) claim.2

/-- **A leanPCS statement as the `80` bytes its list hashes**: its `40` bytes, then `40` zero
bytes. -/
def leanPcsStatementBytes (statement : LeanPcs.Statement) : List UInt8 :=
  statement.toList ++ List.replicate 40 0

def claimListPreimage {Claim : Type} (claimBytes : Claim → List UInt8) (claims : List Claim) :
    List UInt8 :=
  claims.flatMap claimBytes

/-- The digest of a list of leanXMSS claims (`claimBytes = LeanXmssClaim.bytes`), of leanSPHINCS
claims (`LeanSphincsClaim.bytes`) or of leanPCS statements (`leanPcsStatementBytes`): the guest
program's `claim_list_digest`, `formal/Proofs/lean_vm/LeanVM/Guest/Program/`. -/
def claimListDigest {Claim : Type} (claimBytes : Claim → List UInt8) (claims : List Claim) :
    Digest256 :=
  keccak256 (claimListPreimage claimBytes claims)

/-- A DA claim's digest, which a statement carries: Keccak-256 of the root, then the challenge as
its three limbs and 8 zero bytes, little-endian (the guest program's DA digest,
`formal/Proofs/lean_vm/LeanVM/Guest/Program/`). -/
def daClaimDigest (claim : DaClaim) : Digest256 :=
  keccak256 (digestBytes claim.daRoot ++ E.toBytes claim.membershipChallenge ++ List.replicate 8 0)

/-- The DA digest of a statement without a DA claim: zeros (written by `main`,
`formal/Proofs/lean_vm/LeanVM/Guest/Program/`). -/
def zeroDigest : Digest256 := Vector.replicate 4 0

/-- The deferred words' bytes: each word's three limbs, little-endian, zero-padded to a multiple
of `16` bytes (the guest program's `pack_pair`, `formal/Proofs/lean_vm/LeanVM/Guest/Program/`). -/
def deferredBytes (words : List E) : List UInt8 :=
  let bytes := words.flatMap E.toBytes
  bytes ++ List.replicate ((16 - bytes.length % 16) % 16) 0

/-- The bytes `statementDigest iv statement` hashes: the IV, the leanXMSS and leanSPHINCS
claims' digests, the leanPCS statements' digest, the DA digest, then the deferred claim's words
(`BytecodeClaim.toWords`, `deferredBytes`). Each list's digest binds its length through Keccak's
padding. -/
def statementPreimage (iv : Digest256) (statement : NodeStatement) : List UInt8 :=
  digestBytes iv ++
    digestBytes (claimListDigest LeanXmssClaim.bytes statement.claims.xmss) ++
    digestBytes (claimListDigest LeanSphincsClaim.bytes statement.claims.sphincs) ++
    digestBytes (claimListDigest leanPcsStatementBytes statement.claims.leanPcs) ++
    digestBytes statement.claims.daDigest ++
    deferredBytes statement.deferredClaim.toWords

/-- **The statement's digest under `iv`**, a node's public input (`statement_digest`,
`formal/Proofs/lean_vm/LeanVM/Guest/Program/`). -/
def statementDigest (iv : Digest256) (statement : NodeStatement) : Digest256 :=
  keccak256 (statementPreimage iv statement)

end LeanVM.Node

/-! ## The witnesses -/

namespace LeanVM.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- What holds a DA claim: a matrix of codewords. -/
structure MatrixWitness where
  rows : List (List LeanDa.Symbol)

end LeanVM.Da

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

structure Child where
  statement : NodeStatement
  /-- The claim on the bytecode its proof makes. -/
  freshClaim : BytecodeClaim
  proof : Proof

/-- A leanPCS claim, as its bytes (`LeanPcs.Claim.encode`), with its opening proof. -/
structure OpenedLeanPcsClaim where
  claim : Bytes
  openingProof : Proof

structure NodeWitness where
  children : List Child
  /-- The raw leanXMSS signatures, each with its claim. -/
  xmssSignatures : List (LeanXmssClaim × LeanXmss.Signature)
  sphincsSignatures : List (LeanSphincsClaim × Sphincs.Signature)
  /-- The claims of the raw leanPCS statement, in order: none if the node proves no statement
  itself. -/
  leanPcsClaims : List OpenedLeanPcsClaim
  /-- The claim hashes of the two statements of its children's lists the node merges, in order:
  none if it merges none. -/
  leanPcsMerge : Option (List LeanPcs.ClaimHash × List LeanPcs.ClaimHash)
  /-- The blob matrix the node checks directly, with the DA claim it opens. -/
  daMatrix : Option (DaClaim × Da.MatrixWitness)
  batchingHints : BatchingHints

/-- **The statement the node merges**: the statement of its two lists of claim hashes, the first's
then the second's (`LeanPcs.statementOfHashes`); none without a merge, or past
`LeanPcs.maxClaimsPerStatement` claims. -/
def NodeWitness.mergedLeanPcs (witness : NodeWitness) : Option LeanPcs.Statement :=
  witness.leanPcsMerge.bind fun (first, second) ↦ LeanPcs.statementOfHashes (first ++ second)

/-- What the node batches of each child under `iv`: its public input (its statement's digest),
its proof's claim and its statement's deferred claim. -/
def NodeWitness.childClaims (witness : NodeWitness) (iv : Digest256) : List ChildClaims :=
  witness.children.map fun child ↦
    ⟨statementDigest iv child.statement, child.freshClaim, child.statement.deferredClaim⟩

/-- A node's weight on the size budget (`nodeBudget`). `childClaims` counts the entries of its
children's three lists. -/
def nodeWeight (children blobRows xmss sphincs leanPcsOpeningProofs leanPcsMerges childClaims :
    Nat) : Nat :=
  8200 * children + 800 * blobRows + 16 * xmss + 100 * sphincs + 12500 * leanPcsOpeningProofs +
    750 * leanPcsMerges + childClaims

/-- The most a node weighs (`nodeWeight`) for `aggregate` to prove it. -/
def nodeBudget : Nat := 200000

/-- The most claims of a node's raw leanPCS statement, whose opening proofs it verifies. -/
def maxRawLeanPcsClaims : Nat := 16

abbrev deployedIv (guest : LeanIsaProgram) : Digest256 := fiatShamirIv (bytecodeWords guest)

end LeanVM.Node

namespace LeanVM.Guest

/-- The deployed guest's instructions from pc `0`, in order: the generated `Spec/Data/`'s
blocks, joined. Irreducible, so that elaboration never unfolds the whole code. -/
@[irreducible] def guestCode : Array LeanVM.Semantics.LeanIsaInstruction :=
  Data.blocks.flatten.toArray

/-- **The deployed leanISA guest program**: `2^19` slots, the guest's instructions from pc `0`, then
the padding `SET fp[0] = 0`. -/
def guestProgram : LeanVM.Semantics.LeanIsaProgram :=
  ⟨19, by decide, fun i ↦ guestCode.getD i.val (.setConstant (Data.a 0) (Data.k 0 0 0))⟩

end LeanVM.Guest

end
