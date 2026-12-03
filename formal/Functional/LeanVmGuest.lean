module

public import Functional.LeanVmGuestBatching
public import Functional.LeanXmss
public import Functional.LeanSphincs
public import Functional.LeanDa
public import Functional.Data.Bytecode

/-!
# The leanISA guest program: a node's statement and witness

A node of the aggregation has claims (`NodeStatement`: leanXMSS and leanSPHINCS claims, a DA
digest, and a claim it defers on the guest program's bytecode) and witnesses (`NodeWitness`: raw
signatures, a blob matrix, children carrying proofs, the batching's hints). The node's public input
is its statement's digest under an IV (`statementDigest`). The batching (`batch`) is
`LeanVmGuestBatching.lean`'s, the guest's prover `LeanVmGuestProver.lean`'s, and what a valid
execution of the guest program establishes, `NodeRelation`, `Security/LeanVmGuest.lean`'s.

The guest program is `guests/lean_ethereum.py`, cited by its items' names; the deployed one is
`guestProgram`. The signature schemes are `LeanXmss.lean`'s and `LeanSphincs.lean`'s with Keccak-256
as their hash; LeanDA is `LeanDa.lean`'s.
-/

@[expose] public section

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## The claims -/

/-- A leanXMSS key and a message it signed, at a leaf index the claim does not record. -/
abbrev LeanXmssClaim : Type := HashSig.PublicKey × HashSig.Message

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

/-- A claim as the `64` bytes its list hashes: the key's bytes (`publicKeyBytes`), then the
message. -/
def claimBytes {PublicKey : Type} (publicKeyBytes : PublicKey → List UInt8)
    (claim : PublicKey × HashSig.Message) : List UInt8 :=
  publicKeyBytes claim.1 ++ HashSig.littleEndianBytes 32 claim.2

def claimListPreimage {PublicKey : Type} (publicKeyBytes : PublicKey → List UInt8)
    (claims : List (PublicKey × HashSig.Message)) : List UInt8 :=
  claims.flatMap (claimBytes publicKeyBytes)

/-- The digest of a list of leanXMSS claims (`publicKeyBytes = HashSig.PublicKey.toBytes`) or of
leanSPHINCS claims (`Sphincs.PublicKey.toBytes`) (the guest program's `claim_list_digest`,
`lean_ethereum.py`). -/
def claimListDigest {PublicKey : Type} (publicKeyBytes : PublicKey → List UInt8)
    (claims : List (PublicKey × HashSig.Message)) : Digest256 :=
  keccak256 (claimListPreimage publicKeyBytes claims)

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
    digestBytes (claimListDigest HashSig.PublicKey.toBytes statement.claims.xmss) ++
    digestBytes (claimListDigest Sphincs.PublicKey.toBytes statement.claims.sphincs) ++
    digestBytes statement.claims.daDigest ++
    statement.deferredClaim.toWords.flatMap E.toBytes

/-- **The statement's digest under `iv`**, a node's public input (`statement_digest`,
`lean_ethereum.py`). The deferred claim's words carry no length: the digest tells two deferred
claims apart only at one shape. -/
def statementDigest (iv : Digest256) (statement : NodeStatement) : Digest256 :=
  keccak256 (statementPreimage iv statement)

end LeanVM.Node

/-! ## The witnesses -/

namespace LeanVM.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- What holds a DA claim: a matrix of codewords. -/
structure MatrixWitness where
  rows : List (List E)

end LeanVM.Da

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

/-- What the node batches of each child under `iv`: its public input (its statement's digest),
its proof's claim and its statement's deferred claim. -/
def NodeWitness.childClaims (witness : NodeWitness) (iv : Digest256) : List ChildClaims :=
  witness.children.map fun child ↦
    ⟨statementDigest iv child.statement, child.freshClaim, child.statement.deferredClaim⟩

abbrev deployedIv (guest : LeanIsaProgram) : Digest256 := fiatShamirIv (bytecodeWords guest)

end LeanVM.Node

namespace LeanVM.Guest

/-- The deployed guest's instructions from pc `0`, in order: the generated `Functional/Data/`'s
blocks, joined. Irreducible, so that elaboration never unfolds the whole code. -/
@[irreducible] def guestCode : Array LeanVM.Semantics.LeanIsaInstruction :=
  Data.blocks.flatten.toArray

/-- **The deployed leanISA guest program**: `2^19` slots, the guest's instructions from pc `0`, then
the padding `SET fp[0] = 0`. -/
def guestProgram : LeanVM.Semantics.LeanIsaProgram :=
  ⟨19, by decide, fun i ↦ guestCode.getD i.val (.setConstant (Data.a 0) (Data.k 0 0))⟩

end LeanVM.Guest

end
