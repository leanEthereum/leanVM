module

public import Spec.Guest.Prover

/-!
# leanVM's aggregation API

What an aggregate proof proves and how it travels: the claims (`AggregateClaims`), the proof
(`AggregateProof`), their bytes, the verifier a receiver runs (`AggregateProof.verify`), and the
aggregation that makes a proof (`aggregate`: the node `assemble` builds, then the guest's prover).
The proof's statement is a node's (`NodeStatement`, `Guest/Node.lean`): the claims, with the DA
root as its digest, and the claim on the bytecode the node defers, which the receiver checks last.
A node proves leanXMSS and leanSPHINCS signatures, one leanPCS statement by its claims' opening
proofs and one by merging two of its children's, a matrix of blobs and its children's proofs, all of
the one guest program; it batches its children's claims on the bytecode with the ones their
verifications raise into the one it defers (`Guest.Batch.prove`). The module holds an honest prover,
so no soundness statement imports it.
-/

@[expose] public section

/-! ## The batching's prover

The prover's side of the batching the guest verifies (`batchWith`, `Spec/Guest/Batching.lean`):
the same transcript, and the sumcheck of the bytecode's polynomial against the claims' weight,
binding the lowest variable first, each round's message `(g(1), g(∞))`. -/

namespace LeanVM.Guest.Batch

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node

/-- A round's message on the tables `u` and `w`, of their product summed over the other variables:
`g(1)` and the leading coefficient `g(∞)`. -/
def roundMessage (u w : List E) : E × E :=
  let rec go : List E → List E → E × E → E × E
    | u0 :: u1 :: us, w0 :: w1 :: ws, (g1, gInf) => go us ws (g1 + u1 * w1, gInf + (u0 + u1) * (w0 + w1))
    | _, _, acc => acc
  go u w (0, 0)

section Prover

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- `n` rounds of the sumcheck of `Σ u · w`: each sends its message, squeezes `r` and folds both
tables at `r`. The messages, the challenges and `u`'s last value. -/
def proveRounds : Nat → List E → List E → StateT Sponge m (List (E × E) × List E × E)
  | 0, u, _ => return ([], [], u.headD 0)
  | n + 1, u, w => do
    let (g1, gInf) := roundMessage u w
    observe (m := m) π g1
    observe (m := m) π gInf
    let r ← sample (m := m) π
    let (messages, rs, value) ← proveRounds n (foldPairs r u) (foldPairs r w)
    return ((g1, gInf) :: messages, r :: rs, value)

/-- **The batching's prover** over `π`, on the bytecode's polynomial `bytecode` of `vars`
variables: the hints, and the claim the batch reduces the children's to. -/
def proveWith (vars : Nat) (bytecode : List E) (children : List ChildClaims) :
    m (BatchingHints × BytecodeClaim) := do
  let seed ← π (seedInput (← keccak256With π batchingLabel) (Vector.replicate 4 0))
  go.run' ⟨seed, [], none⟩
where
  go : StateT Sponge m (BatchingHints × BytecodeClaim) := do
    for x in padToRate [gpow children.length] do observe (m := m) π x
    for c in children do
      for x in padToRate c.toWords do observe (m := m) π x
    let lambdas := lambdaPowers (← sample (m := m) π) children.length
    -- The claims' weight: `Σ λ^(2i) eq(fresh_i, ·) + λ^(2i+1) eq(carried_i, ·)`.
    let weightOf (c : ChildClaims) (l : E × E) : List E :=
      List.zipWith (· + ·) ((eqKernel c.freshClaim.bytecodePoint).map (l.1 * ·))
        ((eqKernel c.carriedClaim.bytecodePoint).map (l.2 * ·))
    let weight := (List.zipWith weightOf children lambdas).foldl (List.zipWith (· + ·))
      (List.replicate (2 ^ vars) 0)
    let (messages, point, value) ← proveRounds (m := m) π vars bytecode weight
    return (⟨messages, value⟩, ⟨point, value⟩)

end Prover

def prove (vars : Nat) (bytecode : List E) (children : List ChildClaims) :
    BatchingHints × BytecodeClaim :=
  Id.run (proveWith keccakF1600 vars bytecode children)

end LeanVM.Guest.Batch

namespace LeanVM.Aggregate

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node

/-! ## Bytes -/

/-- The number of little-endian bytes. -/
def ofLittleEndian (bytes : List UInt8) : Nat := HashSig.ofBigEndian bytes.reverse

/-- A digest of its 32 bytes, each word little-endian. -/
def digestOfBytes (bytes : Vector UInt8 32) : Digest256 :=
  Vector.ofFn fun i ↦ (ofLittleEndian (bytes.toList.drop (8 * i.val) |>.take 8)).toUInt64

/-- A digest's 32 bytes, each word little-endian. -/
def bytesOfDigest (digest : Digest256) : Vector UInt8 32 :=
  Vector.ofFn fun i ↦ (digestBytes digest).getD i.val 0

/-- A word of its three limbs' `24` little-endian bytes. -/
def wordOfBytes (bytes : List UInt8) : E :=
  let limb (i : Nat) := K.ofLane (ofLittleEndian (bytes.drop (8 * i) |>.take 8)).toUInt64
  E.ofLimbs (limb 0) (limb 1) (limb 2)

/-! ## The claims -/

/-- **What an aggregate proof proves**: each leanXMSS and leanSPHINCS `(public key, message)` claim
had a valid signature, each leanPCS statement is that of a list of claims (`LeanPcs.statement`)
whose opening proofs were all accepted (`LeanPcs.verify`), and, with a DA commitment, that it is the
root of a well-formed matrix of blobs. Each list is strictly sorted (`AggregateClaims.Sorted`). -/
structure AggregateClaims where
  xmss : List LeanXmssClaim
  sphincs : List LeanSphincsClaim
  leanPcs : List LeanPcs.Statement
  /-- The DA root, `none` without blobs. -/
  daCommitment : Option (Vector UInt8 32)
  deriving DecidableEq

/-- A claim's bytes: its key's, then its message's. Claims are ordered as these bytes,
lexicographically. -/
def LeanXmssClaim.key (claim : LeanXmssClaim) : List UInt8 :=
  claim.1.bytes.toList ++ claim.2.bytes.toList

def LeanSphincsClaim.key (claim : LeanSphincsClaim) : List UInt8 :=
  claim.1.bytes.toList ++ claim.2.bytes.toList

/-- Whether a list is strictly increasing in `key`, so without repeats. -/
def StrictlySorted {α : Type} (key : α → List UInt8) : List α → Bool
  | a :: b :: rest => decide (key a < key b) && StrictlySorted key (b :: rest)
  | _ => true

/-- Each list is strictly sorted: claims as their keys, leanPCS statements as their bytes. -/
def AggregateClaims.Sorted (claims : AggregateClaims) : Bool :=
  StrictlySorted LeanXmssClaim.key claims.xmss && StrictlySorted LeanSphincsClaim.key claims.sphincs &&
    StrictlySorted (·.toList) claims.leanPcs

/-- **The claims' bytes**: for leanXMSS, then leanSPHINCS, the count on eight little-endian bytes
and each claim's key and message; for leanPCS, the count on eight little-endian bytes and each
statement's `40` bytes; then `0`, or `1` and the DA root. -/
def AggregateClaims.toBytes (claims : AggregateClaims) : List UInt8 :=
  wordBytes claims.xmss.length.toUInt64 ++ claims.xmss.flatMap LeanXmssClaim.key ++
    wordBytes claims.sphincs.length.toUInt64 ++ claims.sphincs.flatMap LeanSphincsClaim.key ++
    wordBytes claims.leanPcs.length.toUInt64 ++ claims.leanPcs.flatMap (·.toList) ++
    match claims.daCommitment with
    | none => [0]
    | some root => 1 :: root.toList

/-- A count and that many items of `size` bytes off the front of `bytes`. -/
def itemsOfBytes (size : Nat) (bytes : List UInt8) : Option (List (List UInt8) × List UInt8) := do
  let (count, rest) ← takeBytes 8 bytes
  let (items, rest) ← takeBytes (ofLittleEndian count * size) rest
  pure ((List.range (ofLittleEndian count)).map fun i ↦ (items.drop (size * i)).take size, rest)

/-- **The claims of their bytes**, `none` unless the bytes are exactly one encoding: a claim's key
is its item's first `40` bytes and its message the next `40`. -/
def AggregateClaims.ofBytes (bytes : List UInt8) : Option AggregateClaims := do
  let (xmss, rest) ← itemsOfBytes 80 bytes
  let (sphincs, rest) ← itemsOfBytes 80 rest
  let (leanPcs, rest) ← itemsOfBytes 40 rest
  let daCommitment ← match rest with
    | [0] => some none
    | 1 :: root => if h : root.length = 32 then some (some ⟨root.toArray, by simpa using h⟩) else none
    | _ => none
  let part (item : List UInt8) (start : Nat) : Vector UInt8 40 :=
    Vector.ofFn fun j ↦ item.getD (start + j.val) 0
  pure ⟨xmss.map fun item ↦ (⟨part item 0⟩, ⟨part item 40⟩),
    sphincs.map fun item ↦ (⟨part item 0⟩, ⟨part item 40⟩), leanPcs.map (part · 0), daCommitment⟩

/-- **The statement's claims**: the lists, and the DA root as its digest (`daClaimDigest`, under
its membership challenge), zeros without one. -/
def AggregateClaims.nodeClaims (claims : AggregateClaims) : NodeClaims where
  xmss := claims.xmss
  sphincs := claims.sphincs
  leanPcs := claims.leanPcs
  daDigest := match claims.daCommitment with
    | none => zeroDigest
    | some root =>
      let root := digestOfBytes root
      daClaimDigest ⟨root, LeanDa.membershipChallenge root⟩

/-! ## The proof -/

/-- The guest program's bytecode, the program every node runs. -/
def guestBytecode : List K := bytecodeWords Guest.guestProgram

/-- The number of variables of the bytecode's polynomial. -/
def bytecodeVars : Nat := Nat.log2 guestBytecode.length

/-- **An aggregate proof**: the claim on the bytecode the root defers, and the root's VM proof. -/
structure AggregateProof where
  deferredClaim : BytecodeClaim
  proof : Proof

/-- **The proof's bytes**: the deferred claim's point, then its value, each word as its three limbs'
little-endian bytes, then the VM proof. -/
def AggregateProof.toBytes (proof : AggregateProof) : List UInt8 :=
  (proof.deferredClaim.bytecodePoint ++ [proof.deferredClaim.bytecodeValue]).flatMap E.toBytes ++
    proof.proof

/-- **The proof of its bytes**: the deferred claim, `bytecodeVars` words of point then a value, and
the rest as the VM proof; `none` if the bytes are shorter than the claim. -/
def AggregateProof.ofBytes (bytes : List UInt8) : Option AggregateProof := do
  let (claim, proof) ← takeBytes (24 * (bytecodeVars + 1)) bytes
  let words := (List.range (bytecodeVars + 1)).map fun i ↦ wordOfBytes (claim.drop (24 * i))
  pure ⟨⟨words.take bytecodeVars, words.getLastD 0⟩, proof⟩

/-! ## The verifier -/

/-- **The statement an aggregate proof proves**: its claims, and its deferred claim. -/
def statement (claims : AggregateClaims) (proof : AggregateProof) : NodeStatement :=
  ⟨claims.nodeClaims, proof.deferredClaim⟩

/-- **The aggregate verifier**: the lists are sorted, the VM proof verifies on the guest's bytecode
and the statement's digest, and the deferred claim holds: the bytecode's polynomial takes the
claimed value at the claimed point. -/
def AggregateProof.verify (proof : AggregateProof) (claims : AggregateClaims) : Bool :=
  claims.Sorted &&
    Id.run (verifyWith (m := Id) keccakF1600 guestBytecode
      (statementDigest (deployedIv Guest.guestProgram) (statement claims proof)) proof.proof) &&
    -- `proof.deferredClaim.Holds guestBytecode`, decided
    decide (2 ^ proof.deferredClaim.bytecodePoint.length = guestBytecode.length) &&
    decide (multilinearEval (guestBytecode.map ofK) proof.deferredClaim.bytecodePoint =
      proof.deferredClaim.bytecodeValue)

/-! ## The aggregation -/

/-- Why `aggregate` makes no proof: the request is invalid, a raw signature does not verify
(`LeanXmss.verify`, `Sphincs.verify`), a raw leanPCS opening proof is not accepted
(`LeanPcs.verify`), a child's claims are not sorted or its carried value is not the bytecode's at
its point, or the guest cannot prove the node, a child's bytecode point not read (`freshPoint`)
included. -/
inductive AggregateError where
  | invalidInput (reason : String)
  | invalidSignature
  | invalidOpeningProof
  | invalidChild
  | provingFailed
  deriving DecidableEq

/-- Which covered claims an aggregation proves: every one, or exactly these. -/
inductive OutputClaims where
  | all
  | only (claims : AggregateClaims)

/-- **A matrix of blobs**: its rows, each the codeword of one blob (`LeanDa`), `1` to
`LeanDa.maxRows` of them. -/
structure BlobMatrix where
  rows : List (List LeanDa.Symbol)
  rowCount : 1 ≤ rows.length ∧ rows.length ≤ LeanDa.maxRows

/-- The matrix of the rows `rows`, if there are `1` to `LeanDa.maxRows` of them, else `none`. -/
def BlobMatrix.build (rows : List (List LeanDa.Symbol)) : Option BlobMatrix :=
  if h : 1 ≤ rows.length ∧ rows.length ≤ LeanDa.maxRows then some ⟨rows, h⟩ else none

/-- The matrix as the node's witness holds it. -/
def BlobMatrix.witness (matrix : BlobMatrix) : Da.MatrixWitness := ⟨matrix.rows⟩

def BlobMatrix.commitment (matrix : BlobMatrix) : Digest256 :=
  LeanDa.commitCells keccakF1600 (LeanDa.cellsOfRows matrix.rows)

/-- The list sorted by `key`, the first of equal keys kept: stable. -/
def sortDedup {α : Type} (key : α → List UInt8) (list : List α) : List α :=
  let rec dedup : List α → List α
    | a :: b :: rest => if key a = key b then dedup (a :: rest) else a :: dedup (b :: rest)
    | rest => rest
  dedup (list.mergeSort fun a b ↦ decide (key a ≤ key b))

/-- **The claims a node publishes of one list**: every claim `raw` (its raw signatures' claims, or
its raw and merged leanPCS statements) and its children cover, sorted and without repeats, or, if
some are requested, exactly those, each covered. -/
def published {α : Type} [DecidableEq α] (key : α → List UInt8) (raw : List α)
    (children : List (List α)) (requested : Option (List α)) : Except AggregateError (List α) :=
  let covered := sortDedup key (raw ++ children.flatten)
  match requested with
  | none => .ok covered
  | some wanted =>
    if wanted.all (covered.contains ·) then .ok (covered.filter (wanted.contains ·))
    else .error (.invalidInput "a requested claim is not covered by the inputs")

/-- **The DA root a node publishes**: its blobs', or else, unless none is requested, a child's: the
one requested, or the first child's with one. -/
def publishedDaRoot (children : List (AggregateClaims × AggregateProof)) (blobs : Option BlobMatrix)
    (requested : Option (Option (Vector UInt8 32))) : Except AggregateError (Option (Vector UInt8 32)) :=
  match blobs, requested with
  | some matrix, wanted =>
    let root := some (bytesOfDigest (BlobMatrix.commitment matrix))
    if wanted.any (· ≠ root) then .error (.invalidInput "a node with blobs publishes their root")
    else .ok root
  | none, none => .ok ((children.find? (·.1.daCommitment.isSome)).bind (·.1.daCommitment))
  | none, some none => .ok none
  | none, some (some root) =>
    if children.any (·.1.daCommitment = some root) then .ok (some root)
    else .error (.invalidInput "the requested DA root is not a child's")

/-- The bytecode's polynomial at `point`: the claim the honest prover makes there. -/
def honestClaim (point : List E) : BytecodeClaim :=
  ⟨point, multilinearEval (guestBytecode.map ofK) point⟩

/-- **The point a child's proof leaves on the bytecode**: the verifier's steps up to the bus, which
fix it, run on the proof from the seed of `iv` and the child's public input; `none` if they fail. -/
def freshPoint (iv publicInput : Digest256) (proof : Proof) : Option (List E) :=
  let steps : VerifierProgram (List E) := do
    let (layout, logInverseRate) ← readAnnouncedSizes guestBytecode
    commitStack layout.stackLog logInverseRate layout.stackLanes
    let _ ← readOod layout.stackLog
    let bus ← verifyBusBalance layout
    return bus.bytecodePoint
  (Id.run (Compile.run (m := Id) keccakF1600 steps
    ⟨⟨keccakF1600 (seedInput iv publicInput), [], none⟩, proof, [], {}⟩)).map (·.1)

/-- **A child as the node reads it**: its statement, its claims and the claim it carries (at its
proof's point, the bytecode's value there), and the claim its proof makes. -/
def child (iv : Digest256) (claims : AggregateClaims) (proof : AggregateProof) : Option Child := do
  let statement : NodeStatement := ⟨claims.nodeClaims, honestClaim proof.deferredClaim.bytecodePoint⟩
  let point ← freshPoint iv (statementDigest iv statement) proof.proof
  pure ⟨statement, honestClaim point, proof.proof⟩

/-- **The node an aggregation proves**: the claims it publishes, its statement and its witness, of
the claims of `children` (each with its claims, at most `maxRecursions`), of the raw leanXMSS and
leanSPHINCS signatures (in any order; of several on one claim, the first given is kept, valid or
not), of the raw leanPCS statement's claims `rawLeanPcs` (in order, at most `maxRawLeanPcsClaims`,
none for no raw statement), of the claim hashes `leanPcsMerge` of two statements of the children's
lists to merge (together at most `LeanPcs.maxClaimsPerStatement`), and of the blob matrix `blobs`,
at the rate `2^-logInvRate` (`1` to `4`); the claims it publishes are `output`'s. The children's and
the requested lists must be sorted, and the node within the size budget (`nodeWeight`). The checks
run in this order, the first that fails giving the error. -/
def assemble (children : List (AggregateClaims × AggregateProof))
    (rawXmss : List (LeanXmss.PublicKey × HashSig.Message × LeanXmss.Signature))
    (rawSphincs : List (Sphincs.PublicKey × HashSig.Message × Sphincs.Signature))
    (rawLeanPcs : List OpenedLeanPcsClaim)
    (leanPcsMerge : Option (List LeanPcs.ClaimHash × List LeanPcs.ClaimHash))
    (blobs : Option BlobMatrix) (output : OutputClaims) (logInvRate : Nat) :
    Except AggregateError (AggregateClaims × NodeStatement × NodeWitness) := do
  let requested := match output with
    | .all => none
    | .only claims => some claims
  unless 1 ≤ logInvRate ∧ logInvRate ≤ 4 do throw (.invalidInput "log_inv_rate out of range")
  unless children.length ≤ Guest.Batch.maxRecursions do
    throw (.invalidInput "more than MAX_RECURSIONS children")
  let daRoot ← publishedDaRoot children blobs (requested.map (·.daCommitment))
  unless children.all (·.1.Sorted) do throw .invalidChild
  unless requested.all (·.Sorted) do
    throw (.invalidInput "the requested claim lists are not strictly sorted")
  let rawXmss := sortDedup (fun (pk, message, _) ↦ LeanXmssClaim.key (pk, message)) rawXmss
  let rawSphincs := sortDedup (fun (pk, message, _) ↦ LeanSphincsClaim.key (pk, message)) rawSphincs
  unless rawLeanPcs.length ≤ maxRawLeanPcsClaims do
    throw (.invalidInput "a raw leanPCS statement takes at most 16 claims")
  let merged ← leanPcsMerge.mapM fun (first, second) ↦ do
    let (some a, some b, some merged) := (LeanPcs.statementOfHashes first,
        LeanPcs.statementOfHashes second, LeanPcs.statementOfHashes (first ++ second))
      | throw (.invalidInput
          "a merge takes two leanPCS statements of at most 255 claims together")
    unless [a, b].all fun s ↦ children.any (s ∈ ·.1.leanPcs) do
      throw (.invalidInput "a merged leanPCS statement is not a child's")
    pure merged
  unless nodeWeight children.length ((blobs.map (·.rows.length)).getD 0) rawXmss.length
      rawSphincs.length rawLeanPcs.length merged.toList.length
      (children.map fun (claims, _) ↦
        claims.xmss.length + claims.sphincs.length + claims.leanPcs.length).sum ≤ nodeBudget do
    throw (.invalidInput "the node exceeds the size budget")
  let xmss ← published LeanXmssClaim.key (rawXmss.map fun (pk, message, _) ↦ (pk, message))
    (children.map (·.1.xmss)) (requested.map (·.xmss))
  let sphincs ← published LeanSphincsClaim.key (rawSphincs.map fun (pk, message, _) ↦ (pk, message))
    (children.map (·.1.sphincs)) (requested.map (·.sphincs))
  let leanPcs ← published (·.toList)
    ((LeanPcs.statement (rawLeanPcs.map (·.claim))).toList ++ merged.toList)
    (children.map (·.1.leanPcs)) (requested.map (·.leanPcs))
  if xmss = [] ∧ sphincs = [] ∧ leanPcs = [] ∧ daRoot = none then
    throw (.invalidInput "nothing to publish")
  let iv := deployedIv Guest.guestProgram
  unless children.all fun (_, proof) ↦ proof.deferredClaim.bytecodeValue =
      multilinearEval (guestBytecode.map ofK) proof.deferredClaim.bytecodePoint do
    throw .invalidChild
  unless rawXmss.all (fun (pk, message, σ) ↦ LeanXmss.verify pk message σ) &&
      rawSphincs.all fun (pk, message, σ) ↦ Sphincs.verify pk message σ do
    throw .invalidSignature
  unless rawLeanPcs.all fun opened ↦ LeanPcs.verify opened.claim opened.openingProof do
    throw .invalidOpeningProof
  let some read := children.mapM fun (claims, proof) ↦ child iv claims proof
    | throw .provingFailed
  let (hints, deferredClaim) := if read = [] then (⟨[], 0⟩, honestClaim (List.replicate bytecodeVars 0))
    else Guest.Batch.prove bytecodeVars (guestBytecode.map ofK)
      (read.map fun c ↦ ⟨statementDigest iv c.statement, c.freshClaim, c.statement.deferredClaim⟩)
  let claims : AggregateClaims := ⟨xmss, sphincs, leanPcs, daRoot⟩
  let statement : NodeStatement := ⟨claims.nodeClaims, deferredClaim⟩
  let witness : NodeWitness := {
    children := read
    xmssSignatures := rawXmss.map fun (pk, message, σ) ↦ ((pk, message), σ)
    sphincsSignatures := rawSphincs.map fun (pk, message, σ) ↦ ((pk, message), σ)
    leanPcsClaims := rawLeanPcs
    leanPcsMerge := leanPcsMerge
    daMatrix := blobs.map fun matrix ↦
      let root := BlobMatrix.commitment matrix
      (⟨root, LeanDa.membershipChallenge root⟩, matrix.witness)
    batchingHints := hints }
  return (claims, statement, witness)

/-- **Aggregation**: the node `assemble` gives, proved by the guest's prover at the rate
`2^-logInvRate`; the claims it publishes, and its proof. A raw signature that does not verify fails
in `assemble` (`invalidSignature`), and so does a raw leanPCS opening proof that is not accepted
(`invalidOpeningProof`); a child whose proof does not verify fails there or leaves the guest unable
to prove the node (`provingFailed`), as does a proof-of-work search that finds no nonce below
`Prover.grindTries`. -/
def aggregate (children : List (AggregateClaims × AggregateProof))
    (rawXmss : List (LeanXmss.PublicKey × HashSig.Message × LeanXmss.Signature))
    (rawSphincs : List (Sphincs.PublicKey × HashSig.Message × Sphincs.Signature))
    (rawLeanPcs : List OpenedLeanPcsClaim)
    (leanPcsMerge : Option (List LeanPcs.ClaimHash × List LeanPcs.ClaimHash))
    (blobs : Option BlobMatrix) (output : OutputClaims) (logInvRate : Nat) :
    Except AggregateError (AggregateClaims × AggregateProof) := do
  let (claims, statement, witness) ←
    assemble children rawXmss rawSphincs rawLeanPcs leanPcsMerge blobs output logInvRate
  let some proof := Id.run (Guest.guestProve (m := Id) keccakF1600 Guest.guestProgram statement
      witness logInvRate)
    | throw .provingFailed
  return (claims, ⟨statement.deferredClaim, proof⟩)

end LeanVM.Aggregate

end
