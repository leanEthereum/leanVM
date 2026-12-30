module

public import Spec.Guest.Node

/-!
# leanVM's aggregation API: the claims, the proof and the verifier

What an aggregate proof proves and how it travels: the claims (`AggregateClaims`), the proof
(`AggregateProof`), their bytes, and the verifier a receiver runs (`AggregateProof.verify`). The
proof's statement is a node's (`NodeStatement`, `Guest/Node.lean`): the claims, with the DA root as
its digest, and the claim on the bytecode the node defers, which the receiver checks last. The
aggregation that makes a proof is `Aggregate/Prover.lean`'s: this module imports no honest prover.
-/

@[expose] public section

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

/-- **An aggregate proof**: the claim on the bytecode it defers, and its VM proof. -/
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
claimed value at the claimed point. Only the VM proof's verification is over `π`, its transcript
and its seed's IV. The statement's digest, with the IV inside it, is Keccak-f's. -/
def AggregateProof.verifyWith {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (proof : AggregateProof) (claims : AggregateClaims) : m Bool := do
  if !claims.Sorted then return false
  return (← Protocol.Verifier.verifyWith π guestBytecode
      (statementDigest (deployedIv Guest.guestProgram) (statement claims proof)) proof.proof) &&
    -- `proof.deferredClaim.Holds guestBytecode`, decided
    decide (2 ^ proof.deferredClaim.bytecodePoint.length = guestBytecode.length) &&
    decide (multilinearEval (guestBytecode.map ofK) proof.deferredClaim.bytecodePoint =
      proof.deferredClaim.bytecodeValue)

/-- The aggregate verifier, over Keccak-f. -/
def AggregateProof.verify (proof : AggregateProof) (claims : AggregateClaims) : Bool :=
  Id.run (proof.verifyWith (m := Id) keccakF1600 claims)

end LeanVM.Aggregate

end
