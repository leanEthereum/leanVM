module

public import Statement.LeanXmss
public import Statement.LeanSphincs
public import Statement.LeanDa

/-!
# A leaf circuit's statement

A leaf circuit's public input is its statement's digest: Keccak-256 of the statement seed (the
Keccak-256 of `"leanCircuit statement v1"`), the leanXMSS claim list's digest, the leanSPHINCS
claim list's digest and a DA part of four words. A claim list's digest is Keccak-256 of its claims'
bytes, a claim the public key's bytes then the message's 32, as leanVM's node statement encodes
them (`LeanVM.Node.claimListDigest`).
-/

@[expose] public section

namespace LeanCircuitFormal

open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash (keccak256 digestBytes wordBytes)

/-- **A Keccak-256 collision**: two different inputs with one digest. -/
def Collides (input input' : List UInt8) : Prop := input ≠ input' ∧ keccak256 input = keccak256 input'

/-- The statement's domain separator: Keccak-256 of `"leanCircuit statement v1"`. -/
def statementSeed : Digest256 := keccak256 "leanCircuit statement v1".toUTF8.toList

/-- A leanXMSS claim's bytes: the public key's (root, then parameter), then the message's. -/
def xmssClaimBytes (claim : HashSig.PublicKey × HashSig.Message) : List UInt8 :=
  claim.1.toBytes ++ HashSig.littleEndianBytes 32 claim.2

/-- The bytes a leanXMSS claim list's digest hashes. -/
def xmssClaimListPreimage (claims : List (HashSig.PublicKey × HashSig.Message)) : List UInt8 :=
  claims.flatMap xmssClaimBytes

/-- The bytes a statement's digest hashes. -/
def statementPreimage (xmss sphincs : Digest256) (da : Vector UInt64 4) : List UInt8 :=
  digestBytes statementSeed ++ digestBytes xmss ++ digestBytes sphincs ++ da.toList.flatMap wordBytes

/-- **The statement of a leanXMSS leaf**: its claims, no leanSPHINCS claim, a zero DA part. -/
def xmssStatementPreimage (claims : List (HashSig.PublicKey × HashSig.Message)) : List UInt8 :=
  statementPreimage (keccak256 (xmssClaimListPreimage claims)) (keccak256 []) (Vector.replicate 4 0)

/-- **The digest of a leanXMSS leaf's statement**, its public input. -/
def xmssStatementDigest (claims : List (HashSig.PublicKey × HashSig.Message)) : Digest256 :=
  keccak256 (xmssStatementPreimage claims)

/-- The bytes a DA claim's digest hashes: commitment, membership challenge `z`, two zero words. -/
def daClaimPreimage (commitment : Digest256) (z : LeanVM.Parameters.E) : List UInt8 :=
  digestBytes commitment ++ LeanVM.Parameters.E.toBytes z ++ List.replicate 16 0

/-- **A DA claim's digest**: Keccak-256 of its commitment and membership challenge. -/
def daClaimDigest (commitment : Digest256) (z : LeanVM.Parameters.E) : Digest256 :=
  keccak256 (daClaimPreimage commitment z)

/-- **The statement of a LeanDA leaf**: no signature claims, its DA claim digest. -/
def daStatementPreimage (commitment : Digest256) (z : LeanVM.Parameters.E) : List UInt8 :=
  statementPreimage (keccak256 []) (keccak256 []) (daClaimDigest commitment z)

/-- **The digest of a LeanDA leaf's statement**, its public input. -/
def daStatementDigest (commitment : Digest256) (z : LeanVM.Parameters.E) : Digest256 :=
  keccak256 (daStatementPreimage commitment z)

/-- A leanSPHINCS claim's bytes: the public key's (seed, then root), then the message's. -/
def sphincsClaimBytes (claim : Sphincs.PublicKey × HashSig.Message) : List UInt8 :=
  claim.1.toBytes ++ HashSig.littleEndianBytes 32 claim.2

/-- The bytes a leanSPHINCS claim list's digest hashes. -/
def sphincsClaimListPreimage (claims : List (Sphincs.PublicKey × HashSig.Message)) : List UInt8 :=
  claims.flatMap sphincsClaimBytes

/-- **The statement of a leanSPHINCS leaf**: no leanXMSS claim, its leanSPHINCS claims, a zero DA
part. -/
def sphincsStatementPreimage (claims : List (Sphincs.PublicKey × HashSig.Message)) : List UInt8 :=
  statementPreimage (keccak256 []) (keccak256 (sphincsClaimListPreimage claims)) (Vector.replicate 4 0)

/-- **The digest of a leanSPHINCS leaf's statement**, its public input. -/
def sphincsStatementDigest (claims : List (Sphincs.PublicKey × HashSig.Message)) : Digest256 :=
  keccak256 (sphincsStatementPreimage claims)

end LeanCircuitFormal

end
