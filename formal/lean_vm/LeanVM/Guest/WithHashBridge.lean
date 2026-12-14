/-
  LeanVM.Guest.WithHashBridge

  The guest's deployed definitions, over Keccak-f[1600] in the statement, are the proofs' forms with
  the deployed Keccak-256 and Keccak-f[1600] (`LeanVM.Guest.WithHash`).
-/

module

import LeanVM.Protocol.WithHashBridge
public import LeanVM.Guest.WithHash
import LeanDa.WithHashBridge
import LeanDa.Commitment
import LeanXmss.Codec
public import Common.WithHash
public import LeanDa.WithHash
public import LeanVM.Facts.MerkleLeaf

/-!
# The guest's deployed definitions are the forms with a hash

The statement's guest specification computes over Keccak-f[1600], Keccak-256 the sponge over it;
the proofs' forms take Keccak-256 as a function of its own. With Keccak-f[1600] in `Id` the sponge
is the deployed Keccak-256 (`keccak256With_keccakF1600`), so:

* the batching's run and the openings' climb (`climbTo_eq_withHash`);
* LeanDA's commitment (`commitCells_keccakF1600`);
* leanXMSS's verification (`xmssVerify_eq_withHash`): the scheme reads a digest as the
  little-endian number of its 32 bytes, the guest's reading (`keccakHash_keccakF1600`); the
  statement's leanSPHINCS is written over the permutation alone.
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- Keccak-256 over Keccak-f[1600], read as the schemes' hash output, is `keccakBits`. -/
theorem keccakHash_keccakF1600 :
    HashSig.OverPermutation.keccakHash (m := Id) keccakF1600 = Node.keccakBits := by
  funext input
  rw [HashSig.OverPermutation.keccakHash, keccak256With_keccakF1600]
  rfl

-- The codeword's decoding stays folded: unfolded, the unifier decides the digits' sum.
attribute [local irreducible] LeanXmss.Codeword.decode in
/-- The statement's leanXMSS verification over `π` is the hash-query one with the hash Keccak-256
over `π`. -/
theorem xmss_verify_eq_verifyWithHash {m : Type → Type} [Monad m]
    (π : KeccakState → m KeccakState) (pk : LeanXmss.PublicKeyFields) (index : LeanXmss.LeafIndex)
    (message : HashSig.Message) (σ : LeanXmss.SignatureFields) :
    LeanXmss.Verification.verifyFields π pk index message σ =
      @LeanXmss.Verification.verifyWithHash m _ ⟨HashSig.OverPermutation.keccakHash π⟩ pk index message
          σ := rfl

namespace Node

/-- leanXMSS verification over Keccak-f[1600] is the hash-query verification with `keccakBits`. -/
theorem xmssVerify_eq_withHash (pk : LeanXmss.PublicKeyFields) (index : LeanXmss.LeafIndex)
    (message : HashSig.Message) (σ : LeanXmss.SignatureFields) :
    LeanXmss.verifyWithKeccak pk.toPublicKey index message σ.toSignature =
      Id.run (@LeanXmss.Verification.verifyWithHash Id _ ⟨keccakBits⟩ pk index message σ) := by
  rw [LeanXmss.verifyWithKeccak, LeanXmss.Verification.verify,
    LeanXmss.PublicKeyFields.toPublicKey_fields, LeanXmss.SignatureFields.toSignature_fields,
    xmss_verify_eq_verifyWithHash, keccakHash_keccakF1600]

end Node

namespace Da

/-- LeanDA's hash over Keccak-f[1600] is Keccak-256 as LeanDA's hash. -/
theorem hashOver_keccakF1600 : LeanDa.hashOver keccakF1600 = keccak256Bytes := rfl

/-- The statement's commitment to the matrix of codewords `rows`, as bytes, is the crate's, computed
level by level (`LeanDa.commitCodewords_eq_commitCells`). -/
theorem commitCells_keccakF1600 (rows : List (List LeanDa.Symbol))
    (hrows : ∀ row ∈ rows, row.length = 2 ^ LeanDa.logM) (hle : rows.length ≤ LeanDa.maxRows) :
    (LeanDa.commitCells keccakF1600 (LeanDa.cellsOfRows rows)).toBytes =
      LeanDa.commitCodewordsWithHash keccak256Bytes rows := by
  rw [LeanDa.commitCells_eq_withHash, hashOver_keccakF1600,
    LeanDa.commitCodewords_eq_commitCells _ rows hrows hle]

end Da

namespace Guest

theorem Limits.climbTo_eq_withHash (node : Digest256) (q : ℕ) (path : List Digest256) :
    Limits.climbTo node q path = Id.run (climbWithHash (m := Id) keccak256 node q path) := by
  rw [Limits.climbTo, climb_eq_withHash, keccak256With_keccakF1600]

end Guest

end LeanVM

end
