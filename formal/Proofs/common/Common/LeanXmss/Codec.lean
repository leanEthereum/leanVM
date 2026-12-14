module

public import Common.Codec
public import Common.LeanXmss.Fields

/-!
# leanXMSS's byte codecs

The statement's decoders invert its encoders, both ways: a public key's and a signature's fields.
-/

namespace LeanXmss

open HashSig

/-! The byte count the statement states. -/

example : signatureByteCount = 1894 := by decide

/-! ## Public keys -/

/-- The fields' bytes are 36 bytes. -/
public theorem PublicKeyFields.length_toBytes (fields : PublicKeyFields) :
    fields.toBytes.length = 36 := by
  rw [PublicKeyFields.toBytes, List.length_append, length_littleEndianBytes_digest fields.root,
    length_littleEndianBytes 18 fields.parameter]

/-- A public key's bytes are its fields' bytes. -/
public theorem PublicKeyFields.toPublicKey_bytes (fields : PublicKeyFields) :
    fields.toPublicKey.bytes.toList = fields.toBytes :=
  toList_ofFn_getD _ _ fields.length_toBytes

/-- Reading the fields of the fields' public key gives them back. -/
public theorem PublicKeyFields.toPublicKey_fields (fields : PublicKeyFields) :
    fields.toPublicKey.fields = fields := by
  have h := ofLittleEndianBytes_halves fields.root fields.parameter
  simp only [PublicKey.fields, fields.toPublicKey_bytes, PublicKeyFields.toBytes, h.1, h.2]

/-- Writing a public key's fields gives its bytes. -/
public theorem PublicKey.fields_toBytes (publicKey : PublicKey) :
    publicKey.fields.toBytes = publicKey.bytes.toList :=
  littleEndianBytes_halves Vector.length_toList

/-- Writing a public key's fields gives the public key back. -/
public theorem PublicKey.fields_toPublicKey (publicKey : PublicKey) :
    publicKey.fields.toPublicKey = publicKey := by
  obtain ⟨bytes⟩ := publicKey
  exact congrArg PublicKey.mk (Vector.toList_inj.mp
    ((PublicKeyFields.toPublicKey_bytes _).trans (PublicKey.fields_toBytes _)))

/-! ## Signatures -/

/-- The fields' bytes are `signatureByteCount` bytes. -/
public theorem SignatureFields.length_toBytes (fields : SignatureFields) :
    fields.toBytes.length = signatureByteCount := by
  simp only [SignatureFields.toBytes, List.length_append, littleEndianBytes, List.length_ofFn,
    digestsPayload_length]
  simp only [signatureByteCount, HashSig.valueBytes, chainCount, logLifetime]

/-- A signature's bytes are its fields' bytes. -/
public theorem SignatureFields.toSignature_bytes (fields : SignatureFields) :
    fields.toSignature.bytes.toList = fields.toBytes :=
  toList_ofFn_getD _ _ fields.length_toBytes

/-- Reading the fields of the fields' signature gives them back. -/
public theorem SignatureFields.toSignature_fields (fields : SignatureFields) :
    fields.toSignature.fields = fields := by
  have hb := fields.toSignature_bytes
  generalize fields.toSignature = signature at hb ⊢
  obtain ⟨bytes⟩ := signature
  dsimp only at hb
  simp only [Signature.fields, hb]
  obtain ⟨leafIndex, randomizer, chainValues, path⟩ := fields
  have hi := length_littleEndianBytes 4 (BitVec.ofNat 32 leafIndex.val)
  have hr := length_littleEndianBytes_digest randomizer
  have hc := digestsPayload_length chainValues
  simp only [SignatureFields.toBytes, List.append_assoc]
  rw [← List.drop_drop (j := 4) (i := 18), ← List.drop_drop (i := 18 * chainCount),
    ← List.drop_drop (j := 4) (i := 18)]
  simp only [List.take_left' hi, List.drop_left' hi, List.take_left' hr, List.drop_left' hr,
    List.take_left' hc, List.drop_left' hc, ofLittleEndianBytes_littleEndianBytes,
    ofLittleEndianBytes_littleEndianBytes_digest, digestsOfPayload_digestsPayload,
    BitVec.toNat_ofNat, SignatureFields.mk.injEq, and_true]
  exact Fin.ext (Nat.mod_eq_of_lt leafIndex.isLt)

/-- Writing a signature's fields gives its bytes. -/
public theorem Signature.fields_toBytes (signature : Signature) :
    signature.fields.toBytes = signature.bytes.toList := by
  have hlen : signature.bytes.toList.length = signatureByteCount := Vector.length_toList
  simp only [Signature.fields, SignatureFields.toBytes]
  generalize signature.bytes.toList = list at hlen ⊢
  simp only [signatureByteCount, HashSig.valueBytes, chainCount, logLifetime] at hlen
  have hc : chainCount = 72 := rfl
  have hh : logLifetime = 32 := rfl
  have hidx : BitVec.ofNat 32 (ofLittleEndianBytes 4 (list.take 4)).toNat =
      ofLittleEndianBytes 4 (list.take 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (BitVec.isLt _)
  rw [hidx, littleEndianBytes_ofLittleEndianBytes (by rw [List.length_take]; omega),
    littleEndianBytes_ofLittleEndianBytes
      (by simp only [List.length_take, List.length_drop]; omega),
    digestsPayload_digestsOfPayload (by simp only [List.length_take, List.length_drop]; omega),
    digestsPayload_digestsOfPayload (by rw [List.length_drop]; omega)]
  conv => rhs; rw [← List.take_append_drop 4 list, ← List.take_append_drop 18 (list.drop 4),
    ← List.take_append_drop (18 * chainCount) ((list.drop 4).drop 18)]
  simp only [List.drop_drop, List.append_assoc, Nat.reduceAdd]

/-- Writing a signature's fields gives the signature back. -/
public theorem Signature.fields_toSignature (signature : Signature) :
    signature.fields.toSignature = signature := by
  obtain ⟨bytes⟩ := signature
  exact congrArg Signature.mk (Vector.toList_inj.mp
    ((SignatureFields.toSignature_bytes _).trans (Signature.fields_toBytes _)))

/-! ## The verifier on bytes -/

variable {m : Type → Type} [Monad m]
  (π : LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState)

/-- The verifier under the fields' public key is the verifier of the fields. -/
public theorem Verification.verify_toPublicKey (fields : PublicKeyFields) (message : Message)
    (signature : Signature) :
    Verification.verify π fields.toPublicKey message signature =
      Verification.verifyFields π fields message signature.fields := by
  rw [Verification.verify, fields.toPublicKey_fields]

end LeanXmss
