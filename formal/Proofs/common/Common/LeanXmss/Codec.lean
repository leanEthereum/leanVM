module

public import Common.Codec
public import Common.LeanXmss.Fields
public meta import Spec.Schemes.LeanXmss

/-!
# leanXMSS's byte codecs

The statement's decoders invert its encoders, both ways: a public key's and a signature's fields.
-/

namespace LeanXmss

open HashSig

/-! The byte count the statement states. -/

example : signatureByteCount = 2264 := by native_decide

/-! ## Public keys -/

/-- The fields' bytes are 40 bytes. -/
public theorem PublicKeyFields.length_toBytes (fields : PublicKeyFields) :
    fields.toBytes.length = 40 := by
  rw [PublicKeyFields.toBytes, List.length_append, length_littleEndianBytes 20 fields.parameter,
    length_littleEndianBytes_digest fields.root]

/-- A public key's bytes are its fields' bytes. -/
public theorem PublicKeyFields.toPublicKey_bytes (fields : PublicKeyFields) :
    fields.toPublicKey.bytes.toList = fields.toBytes :=
  toList_ofFn_getD _ _ fields.length_toBytes

/-- Reading the fields of the fields' public key gives them back. -/
public theorem PublicKeyFields.toPublicKey_fields (fields : PublicKeyFields) :
    fields.toPublicKey.fields = fields := by
  have h := ofLittleEndianBytes_halves fields.parameter fields.root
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
  simp only [SignatureFields.toBytes, List.length_append, List.length_reverse, littleEndianBytes, List.length_ofFn,
    digestsPayload_length, signatureByteCount, valueBytes]
  omega

/-- A signature's bytes are its fields' bytes. -/
public theorem SignatureFields.toSignature_bytes (fields : SignatureFields) :
    fields.toSignature.bytes.toList = fields.toBytes :=
  toList_ofFn_getD _ _ fields.length_toBytes

/-- The leaf index's 4 bytes read back as the leaf index. -/
private theorem leafIndex_toNat (leafIndex : LeafIndex) :
    (BitVec.ofNat (8 * 4) leafIndex.val).toNat = leafIndex.val := by
  have h := leafIndex.isLt
  simp only [lifetime, logLifetime] at h
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- Reading the fields of the fields' signature gives them back. -/
public theorem SignatureFields.toSignature_fields (fields : SignatureFields) :
    fields.toSignature.fields = fields := by
  have hb := fields.toSignature_bytes
  generalize fields.toSignature = signature at hb ⊢
  obtain ⟨bytes⟩ := signature
  dsimp only at hb
  simp only [Signature.fields, hb]
  obtain ⟨leafIndex, randomizer, chainValues, path⟩ := fields
  have hi : (littleEndianBytes 4 (BitVec.ofNat (8 * 4) leafIndex.val)).reverse.length = 4 := by
    rw [List.length_reverse, length_littleEndianBytes]
  have hr := length_littleEndianBytes_digest randomizer
  have hc := digestsPayload_length chainValues
  simp only [SignatureFields.toBytes, List.append_assoc]
  rw [← List.drop_drop (j := 20) (i := 20 * chainCount)]
  simp only [List.take_left' hi, List.drop_left' hi, List.take_left' hr, List.drop_left' hr,
    List.take_left' hc, List.drop_left' hc, List.reverse_reverse, ofLittleEndianBytes_littleEndianBytes,
    ofLittleEndianBytes_littleEndianBytes_digest, digestsOfPayload_digestsPayload, leafIndex_toNat]

/-- Writing a signature's fields gives its bytes. -/
public theorem Signature.fields_toBytes (signature : Signature) :
    signature.fields.toBytes = signature.bytes.toList := by
  have hlen : signature.bytes.toList.length = signatureByteCount := Vector.length_toList
  simp only [Signature.fields, SignatureFields.toBytes]
  generalize signature.bytes.toList = list at hlen ⊢
  simp only [signatureByteCount, valueBytes] at hlen
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq,
    littleEndianBytes_ofLittleEndianBytes (by rw [List.length_reverse, List.length_take]; omega),
    List.reverse_reverse,
    littleEndianBytes_ofLittleEndianBytes (by rw [List.length_take, List.length_drop]; omega),
    digestsPayload_digestsOfPayload (by simp only [List.length_take, List.length_drop]; omega),
    digestsPayload_digestsOfPayload (by rw [List.length_drop, List.length_drop]; omega)]
  conv => rhs; rw [← List.take_append_drop 4 list,
    ← List.take_append_drop 20 (list.drop 4),
    ← List.take_append_drop (20 * chainCount) ((list.drop 4).drop 20)]
  simp only [List.drop_drop, List.append_assoc, Nat.add_assoc]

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
public theorem Fields.verify_toPublicKey (fields : PublicKeyFields) (message : Message)
    (signature : Signature) :
    Fields.verify π fields.toPublicKey message signature =
      Fields.verifyFields π fields message signature.fields := by
  rw [Fields.verify, fields.toPublicKey_fields]

end LeanXmss
