module

public import Common.Codec
public import Statement.LeanSphincs
import Mathlib.Data.List.OfFn

/-!
# leanSPHINCS's byte codecs

The statement's decoders invert its encoders, both ways: a signature's pieces, a public key's and a
signature's fields.
-/

namespace Sphincs

open HashSig (littleEndianBytes ofLittleEndianBytes bigEndianBytes length_littleEndianBytes
  ofLittleEndianBytes_littleEndianBytes littleEndianBytes_ofLittleEndianBytes chunk_flatten_ofFn
  flatten_ofFn_chunk toList_ofFn_getD length_flatten_ofFn length_flatten_ofFn_const
  chunk_flatten_ofFn_const flatten_ofFn_chunk_const Message)

/-! The byte counts the statement states. -/

example : forsTreeOpeningByteCount = 198 := by decide
example : forsOpeningByteCount = 5544 := by decide
example : List.ofFn layerSignatureByteCount = [1444, 1444, 1480] := by decide
example : signatureByteCount = 9930 := by decide

/-! ## Hash values -/

/-- A hash value's little-endian bytes are 18 bytes. -/
public theorem length_littleEndianBytes_digest (digest : Digest) :
    (littleEndianBytes 18 digest).length = 18 :=
  length_littleEndianBytes 18 digest

/-- Decoding a hash value's bytes gives the value back. -/
public theorem ofLittleEndianBytes_littleEndianBytes_digest (digest : Digest) :
    ofLittleEndianBytes 18 (littleEndianBytes 18 digest) = digest :=
  ofLittleEndianBytes_littleEndianBytes 18 digest

private theorem digestsPayload_eq_flatten {n : Nat} (digests : Fin n → Digest) :
    digestsPayload digests = (List.ofFn fun i ↦ littleEndianBytes 18 (digests i)).flatten :=
  congrArg List.flatten List.map_ofFn

/-- The payload of `n` hash values has `18 n` bytes. -/
public theorem digestsPayload_length {n : Nat} (digests : Fin n → Digest) :
    (digestsPayload digests).length = 18 * n := by
  rw [digestsPayload_eq_flatten]
  exact length_flatten_ofFn_const _ fun _ ↦ length_littleEndianBytes_digest _

/-- Decoding the payload of `n` hash values gives the values back. -/
public theorem digestsOfPayload_digestsPayload {n : Nat} (digests : Fin n → Digest) :
    digestsOfPayload n (digestsPayload digests) = digests := by
  funext i
  have h := chunk_flatten_ofFn_const (c := 18) (fun i ↦ littleEndianBytes 18 (digests i))
    (fun _ ↦ length_littleEndianBytes _ _) i
  rw [digestsOfPayload, digestsPayload_eq_flatten, h]
  exact ofLittleEndianBytes_littleEndianBytes 18 _

/-- Encoding the `n` hash values that `18 n` bytes decode to gives the bytes back. -/
public theorem digestsPayload_digestsOfPayload {n : Nat} {bytes : List UInt8}
    (h : bytes.length = 18 * n) : digestsPayload (digestsOfPayload n bytes) = bytes := by
  rw [digestsPayload_eq_flatten]
  conv => rhs; rw [← flatten_ofFn_chunk_const (n := n) 18 bytes h]
  congr 2
  funext i
  apply littleEndianBytes_ofLittleEndianBytes
  have hi := i.isLt
  simp only [List.length_take, List.length_drop, h]
  omega

/-- Decoding each half of two values' bytes gives the values back. -/
private theorem ofLittleEndianBytes_halves (a b : BitVec (8 * 18)) :
    ofLittleEndianBytes 18 ((littleEndianBytes 18 a ++ littleEndianBytes 18 b).take 18) = a ∧
      ofLittleEndianBytes 18 ((littleEndianBytes 18 a ++ littleEndianBytes 18 b).drop 18) = b := by
  have h := length_littleEndianBytes 18 a
  rw [List.take_left' h, List.drop_left' h]
  exact ⟨ofLittleEndianBytes_littleEndianBytes 18 a, ofLittleEndianBytes_littleEndianBytes 18 b⟩

/-- Encoding the values 36 bytes' halves decode to gives the bytes back. -/
private theorem littleEndianBytes_halves {bytes : List UInt8} (h : bytes.length = 36) :
    littleEndianBytes 18 (ofLittleEndianBytes 18 (bytes.take 18)) ++
      littleEndianBytes 18 (ofLittleEndianBytes 18 (bytes.drop 18)) = bytes := by
  rw [littleEndianBytes_ofLittleEndianBytes (by rw [List.length_take]; omega),
    littleEndianBytes_ofLittleEndianBytes (by rw [List.length_drop]; omega),
    List.take_append_drop]

/-- `toByte`'s bytes are the little-endian bytes reversed. -/
private theorem bigEndianBytes_eq_reverse (n : Nat) (value : BitVec (8 * n)) :
    bigEndianBytes n value = (littleEndianBytes n value).reverse := by
  apply List.ext_getElem (by simp [bigEndianBytes, littleEndianBytes])
  intro i h₁ h₂
  simp only [bigEndianBytes, littleEndianBytes, List.getElem_ofFn, List.getElem_reverse,
    List.length_ofFn]

/-- `toByte` gives `n` bytes. -/
private theorem length_bigEndianBytes (n : Nat) (value : BitVec (8 * n)) :
    (bigEndianBytes n value).length = n := by
  simp [bigEndianBytes]

/-- Decoding the big-endian bytes of a bit vector gives the bit vector back. -/
private theorem ofBigEndianBytes_bigEndianBytes (n : Nat) (value : BitVec (8 * n)) :
    ofBigEndianBytes n (bigEndianBytes n value) = value := by
  rw [ofBigEndianBytes, bigEndianBytes_eq_reverse, List.reverse_reverse,
    ofLittleEndianBytes_littleEndianBytes]

/-- Encoding what `n` bytes decode to, big endian, gives the bytes back. -/
private theorem bigEndianBytes_ofBigEndianBytes {n : Nat} {bytes : List UInt8}
    (h : bytes.length = n) :
    bigEndianBytes n (ofBigEndianBytes n bytes) = bytes := by
  rw [ofBigEndianBytes, bigEndianBytes_eq_reverse,
    littleEndianBytes_ofLittleEndianBytes (by simpa using h), List.reverse_reverse]

/-! The two laws at the counter's type, which `rw` and `simp` match syntactically. -/

/-- A counter's big-endian bytes are 4 bytes. -/
private theorem length_bigEndianBytes_counter (counter : EncodingCounter) :
    (bigEndianBytes 4 counter).length = 4 :=
  length_bigEndianBytes 4 counter

/-- Decoding a counter's bytes gives the counter back. -/
private theorem ofBigEndianBytes_bigEndianBytes_counter (counter : EncodingCounter) :
    ofBigEndianBytes 4 (bigEndianBytes 4 counter) = counter :=
  ofBigEndianBytes_bigEndianBytes 4 counter

/-! ## The pieces of a signature -/

/-- A FORS tree's opening has `forsTreeOpeningByteCount` bytes. -/
public theorem ForsTreeOpening.length_toBytes (opening : ForsTreeOpening) :
    opening.toBytes.length = forsTreeOpeningByteCount := by
  simp only [ForsTreeOpening.toBytes, forsTreeOpeningByteCount, List.length_append,
    length_littleEndianBytes_digest, digestsPayload_length]
  omega

/-- Decoding a FORS tree's opening gives it back. -/
public theorem ForsTreeOpening.ofBytes_toBytes (opening : ForsTreeOpening) :
    ForsTreeOpening.ofBytes opening.toBytes = opening := by
  have h := length_littleEndianBytes_digest opening.secret
  simp only [ForsTreeOpening.ofBytes, ForsTreeOpening.toBytes, List.take_left' h,
    List.drop_left' h, ofLittleEndianBytes_littleEndianBytes_digest,
    digestsOfPayload_digestsPayload]

/-- The opening decoded from `forsTreeOpeningByteCount` bytes encodes back to them. -/
public theorem ForsTreeOpening.toBytes_ofBytes {bytes : List UInt8}
    (h : bytes.length = forsTreeOpeningByteCount) :
    (ForsTreeOpening.ofBytes bytes).toBytes = bytes := by
  simp only [forsTreeOpeningByteCount] at h
  simp only [ForsTreeOpening.toBytes, ForsTreeOpening.ofBytes]
  rw [littleEndianBytes_ofLittleEndianBytes (by rw [List.length_take]; omega),
    digestsPayload_digestsOfPayload (by rw [List.length_drop]; omega), List.take_append_drop]

/-- Layer `l`'s signature has `layerSignatureByteCount l` bytes. -/
public theorem LayerSignature.length_toBytes {layer : Layer} (signature : LayerSignature layer) :
    signature.toBytes.length = layerSignatureByteCount layer := by
  simp only [LayerSignature.toBytes, layerSignatureByteCount, List.length_append,
    length_bigEndianBytes_counter, digestsPayload_length]
  omega

/-- Decoding a layer's signature gives it back. -/
public theorem LayerSignature.ofBytes_toBytes {layer : Layer} (signature : LayerSignature layer) :
    LayerSignature.ofBytes layer signature.toBytes = signature := by
  have hc := length_bigEndianBytes_counter signature.counter
  have hv := digestsPayload_length signature.chainValues
  simp only [LayerSignature.ofBytes, LayerSignature.toBytes, List.append_assoc,
    List.take_left' hc, List.drop_left' hc, ← List.drop_drop, List.take_left' hv,
    List.drop_left' hv, ofBigEndianBytes_bigEndianBytes_counter, digestsOfPayload_digestsPayload]

/-- The layer signature decoded from `layerSignatureByteCount l` bytes encodes back to them. -/
public theorem LayerSignature.toBytes_ofBytes {layer : Layer} {bytes : List UInt8}
    (h : bytes.length = layerSignatureByteCount layer) :
    (LayerSignature.ofBytes layer bytes).toBytes = bytes := by
  simp only [layerSignatureByteCount] at h
  simp only [LayerSignature.toBytes, LayerSignature.ofBytes]
  rw [bigEndianBytes_ofBigEndianBytes (by rw [List.length_take]; omega),
    digestsPayload_digestsOfPayload (by simp only [List.length_take, List.length_drop]; omega),
    digestsPayload_digestsOfPayload (by simp only [List.length_drop]; omega), List.append_assoc,
    ← List.drop_drop, List.take_append_drop, List.take_append_drop]

/-! ## Public keys -/

/-- The fields' bytes are 36 bytes. -/
public theorem PublicKeyFields.length_toBytes (fields : PublicKeyFields) :
    fields.toBytes.length = 36 := by
  rw [PublicKeyFields.toBytes, List.length_append, length_littleEndianBytes 18 fields.publicSeed,
    length_littleEndianBytes_digest fields.root]

/-- A public key's bytes are its fields' bytes. -/
public theorem PublicKeyFields.toPublicKey_bytes (fields : PublicKeyFields) :
    fields.toPublicKey.bytes.toList = fields.toBytes :=
  toList_ofFn_getD _ _ fields.length_toBytes

/-- Reading the fields of the fields' public key gives them back. -/
public theorem PublicKeyFields.toPublicKey_fields (fields : PublicKeyFields) :
    fields.toPublicKey.fields = fields := by
  have h := ofLittleEndianBytes_halves fields.publicSeed fields.root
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

private theorem length_fors_flatten (fields : SignatureFields) :
    (List.ofFn fun tree ↦ (fields.forsOpening tree).toBytes).flatten.length =
      forsOpeningByteCount := by
  rw [length_flatten_ofFn_const _ (fun _ ↦ ForsTreeOpening.length_toBytes _),
    forsOpeningByteCount, Nat.mul_comm]

/-- The fields' bytes are `signatureByteCount` bytes. -/
public theorem SignatureFields.length_toBytes (fields : SignatureFields) :
    fields.toBytes.length = signatureByteCount := by
  rw [SignatureFields.toBytes, List.length_append, List.length_append, length_fors_flatten,
    length_flatten_ofFn _ _ fun _ ↦ LayerSignature.length_toBytes _,
    length_littleEndianBytes_digest, signatureByteCount]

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
  obtain ⟨randomizer, fors, layers⟩ := fields
  have hr := length_littleEndianBytes_digest randomizer
  have hf := length_fors_flatten ⟨randomizer, fors, layers⟩
  simp only [SignatureFields.toBytes, List.append_assoc] at hf ⊢
  rw [List.take_left' hr, List.drop_left' hr, List.take_left' hf, ← List.drop_drop,
    List.drop_left' hr, List.drop_left' hf, ofLittleEndianBytes_littleEndianBytes_digest]
  congr 1
  · funext tree
    rw [chunk_flatten_ofFn_const _ (fun _ ↦ ForsTreeOpening.length_toBytes _),
      ForsTreeOpening.ofBytes_toBytes]
  · funext layer
    rw [layerSignatureOffset, chunk_flatten_ofFn (fun layer ↦ (layers layer).toBytes)
      layerSignatureByteCount (fun _ ↦ LayerSignature.length_toBytes _),
      LayerSignature.ofBytes_toBytes]

/-- Writing a signature's fields gives its bytes. -/
public theorem Signature.fields_toBytes (signature : Signature) :
    signature.fields.toBytes = signature.bytes.toList := by
  have hlen : signature.bytes.toList.length = signatureByteCount := Vector.length_toList
  simp only [Signature.fields, SignatureFields.toBytes]
  generalize signature.bytes.toList = list at hlen ⊢
  simp only [signatureByteCount] at hlen
  have hfors : ((list.drop 18).take forsOpeningByteCount).length =
      forsTreeOpeningByteCount * forsTreeCount := by
    have hlen' : ((list.drop 18).take forsOpeningByteCount).length = forsOpeningByteCount := by
      rw [List.length_take, List.length_drop]
      omega
    rw [hlen', forsOpeningByteCount, Nat.mul_comm]
  have hlayers : (list.drop (18 + forsOpeningByteCount)).length =
      (List.ofFn layerSignatureByteCount).sum := by
    rw [List.length_drop]
    omega
  rw [littleEndianBytes_ofLittleEndianBytes (by rw [List.length_take]; omega)]
  have ef : (List.ofFn fun tree : ForsTreeIndex ↦ (ForsTreeOpening.ofBytes
      ((((list.drop 18).take forsOpeningByteCount).drop
        (forsTreeOpeningByteCount * tree.val)).take forsTreeOpeningByteCount)).toBytes).flatten =
      (list.drop 18).take forsOpeningByteCount := by
    conv => rhs; rw [← flatten_ofFn_chunk_const forsTreeOpeningByteCount _ hfors]
    congr 1
    apply List.ofFn_inj.mpr
    funext tree
    apply ForsTreeOpening.toBytes_ofBytes
    have := tree.isLt
    rw [List.length_take, List.length_drop, hfors]
    simp only [forsTreeOpeningByteCount, forsTreeHeight, forsTreeCount] at this ⊢
    omega
  have el : (List.ofFn fun layer : Layer ↦ (LayerSignature.ofBytes layer
      (((list.drop (18 + forsOpeningByteCount)).drop (layerSignatureOffset layer)).take
        (layerSignatureByteCount layer))).toBytes).flatten =
      list.drop (18 + forsOpeningByteCount) := by
    conv => rhs; rw [← flatten_ofFn_chunk layerSignatureByteCount _ hlayers]
    congr 1
    apply List.ofFn_inj.mpr
    funext layer
    apply LayerSignature.toBytes_ofBytes
    rw [List.length_take, List.length_drop, hlayers, layerSignatureOffset]
    revert layer
    decide
  rw [ef, el, ← List.drop_drop, List.append_assoc, List.take_append_drop,
    List.take_append_drop]

/-- Writing a signature's fields gives the signature back. -/
public theorem Signature.fields_toSignature (signature : Signature) :
    signature.fields.toSignature = signature := by
  obtain ⟨bytes⟩ := signature
  exact congrArg Signature.mk (Vector.toList_inj.mp
    ((SignatureFields.toSignature_bytes _).trans (Signature.fields_toBytes _)))

/-! ## The verifier on bytes -/

/-- The verifier under the fields' public key is the verifier of the fields. -/
public theorem Verification.verify_toPublicKey {m : Type → Type} [Monad m]
    (π : LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) (fields : PublicKeyFields)
    (message : Message) (signature : Signature) :
    Verification.verify π fields.toPublicKey message signature =
      Verification.verifyFields π fields message signature.fields := by
  rw [Verification.verify, fields.toPublicKey_fields]

end Sphincs
