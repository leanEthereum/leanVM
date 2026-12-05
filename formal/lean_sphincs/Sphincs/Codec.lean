module

public import Common.Codec
public import Statement.LeanSphincsScheme

/-!
# leanSPHINCS's byte codecs

The decoders of `Statement/LeanSphincsScheme.lean` invert the encoders:

* decoding an encoded public key or signature gives it back;
* a decoder that succeeds was given the encoding of what it returns;
* a decoder fails exactly on an input of another length.
-/

namespace Sphincs

open HashSig

/-- `toByte`'s bytes are the little-endian bytes reversed. -/
public theorem bigEndianBytes_eq_reverse (n : Nat) (value : BitVec (8 * n)) :
    bigEndianBytes n value = (littleEndianBytes n value).reverse := by
  apply List.ext_getElem (by simp [bigEndianBytes, littleEndianBytes])
  intro i h₁ h₂
  simp only [bigEndianBytes, littleEndianBytes, List.getElem_ofFn, List.getElem_reverse,
    List.length_ofFn]

/-- `toByte` gives `n` bytes. -/
public theorem length_bigEndianBytes (n : Nat) (value : BitVec (8 * n)) :
    (bigEndianBytes n value).length = n := by
  simp [bigEndianBytes]

/-- Decoding the big-endian bytes of a bit vector gives the bit vector back. -/
public theorem ofBigEndianBytes_bigEndianBytes (n : Nat) (value : BitVec (8 * n)) :
    ofBigEndianBytes n (bigEndianBytes n value) = value := by
  rw [ofBigEndianBytes, bigEndianBytes_eq_reverse, List.reverse_reverse,
    ofLittleEndianBytes_littleEndianBytes]

/-- Encoding the bit vector that `n` bytes decode to, big endian, gives the bytes back. -/
public theorem bigEndianBytes_ofBigEndianBytes {n : Nat} {bytes : List UInt8}
    (h : bytes.length = n) :
    bigEndianBytes n (ofBigEndianBytes n bytes) = bytes := by
  rw [ofBigEndianBytes, bigEndianBytes_eq_reverse,
    littleEndianBytes_ofLittleEndianBytes (by simpa using h), List.reverse_reverse]

/-! The two laws at the counter's type, which `rw` and `simp` match syntactically. -/

public theorem length_bigEndianBytes_counter (counter : EncodingCounter) :
    (bigEndianBytes 4 counter).length = 4 :=
  length_bigEndianBytes 4 counter

public theorem ofBigEndianBytes_bigEndianBytes_counter (counter : EncodingCounter) :
    ofBigEndianBytes 4 (bigEndianBytes 4 counter) = counter :=
  ofBigEndianBytes_bigEndianBytes 4 counter

/-! ## Public keys -/

public theorem publicKey_ofBytes_toBytes (publicKey : PublicKey) :
    PublicKey.ofBytes publicKey.toBytes = some publicKey := by
  have h := length_littleEndianBytes 16 publicKey.publicSeed
  simp only [PublicKey.ofBytes, PublicKey.toBytes, List.length_append, h,
    length_littleEndianBytes_digest, List.take_left' h, List.drop_left' h,
    ofLittleEndianBytes_littleEndianBytes_digest, ofLittleEndianBytes_littleEndianBytes,
    Nat.reduceAdd, ↓reduceIte]

/-- A public key decoded from bytes encodes back to them. -/
public theorem publicKey_toBytes_of_ofBytes {bytes : List UInt8} {publicKey : PublicKey}
    (h : PublicKey.ofBytes bytes = some publicKey) : publicKey.toBytes = bytes := by
  unfold PublicKey.ofBytes at h
  split at h
  · next hlen =>
    cases h
    rw [PublicKey.toBytes, littleEndianBytes_ofLittleEndianBytes (by simp; omega),
      littleEndianBytes_ofLittleEndianBytes (by simp; omega), List.take_append_drop]
  · cases h

/-! ## The pieces of a signature -/

public theorem length_forsTreeOpening_toBytes (opening : ForsTreeOpening) :
    opening.toBytes.length = forsTreeOpeningByteCount := by
  simp only [ForsTreeOpening.toBytes, forsTreeOpeningByteCount, List.length_append,
    length_littleEndianBytes_digest, length_digestsPayload]
  omega

/-- Decoding a FORS tree's opening gives it back. -/
public theorem forsTreeOpening_ofBytes_toBytes (opening : ForsTreeOpening) :
    ForsTreeOpening.ofBytes opening.toBytes = opening := by
  have h := length_littleEndianBytes_digest opening.secret
  simp only [ForsTreeOpening.ofBytes, ForsTreeOpening.toBytes, List.take_left' h,
    List.drop_left' h, ofLittleEndianBytes_littleEndianBytes_digest,
    digestsOfPayload_digestsPayload]

/-- The opening decoded from `forsTreeOpeningByteCount` bytes encodes back to them. -/
public theorem forsTreeOpening_toBytes_ofBytes {bytes : List UInt8}
    (h : bytes.length = forsTreeOpeningByteCount) :
    (ForsTreeOpening.ofBytes bytes).toBytes = bytes := by
  simp only [forsTreeOpeningByteCount, forsTreeHeight] at h
  simp only [ForsTreeOpening.toBytes, ForsTreeOpening.ofBytes]
  rw [littleEndianBytes_ofLittleEndianBytes (by simp; omega),
    digestsPayload_digestsOfPayload (by simp [forsTreeHeight]; omega), List.take_append_drop]

/-- Layer `l`'s signature has `layerSignatureByteCount l` bytes. -/
public theorem length_layerSignature_toBytes {layer : Layer}
    (signature : LayerSignature layer) :
    signature.toBytes.length = layerSignatureByteCount layer := by
  simp only [LayerSignature.toBytes, layerSignatureByteCount, List.length_append,
    length_bigEndianBytes_counter, length_digestsPayload]
  omega

/-- Decoding a layer's signature gives it back. -/
public theorem layerSignature_ofBytes_toBytes {layer : Layer}
    (signature : LayerSignature layer) :
    LayerSignature.ofBytes layer signature.toBytes = signature := by
  have hc := length_bigEndianBytes_counter signature.counter
  have hv : (digestsPayload signature.chainValues).length = 16 * chainCount :=
    length_digestsPayload _
  simp only [LayerSignature.ofBytes, LayerSignature.toBytes, List.append_assoc,
    List.take_left' hc, List.drop_left' hc, ← List.drop_drop, List.take_left' hv,
    List.drop_left' hv, ofBigEndianBytes_bigEndianBytes_counter, digestsOfPayload_digestsPayload]

/-- The layer signature decoded from `layerSignatureByteCount l` bytes encodes back to them. -/
public theorem layerSignature_toBytes_ofBytes {layer : Layer} {bytes : List UInt8}
    (h : bytes.length = layerSignatureByteCount layer) :
    (LayerSignature.ofBytes layer bytes).toBytes = bytes := by
  simp only [layerSignatureByteCount] at h
  simp only [LayerSignature.toBytes, LayerSignature.ofBytes]
  rw [bigEndianBytes_ofBigEndianBytes (by simp; omega),
    digestsPayload_digestsOfPayload (by simp; omega),
    digestsPayload_digestsOfPayload (by simp; omega), List.append_assoc,
    ← List.drop_drop, List.take_append_drop, List.take_append_drop]

/-! ## Signatures -/

private theorem length_fors_flatten (signature : Signature) :
    (List.ofFn fun tree ↦ (signature.forsOpening tree).toBytes).flatten.length =
      forsOpeningByteCount := by
  rw [length_flatten_ofFn_const _ (fun _ ↦ length_forsTreeOpening_toBytes _), forsOpeningByteCount,
    Nat.mul_comm]

private theorem length_layers_flatten (signature : Signature) :
    (List.ofFn fun layer ↦ (signature.layers layer).toBytes).flatten.length =
      (List.ofFn layerSignatureByteCount).sum :=
  length_flatten_ofFn _ _ fun _ ↦ length_layerSignature_toBytes _

/-- A signature's bytes number `signatureByteCount`. -/
public theorem length_signature_toBytes (signature : Signature) :
    signature.toBytes.length = signatureByteCount := by
  rw [Signature.toBytes, List.length_append, List.length_append,
    length_littleEndianBytes_digest, length_fors_flatten, length_layers_flatten,
    signatureByteCount]

/-- Decoding a signature's bytes gives the signature back. -/
public theorem signature_ofBytes_toBytes (signature : Signature) :
    Signature.ofBytes signature.toBytes = some signature := by
  obtain ⟨randomizer, fors, layers⟩ := signature
  have hr := length_littleEndianBytes_digest randomizer
  have hf := length_fors_flatten ⟨randomizer, fors, layers⟩
  unfold Signature.ofBytes
  simp only [length_signature_toBytes, ↓reduceIte]
  simp only [Signature.toBytes, List.append_assoc] at hf ⊢
  rw [List.take_left' hr, List.drop_left' hr, List.take_left' hf, ← List.drop_drop,
    List.drop_left' hr, List.drop_left' hf, ofLittleEndianBytes_littleEndianBytes_digest]
  congr
  · funext tree
    rw [chunk_flatten_ofFn_const _ (fun _ ↦ length_forsTreeOpening_toBytes _),
      forsTreeOpening_ofBytes_toBytes]
  · funext layer
    rw [layerSignatureOffset, chunk_flatten_ofFn (fun layer ↦ (layers layer).toBytes)
      layerSignatureByteCount (fun _ ↦ length_layerSignature_toBytes _),
      layerSignature_ofBytes_toBytes]

/-- A signature decoded from bytes encodes back to them. -/
public theorem signature_toBytes_of_ofBytes {bytes : List UInt8} {signature : Signature}
    (h : Signature.ofBytes bytes = some signature) : signature.toBytes = bytes := by
  unfold Signature.ofBytes at h
  split at h
  · next hlen =>
    cases h
    simp only [signatureByteCount] at hlen
    simp only [Signature.toBytes]
    have hfors : ((bytes.drop 16).take forsOpeningByteCount).length =
        forsTreeOpeningByteCount * forsTreeCount := by
      have hlen' : ((bytes.drop 16).take forsOpeningByteCount).length = forsOpeningByteCount := by
        rw [List.length_take, List.length_drop]
        omega
      rw [hlen', forsOpeningByteCount, Nat.mul_comm]
    have hlayers : (bytes.drop (16 + forsOpeningByteCount)).length =
        (List.ofFn layerSignatureByteCount).sum := by
      simp; omega
    rw [littleEndianBytes_ofLittleEndianBytes (by simp; omega)]
    have ef : (List.ofFn fun tree : ForsTreeIndex ↦ (ForsTreeOpening.ofBytes
        ((((bytes.drop 16).take forsOpeningByteCount).drop
          (forsTreeOpeningByteCount * tree.val)).take forsTreeOpeningByteCount)).toBytes).flatten =
        (bytes.drop 16).take forsOpeningByteCount := by
      conv => rhs; rw [← flatten_ofFn_chunk_const forsTreeOpeningByteCount _ hfors]
      congr 1
      apply List.ofFn_inj.mpr
      funext tree
      apply forsTreeOpening_toBytes_ofBytes
      have := tree.isLt
      rw [List.length_take, List.length_drop, hfors]
      simp only [forsTreeOpeningByteCount, forsTreeHeight, forsTreeCount] at this ⊢
      omega
    have el : (List.ofFn fun layer : Layer ↦ (LayerSignature.ofBytes layer
        (((bytes.drop (16 + forsOpeningByteCount)).drop (layerSignatureOffset layer)).take
          (layerSignatureByteCount layer))).toBytes).flatten =
        bytes.drop (16 + forsOpeningByteCount) := by
      conv => rhs; rw [← flatten_ofFn_chunk layerSignatureByteCount _ hlayers]
      congr 1
      apply List.ofFn_inj.mpr
      funext layer
      apply layerSignature_toBytes_ofBytes
      rw [List.length_take, List.length_drop, hlayers, layerSignatureOffset]
      revert layer
      decide
    rw [ef, el, ← List.drop_drop, List.append_assoc, List.take_append_drop,
      List.take_append_drop]
  · cases h

/-- A public key decodes from exactly 32 bytes. -/
public theorem publicKey_ofBytes_eq_none_iff {bytes : List UInt8} :
    PublicKey.ofBytes bytes = none ↔ bytes.length ≠ 32 := by
  unfold PublicKey.ofBytes
  split <;> simp_all

/-- A signature decodes from exactly `signatureByteCount` bytes. -/
public theorem signature_ofBytes_eq_none_iff {bytes : List UInt8} :
    Signature.ofBytes bytes = none ↔ bytes.length ≠ signatureByteCount := by
  unfold Signature.ofBytes
  split <;> simp_all

end Sphincs
