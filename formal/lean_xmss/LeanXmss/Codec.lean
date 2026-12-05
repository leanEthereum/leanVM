module

public import Common.Codec
public import Statement.LeanXmssScheme

/-!
# leanXMSS's byte codecs

The decoders of `Statement/LeanXmssScheme.lean` and `Statement/HashSignatures.lean` invert the
encoders:

* decoding an encoded public key or signature gives it back;
* a decoder that succeeds was given the encoding of what it returns;
* a decoder fails exactly on an input of another length.
-/

namespace LeanXmss

open HashSig

/-- Decoding a public key's bytes gives the public key back. -/
public theorem publicKey_ofBytes_toBytes (publicKey : PublicKey) :
    PublicKey.ofBytes publicKey.toBytes = some publicKey := by
  have h := length_littleEndianBytes_digest publicKey.root
  simp only [PublicKey.ofBytes, PublicKey.toBytes, List.length_append, h,
    length_littleEndianBytes, List.take_left' h, List.drop_left' h,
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

/-- A signature's bytes number `signatureByteCount`. -/
public theorem length_signature_toBytes (signature : Signature) :
    signature.toBytes.length = signatureByteCount := by
  simp only [Signature.toBytes, signatureByteCount, List.length_append, length_littleEndianBytes,
    length_littleEndianBytes_digest, length_digestsPayload]
  omega

/-- Decoding a signature's bytes gives the signature back. -/
public theorem signature_ofBytes_toBytes (signature : Signature) :
    Signature.ofBytes signature.toBytes = some signature := by
  obtain ⟨leafIndex, randomizer, chainValues, path⟩ := signature
  have hi := length_littleEndianBytes 4 (BitVec.ofNat 32 leafIndex.val)
  have hr := length_littleEndianBytes_digest randomizer
  have hc : (digestsPayload chainValues).length = 16 * chainCount := length_digestsPayload _
  have hlen := length_signature_toBytes ⟨leafIndex, randomizer, chainValues, path⟩
  unfold Signature.ofBytes
  simp only [hlen, ↓reduceIte]
  simp only [Signature.toBytes, List.append_assoc]
  rw [show 20 = 4 + 16 from rfl, ← List.drop_drop, ← List.drop_drop, ← List.drop_drop]
  simp only [List.take_left' hi, List.drop_left' hi, List.take_left' hr, List.drop_left' hr,
    List.take_left' hc, List.drop_left' hc, ofLittleEndianBytes_littleEndianBytes,
    ofLittleEndianBytes_littleEndianBytes_digest, digestsOfPayload_digestsPayload,
    BitVec.toNat_ofNat, Option.some.injEq, Signature.mk.injEq, and_true]
  exact Fin.ext (Nat.mod_eq_of_lt leafIndex.isLt)

/-- A signature decoded from bytes encodes back to them. -/
public theorem signature_toBytes_of_ofBytes {bytes : List UInt8} {signature : Signature}
    (h : Signature.ofBytes bytes = some signature) : signature.toBytes = bytes := by
  unfold Signature.ofBytes at h
  split at h
  · next hlen =>
    cases h
    simp only [signatureByteCount, chainCount, logLifetime] at hlen
    have hidx : BitVec.ofNat 32 (ofLittleEndianBytes 4 (bytes.take 4)).toNat =
        ofLittleEndianBytes 4 (bytes.take 4) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (BitVec.isLt _)
    simp only [Signature.toBytes, hidx]
    rw [littleEndianBytes_ofLittleEndianBytes (by simp; omega),
      littleEndianBytes_ofLittleEndianBytes (by simp; omega),
      digestsPayload_digestsOfPayload (by simp [chainCount]; omega),
      digestsPayload_digestsOfPayload (by simp [chainCount, logLifetime]; omega)]
    conv => rhs; rw [← List.take_append_drop 4 bytes, ← List.take_append_drop 16 (bytes.drop 4),
      ← List.take_append_drop (16 * chainCount) ((bytes.drop 4).drop 16)]
    simp only [List.drop_drop, List.append_assoc, Nat.reduceAdd]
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

end LeanXmss
