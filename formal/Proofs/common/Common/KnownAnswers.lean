module

public import Spec.Schemes.LeanXmss
public import Spec.Schemes.LeanSphincs

/-!
# Decoders of the schemes' messages, public keys and signatures

For the known-answer tools; each gives `none` on bytes of the wrong length.
-/

/-- The `n` bytes as a vector. -/
private def vector? (n : Nat) (bytes : List UInt8) : Option (Vector UInt8 n) :=
  if h : bytes.length = n then some ⟨bytes.toArray, by simpa using h⟩ else none

/-- A message of 40 bytes. -/
public def HashSig.Message.ofBytes? (bytes : List UInt8) : Option HashSig.Message :=
  (vector? _ bytes).map .mk

/-- leanXMSS's public key of 40 bytes. -/
public def LeanXmss.PublicKey.ofBytes? (bytes : List UInt8) : Option LeanXmss.PublicKey :=
  (vector? _ bytes).map .mk

/-- leanXMSS's signature of `signatureByteCount` bytes. -/
public def LeanXmss.Signature.ofBytes? (bytes : List UInt8) : Option LeanXmss.Signature :=
  (vector? _ bytes).map .mk

/-- leanSPHINCS's public key of 40 bytes. -/
public def Sphincs.PublicKey.ofBytes? (bytes : List UInt8) : Option Sphincs.PublicKey :=
  (vector? _ bytes).map .mk

/-- leanSPHINCS's signature of `signatureByteCount` bytes. -/
public def Sphincs.Signature.ofBytes? (bytes : List UInt8) : Option Sphincs.Signature :=
  (vector? _ bytes).map .mk
