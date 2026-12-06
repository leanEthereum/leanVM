module

public import Statement.LeanXmssScheme
public import Statement.LeanSphincsScheme

/-!
# Decoders of the schemes' messages, keys and signatures

For the known-answer tools; each gives `none` on bytes of the wrong length.
-/

/-- The `n` bytes as a vector. -/
private def vector? (n : Nat) (bytes : List UInt8) : Option (Vector UInt8 n) :=
  if h : bytes.length = n then some ⟨bytes.toArray, by simpa using h⟩ else none

/-- A message of 32 bytes. -/
public def HashSig.Message.ofBytes? (bytes : List UInt8) : Option HashSig.Message :=
  (vector? _ bytes).map .mk

/-- leanXMSS's secret key of 32 bytes. -/
public def LeanXmss.SecretKey.ofBytes? (bytes : List UInt8) : Option LeanXmss.SecretKey :=
  (vector? _ bytes).map .mk

/-- leanXMSS's public key of 32 bytes. -/
public def LeanXmss.PublicKey.ofBytes? (bytes : List UInt8) : Option LeanXmss.PublicKey :=
  (vector? _ bytes).map .mk

/-- leanXMSS's signature of `signatureByteCount` bytes. -/
public def LeanXmss.Signature.ofBytes? (bytes : List UInt8) : Option LeanXmss.Signature :=
  (vector? _ bytes).map .mk

/-- leanSPHINCS's secret key of 32 bytes. -/
public def Sphincs.SecretKey.ofBytes? (bytes : List UInt8) : Option Sphincs.SecretKey :=
  (vector? _ bytes).map .mk

/-- leanSPHINCS's public key of 32 bytes. -/
public def Sphincs.PublicKey.ofBytes? (bytes : List UInt8) : Option Sphincs.PublicKey :=
  (vector? _ bytes).map .mk

/-- leanSPHINCS's signature of `signatureByteCount` bytes. -/
public def Sphincs.Signature.ofBytes? (bytes : List UInt8) : Option Sphincs.Signature :=
  (vector? _ bytes).map .mk
