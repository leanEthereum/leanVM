module

public import HashSignatures.KnownAnswers
public import LeanXmss.Statement.LeanXmss

/-!
# Decoders of leanXMSS's keys and signatures

For the known-answer tools; each gives `none` on bytes of the wrong length.
-/

/-- leanXMSS's secret key of 32 bytes. -/
public def LeanXmss.SecretKey.ofBytes? (bytes : List UInt8) : Option LeanXmss.SecretKey :=
  (HashSig.vector? _ bytes).map .mk

/-- leanXMSS's public key of 36 bytes. -/
public def LeanXmss.PublicKey.ofBytes? (bytes : List UInt8) : Option LeanXmss.PublicKey :=
  (HashSig.vector? _ bytes).map .mk

/-- leanXMSS's signature of `signatureByteCount` bytes. -/
public def LeanXmss.Signature.ofBytes? (bytes : List UInt8) : Option LeanXmss.Signature :=
  (HashSig.vector? _ bytes).map .mk
