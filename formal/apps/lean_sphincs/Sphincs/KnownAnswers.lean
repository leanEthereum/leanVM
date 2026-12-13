module

public import HashSignatures.KnownAnswers
public import Sphincs.Statement.LeanSphincs

/-!
# Decoders of leanSPHINCS's keys and signatures

For the known-answer tools; each gives `none` on bytes of the wrong length.
-/

/-- leanSPHINCS's secret key of 32 bytes. -/
public def Sphincs.SecretKey.ofBytes? (bytes : List UInt8) : Option Sphincs.SecretKey :=
  (HashSig.vector? _ bytes).map .mk

/-- leanSPHINCS's public key of 36 bytes. -/
public def Sphincs.PublicKey.ofBytes? (bytes : List UInt8) : Option Sphincs.PublicKey :=
  (HashSig.vector? _ bytes).map .mk

/-- leanSPHINCS's signature of `signatureByteCount` bytes. -/
public def Sphincs.Signature.ofBytes? (bytes : List UInt8) : Option Sphincs.Signature :=
  (HashSig.vector? _ bytes).map .mk
