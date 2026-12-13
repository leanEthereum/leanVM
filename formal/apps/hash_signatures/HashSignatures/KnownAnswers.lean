module

public import HashSignatures.Statement.HashSignatures

/-!
# Decoders of the schemes' messages

For the known-answer tools; each gives `none` on bytes of the wrong length. The schemes' keys and
signatures are decoded in their own projects (`LeanXmss.KnownAnswers`, `Sphincs.KnownAnswers`).
-/

/-- The `n` bytes as a vector. -/
public def HashSig.vector? (n : Nat) (bytes : List UInt8) : Option (Vector UInt8 n) :=
  if h : bytes.length = n then some ⟨bytes.toArray, by simpa using h⟩ else none

/-- A message of 36 bytes. -/
public def HashSig.Message.ofBytes? (bytes : List UInt8) : Option HashSig.Message :=
  (HashSig.vector? _ bytes).map .mk
