module

public import Statement.HashSignatures

/-!
# A message as a number

A message is the little-endian number of its bytes (`Message.value`, `Message.ofValue`), which
the guest's cells hold. Their laws are in `Common.Codec`.
-/

namespace HashSig

/-- A message's value: its bytes, little-endian. -/
@[expose] public def Message.value (message : Message) : BitVec 320 :=
  ofLittleEndianBytes 40 message.bytes.toList

/-- The message whose bytes are the value's, little-endian. -/
@[expose] public def Message.ofValue (value : BitVec 320) : Message :=
  ⟨Vector.ofFn fun i ↦ (littleEndianBytes 40 value).getD i 0⟩

end HashSig
