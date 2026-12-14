module

public import Spec.Schemes.HashSignatures

/-!
# Bytes as little-endian numbers

The bit vector whose little-endian bytes a byte string is, and back (`ofLittleEndianBytes`,
`littleEndianBytes`), and a message as the little-endian number of its bytes (`Message.value`,
`Message.ofValue`), which the guest's cells hold. Their laws are in `Common.Codec`.
-/

namespace HashSig

/-- The `byteCount` little-endian bytes of `value`. -/
@[expose] public def littleEndianBytes (byteCount : Nat) (value : BitVec (8 * byteCount)) :
    List UInt8 :=
  List.ofFn fun index : Fin byteCount =>
    UInt8.ofBitVec (value.extractLsb' (8 * index.val) 8)

/-- `LE^{-1}`: the bit vector whose `byteCount` little-endian bytes are `bytes`. -/
@[expose] public def ofLittleEndianBytes (byteCount : Nat) (bytes : List UInt8) :
    BitVec (8 * byteCount) :=
  BitVec.ofNat (8 * byteCount) (bytes.foldr (fun byte acc ↦ byte.toNat + 256 * acc) 0)

/-- A message's value: its bytes, little-endian. -/
@[expose] public def Message.value (message : Message) : BitVec 288 :=
  ofLittleEndianBytes 36 message.bytes.toList

/-- The message whose bytes are the value's, little-endian. -/
@[expose] public def Message.ofValue (value : BitVec 288) : Message :=
  ⟨Vector.ofFn fun i ↦ (littleEndianBytes 36 value).getD i 0⟩

end HashSig
