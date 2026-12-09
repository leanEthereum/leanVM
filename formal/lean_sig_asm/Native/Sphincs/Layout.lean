module

public import Native.Bytes
public import Native.Codec
public import Statement.LeanSphincs

/-!
# leanSPHINCS's canonical byte encodings

The public key (36 bytes), the message (36 bytes) and the signature (9930 bytes) are byte lists,
each value little-endian except the layers' counters, which are big-endian:

| bytes | hold |
|---|---|
| key `0 .. 17` | `PK.seed` |
| key `18 .. 35` | `PK.root` |
| message `0 .. 35` | the message |
| signature `0 .. 17` | the randomizer `R` |
| signature `18 + 198 κ ..` | FORS tree `κ`'s opening: the secret (18 bytes), the path's height `z` at `36 + 198 κ + 18 z` (10 heights) |
| signature `5562`, `7006`, `8450` | layer `0`, `1`, `2`'s signature (`sigByteLayerOff`): the counter (4 bytes), chain `i` at `4 + 18 i` (72 chains), the path's level `j` at `1300 + 18 j` (8, 8, 10 levels) |

`decodePk`, `decodeMsg` and `decodeSig` read these encodings into the statement's key and signature
fields and its message: `Native.Sphincs.Fields` proves them the statement's own readers
(`PublicKey.fields`, `Signature.fields`).
-/

@[expose] public section

namespace Native.SphincsVerifier

open _root_.Sphincs HashSig

export Native.Codec (leNatBytes sliceBytes)

/-- Byte offset of layer `l` in the 9930-byte canonical signature encoding. -/
def sigByteLayerOff (l : Nat) : Nat := [5562, 7006, 8450].getD l 0

/-- Decode a 36-byte canonical public key (`PK.seed || PK.root`). -/
def decodePk (pk : List UInt8) : PublicKeyFields :=
  { publicSeed := BitVec.ofNat 144 (leNatBytes (sliceBytes pk 0 18))
    root := BitVec.ofNat 144 (leNatBytes (sliceBytes pk 18 18)) }

/-- Decode a 36-byte message: its first 36 bytes. -/
def decodeMsg (msg : List UInt8) : Message :=
  ⟨Vector.ofFn fun i ↦ msg.getD i 0⟩

/-- Decode a 9930-byte canonical leanSPHINCS signature. -/
def decodeSig (sig : List UInt8) : SignatureFields :=
  let d := fun off => BitVec.ofNat 144 (leNatBytes (sliceBytes sig off 18))
  { randomizer := d 0
    forsOpening := fun c =>
      { secret := d (18 + 198 * c.val)
        path := fun z => d (36 + 198 * c.val + 18 * z.val) }
    layers := fun l =>
      { counter := BitVec.ofNat 32 (leNatBytes (sliceBytes sig (sigByteLayerOff l.val) 4).reverse)
        chainValues := fun i => d (sigByteLayerOff l.val + 4 + 18 * i.val)
        authenticationPath := fun j => d (sigByteLayerOff l.val + 1300 + 18 * j.val) } }

/-- Specification of `sphincs_verify_checked`'s pointer and length checks before calling
`sphincs_verify`: returns `some code` (`2..7`) when an input pointer/length is rejected, or
`none` when all three lengths match (`36, 36, 9930`) and all three pointers are non-null. -/
def checkedErrorCode (pk pkLen msg msgLen sig sigLen : BitVec 64) : Option Nat :=
  if pkLen = 0#64 then some 3
  else if pk = 0#64 then some 2
  else if pkLen ≠ 36#64 then some 3
  else if msgLen = 0#64 then some 5
  else if msg = 0#64 then some 4
  else if msgLen ≠ 36#64 then some 5
  else if sigLen = 0#64 then some 7
  else if sig = 0#64 then some 6
  else if sigLen ≠ 9930#64 then some 7
  else none

end Native.SphincsVerifier
