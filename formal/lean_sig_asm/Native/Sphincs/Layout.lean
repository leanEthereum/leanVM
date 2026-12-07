module

public import Native.Bytes
public import Native.Codec
public import Statement.LeanSphincs

/-!
# leanSPHINCS's canonical byte encodings

The public key (32 bytes), the message (32 bytes) and the signature (7740 bytes) are byte lists,
each value little-endian except the layers' counters, which are big-endian:

| bytes | hold |
|---|---|
| key `0 .. 15` | `PK.seed` |
| key `16 .. 31` | `PK.root` |
| message `0 .. 31` | the message |
| signature `0 .. 15` | the randomizer `R` |
| signature `16 + 176 κ ..` | FORS tree `κ`'s opening: the secret (16 bytes), the path's height `z` at `32 + 176 κ + 16 z` (10 heights) |
| signature `4240`, `5396`, `6552` | layer `0`, `1`, `2`'s signature (`sigByteLayerOff`): the counter (4 bytes), chain `i` at `4 + 16 i` (64 chains), the path's level `j` at `1028 + 16 j` (8, 8, 10 levels) |

`decodePk`, `decodeMsg` and `decodeSig` read these encodings into the statement's key and signature
fields and its message: `Native.Sphincs.Fields` proves them the statement's own readers
(`PublicKey.fields`, `Signature.fields`).
-/

@[expose] public section

namespace Native.SphincsVerifier

open _root_.Sphincs HashSig

export Native.Codec (leNatBytes sliceBytes)

/-- Byte offset of layer `l` in the 7740-byte canonical signature encoding. -/
def sigByteLayerOff (l : Nat) : Nat := [4240, 5396, 6552].getD l 0

/-- Decode a 32-byte canonical public key (`PK.seed || PK.root`). -/
def decodePk (pk : List UInt8) : PublicKeyFields :=
  { publicSeed := BitVec.ofNat 128 (leNatBytes (sliceBytes pk 0 16))
    root := BitVec.ofNat 128 (leNatBytes (sliceBytes pk 16 16)) }

/-- Decode a 32-byte message: its first 32 bytes. -/
def decodeMsg (msg : List UInt8) : Message :=
  ⟨Vector.ofFn fun i ↦ msg.getD i 0⟩

/-- Decode a 7740-byte canonical leanSPHINCS signature. -/
def decodeSig (sig : List UInt8) : SignatureFields :=
  let d := fun off => BitVec.ofNat 128 (leNatBytes (sliceBytes sig off 16))
  { randomizer := d 0
    forsOpening := fun c =>
      { secret := d (16 + 176 * c.val)
        path := fun z => d (32 + 176 * c.val + 16 * z.val) }
    layers := fun l =>
      { counter := BitVec.ofNat 32 (leNatBytes (sliceBytes sig (sigByteLayerOff l.val) 4).reverse)
        chainValues := fun i => d (sigByteLayerOff l.val + 4 + 16 * i.val)
        authenticationPath := fun j => d (sigByteLayerOff l.val + 1028 + 16 * j.val) } }

/-- Specification of `sphincs_verify_checked`'s pointer and length checks before calling
`sphincs_verify`: returns `some code` (`2..7`) when an input pointer/length is rejected, or
`none` when all three lengths match (`32, 32, 7740`) and all three pointers are non-null. -/
def checkedErrorCode (pk pkLen msg msgLen sig sigLen : BitVec 64) : Option Nat :=
  if pkLen = 0#64 then some 3
  else if pk = 0#64 then some 2
  else if pkLen ≠ 32#64 then some 3
  else if msgLen = 0#64 then some 5
  else if msg = 0#64 then some 4
  else if msgLen ≠ 32#64 then some 5
  else if sigLen = 0#64 then some 7
  else if sig = 0#64 then some 6
  else if sigLen ≠ 7740#64 then some 7
  else none

end Native.SphincsVerifier
