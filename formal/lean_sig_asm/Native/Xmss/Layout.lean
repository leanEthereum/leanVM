module

public import Native.Bytes
public import Native.Codec
public import Statement.LeanXmss

/-!
# leanXMSS's canonical byte encodings

The public key (32 bytes), the message (32 bytes) and the signature (1556 bytes) are byte lists,
each value little-endian:

| bytes | hold |
|---|---|
| key `0 .. 15` | the root |
| key `16 .. 31` | the public parameter `P` |
| message `0 .. 31` | the message |
| signature `0 .. 3` | the leaf index |
| signature `4 .. 19` | the randomizer |
| signature `20 + 16 i` | chain `i`'s value (64 chains) |
| signature `1044 + 16 j` | the path's level `j` (32 levels) |

`decodePk`, `decodeMsg` and `decodeSig` read these encodings into the statement's key and signature
fields and its message: `Native.Xmss.Fields` proves them the statement's own readers
(`PublicKey.fields`, `Signature.fields`).
-/

@[expose] public section

namespace Native.XmssVerifier

open LeanXmss HashSig

export Native.Codec (leNatBytes sliceBytes)

/-- Decode a 32-byte public key (`root || P`). -/
def decodePk (pk : List UInt8) : PublicKeyFields :=
  { root := BitVec.ofNat 128 (leNatBytes (sliceBytes pk 0 16))
    parameter := BitVec.ofNat 128 (leNatBytes (sliceBytes pk 16 16)) }

/-- Decode a 32-byte message: its first 32 bytes. -/
def decodeMsg (msg : List UInt8) : Message := ⟨Vector.ofFn fun i ↦ msg.getD i 0⟩

/-- Decode a 1556-byte signature. -/
def decodeSig (sig : List UInt8) : SignatureFields :=
  let d := fun off ↦ BitVec.ofNat 128 (leNatBytes (sliceBytes sig off 16))
  let e := BitVec.ofNat 32 (leNatBytes (sliceBytes sig 0 4))
  { leafIndex := ⟨e.toNat, e.isLt⟩
    randomizer := d 4
    chainValues := fun i ↦ d (20 + 16 * i.val)
    authenticationPath := fun j ↦ d (1044 + 16 * j.val) }

end Native.XmssVerifier
