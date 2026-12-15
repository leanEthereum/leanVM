module

public import Native.Bytes
public import Native.Codec
public import Statement.LeanXmss

/-!
# leanXMSS's canonical byte encodings

The public key (40 bytes), the message (40 bytes) and the signature (2264 bytes) are byte lists,
each value little-endian:

| bytes | hold |
|---|---|
| key `0 .. 19` | the root |
| key `20 .. 39` | the public parameter `P` |
| message `0 .. 39` | the message |
| signature `0 .. 3` | the leaf index |
| signature `4 .. 23` | the randomizer |
| signature `24 + 20 i` | chain `i`'s value (80 chains) |
| signature `1624 + 20 j` | the path's level `j` (32 levels) |

`decodePk`, `decodeMsg` and `decodeSig` read these encodings into the statement's key and signature
fields and its message: `Native.Xmss.Fields` proves them the statement's own readers
(`PublicKey.fields`, `Signature.fields`).
-/

@[expose] public section

namespace Native.XmssVerifier

open LeanXmss HashSig

export Native.Codec (leNatBytes sliceBytes)

/-- Decode a 40-byte public key (`root || P`). -/
def decodePk (pk : List UInt8) : PublicKeyFields :=
  { root := BitVec.ofNat 160 (leNatBytes (sliceBytes pk 0 20))
    parameter := BitVec.ofNat 160 (leNatBytes (sliceBytes pk 20 20)) }

/-- Decode a 40-byte message: its first 40 bytes. -/
def decodeMsg (msg : List UInt8) : Message := ⟨Vector.ofFn fun i ↦ msg.getD i 0⟩

/-- Decode a 2264-byte signature. -/
def decodeSig (sig : List UInt8) : SignatureFields :=
  let d := fun off ↦ BitVec.ofNat 160 (leNatBytes (sliceBytes sig off 20))
  let e := BitVec.ofNat 32 (leNatBytes (sliceBytes sig 0 4))
  { leafIndex := ⟨e.toNat, e.isLt⟩
    randomizer := d 4
    chainValues := fun i ↦ d (24 + 20 * i.val)
    authenticationPath := fun j ↦ d (1624 + 20 * j.val) }

end Native.XmssVerifier
