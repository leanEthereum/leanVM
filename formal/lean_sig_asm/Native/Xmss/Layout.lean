module

public import Native.Bytes
public import Native.Codec
public import Statement.LeanXmss

/-!
# leanXMSS's canonical byte encodings

The public key (40 bytes), the message (40 bytes) and the signature (2260 bytes) are byte lists,
each value little-endian:

| bytes | hold |
|---|---|
| key `0 .. 19` | the root |
| key `20 .. 39` | the public parameter `P` |
| message `0 .. 39` | the message |
| signature `0 .. 19` | the randomizer |
| signature `20 + 20 i` | chain `i`'s value (80 chains) |
| signature `1620 + 20 j` | the path's level `j` (32 levels) |

The leaf index is not among the signature's bytes: it is a `u32` given beside them.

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

/-- Decode a 2260-byte signature. -/
def decodeSig (sig : List UInt8) : SignatureFields :=
  let d := fun off ↦ BitVec.ofNat 160 (leNatBytes (sliceBytes sig off 20))
  { randomizer := d 0
    chainValues := fun i ↦ d (20 + 20 * i.val)
    authenticationPath := fun j ↦ d (1620 + 20 * j.val) }

/-- The leaf index a `u32` carries. -/
def leafOf (e : UInt32) : LeafIndex := ⟨e.toNat, e.toNat_lt⟩

end Native.XmssVerifier
