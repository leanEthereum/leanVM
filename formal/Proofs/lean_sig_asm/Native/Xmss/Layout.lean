module

public import Native.Bytes
public import Native.Codec
public import Spec.Schemes.LeanXmss

/-!
# leanXMSS's canonical byte encodings

The public key (36 bytes), the message (36 bytes) and the signature (1894 bytes) are byte lists,
each value little-endian:

| bytes | hold |
|---|---|
| key `0 .. 17` | the root |
| key `18 .. 35` | the public parameter `P` |
| message `0 .. 35` | the message |
| signature `0 .. 3` | the leaf index |
| signature `4 .. 21` | the randomizer |
| signature `22 + 18 i` | chain `i`'s value (72 chains) |
| signature `1318 + 18 j` | the path's level `j` (32 levels) |

`decodePk`, `decodeMsg` and `decodeSig` read these encodings into the statement's key and signature
fields and its message: `Native.Xmss.Fields` proves them the statement's own readers
(`PublicKey.fields`, `Signature.fields`).
-/

@[expose] public section

namespace Native.XmssVerifier

open LeanXmss HashSig

export Native.Codec (leNatBytes sliceBytes)

/-- Decode a 36-byte public key (`root || P`). -/
def decodePk (pk : List UInt8) : PublicKeyFields :=
  { root := BitVec.ofNat 144 (leNatBytes (sliceBytes pk 0 18))
    parameter := BitVec.ofNat 144 (leNatBytes (sliceBytes pk 18 18)) }

/-- Decode a 36-byte message: its first 36 bytes. -/
def decodeMsg (msg : List UInt8) : Message := ⟨Vector.ofFn fun i ↦ msg.getD i 0⟩

/-- Decode a 1894-byte signature. -/
def decodeSig (sig : List UInt8) : SignatureFields :=
  let d := fun off ↦ BitVec.ofNat 144 (leNatBytes (sliceBytes sig off 18))
  let e := BitVec.ofNat 32 (leNatBytes (sliceBytes sig 0 4))
  { leafIndex := ⟨e.toNat, e.isLt⟩
    randomizer := d 4
    chainValues := fun i ↦ d (22 + 18 * i.val)
    authenticationPath := fun j ↦ d (1318 + 18 * j.val) }

end Native.XmssVerifier
