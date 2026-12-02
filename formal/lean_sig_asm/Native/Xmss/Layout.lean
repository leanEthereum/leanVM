module

public import Native.Bytes
public import Native.Sphincs.Layout
public import Statement.LeanXmss

/-!
# leanXMSS's input words

The public key, message and signature occupy 309 words:
a 128-bit value as two words, low first (`digestLo`, `digestHi`); the message as four, low first;
the leaf index as one.

| words | hold |
|---|---|
| `0, 1` | the root |
| `2, 3` | the public parameter `P` |
| `4 .. 7` | the message |
| `8` | the leaf index |
| `9 + 150 l ..` | layer `l`'s signature: the randomizer (2 words), chain `i` at `2 + 2 i` (58 chains), the path's level `j` at `118 + 2 j` (16 levels) |

The crate's own byte encodings (`crates/lean_xmss/src/scheme.rs`), which `xmss_verify` takes:
the 32-byte public key is the root then the public parameter (`decodePk`), the message 32 bytes
(`decodeMsg`), the 2404-byte signature the leaf index as a little-endian `u32` then the bottom and
the top layer, each 1200 bytes: the randomizer, the 58 chain values, the 16 path nodes
(`decodeSig`).
-/

@[expose] public section

namespace Native.XmssVerifier

open LeanXmss HashSig

/-- The input's words. -/
def inputWords : Nat := 309

/-- The words of a layer's signature. -/
def layerWords : Nat := 150

/-- Word `k` of a 128-bit value: `0` the low word, `1` the high. -/
def digestWord (d : BitVec 128) (k : Nat) : UInt64 := if k = 0 then digestLo d else digestHi d

/-- Word `k < 150` of a layer's signature. -/
def layerWord (ls : LayerSignature) (k : Nat) : UInt64 :=
  if k < 2 then digestWord ls.randomizer k
  else if h : k < 118 then digestWord (ls.chainValues ⟨(k - 2) / 2, by unfold chainCount; omega⟩) (k % 2)
  else if h : k < 150 then
    digestWord (ls.authenticationPath ⟨(k - 118) / 2, by unfold layerHeight; omega⟩) (k % 2)
  else 0

/-- Word `i` of the input. -/
def encode (pk : PublicKey) (message : Message) (sig : Signature) (i : Nat) : UInt64 :=
  if i < 2 then digestWord pk.root i
  else if i < 4 then digestWord pk.parameter (i - 2)
  else if i < 8 then word256 message (i - 4)
  else if i = 8 then sig.leafIndex.val.toUInt64
  else if h : i < 9 + 2 * layerWords then
    layerWord (sig.layers ⟨(i - 9) / layerWords, by unfold layerCount layerWords at *; omega⟩)
      ((i - 9) % layerWords)
  else 0

/-- Decode the wrapper's words, discarding the leaf index's high 32 bits as Rust does. -/
def decode (w : Nat → UInt64) : PublicKey × Message × Signature :=
  let d := fun i => ofWords (w i) (w (i + 1))
  ({ root := d 0, parameter := d 2 },
    BitVec.ofNat 256 ((w 4).toNat + 2 ^ 64 * (w 5).toNat +
      2 ^ 128 * (w 6).toNat + 2 ^ 192 * (w 7).toNat),
    { leafIndex := ⟨(w 8).toUInt32.toNat, (w 8).toUInt32.toNat_lt⟩
      layers := fun l =>
        let b := 9 + 150 * l.val
        { randomizer := d b
          chainValues := fun i => d (b + 2 + 2 * i.val)
          authenticationPath := fun j => d (b + 118 + 2 * j.val) } })

open Native.SphincsVerifier (leNatBytes sliceBytes)

/-- Decode a 32-byte public key (`merkle_root || public_param`). -/
def decodePk (pk : List UInt8) : PublicKey :=
  { root := BitVec.ofNat 128 (leNatBytes (sliceBytes pk 0 16))
    parameter := BitVec.ofNat 128 (leNatBytes (sliceBytes pk 16 16)) }

/-- Decode a 32-byte message. -/
def decodeMsg (msg : List UInt8) : Message :=
  BitVec.ofNat 256 (leNatBytes (sliceBytes msg 0 32))

/-- Byte offset of layer `l` in the 2404-byte signature. -/
def sigByteLayerOff (l : Nat) : Nat := 4 + 1200 * l

/-- Decode a 2404-byte signature. -/
def decodeSig (sig : List UInt8) : Signature :=
  let d := fun off => BitVec.ofNat 128 (leNatBytes (sliceBytes sig off 16))
  { leafIndex := ⟨leNatBytes (sliceBytes sig 0 4) % 2 ^ 32, Nat.mod_lt _ (by decide)⟩
    layers := fun l =>
      { randomizer := d (sigByteLayerOff l.val)
        chainValues := fun i => d (sigByteLayerOff l.val + 16 + 16 * i.val)
        authenticationPath := fun j => d (sigByteLayerOff l.val + 944 + 16 * j.val) } }

end Native.XmssVerifier
