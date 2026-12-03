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

`decodePk`, `decodeMsg` and `decodeSig` read these encodings; `encodePk`, `encodeMsg` and
`encodeSig` write them.
-/

@[expose] public section

namespace Native.SphincsVerifier

open _root_.Sphincs HashSig

export Native.Codec (leNatBytes sliceBytes)

/-- Byte offset of layer `l` in the 7740-byte canonical signature encoding. -/
def sigByteLayerOff (l : Nat) : Nat := [4240, 5396, 6552].getD l 0

/-- Decode a 32-byte canonical public key (`PK.seed || PK.root`). -/
def decodePk (pk : List UInt8) : _root_.Sphincs.PublicKey :=
  { publicSeed := BitVec.ofNat 128 (leNatBytes (sliceBytes pk 0 16))
    root := BitVec.ofNat 128 (leNatBytes (sliceBytes pk 16 16)) }

/-- Decode a 32-byte message. -/
def decodeMsg (msg : List UInt8) : Message :=
  BitVec.ofNat 256 (leNatBytes (sliceBytes msg 0 32))

/-- Decode a 7740-byte canonical leanSPHINCS signature. -/
def decodeSig (sig : List UInt8) : Signature :=
  let d := fun off => BitVec.ofNat 128 (leNatBytes (sliceBytes sig off 16))
  { randomizer := d 0
    forsOpening := fun c =>
      { secret := d (16 + 176 * c.val)
        path := fun z => d (32 + 176 * c.val + 16 * z.val) }
    layers := fun l =>
      { counter := BitVec.ofNat 32 (leNatBytes (sliceBytes sig (sigByteLayerOff l.val) 4).reverse)
        chainValues := fun i => d (sigByteLayerOff l.val + 4 + 16 * i.val)
        authenticationPath := fun j => d (sigByteLayerOff l.val + 1028 + 16 * j.val) } }

/-- Encode the low `n` little-endian bytes of `x`. -/
def natToLeBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, x => UInt8.ofNat (x % 256) :: natToLeBytes k (x / 256)

/-- Length of `natToLeBytes n x`. -/
theorem natToLeBytes_length (n x : Nat) : (natToLeBytes n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => simp [natToLeBytes, ih]

/-- Encode a 128-bit digest as 16 little-endian bytes. -/
abbrev encodeDigest128 (d : BitVec 128) : List UInt8 := natToLeBytes 16 d.toNat

/-- Encode a structured `Sphincs.PublicKey` as a 32-byte list (`PK.seed || PK.root`). -/
def encodePkList (pk : _root_.Sphincs.PublicKey) : List UInt8 :=
  encodeDigest128 pk.publicSeed ++ encodeDigest128 pk.root

theorem encodePkList_length (pk : _root_.Sphincs.PublicKey) : (encodePkList pk).length = 32 := by
  simp [encodePkList, encodeDigest128, natToLeBytes_length]

/-- Encode a structured `Sphincs.PublicKey` as a 32-byte canonical wire vector. -/
def encodePk (pk : _root_.Sphincs.PublicKey) : Vector UInt8 32 :=
  ⟨(encodePkList pk).toArray, by simpa using encodePkList_length pk⟩

/-- Encode a structured `Sphincs.Message` as a 32-byte list. -/
def encodeMsgList (msg : Message) : List UInt8 := natToLeBytes 32 msg.toNat

theorem encodeMsgList_length (msg : Message) : (encodeMsgList msg).length = 32 :=
  natToLeBytes_length 32 msg.toNat

/-- Encode a structured `Sphincs.Message` as a 32-byte canonical wire vector. -/
def encodeMsg (msg : Message) : Vector UInt8 32 :=
  ⟨(encodeMsgList msg).toArray, by simpa using encodeMsgList_length msg⟩

/-- Encode one FORS tree opening (16 B secret + 10 * 16 B path = 176 B). -/
def encodeForsOpeningList (o : ForsTreeOpening) : List UInt8 :=
  encodeDigest128 o.secret ++ (List.finRange forsTreeHeight).flatMap (fun z => encodeDigest128 (o.path z))

theorem length_flatMap_const {α β : Type _} (l : List α) (f : α → List β) (k : Nat)
    (hf : ∀ x, (f x).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, hf, ih, Nat.succ_mul, Nat.add_comm]

theorem encodeForsOpeningList_length (o : ForsTreeOpening) : (encodeForsOpeningList o).length = 176 := by
  have h1 := length_flatMap_const (List.finRange forsTreeHeight) (fun z => encodeDigest128 (o.path z)) 16
    (fun _ => natToLeBytes_length 16 _)
  unfold encodeForsOpeningList
  rw [List.length_append, h1, List.length_finRange]
  simp [encodeDigest128, natToLeBytes_length, forsTreeHeight]

/-- Encode one hypertree layer signature (4 B big-endian counter + 64 * 16 B chains + `layerHeight l * 16` B path). -/
def encodeLayerSigList {l : Layer} (ls : LayerSignature l) : List UInt8 :=
  (natToLeBytes 4 ls.counter.toNat).reverse ++
  (List.finRange chainCount).flatMap (fun i => encodeDigest128 (ls.chainValues i)) ++
  (List.finRange (layerHeight l)).flatMap (fun j => encodeDigest128 (ls.authenticationPath j))

theorem encodeLayerSigList_length {l : Layer} (ls : LayerSignature l) :
    (encodeLayerSigList ls).length = 1028 + 16 * layerHeight l := by
  have h1 := length_flatMap_const (List.finRange chainCount) (fun i => encodeDigest128 (ls.chainValues i)) 16
    (fun _ => natToLeBytes_length 16 _)
  have h2 := length_flatMap_const (List.finRange (layerHeight l)) (fun j => encodeDigest128 (ls.authenticationPath j)) 16
    (fun _ => natToLeBytes_length 16 _)
  unfold encodeLayerSigList
  rw [List.length_append, List.length_append, List.length_reverse, natToLeBytes_length, h1, h2,
    List.length_finRange, List.length_finRange]
  unfold chainCount; omega

/-- Encode a structured `Sphincs.Signature` as a 7740-byte canonical list. -/
def encodeSigList (sig : Signature) : List UInt8 :=
  encodeDigest128 sig.randomizer ++
  (List.finRange forsTreeCount).flatMap (fun c => encodeForsOpeningList (sig.forsOpening c)) ++
  encodeLayerSigList (sig.layers ⟨0, by decide⟩) ++
  encodeLayerSigList (sig.layers ⟨1, by decide⟩) ++
  encodeLayerSigList (sig.layers ⟨2, by decide⟩)

theorem encodeSigList_length (sig : Signature) : (encodeSigList sig).length = 7740 := by
  have h1 := length_flatMap_const (List.finRange forsTreeCount) (fun c => encodeForsOpeningList (sig.forsOpening c)) 176
    (fun _ => encodeForsOpeningList_length _)
  simp only [encodeSigList, List.length_append, encodeDigest128, natToLeBytes_length, encodeLayerSigList_length]
  rw [h1, List.length_finRange]
  decide

/-- Encode a structured `Sphincs.Signature` as a 7740-byte canonical wire vector. -/
def encodeSig (sig : Signature) : Vector UInt8 7740 :=
  ⟨(encodeSigList sig).toArray, by simpa using encodeSigList_length sig⟩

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
