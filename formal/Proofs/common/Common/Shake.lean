module

public import Common.Lanes
public import Spec.Schemes.LeanPcsVerifier

/-!
# SHAKE256-320 as a sponge of `common`

leanPCS hashes its Merkle trees with SHAKE256 read to 320 bits (`LeanPcs.shake256_320With`). In
`common`'s terms it is the sponge over Keccak-f[1600] whose digest part is the first 40 bytes of
the state, with 96 more bytes of rate and the capacity of 64 bytes of Keccak-256
(`Common.SState`), and the SHAKE padding `msg ‖ 0x1F ‖ 0^* ‖ 0x80` (`Common.shakePadding`).

* `Common.SState`, `Common.shakePadding`: the state and the padding.
* `LeanVM.SState.toRpm`, `LeanVM.SState.ofRpm`, `LeanVM.Digest320.ofRpm`, `LeanVM.Digest320.toRpm`:
  the state and the digest on lanes and on bytes, byte `8i + k` byte `k` of lane `i`,
  little-endian.
-/

@[expose] public section

namespace Common

/-- The digest part of the SHAKE256-320 state: bytes 0 to 39. -/
abbrev SDigest := Vector UInt8 40

/-- The rate bytes of the SHAKE256-320 state after the digest: bytes 40 to 135. -/
abbrev SRest := Vector UInt8 96

/-- The Keccak-f[1600] state as 200 bytes, split for SHAKE256-320 into digest, rest of the rate
and capacity. -/
abbrev SState := SpState SDigest SRest KCap

/-- A SHAKE256-320 block: the 136 rate bytes. -/
abbrev SBlock := SDigest × SRest

/-- The 200 bytes of a state, in order. -/
def SState.toBytes (s : SState) : List UInt8 := s.1.1.toList ++ s.1.2.toList ++ s.2.toList

/-- The state of 200 bytes (missing bytes read as zero). -/
def SState.ofBytes (bs : List UInt8) : SState :=
  ((Vector.ofFn fun i : Fin 40 ↦ bs.getD i 0, Vector.ofFn fun i : Fin 96 ↦ bs.getD (40 + i) 0),
    Vector.ofFn fun i : Fin 64 ↦ bs.getD (136 + i) 0)

/-- The all-zero initial state. -/
def SState.zero : SState := ((Vector.replicate 40 0, Vector.replicate 96 0), Vector.replicate 64 0)

/-- The block of the 136 bytes `bs` (missing bytes read as zero). -/
def SBlock.ofBytes (bs : List UInt8) : SBlock :=
  (Vector.ofFn fun i : Fin 40 ↦ bs.getD i 0, Vector.ofFn fun i : Fin 96 ↦ bs.getD (40 + i) 0)

/-- The 136 bytes of a block. -/
def SBlock.toBytes (B : SBlock) : List UInt8 := B.1.toList ++ B.2.toList

/-- The padded message: `msg ‖ 0x1F ‖ 0^* ‖ 0x80`, with `0x1F` and `0x80` merged into `0x9F` when
`msg` leaves one byte in its last block; the length is the next multiple of 136. -/
def shakePadBytes (msg : List UInt8) : List UInt8 :=
  if msg.length % 136 = 135 then msg ++ [0x9F]
  else msg ++ [0x1F] ++ List.replicate (134 - msg.length % 136) 0 ++ [0x80]

/-- Split a byte list into 136-byte blocks. -/
def toSBlocks : List UInt8 → List SBlock
  | [] => []
  | b :: bs => SBlock.ofBytes ((b :: bs).take 136) :: toSBlocks ((b :: bs).drop 136)
termination_by l => l.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- The bytes of a block list. -/
def sBlocksToBytes (β : List SBlock) : List UInt8 := β.flatMap SBlock.toBytes

/-- Undo the SHAKE padding of a padded byte list (arbitrary on other inputs). -/
def stripShakePad (bs : List UInt8) : List UInt8 :=
  match bs.reverse with
  | 0x9F :: rest => rest.reverse
  | _ :: rest => (((rest.dropWhile (· = 0)).drop 1)).reverse
  | [] => []

/-- The SHAKE256 padding of a message into blocks. -/
def shakePad (msg : List UInt8) : List SBlock := toSBlocks (shakePadBytes msg)

/-- The SHAKE256 decoder: strip the padding, and accept when it pads back. -/
def shakeUnpad (β : List SBlock) : Option (List UInt8) :=
  let msg := stripShakePad (sBlocksToBytes β)
  if shakePad msg = β then some msg else none

/-- **The SHAKE256 padding**, with its decoder. -/
def shakePadding : Padding (List UInt8) SBlock := ⟨shakePad, shakeUnpad⟩

end Common

namespace LeanVM

open LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- The 200 bytes of a Keccak state, as `common` splits them for SHAKE256-320: byte `8i + k` is
byte `k` of lane `i`, little-endian. -/
def SState.toRpm (s : KeccakState) : Common.SState :=
  Common.SState.ofBytes (s.toList.flatMap wordBytes)

/-- The lane state of 200 bytes: lane `i` is bytes `8i` to `8i + 7`, little-endian. -/
def SState.ofRpm (x : Common.SState) : KeccakState :=
  Vector.ofFn fun i : Fin 25 ↦ littleEndianLane x.toBytes i

/-- A digest of 40 bytes as five little-endian words. -/
def Digest320.ofRpm (d : Common.SDigest) : LeanPcs.Digest320 := LeanPcs.digestOfBytes d.toList

/-- The 40 bytes of a digest. -/
def Digest320.toRpm (d : LeanPcs.Digest320) : Common.SDigest :=
  Vector.ofFn fun i : Fin 40 ↦ (LeanPcs.digestBytes d).getD i 0

/-- A query on the bytes of the states, split for SHAKE256-320. -/
def permQueryToS : Common.PermutationQuery KeccakState → Common.PermutationQuery Common.SState
  | .forward x => .forward (SState.toRpm x)
  | .inverse y => .inverse (SState.toRpm y)

end LeanVM

end
