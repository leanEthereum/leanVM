module

public import Spec.Prover.KeccakLayer
public import Bridge.ProverAsm.Statement.Transcript.Layout

/-!
# What the prover's Keccak entry points compute

The values the machine-code contracts of `Keccak/Contracts.lean` state, on the specification's
Keccak (`Spec/Keccak.lean`): `keccakF1600`, the sponge `absorbWith` and the round's linear part
`Keccak.linear`. Each follows the Rust function it specifies (`crates/keccak256/src/lanes.rs`,
`positions.rs`, `crates/prover/pcs/src/merkle.rs`):

- `lanesOf`: a `[u64; 25]` in memory, its 200 bytes as 25 little-endian lanes (`lanesBytes` is the
  converse).
- `spongeFrom state data`: `hash_from_state(data, state)`, the sponge continued from `state` on
  `data`'s whole blocks and its padded last block, the first four lanes. From the zero state it is
  `keccak256`.
- `hashMany data len state n`: `hash_many_from_state_uninit`, the digests' bytes of the `n` inputs of
  `len` bytes in `data`, each `spongeFrom state`.
- `firstPassing template pos start stop mask`: `first_nonce` with the tested lane `grindLane`, the
  first nonce of `start ..< stop` that, XORed into lane `pos` of `template`, leaves lane
  `grindLane` of the permuted state zero under `mask`.
- `linearSliced bytes`: `positions::linear` on 1600 positions of `[u64; 8]`, 512 states bit-sliced
  (`unslice`, `slice`), each state's `Keccak.linear`.
- `leafDigests`: `LeafHasher::hash`, one `spongeFrom state` per row of its image (`leafImage`).
-/

@[expose] public section

namespace ProverAsm.Statement.Keccak

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- The state of the 25 little-endian words of `bytes`: a `[u64; 25]` read from memory. -/
def lanesOf (bytes : List UInt8) : KeccakState :=
  Vector.ofFn fun i : Fin 25 ↦ littleEndianLane bytes i.val

/-! ## The sponge -/

/-- **`hash_from_state(data, state)`**: `data` absorbed from `state` over `keccakF1600`, its whole
blocks of `rate` bytes and then its padded last block, and the first four lanes of the state. From
the zero state it is `keccak256` (`ProverAsm.Model.Keccak.Contract.spongeFrom_zero`, in the proofs'
package). -/
def spongeFrom (state : KeccakState) (data : List UInt8) : Digest256 :=
  let s := Id.run (absorbWith (m := Id) (fun s ↦ pure (keccakF1600 s)) (data.length / rate) state data)
  #v[Keccak.lane s 0, Keccak.lane s 1, Keccak.lane s 2, Keccak.lane s 3]

/-- Input `i` of inputs of `len` bytes laid end to end: `data[i * len..][..len]`. -/
def chunk (data : List UInt8) (len i : Nat) : List UInt8 := (data.drop (i * len)).take len

/-- **`hash_many_from_state_uninit(data, len, state, out)`** with `n` digests: the 32 bytes of
`spongeFrom state` of each of the `n` inputs of `len` bytes, in order. -/
def hashMany (data : List UInt8) (len : Nat) (state : KeccakState) (n : Nat) : List UInt8 :=
  (List.range n).flatMap fun i ↦ digestBytes (spongeFrom state (chunk data len i))

/-! ## The proof-of-work search -/

/-- `st[pos] ^= w`. -/
def xorLane (a : KeccakState) (pos : Nat) (w : UInt64) : KeccakState :=
  Vector.ofFn fun i ↦ if i.val = pos then a[i] ^^^ w else a[i]

/-- The lane `first_nonce` tests: `out = 3`, the fourth lane, the only value the prover's grind
passes (`fiat_shamir_prover`'s `FiatShamirState::grind`); the pinned code is specialised to it. -/
def grindLane : Nat := 3

/-- `nonce`, XORed into lane `pos` of `template`, leaves lane `grindLane` of the permuted state zero
under `mask`. -/
def noncePasses (template : KeccakState) (pos : Nat) (mask nonce : UInt64) : Bool :=
  (Keccak.lane (keccakF1600 (xorLane template pos nonce)) grindLane &&& mask) == 0

/-- **`first_nonce(template, pos, start..stop, grindLane, mask)`**: the first nonce of
`start ..< stop` that passes, `none` if none does. -/
def firstPassing (template : KeccakState) (pos : Nat) (start stop mask : UInt64) : Option UInt64 :=
  ((List.range (stop.toNat - start.toNat)).map fun i ↦ start + i.toUInt64).find?
    (noncePasses template pos mask)

/-! ## The round's linear part on bit-sliced states -/

/-- Byte length of 1600 positions of `[u64; 8]`. -/
def positionsBytes : Nat := 1600 * 64

/-- Bit `b < 512` of position `j` of 1600 positions of `[u64; 8]`: bit `b % 64` of word `b / 64`,
position `j` the 64 bytes from `64 j`. -/
def slicedBit (bytes : List UInt8) (j b : Nat) : Bool :=
  (littleEndianLane bytes (8 * j + b / 64)).toNat.testBit (b % 64)

/-- The word whose bit `t < 64` is `f t`. -/
def wordOfBits (f : Nat → Bool) : UInt64 :=
  ((List.range 64).map fun t ↦ if f t then 2 ^ t else 0).sum.toUInt64

/-- State `b < 512` of the positions in `bytes`: its bit `j` (`KeccakGkr.bitOf`, bit `j % 64` of
lane `j / 64`) is bit `b` of position `j`. -/
def unslice (bytes : List UInt8) (b : Nat) : KeccakState :=
  Vector.ofFn fun l : Fin 25 ↦ wordOfBits fun z ↦ slicedBit bytes (64 * l.val + z) b

/-- The bytes of 1600 positions of `[u64; 8]` whose bit `b` of position `j` is bit `j` of
`states b`. -/
def slice (states : Nat → KeccakState) : List UInt8 :=
  (List.range 1600).flatMap fun j ↦ (List.range 8).flatMap fun w ↦
    wordBytes (wordOfBits fun t ↦ LeanVM.Prover.KeccakGkr.bitOf (states (64 * w + t)) j)

/-- **`positions::linear(a, out, xor)` on `[u64; 8]`** with the lane-wise XOR: each of the 512
bit-sliced states of `a` through `Keccak.linear`, bit-sliced back. -/
def linearSliced (bytes : List UInt8) : List UInt8 :=
  slice fun b ↦ Keccak.linear (unslice bytes b)

/-! ## The Merkle leaves -/

/-- `STAGE_TILE_BYTES`: the staging tile of `LeafHasher::hash`, `16 << 10` bytes. -/
def stageTileBytes : Nat := 16 * 1024

/-- The image a leaf hashes of a row of `rowBytes`: the row itself (`Direct`), or (`Staged`) its
last `min rowBytes image` bytes at the end of `image` zero bytes. -/
def leafImage (staged : Bool) (rowBytes image : Nat) (row : List UInt8) : List UInt8 :=
  if staged then
    let kept := min rowBytes image
    List.replicate (image - kept) 0 ++ row.drop (rowBytes - kept)
  else row

/-- **`LeafHasher::hash(rows, out)`** on `n` rows of `rowBytes`: the 32 bytes of `spongeFrom state`
of each row's image, in order. -/
def leafDigests (staged : Bool) (rowBytes image : Nat) (state : KeccakState) (rows : List UInt8)
    (n : Nat) : List UInt8 :=
  (List.range n).flatMap fun i ↦
    digestBytes (spongeFrom state (leafImage staged rowBytes image (chunk rows rowBytes i)))

end ProverAsm.Statement.Keccak

end
