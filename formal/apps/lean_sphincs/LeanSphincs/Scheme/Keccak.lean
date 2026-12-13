module

public import Mathlib.Data.Nat.Notation
public import LeanSphincs.Model.RandomPermutationModel

/-!
# Keccak

Keccak-f[1600], and Keccak-256 over any permutation of the Keccak state (`keccak256With`; `keccak256`
over Keccak-f[1600]). The hash is Keccak-256 as Ethereum computes it: rate 136 bytes, the message
padded with `0x01 ‖ 0^* ‖ 0x80`.
-/

@[expose] public section

namespace leanSphincs.Keccak

open Model

def keccakRC : List UInt64 := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
  0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- The rotation of each lane, by index `x + 5y`. -/
def keccakRho : List ℕ :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

/-- The lane permutation: where lane `i = x + 5y` lands. -/
def keccakPi (i : ℕ) : ℕ := i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)

/-! ### Keccak-f[1600] -/

def lane (a : KeccakState) (i : ℕ) : UInt64 := a.toArray.getD i 0

/-- Rotate a lane left by `n < 64` bits. -/
def rot (x : UInt64) (n : ℕ) : UInt64 :=
  if n = 0 then x else (x <<< n.toUInt64) ||| (x >>> (64 - n).toUInt64)

/-- A round's linear part: θ, then ρ and π (`b[keccakPi i] = rot a[i] keccakRho[i]`). -/
def linear (a : KeccakState) : KeccakState :=
  let c : Vector UInt64 5 := Vector.ofFn fun x ↦
    lane a x ^^^ lane a (x + 5) ^^^ lane a (x + 10) ^^^ lane a (x + 15) ^^^ lane a (x + 20)
  let cAt := fun x ↦ c.toArray.getD x 0
  -- θ
  let a : KeccakState := Vector.ofFn fun i ↦
    lane a i ^^^ cAt ((i.val + 4) % 5) ^^^ rot (cAt ((i.val + 1) % 5)) 1
  -- ρ and π
  (List.range 25).foldl
    (fun b i ↦ b.setIfInBounds (keccakPi i) (rot (lane a i) (keccakRho.getD i 0)))
    (Vector.replicate 25 0)

/-- One round of Keccak-f[1600] with the round constant `rc`: the linear part, then χ and ι. -/
def round (a : KeccakState) (rc : UInt64) : KeccakState :=
  let b := linear a
  -- χ
  let a : KeccakState := Vector.ofFn fun i ↦
    lane b i ^^^ (~~~ lane b (i.val - i.val % 5 + (i.val + 1) % 5) &&&
      lane b (i.val - i.val % 5 + (i.val + 2) % 5))
  -- ι
  a.setIfInBounds 0 (lane a 0 ^^^ rc)

def keccakF1600 (a : KeccakState) : KeccakState := keccakRC.foldl round a

/-- A Keccak-256 digest: its 32 bytes as four little-endian 64-bit words. -/
abbrev Digest256 := Vector UInt64 4

/-! ### Keccak-256 -/

/-- The rate: a block is 136 bytes, 17 lanes. -/
def rate : ℕ := 136

def padFirst : UInt8 := 0x01

def padLast : UInt8 := 0x80

def littleEndianLane (bytes : List UInt8) (i : ℕ) : UInt64 :=
  (List.range 8).foldl (fun acc k ↦ acc ||| ((bytes.getD (8 * i + k) 0).toUInt64 <<<
      (8 * k).toUInt64)) 0

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

def absorbBlockWith (state : KeccakState) (block : List UInt8) : m KeccakState :=
  π (Vector.ofFn fun i ↦
    if i.val < 17 then lane state i ^^^ littleEndianLane block i else lane state i)

/-- The last block: the remaining 0 to 135 bytes, the padding's first byte `first`, zeros, and
`padLast` XORed into the last byte. -/
def padBlock (first : UInt8) (remainingBytes : List UInt8) : List UInt8 :=
  ((remainingBytes ++ List.replicate (rate - remainingBytes.length) 0).modify
      remainingBytes.length (· ^^^ first)).modify (rate - 1) (· ^^^ padLast)

/-- Absorb `data` into `state` with `π`: `wholeBlockCount` whole blocks of 136 bytes, then the padded
last block. -/
def absorbWith (first : UInt8) : (wholeBlockCount : ℕ) → KeccakState → List UInt8 → m KeccakState
  | 0, state, data => absorbBlockWith π state (padBlock first data)
  | wholeBlockCount + 1, state, data => do
    let state ← absorbBlockWith π state (data.take rate)
    absorbWith first wholeBlockCount state (data.drop rate)

def keccak256With (data : List UInt8) : m Digest256 := do
  let state ← absorbWith π padFirst (data.length / rate) (Vector.replicate 25 0) data
  pure #v[lane state 0, lane state 1, lane state 2, lane state 3]

end With

def keccak256 (data : List UInt8) : Digest256 :=
  Id.run (keccak256With (fun s ↦ pure (keccakF1600 s)) data)

/-! ### Bytes of words and digests -/

def wordBytes (w : UInt64) : List UInt8 :=
  (List.range 8).map fun k ↦ (w >>> (8 * k).toUInt64).toUInt8

def digestBytes (digest : Digest256) : List UInt8 := digest.toList.flatMap wordBytes

end leanSphincs.Keccak
