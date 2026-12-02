module

/-!
# Keccak

Keccak-f[1600] as leanVM computes it, and Keccak-256 over any permutation of its state, in any
monad (`keccak256With`), the deployed one over Keccak-f[1600] (`keccak256`). Every party hashes with
Keccak-256 over the permutation it is given, `π` in the model (`Probability.lean`). The
permutation's state is one type throughout, `KeccakState`: `25` lanes of `64` bits, lane `x + 5y`
at index `x + 5y`.

The hash is Keccak-256 as Ethereum computes it: rate `136` bytes, the message padded with
`0x01 ‖ 0^* ‖ 0x80` (FIPS 202's SHA3-256 would put `0x06` first).
-/

@[expose] public section

/-- Two functions on `Fin n` are equal when they agree at each point, which is decidable when each
value's equality is. The structures that hold such functions (instructions, cells, keys,
signatures) derive their equality from it (`attribute [local instance]`). -/
@[instance_reducible] def decEqFinFunction {n : Nat} {β : Fin n → Type} [∀ i, DecidableEq (β i)] :
    DecidableEq ((i : Fin n) → β i) := fun f g ↦
  decidable_of_iff (∀ i, f i = g i) ⟨funext, fun h _ ↦ h ▸ rfl⟩

namespace LeanVM.Parameters

/-- The round constants of the `24` rounds. -/
def keccakRC : List UInt64 := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
  0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- The rotation of each lane, by index `x + 5y`. -/
def keccakRho : List Nat :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

/-- The lane permutation: where lane `i = x + 5y` lands,
`⌊i/5⌋ + 5 · ((2 · (i % 5) + 3 · ⌊i/5⌋) % 5)`. -/
def keccakPi (i : Nat) : Nat := i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)

end LeanVM.Parameters

namespace LeanVM.Semantics

open LeanVM.Parameters

/-! ### Keccak-f[1600] -/

/-- A Keccak state: `25` lanes of `64` bits, lane `x + 5y` at index `x + 5y`. -/
abbrev KeccakState := Vector UInt64 25

namespace Keccak

/-- Lane `i` of a state, `0` past the end. -/
def lane (a : KeccakState) (i : Nat) : UInt64 := a.toArray.getD i 0

/-- Rotate a lane left by `n < 64` bits. -/
def rot (x : UInt64) (n : Nat) : UInt64 :=
  if n = 0 then x else (x <<< n.toUInt64) ||| (x >>> (64 - n).toUInt64)

/-- One round of Keccak-f[1600] with the round constant `rc`: θ, then ρ and π
(`b[keccakPi i] = rot a[i] keccakRho[i]`), then χ and ι. -/
def round (a : KeccakState) (rc : UInt64) : KeccakState :=
  let c : Vector UInt64 5 := Vector.ofFn fun x ↦
    lane a x ^^^ lane a (x + 5) ^^^ lane a (x + 10) ^^^ lane a (x + 15) ^^^ lane a (x + 20)
  let cAt := fun x ↦ c.toArray.getD x 0
  -- θ: `a[i] ^^^ c[(i + 4) % 5] ^^^ rot c[(i + 1) % 5] 1`
  let a : KeccakState := Vector.ofFn fun i ↦
    lane a i ^^^ cAt ((i.val + 4) % 5) ^^^ rot (cAt ((i.val + 1) % 5)) 1
  -- ρ and π
  let b : KeccakState := (List.range 25).foldl
    (fun b i ↦ b.setIfInBounds (keccakPi i) (rot (lane a i) (keccakRho.getD i 0)))
    (Vector.replicate 25 0)
  -- χ
  let a : KeccakState := Vector.ofFn fun i ↦
    lane b i ^^^ (~~~ lane b (i.val - i.val % 5 + (i.val + 1) % 5) &&&
      lane b (i.val - i.val % 5 + (i.val + 2) % 5))
  -- ι
  a.setIfInBounds 0 (lane a 0 ^^^ rc)

end Keccak

/-- **Keccak-f[1600]**: the `24` rounds. -/
def keccakF1600 (a : KeccakState) : KeccakState := keccakRC.foldl Keccak.round a

end LeanVM.Semantics

namespace LeanVM.Protocol

open LeanVM.Parameters LeanVM.Semantics

/-- A Keccak-256 digest: its `32` bytes as four little-endian 64-bit words, the first four lanes of
the last state. -/
abbrev Digest256 := Vector UInt64 4

namespace KeccakHash

/-! ### Keccak-256 -/

/-- The rate: a block is `136` bytes, `17` lanes. -/
def rate : Nat := 136

/-- The padding's first byte, after the message. -/
def padFirst : UInt8 := 0x01

/-- The padding's last byte, the block's last. -/
def padLast : UInt8 := 0x80

/-- The little-endian 64-bit word of bytes `8i` to `8i + 7` of a byte string, missing bytes
`0`. -/
def littleEndianLane (bytes : List UInt8) (i : Nat) : UInt64 :=
  (List.range 8).foldl (fun acc k ↦ acc ||| ((bytes.getD (8 * i + k) 0).toUInt64 <<<
      (8 * k).toUInt64)) 0

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- Absorb one block of `136` bytes with the permutation `π`: XOR its `17` lanes into the rate,
then permute. -/
def absorbBlockWith (state : KeccakState) (block : List UInt8) : m KeccakState :=
  π (Vector.ofFn fun i ↦
    if i.val < 17 then Keccak.lane state i ^^^ littleEndianLane block i else Keccak.lane state i)

/-- The last block: the remaining `0` to `135` bytes, `padFirst` after them, zeros, and
`padLast` XORed into the block's last byte (one byte `0x81` when `135` bytes remain). -/
def padBlock (remainingBytes : List UInt8) : List UInt8 :=
  ((remainingBytes ++ List.replicate (rate - remainingBytes.length) 0).modify
      remainingBytes.length (· ^^^ padFirst)).modify (rate - 1) (· ^^^ padLast)

/-- Absorb `data` into `state` with `π`: `wholeBlockCount` whole blocks of `136` bytes, then the
padded last block, which holds the remaining `0` to `135` bytes. -/
def absorbWith : (wholeBlockCount : Nat) → KeccakState → List UInt8 → m KeccakState
  | 0, state, data => absorbBlockWith π state (padBlock data)
  | wholeBlockCount + 1, state, data => do
    let state ← absorbBlockWith π state (data.take rate)
    absorbWith wholeBlockCount state (data.drop rate)

/-- **Keccak-256 over a permutation `π`**, in any monad: `⌊len/136⌋` whole blocks, then the
padded last one, from the zero state; the digest is the first four lanes. -/
def keccak256With (data : List UInt8) : m Digest256 := do
  let state ← absorbWith π (data.length / rate) (Vector.replicate 25 0) data
  pure #v[Keccak.lane state 0, Keccak.lane state 1, Keccak.lane state 2, Keccak.lane state 3]

end With

/-- **Keccak-256 of a byte string**: Keccak-256 over Keccak-f[1600]. -/
def keccak256 (data : List UInt8) : Digest256 :=
  Id.run (keccak256With (fun s ↦ pure (keccakF1600 s)) data)

/-! ### Bytes of words and digests -/

/-- The eight little-endian bytes of a 64-bit word. -/
def wordBytes (w : UInt64) : List UInt8 :=
  (List.range 8).map fun k ↦ (w >>> (8 * k).toUInt64).toUInt8

/-- The 32 bytes of a digest: its words, little-endian. -/
def digestBytes (digest : Digest256) : List UInt8 := digest.toList.flatMap wordBytes

end KeccakHash

end LeanVM.Protocol
