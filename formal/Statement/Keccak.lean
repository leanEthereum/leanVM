module

public import EthLib.Cryptography.Hash.Keccak.Rounds
public import EthLib.Cryptography.Hash.Keccak.State
public import EthLib.Cryptography.Hash.Keccak.Steps
public import Mathlib.Data.Nat.Notation

/-!
# Keccak

The Keccak state, Keccak-f[1600] and Keccak-256 are EthLib's (`EthLib.Cryptography.Hash.Keccak`,
FIPS 202): `State`, `keccakF`, and `keccak256With π`, EthLib's Keccak-256 sponge over a permutation
`π` in any monad, here with its digest read as four lanes; `keccak256` is it over Keccak-f[1600].

The Keccak GKR circuit (`Verifier/Keccak.lean`, `Prover/`) runs the rounds one at a time, and reads
the round constants, the rotation offsets and the lane permutation as data. They are EthLib's:
`keccakRC` is `RC`, `keccakRho` is `RHO`, `keccakPi` is `piTarget`, and `Keccak.round` is EthLib's
θ, ρ, π and χ, then ι with the round constant it is given.

Keccak-256 here is Keccak-256 as Ethereum computes it: rate `136` bytes, the message padded with
`0x01 ‖ 0^* ‖ 0x80` (FIPS 202's SHA3-256 would put `0x06` first).
-/
@[expose] public section

namespace LeanVM.Parameters

open EthLib.Cryptography.Hash.Keccak (RC RHO piTarget)

/-! ### The constants of the rounds -/

/-- The round constants of the `24` rounds: EthLib's `RC`. -/
def keccakRC : List UInt64 := RC.toList

/-- The rotation of each lane in ρ, by index `x + 5y`: EthLib's `RHO`. -/
def keccakRho : List ℕ := RHO.toList.map UInt64.toNat

/-- Where π moves lane `i < 25`: EthLib's `piTarget`. Its value at `i ≥ 25` is never read. -/
def keccakPi (i : ℕ) : ℕ :=
  if h : i < 25 then (piTarget ⟨i, h⟩).val else 0

end LeanVM.Parameters

namespace LeanVM.Semantics

open EthLib.Cryptography.Hash.Keccak (State theta rho pi chi iotaWith)

namespace Keccak

/-- One round with the round constant `rc`: EthLib's θ, ρ, π and χ, then ι with `rc`
(`iotaWith`). With `rc` the constant of round `i` (`keccakRC`), it is EthLib's `round i`. -/
def round (a : State) (rc : UInt64) : State :=
  iotaWith rc (chi (pi (rho (theta a))))

end Keccak

end LeanVM.Semantics

namespace LeanVM.Protocol

open EthLib.Cryptography.Hash.Keccak (State keccakF)

/-- A Keccak-256 digest: its `32` bytes as four little-endian 64-bit words, the first four lanes of
the last state. -/
abbrev Digest256 := Vector UInt64 4

namespace KeccakHash

/-! ### The parameters of Keccak-256 -/

/-- `RATE`: a block is `136` bytes, `17` lanes (EthLib's `RATE_256`). -/
def rate : ℕ := 136

/-- `PAD_FIRST`: the padding's first byte, after the message (pad10*1's first bit). -/
def padFirst : UInt8 := 0x01

/-- `PAD_LAST`: the padding's last byte, the block's last (pad10*1's last bit). -/
def padLast : UInt8 := 0x80

/-! ### Bytes of words and digests -/

/-- The little-endian 64-bit word of bytes `8i` to `8i + 7` of a byte string, missing bytes
`0`. -/
def littleEndianLane (bytes : List UInt8) (i : ℕ) : UInt64 :=
  (List.range 8).foldl (fun acc k ↦ acc ||| ((bytes.getD (8 * i + k) 0).toUInt64 <<<
      (8 * k).toUInt64)) 0

/-- The eight little-endian bytes of a 64-bit word. -/
def wordBytes (w : UInt64) : List UInt8 :=
  (List.range 8).map fun k ↦ (w >>> (8 * k).toUInt64).toUInt8

/-- The 32 bytes of a digest: its words, little-endian. -/
def digestBytes (digest : Digest256) : List UInt8 := digest.toList.flatMap wordBytes

/-! ### Keccak-256 -/

section With

variable {m : Type → Type} [Monad m] (π : State → m State)

/-- **Keccak-256 over a permutation `π`**, in any monad: EthLib's sponge over `π`; the digest's
`32` bytes read as four words. -/
def keccak256With (data : List UInt8) : m Digest256 := do
  let bytes ← EthLib.Cryptography.Hash.Keccak.keccak256With π ⟨data.toArray⟩
  pure (Vector.ofFn fun i : Fin 4 ↦ littleEndianLane bytes.toList i)

end With

/-- **Keccak-256 of a byte string**: Keccak-256 over Keccak-f[1600]. -/
def keccak256 (data : List UInt8) : Digest256 :=
  Id.run (keccak256With (fun s ↦ pure (keccakF s)) data)

end KeccakHash

end LeanVM.Protocol
