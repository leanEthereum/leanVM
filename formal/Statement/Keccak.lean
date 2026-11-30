module

public import EthLib.Cryptography.Hash.Keccak
public import Mathlib.Data.Nat.Notation

/-!
# Keccak

Keccak-f[1600] and Keccak-256 are EthLib's (`EthLib.Cryptography.Hash.Keccak`, FIPS 202), carried to
leanVM's layout of the state. leanVM's state is `KeccakState`: `25` lanes of `64` bits, lane
`x + 5y` at index `x + 5y`, as in EthLib's `State`, whose field `a(x+5y)` holds that lane
(`stateToEthLib`, `stateOfEthLib`).

* `keccakF1600` is EthLib's `keccakF`. `keccak256With π` is EthLib's Keccak-256 sponge over a
  permutation `π` of leanVM's state, in any monad, its digest as four lanes; `keccak256` is it over
  Keccak-f[1600].
* The Keccak GKR circuit (`Verifier/Keccak.lean`, `Prover/`) runs the rounds one at a time, and
  reads the round constants, the rotation offsets and the lane permutation as data. They are
  EthLib's: `keccakRC` is `RC`, `keccakRho` is `RHO`, `keccakPi` is where EthLib's `pi` moves a
  lane, and `Keccak.round` is EthLib's θ, ρ, π and χ, then ι with the round constant it is given.

Keccak-256 here is Keccak-256 as Ethereum computes it: rate `136` bytes, the message padded with
`0x01 ‖ 0^* ‖ 0x80` (FIPS 202's SHA3-256 would put `0x06` first).
-/

@[expose] public section

namespace LeanVM.Semantics

open EthLib.Cryptography.Hash.Keccak (State)

/-! ### The state -/

/-- A Keccak state: `25` lanes of `64` bits, lane `x + 5y` at index `x + 5y`. -/
abbrev KeccakState := Vector UInt64 25

/-- leanVM's Keccak state as EthLib's: lane `x + 5y`, at index `x + 5y`, in the field `a(x+5y)`. -/
def stateToEthLib (s : KeccakState) : State :=
  ⟨s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7], s[8], s[9], s[10], s[11], s[12], s[13], s[14],
    s[15], s[16], s[17], s[18], s[19], s[20], s[21], s[22], s[23], s[24]⟩

/-- EthLib's Keccak state as leanVM's. -/
def stateOfEthLib (s : State) : KeccakState :=
  #v[s.a0, s.a1, s.a2, s.a3, s.a4, s.a5, s.a6, s.a7, s.a8, s.a9, s.a10, s.a11, s.a12, s.a13, s.a14,
    s.a15, s.a16, s.a17, s.a18, s.a19, s.a20, s.a21, s.a22, s.a23, s.a24]

/-- leanVM's layout, carried to EthLib's and back, is unchanged. -/
theorem stateOfEthLib_stateToEthLib (s : KeccakState) : stateOfEthLib (stateToEthLib s) = s := by
  apply Vector.ext
  intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ => exact rfl
  | _ + 25, h => exact absurd h (Nat.not_lt.2 (Nat.le_add_left 25 _))

/-- EthLib's layout, carried to leanVM's and back, is unchanged. -/
theorem stateToEthLib_stateOfEthLib (s : State) : stateToEthLib (stateOfEthLib s) = s := rfl

namespace Keccak

/-- Lane `i` of a state, `0` past the end. -/
def lane (a : KeccakState) (i : ℕ) : UInt64 := a.toArray.getD i 0

end Keccak

end LeanVM.Semantics

namespace LeanVM.Parameters

open EthLib.Cryptography.Hash.Keccak (RC RHO pi)
open LeanVM.Semantics

/-! ### The constants of the rounds -/

/-- The round constants of the `24` rounds: EthLib's `RC`. -/
def keccakRC : List UInt64 := RC.toList

/-- The rotation of each lane in ρ, by index `x + 5y`: EthLib's `RHO`. -/
def keccakRho : List ℕ := RHO.toList.map UInt64.toNat

/-- Where π moves lane `i < 25`: π, EthLib's `pi`, applied to the state whose lane `j` holds `j`,
holds `i` at this index. Its value at `i ≥ 25` is never read. -/
def keccakPi (i : ℕ) : ℕ :=
  (stateOfEthLib (pi (stateToEthLib (Vector.ofFn fun j : Fin 25 ↦ j.val.toUInt64)))).toList.idxOf
    i.toUInt64

end LeanVM.Parameters

namespace LeanVM.Semantics

open EthLib.Cryptography.Hash.Keccak (State theta rho pi chi keccakF)

/-! ### Keccak-f[1600] -/

namespace Keccak

/-- One round with the round constant `rc`: EthLib's θ, ρ, π and χ, then ι, which XORs `rc` into
lane `0`. With `rc` the constant of round `i` (`keccakRC`), it is EthLib's `round i`. -/
def round (a : KeccakState) (rc : UInt64) : KeccakState :=
  stateOfEthLib ((chi (pi (rho (theta (stateToEthLib a))))).xorLane 0 rc)

end Keccak

/-- **Keccak-f[1600]**: EthLib's `keccakF`. -/
def keccakF1600 (a : KeccakState) : KeccakState := stateOfEthLib (keccakF (stateToEthLib a))

end LeanVM.Semantics

namespace LeanVM.Protocol

open LeanVM.Semantics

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

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **Keccak-256 over a permutation `π`**, in any monad: EthLib's sponge over `π`, each state
carried to leanVM's layout and back; the digest's `32` bytes read as four words. -/
def keccak256With (data : List UInt8) : m Digest256 := do
  let bytes ← EthLib.Cryptography.Hash.Keccak.keccak256With
    (fun s ↦ stateToEthLib <$> π (stateOfEthLib s)) ⟨data.toArray⟩
  pure (Vector.ofFn fun i : Fin 4 ↦ littleEndianLane bytes.toList i)

end With

/-- **Keccak-256 of a byte string**: Keccak-256 over Keccak-f[1600]. -/
def keccak256 (data : List UInt8) : Digest256 :=
  Id.run (keccak256With (fun s ↦ pure (keccakF1600 s)) data)

end KeccakHash

end LeanVM.Protocol
