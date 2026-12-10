module

public import LeanSphincs.Scheme.Keccak

/-!
# SHAKE256, read to any length

SHAKE256 (FIPS 202) over any permutation of the Keccak state (`shake256With`; `shake256` over
Keccak-f[1600]): the sponge of Keccak-256 with the padding `0x1F ‖ 0^* ‖ 0x80` and an output of any
length. Reading `L ≥ 1` bytes of an `n`-byte message applies the permutation
`⌊n / 136⌋ + 1 + ⌊(L - 1) / 136⌋` times.
-/

@[expose] public section

namespace leanSphincs.Keccak

open Model

/-- SHAKE256's first padding byte (FIPS 202, Sections 6.2 and B.2). -/
def shakePadFirst : UInt8 := 0x1F

/-- The rate of a state, its first 136 bytes: byte `8i + k` is byte `k` of lane `i`. -/
def rateBytes (state : KeccakState) : Vector UInt8 136 :=
  Vector.ofFn fun j : Fin 136 ↦ (wordBytes (Keccak.lane state (j.val / 8))).getD (j.val % 8) 0

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- Squeezing: the rate of the state, then `more` times the permutation and the rate of the new
state. -/
def squeezeWith : (more : ℕ) → KeccakState → m (List (Vector UInt8 136))
  | 0, state => pure [rateBytes state]
  | more + 1, state => do
    let next ← π state
    let rest ← squeezeWith more next
    pure (rateBytes state :: rest)

/-- SHAKE256 over a permutation `π`, read to `outputBytes` bytes: absorb the padded message, squeeze
`⌊(outputBytes - 1) / 136⌋ + 1` blocks and keep their first `outputBytes` bytes. -/
def shake256With (data : List UInt8) (outputBytes : ℕ) : m (Vector UInt8 outputBytes) := do
  let state ← absorbWith π shakePadFirst (data.length / rate) (Vector.replicate 25 0) data
  let blocks ← squeezeWith π ((outputBytes - 1) / rate) state
  pure (Vector.ofFn fun j : Fin outputBytes ↦ (blocks.flatMap Vector.toList).getD j.val 0)

end With

/-- SHAKE256 read to `outputBytes` bytes, over Keccak-f[1600]. -/
def shake256 (data : List UInt8) (outputBytes : ℕ) : Vector UInt8 outputBytes :=
  Id.run (shake256With (fun s ↦ pure (keccakF1600 s)) data outputBytes)

end leanSphincs.Keccak
