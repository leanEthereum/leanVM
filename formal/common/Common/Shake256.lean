module

public import Statement.HashSignatures

/-!
# SHAKE256 over a permutation

SHAKE256 (FIPS 202) over a permutation `π` of the Keccak state in any monad
(`HashSig.OverPermutation.shake256`), which the schemes' signers derive their secrets with
(`lean_xmss/LeanXmss/Signer.lean`, `lean_sphincs/LeanSphincs/Signer.lean`). The verifiers do not
use it.
-/

@[expose] public section

namespace HashSig.OverPermutation

open LeanVM.Semantics (KeccakState)

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

open LeanVM.Protocol.KeccakHash (rate absorbBlockWith wordBytes)

open LeanVM.Protocol.KeccakHash (rate absorbBlockWith wordBytes)

/-- SHAKE256's last block: the remaining `0` to `135` bytes, `0x1F` after them, zeros, and `0x80`
XORed into the block's last byte. -/
def shakePadBlock (remainingBytes : List UInt8) : List UInt8 :=
  ((remainingBytes ++ List.replicate (rate - remainingBytes.length) 0).modify
      remainingBytes.length (· ^^^ 0x1F)).modify (rate - 1) (· ^^^ 0x80)

/-- Absorb `data` with SHAKE256's padding: `wholeBlockCount` whole blocks, then the padded last
block. -/
def shakeAbsorbWith : (wholeBlockCount : Nat) → KeccakState → List UInt8 → m KeccakState
  | 0, state, data => absorbBlockWith π state (shakePadBlock data)
  | wholeBlockCount + 1, state, data => do
    let state ← absorbBlockWith π state (data.take rate)
    shakeAbsorbWith wholeBlockCount state (data.drop rate)

/-- A state's rate, its first `136` bytes. -/
def rateBytes (state : KeccakState) : List UInt8 :=
  (List.range 17).flatMap fun i ↦ wordBytes (LeanVM.Semantics.Keccak.lane state i)

/-- The rate of `state`, then `more` times `π` and the rate of the new state. -/
def squeezeWith : (more : Nat) → KeccakState → m (List UInt8)
  | 0, state => pure (rateBytes state)
  | more + 1, state => do
    let rest ← squeezeWith more (← π state)
    pure (rateBytes state ++ rest)

/-- **SHAKE256** (FIPS 202) over the permutation `π`: the first `outputBytes` bytes of its
output. -/
def shake256 (input : HashInput) (outputBytes : Nat) : m (List UInt8) := do
  let state ← shakeAbsorbWith π (input.length / rate) (Vector.replicate 25 0) input
  return (← squeezeWith π ((outputBytes - 1) / rate) state).take outputBytes

end HashSig.OverPermutation

end
