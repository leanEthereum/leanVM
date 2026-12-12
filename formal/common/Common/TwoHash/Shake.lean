module

public import Common.MonadMorphism
public import Statement.HashSignatures

/-!
# Keccak-256 and SHAKE256 with the padding byte a parameter

Both functions absorb the same way and differ only in the padding's first byte (`0x01`, `0x1F`):
`absorbWith π first` absorbs with either; `rateBytes` reads a state's rate as a vector;
`squeezeWith` and `shake256With` read SHAKE256's output block by block. The statement's
functions (`LeanVM.Protocol.KeccakHash.absorbWith`, `HashSig.OverPermutation.shakeAbsorbWith`) are
these (`keccakAbsorbWith_eq`, `shakeAbsorbWith_eq`); `Common.TwoHash.Lanes` relates the rest.
Each commutes with a monad morphism (`shake256_natural`).
-/

@[expose] public section

namespace Common.TwoHash.Lane

open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol.KeccakHash (rate padFirst padLast littleEndianLane absorbBlockWith wordBytes)

/-- SHAKE256's first padding byte (FIPS 202, Sections 6.2 and B.2). -/
def shakePadFirst : UInt8 := 0x1F

/-- The rate of a state, its first 136 bytes: byte `8i + k` is byte `k` of lane `i`. -/
def rateBytes (state : KeccakState) : Vector UInt8 136 :=
  Vector.ofFn fun j : Fin 136 ↦
    (wordBytes (LeanVM.Semantics.Keccak.lane state (j.val / 8))).getD (j.val % 8) 0

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- The last block: the remaining 0 to 135 bytes, the padding's first byte `first`, zeros, and
`padLast` XORed into the last byte. -/
def padBlock (first : UInt8) (remainingBytes : List UInt8) : List UInt8 :=
  ((remainingBytes ++ List.replicate (rate - remainingBytes.length) 0).modify
      remainingBytes.length (· ^^^ first)).modify (rate - 1) (· ^^^ padLast)

/-- Absorb `data` into `state` with `π`: `wholeBlockCount` whole blocks of 136 bytes, then the
padded last block. -/
def absorbWith (first : UInt8) : (wholeBlockCount : Nat) → KeccakState → List UInt8 → m KeccakState
  | 0, state, data => absorbBlockWith π state (padBlock first data)
  | wholeBlockCount + 1, state, data => do
    let state ← absorbBlockWith π state (data.take rate)
    absorbWith first wholeBlockCount state (data.drop rate)

/-- Squeezing: the rate of the state, then `more` times the permutation and the rate of the new
state. -/
def squeezeWith : (more : Nat) → KeccakState → m (List (Vector UInt8 136))
  | 0, state => pure [rateBytes state]
  | more + 1, state => do
    let next ← π state
    let rest ← squeezeWith more next
    pure (rateBytes state :: rest)

/-- SHAKE256 over `π`, read to `outputBytes` bytes: absorb the padded message, squeeze
`⌊(outputBytes - 1) / 136⌋ + 1` blocks and keep their first `outputBytes` bytes. -/
def shake256With (data : List UInt8) (outputBytes : Nat) : m (Vector UInt8 outputBytes) := do
  let state ← absorbWith π shakePadFirst (data.length / rate) (Vector.replicate 25 0) data
  let blocks ← squeezeWith π ((outputBytes - 1) / rate) state
  pure (Vector.ofFn fun j : Fin outputBytes ↦ (blocks.flatMap Vector.toList).getD j.val 0)

/-- The statement's Keccak-256 absorption is `absorbWith` with Keccak-256's first byte. -/
theorem keccakAbsorbWith_eq : ∀ (n : Nat) (s : KeccakState) (data : List UInt8),
    LeanVM.Protocol.KeccakHash.absorbWith π n s data = absorbWith π padFirst n s data
  | 0, _, _ => rfl
  | n + 1, s, data => by
    simp only [LeanVM.Protocol.KeccakHash.absorbWith, absorbWith]
    exact bind_congr fun s' ↦ keccakAbsorbWith_eq n s' _

/-- The statement's SHAKE256 absorption is `absorbWith` with SHAKE256's first byte. -/
theorem shakeAbsorbWith_eq : ∀ (n : Nat) (s : KeccakState) (data : List UInt8),
    HashSig.OverPermutation.shakeAbsorbWith π n s data = absorbWith π shakePadFirst n s data
  | 0, _, _ => rfl
  | n + 1, s, data => by
    simp only [HashSig.OverPermutation.shakeAbsorbWith, absorbWith]
    exact bind_congr fun s' ↦ shakeAbsorbWith_eq n s' _

end With

section Natural

variable {m n : Type → Type} [Monad m] [Monad n]
  (φ : ∀ {α}, m α → n α) (hpure : ∀ {α} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (P : KeccakState → m KeccakState)

include hbind in
theorem shakeAbsorbWith_natural : ∀ (blocks : Nat) (s : KeccakState) (d : List UInt8),
    φ (HashSig.OverPermutation.shakeAbsorbWith P blocks s d) =
      HashSig.OverPermutation.shakeAbsorbWith (fun x ↦ φ (P x)) blocks s d
  | 0, _, _ => rfl
  | blocks + 1, s, d => by
    simp only [HashSig.OverPermutation.shakeAbsorbWith, hbind]
    exact bind_congr fun s' ↦ shakeAbsorbWith_natural blocks s' _

include hpure hbind in
theorem squeezeWith_natural : ∀ (more : Nat) (s : KeccakState),
    φ (HashSig.OverPermutation.squeezeWith P more s) =
      HashSig.OverPermutation.squeezeWith (fun x ↦ φ (P x)) more s
  | 0, _ => hpure _
  | more + 1, s => by
    simp only [HashSig.OverPermutation.squeezeWith, hbind, hpure]
    exact bind_congr fun s' ↦ by rw [squeezeWith_natural more s']

include hpure hbind in
/-- **SHAKE256 over `π` through a monad morphism `φ`** is SHAKE256 over `φ ∘ π`. -/
theorem _root_.HashSig.OverPermutation.shake256_natural (d : List UInt8) (L : Nat) :
    φ (HashSig.OverPermutation.shake256 P d L) =
      HashSig.OverPermutation.shake256 (fun x ↦ φ (P x)) d L := by
  simp only [HashSig.OverPermutation.shake256, hbind, hpure, shakeAbsorbWith_natural φ hbind,
    squeezeWith_natural φ hpure hbind]

end Natural

end Common.TwoHash.Lane

end
