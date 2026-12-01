/-
  LeanVM.Protocol.KeccakAbsorb

  Keccak-256 over Keccak-f[1600] without the monad: the absorption of a block and of a byte
  string as pure functions, and `keccak256` through them.
-/

module

public import Statement.Keccak
public import Common.KeccakSponge
public import Mathlib.Tactic.IntervalCases

open EthLib.Cryptography.Hash.Keccak (State keccakF)

/-!
# Keccak-256 without the monad

`Statement/RandomPermutation.lean` defines Keccak-256 once, over any permutation in any monad
(`keccak256With`), and the deployed `keccak256` as it over Keccak-f[1600] in `Id`. The proofs
about the deployed hash work with the pure absorption: `absorbBlock` (XOR a block's `17` lanes
into the rate, then Keccak-f[1600]) and `absorb` (whole blocks, then the padded last one), with
`keccak256_eq_absorb`.
-/

namespace LeanVM.Protocol.KeccakHash

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- Absorb one block of `136` bytes with Keccak-f[1600]: XOR its `17` lanes into the rate, then
permute (`absorbBlockWith` without the monad). -/
def absorbBlock (state : State) (block : List UInt8) : State :=
  keccakF (State.ofFn fun i ↦
    if i.val < 17 then state.get i ^^^ littleEndianLane block i else state.get i)

/-- Absorb `data` into `state` with Keccak-f[1600]: `blocks` whole blocks of `136` bytes, then the
padded last block (`absorbWith` without the monad). -/
def absorb : (blocks : ℕ) → State → List UInt8 → State
  | 0, state, data => absorbBlock state (padBlock data)
  | blocks + 1, state, data => absorb blocks (absorbBlock state (data.take rate)) (data.drop rate)

/-- `absorbWith` over Keccak-f[1600] in `Id` is `absorb`. -/
theorem absorbWith_keccakF : ∀ (blocks : ℕ) (state : State) (data : List UInt8),
    absorbWith (m := Id) (fun s ↦ pure (keccakF s)) blocks state data = absorb blocks state data
  | 0, _, _ => rfl
  | blocks + 1, _, _ => absorbWith_keccakF blocks _ _

/-- **The deployed Keccak-256 through the pure absorption.** -/
theorem keccak256_eq_absorb (data : List UInt8) :
    keccak256 data =
      let state := absorb (data.length / rate) (State.zero) data
      #v[State.getD state 0, State.getD state 1, State.getD state 2, State.getD state 3] := by
  rw [keccak256, KeccakHash.keccak256With_id, absorbWith_keccakF]
  rfl

end

end LeanVM.Protocol.KeccakHash
