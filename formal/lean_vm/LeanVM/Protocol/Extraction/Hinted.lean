module

public import Statement.Verifier.Layout
public import Mathlib.Data.Nat.Notation

/-!
# A `KECCAK` row's hinted value, from its input lanes

`keccakInput` writes the value a row reads (its `18` bytes) into the input lanes, at a byte offset
its flags name: lanes `0`, `1` and lane `2`'s low bytes under `dig`, lanes `5`, `6` and lane `7`'s
low bytes under `start` and `nodeR`, lane `7`'s byte `2` on under `nodeL` and `chain` (`chain`
reads only the first four bytes). `hintedValueOf` reads it back from the flag word and the lanes:
the extractor reads a row's value this way off the stack.
-/

namespace LeanVM.Extraction

open LeanVM.Protocol.Verifier

@[expose] public section

/-- **The byte offset of a row's hinted value** in its input lanes, from its flag word: `0`
(lanes `0`, `1`, `2`) under `dig`, `40` (lanes `5`, `6`, `7`) under `start` and `nodeR`, `58`
(lane `7`'s byte `2` on) otherwise, where `nodeL` and `chain` put it (a row reading no value
reads none of it). -/
def hintedOffset (flags : UInt64) : ℕ :=
  let bit (k : ℕ) : Bool := (flags >>> k.toUInt64) &&& 1 == 1
  if bit keccakFlagDig then 0 else if bit keccakFlagStart || bit keccakFlagNodeR then 40 else 58

/-- Byte `i` of the little-endian bytes of the lanes `lane 0, lane 1, …`. -/
def laneByte (lane : ℕ → UInt64) (i : ℕ) : UInt8 := (lane (i / 8) >>> (8 * (i % 8)).toUInt64).toUInt8

/-- **A row's hinted value** from its flag word and its input lanes: the `18` bytes of the lanes
from `hintedOffset`, where `keccakInput` puts the value it reads. -/
def hintedValueOf (flags : UInt64) (lane : ℕ → UInt64) : Vector UInt8 18 :=
  Vector.ofFn fun b ↦ laneByte lane (hintedOffset flags + b.val)

theorem hintedOffset_le (flags : UInt64) : hintedOffset flags ≤ 58 := by
  unfold hintedOffset
  dsimp only
  repeat' split
  all_goals omega

/-- A hinted value reads only the lanes below `10`. -/
theorem hintedValueOf_congr (flags : UInt64) {a b : ℕ → UInt64} (h : ∀ l < 10, a l = b l) :
    hintedValueOf flags a = hintedValueOf flags b := by
  have := hintedOffset_le flags
  refine Vector.ext fun i hi ↦ ?_
  simp only [hintedValueOf, Vector.getElem_ofFn, laneByte]
  rw [h _ (by omega)]

end

end LeanVM.Extraction
