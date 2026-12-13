module

public import Spec.Common.Field
public import Common.KBits
import Mathlib.Tactic.NormNum

/-!
# Keccak states as `K` lanes

A Keccak state's 25 lanes, as words of `K` (`stateLanes`), and back (`laneState`); `K.ofLane` and
`K.lane` are inverse (`K.ofLane_lane`, `K.lane_ofLane`), so lanes determine words
(`K.lane_injective`, `Common.KBits`); a word is read back from its eight bytes
(`KeccakHash.wordBytes_injective`). `keccakSegment m` is rounds `12m` to `12m + 11` of
Keccak-f[1600].
-/

namespace Common.Parameters

@[expose] public section

/-! ## Words and lanes -/

/-- A `K` word is the word of its lane. -/
@[simp] theorem K.ofLane_lane (a : K) : K.ofLane a.lane = a := rfl

/-- A lane is the lane of its word. -/
@[simp] theorem K.lane_ofLane (w : UInt64) : (K.ofLane w).lane = w := rfl

end

end Common.Parameters

namespace Common

open Common.Parameters

@[expose] public section

/-! ## States as lanes -/

/-- The state of the lanes `L`, each as a 64-bit lane. -/
def laneState (L : Fin 25 → K) : KeccakState := Vector.ofFn fun l ↦ (L l).lane

/-- The lanes of a state, as `K` words. -/
def stateLanes (S : KeccakState) (l : Fin 25) : K := K.ofLane (Keccak.lane S l)

theorem laneState_stateLanes (S : KeccakState) : laneState (stateLanes S) = S := by
  apply Vector.ext
  intro i hi
  simp [laneState, stateLanes, Keccak.lane, Array.getD_eq_getD_getElem?]

theorem stateLanes_laneState (L : Fin 25 → K) : stateLanes (laneState L) = L := by
  funext l
  simp [laneState, stateLanes, Keccak.lane, Array.getD_eq_getD_getElem?]

/-! ## Segments of the permutation -/

/-- Segment `m` of Keccak-f[1600]: its rounds `12m` to `12m + 11`. -/
def keccakSegment (m : ℕ) (a : KeccakState) : KeccakState :=
  ((keccakRC.drop (12 * m)).take 12).foldl Keccak.round a

end

end Common

namespace Common.KeccakHash

@[expose] public section

theorem wordBytes_length (w : UInt64) : (wordBytes w).length = 8 := rfl

/-- A word is read back from its eight bytes. -/
theorem wordBytes_injective : Function.Injective wordBytes := by
  intro a b h
  simp only [wordBytes, List.range, List.range.loop, List.map_cons, List.map_nil,
    List.cons.injEq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  apply UInt64.toNat_inj.mp
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  replace h0 := congrArg UInt8.toNat h0
  replace h1 := congrArg UInt8.toNat h1
  replace h2 := congrArg UInt8.toNat h2
  replace h3 := congrArg UInt8.toNat h3
  replace h4 := congrArg UInt8.toNat h4
  replace h5 := congrArg UInt8.toNat h5
  replace h6 := congrArg UInt8.toNat h6
  replace h7 := congrArg UInt8.toNat h7
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mul_zero, Nat.mul_one] at h0 h1 h2 h3 h4 h5 h6 h7
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 ha hb
  omega

end

end Common.KeccakHash
