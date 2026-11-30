module

public import Common.Statement.Field

/-!
# Keccak states as `K` lanes

A Keccak state's 25 lanes, as words of `K` (`stateLanes`), and back (`laneState`); `K.ofLane` and
`K.lane` are inverse (`K.ofLane_lane`, `K.lane_ofLane`), so lanes determine words
(`K.lane_injective`). `keccakSegment m` is rounds `12m` to `12m + 11` of Keccak-f[1600].
-/

namespace LeanVM.Semantics

open LeanVM.Parameters

@[expose] public section

/-! ## Words and lanes -/

/-- A `K` word is the word of its lane. -/
@[simp] theorem K.ofLane_lane (a : K) : K.ofLane a.lane = a := rfl

/-- A lane is the lane of its word. -/
@[simp] theorem K.lane_ofLane (w : UInt64) : (K.ofLane w).lane = w := rfl

/-- Lanes determine words. -/
theorem K.lane_injective : Function.Injective K.lane := fun a b h ↦ by
  rw [← K.ofLane_lane a, ← K.ofLane_lane b, h]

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

/-- Segment `m` of Keccak-f[1600]: its rounds `12m` to `12m + 11` (the Keccak reduction's
`KECCAK_DEPTH = 12`, `crates/verifier/src/layout.rs`). -/
def keccakSegment (m : ℕ) (a : KeccakState) : KeccakState :=
  ((keccakRC.drop (12 * m)).take 12).foldl Keccak.round a

end

end LeanVM.Semantics
