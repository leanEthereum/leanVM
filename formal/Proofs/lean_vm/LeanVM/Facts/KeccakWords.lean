/-
  LeanVM.Facts.KeccakWords

  The words of a `KECCAK`: every layout holds the state's bytes once and in order, and the number of words a write mode
  writes.
-/

module

public import Spec.LeanIsa

/-!
# The words of a `KECCAK`

* `KeccakLayout.range_tiles`: the ranges `[a, b)` of the thirteen words that hold a state (`KeccakLayout.range`) are
  bytes `0` to `199` in order, which `keccakInput` concatenates.
* `KeccakWrite.words`: the number of words a write mode writes, the length of `KeccakWrite.ranges` (`length_ranges`)
  and of `keccakWritten` (`length_keccakWritten`).
-/

namespace LeanVM.Semantics

@[expose] public section

/-- In every layout the bytes that the thirteen words of a state hold are the state's `200`, each once and in order. -/
theorem KeccakLayout.range_tiles (l : KeccakLayout) :
    ((List.range 13).flatMap fun c ↦ List.range' (l.range c).1 ((l.range c).2 - (l.range c).1)) = List.range 200 := by
  cases l with
  | packed p => revert p; decide
  | _ => decide

/-- The number of words a write mode writes from `[o_out]` on. -/
def KeccakWrite.words : KeccakWrite → Nat
  | .state _ => 13
  | .two => 2
  | .value => 1
  | .cut _ => 2

theorem KeccakWrite.length_ranges (write : KeccakWrite) : write.ranges.length = write.words := by
  cases write <;> simp [KeccakWrite.ranges, KeccakWrite.words]

theorem length_keccakWritten (write : KeccakWrite) (output : KeccakState) :
    (keccakWritten write output).length = write.words := by
  rw [keccakWritten, List.length_map, write.length_ranges]

end

end LeanVM.Semantics
