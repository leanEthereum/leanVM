/-
  LeanVM.Facts.KeccakWords

  The words of a `KECCAK`: every layout holds the rate's bytes once and in order, and the number of words a write mode
  writes.
-/

module

public import Spec.LeanIsa

/-!
# The words of a `KECCAK`

* `KeccakLayout.limb_tiles`: the runs `[a, b)` of the rate that the limbs of the nine message words hold
  (`KeccakLayout.limb`) are bytes `0` to `135` in order, which `KeccakLayout.rate` concatenates.
* `KeccakWrite.words`: the number of words a write mode writes, `keccakWritten`'s length (`length_keccakWritten`).
-/

namespace LeanVM.Semantics

@[expose] public section

/-- In every layout the bytes that the limbs of the nine message words hold, word by word and limb by limb, are the
rate's `136`, each once and in order. -/
theorem KeccakLayout.limb_tiles (l : KeccakLayout) :
    ((List.range 9).flatMap fun c ↦ (List.range 3).flatMap fun i ↦
      match l.limb c i with
      | some (a, b) => List.range' a (b - a)
      | none => []) = List.range 136 := by
  cases l with
  | packed p => revert p; decide
  | _ => decide

/-- The number of words a write mode writes from `[o_out]` on. -/
def KeccakWrite.words : KeccakWrite → Nat
  | .state _ => 13
  | .two => 2
  | .value => 1
  | .cut _ => 2

theorem length_keccakWritten (write : KeccakWrite) (output : KeccakState) :
    (keccakWritten write output).length = write.words := by
  cases write <;> simp [keccakWritten, KeccakWrite.words]

end

end LeanVM.Semantics
