/-
  Rv64mcFaithful.FinalF.Bool

  **`BoolVerdict` of the faithful image, for every input bound up to `2^24` words.** `BoolVerdictW W img` is
  `EndStatement.lean`'s `BoolVerdict img` with its bound a parameter `W` (`boolVerdict_iff`). Beyond `SafeVerdict`'s
  argument (`Safe.lean`), it reads `main`'s stop: on an input of fewer than `2^24` words, `main` stops only on an input
  that does not decode (`mainStopC_bool`, `BoolObligations.lean`), so exit code `2` only there.

  A `BoolVerdict` module: it imports `Safe.lean` and `BoolObligations.lean`, and no `CompleteVerdict` module of
  `FinalF`.

  ## Main definitions

  * `BoolVerdictW`

  ## Main results

  * `boolVerdict_iff`
  * `boolVerdictW_image`: `BoolVerdictW W GenF.image` for every `W ≤ 2^24`
  * `boolVerdict_image`: `BoolVerdict GenF.image`
-/

import Rv64mcFaithful.FinalF.Safe
import Rv64mcFaithful.FinalF.BoolObligations

namespace Rv64mc.FinalF

open RiscvZkvm.Rv64 Rv64mc.ProofF.Main Rv64mc.ProofF.Walk.Obligations

/-- **`BoolVerdict` with the input bound a parameter**: `EndStatement.lean`'s `BoolVerdict img` for inputs of fewer
than `W` words. -/
def BoolVerdictW (W : Nat) (img : Image) : Prop :=
  ∀ words s, words.length < W → Loaded img words s →
    ∃ n v, Halts s n v ∧ (v = 0 ∨ v = 1 ∨ (v = 2 ∧ decodeInput words = none)) ∧
      (v = 0 → ∃ bytecode publicInput proof, decodeInput words = some (bytecode, publicInput, proof) ∧
        verify bytecode publicInput proof = true)

/-- `BoolVerdict` is `BoolVerdictW` at `maxInputWords`. -/
theorem boolVerdict_iff (img : Image) : BoolVerdict img ↔ BoolVerdictW maxInputWords img := Iff.rfl

/-- **`BoolVerdict` of the faithful image for inputs of fewer than `W ≤ 2^24` words.** -/
theorem boolVerdictW_image {W : Nat} (hW : W ≤ 2 ^ 24) : BoolVerdictW W GenF.image := by
  intro words s hlen hl
  have hlen' : words.length < 2 ^ 24 := by omega
  obtain ⟨n, v, hh, hv, h0⟩ := halts_of_mainC hlen' hl
    (V := fun v => (v = 0 ∨ v = 1 ∨ (v = 2 ∧ decodeInput words = none)) ∧ (v = 0 → MainAcc words))
    (fun _ hv hacc => ⟨hv.elim .inl (.inr ∘ .inl), hacc.1⟩)
    (fun _ _ _ _ hs => by
      obtain ⟨h2, hd⟩ := mainStopC_bool hlen' hs
      rw [h2]
      exact ⟨.inr (.inr ⟨rfl, hd⟩), fun h => absurd h (by decide)⟩)
  refine ⟨n, v, hh, hv, fun hv0 => ?_⟩
  obtain ⟨bc, pi, pf, hd, hacc⟩ := h0 hv0
  exact Proof.Walk.verdict_of_accept hd hacc

/-- **The targeted headline for the faithful image**: `BoolVerdict GenF.image` at the trusted statement's
`maxInputWords`, with no hypothesis. -/
theorem boolVerdict_image : BoolVerdict GenF.image :=
  (boolVerdict_iff _).2 (boolVerdictW_image maxInputWords_le)

end Rv64mc.FinalF

/-- info: 'Rv64mc.FinalF.boolVerdictW_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.FinalF.boolVerdictW_image

/-- info: 'Rv64mc.FinalF.boolVerdict_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.FinalF.boolVerdict_image
