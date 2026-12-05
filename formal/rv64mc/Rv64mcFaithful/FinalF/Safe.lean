/-
  Rv64mcFaithful.FinalF.Safe

  **`SafeVerdict` of the faithful image, for every input bound up to `2^24` words.** `SafeVerdictW W img` is
  `EndStatement.lean`'s `SafeVerdict img` with its bound `maxInputWords` a parameter `W` (`safeVerdict_iff`: the two
  agree at `W = maxInputWords`). On an input of fewer than `W ≤ 2^24` words, the loaded image halts
  (`halts_of_mainC`) with `a0` a return of `main` (`0` or `1`) or a stop (`2`, `mainStopC_two`), and `0` only where
  `MainAcc`, which `Proof.Walk.verdict_of_accept` (`Model.mainVerdictRust_sound`) turns into the statement's verifier
  accepting the decoded input. `safeVerdict_image` is the trusted statement at its own `maxInputWords`, through
  `maxInputWords_le` (`Run.lean`), which holds for every `maxInputWords` up to `2^24`.

  A `SafeVerdict` module: it imports no `BoolVerdict` or `CompleteVerdict` module of `FinalF`, and no `walk`
  `BoolVerdict` obligation module (`Walk/Obligations/Bool`, `NoFail`, `WalkBudget`, the `PLe` bounds). `main`'s
  contract itself is proved with `main`'s budget facts (`Main.FitsBudget.mainFits`), which its exact stop needs.

  ## Main definitions

  * `SafeVerdictW`

  ## Main results

  * `safeVerdict_iff`
  * `safeVerdictW_image`: `SafeVerdictW W GenF.image` for every `W ≤ 2^24`
  * `safeVerdict_image`: `SafeVerdict GenF.image`
-/

import Rv64mcFaithful.FinalF.Run
import Rv64mc.Proof.Walk.Verdict

namespace Rv64mc.FinalF

open RiscvZkvm.Rv64 Rv64mc.ProofF.Main

/-- **`SafeVerdict` with the input bound a parameter**: `EndStatement.lean`'s `SafeVerdict img` for inputs of fewer
than `W` words. -/
def SafeVerdictW (W : Nat) (img : Image) : Prop :=
  ∀ words s, words.length < W → Loaded img words s →
    ∃ n v, Halts s n v ∧ (v = 0 ∨ v = 1 ∨ v = 2) ∧
      (v = 0 → ∃ bytecode publicInput proof, decodeInput words = some (bytecode, publicInput, proof) ∧
        verify bytecode publicInput proof = true)

/-- `SafeVerdict` is `SafeVerdictW` at `maxInputWords`. -/
theorem safeVerdict_iff (img : Image) : SafeVerdict img ↔ SafeVerdictW maxInputWords img := Iff.rfl

/-- **`SafeVerdict` of the faithful image for inputs of fewer than `W ≤ 2^24` words.** -/
theorem safeVerdictW_image {W : Nat} (hW : W ≤ 2 ^ 24) : SafeVerdictW W GenF.image := by
  intro words s hlen hl
  obtain ⟨n, v, hh, hv, h0⟩ := halts_of_mainC (by omega) hl
    (V := fun v => (v = 0 ∨ v = 1 ∨ v = 2) ∧ (v = 0 → MainAcc words))
    (fun _ hv hacc => ⟨hv.elim .inl (.inr ∘ .inl), hacc.1⟩)
    (fun _ _ _ _ hs => by
      rw [mainStopC_two hs]
      exact ⟨.inr (.inr rfl), fun h => absurd h (by decide)⟩)
  refine ⟨n, v, hh, hv, fun hv0 => ?_⟩
  obtain ⟨bc, pi, pf, hd, hacc⟩ := h0 hv0
  exact Proof.Walk.verdict_of_accept hd hacc

/-- **The headline for the faithful image**: `SafeVerdict GenF.image` at the trusted statement's `maxInputWords`,
with no hypothesis. -/
theorem safeVerdict_image : SafeVerdict GenF.image :=
  (safeVerdict_iff _).2 (safeVerdictW_image maxInputWords_le)

end Rv64mc.FinalF

/-- info: 'Rv64mc.FinalF.safeVerdictW_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.FinalF.safeVerdictW_image

/-- info: 'Rv64mc.FinalF.safeVerdict_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.FinalF.safeVerdict_image
