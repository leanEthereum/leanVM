/-
  Rv64mcFaithful.FinalF.Complete

  **`CompleteVerdict` of the faithful image, for every input bound up to `2^24` words.** `CompleteVerdictW W img` is
  `EndStatement.lean`'s `CompleteVerdict img` with its bound a parameter `W` (`completeVerdict_iff`). On an input of
  fewer than `2^24` words that decodes to a program's bytecode and a proof `verify` accepts, the Rust verifier's Lean
  mirror accepts too (`modelCompleteF`: track D's `Model.assembly` over the completeness tracks' goals), so `main`'s
  verdict `MainAcc` holds; `main` does not stop on a decodable input (`mainStopC_decodable`, from `BoolVerdict`'s
  obligations), so it returns, and its return is `0` exactly where `MainAcc` (`MainPostC`).

  `trackGoalsF` restates legacy `Final/CompleteImage.lean`'s `Model.trackGoals` (the same fifteen fields): that module
  belongs to the legacy image's end chain, which this one replaces, while the goals themselves are the Model's and
  image-independent.

  A `CompleteVerdict` module: it imports `BoolObligations.lean` (for `walkBudget`), not `Safe.lean` or `Bool.lean`,
  and the Model's completeness modules.

  ## Main definitions

  * `CompleteVerdictW`

  ## Main results

  * `completeVerdict_iff`, `trackGoalsF`, `modelCompleteF`
  * `completeVerdictW_image`: `CompleteVerdictW W GenF.image` for every `W ≤ 2^24`
  * `completeVerdict_image`: `CompleteVerdict GenF.image`
-/

import Rv64mcFaithful.FinalF.Run
import Rv64mcFaithful.FinalF.BoolObligations
import Rv64mc.Proof.Walk.Verdict
import Rv64mcFaithful.ProofF.Walk.Obligations.Complete
import Rv64mc.Model.Complete.A2
import Rv64mc.Model.Complete.A3
import Rv64mc.Model.Complete.A4
import Rv64mc.Model.Complete.A5
import Rv64mc.Model.Complete.B6
import Rv64mc.Model.Complete.B7a
import Rv64mc.Model.Complete.C7bClaims
import Rv64mc.Model.Complete.C7bOpening
import Rv64mc.Model.Complete.D8

namespace Rv64mc.FinalF

open RiscvZkvm.Rv64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  Rv64mc.ProofF.Main Rv64mc.ProofF.Walk.Obligations

/-- **`CompleteVerdict` with the input bound a parameter**: `EndStatement.lean`'s `CompleteVerdict img` for inputs of
fewer than `W` words. -/
def CompleteVerdictW (W : Nat) (img : Image) : Prop :=
  ∀ words s, words.length < W → Loaded img words s →
    ∀ program publicInput proof, decodeInput words = some (LeanVM.bytecodeWords program, publicInput, proof) →
      verify (LeanVM.bytecodeWords program) publicInput proof = true → ∃ n, Halts s n 0

/-- `CompleteVerdict` is `CompleteVerdictW` at `maxInputWords`. -/
theorem completeVerdict_iff (img : Image) : CompleteVerdict img ↔ CompleteVerdictW maxInputWords img := Iff.rfl

/-- Every completeness track's goal, proved. -/
theorem trackGoalsF : Model.TrackGoals where
  commit := Model.commit_goal
  busComp := Model.busComp_goal
  busReturns := Model.busReturns_goal
  tablePhaseComp := Model.tablePhaseComp_goal
  tableReturns := Model.tableReturns_goal
  tableClaimsSized := Model.tableClaimsSized_goal
  publicInputComp := Model.publicInputComp_goal
  publicReturns := Model.publicReturns_goal
  keccakPhaseComp := Model.keccakPhaseComp
  keccakReturns := Model.keccakReturns
  ringSwitchComp := Model.ringSwitchComp
  stackEq := Model.stackClaimCompEq
  stackOod := Model.stackClaimCompOod
  stackRing := Model.stackClaimCompRing
  stackedOpening := Model.stackedOpeningComp

/-- **The Rust verifier's Lean mirror accepts what the statement's verifier accepts**, on programs' bytecodes and
proofs whose leaf indices are words. -/
theorem modelCompleteF (program : LeanIsaProgram) (publicInput : Digest) (proof : Proof)
    (hl : ∀ phase ∈ proof.openings, ∀ o ∈ phase, o.leafIndex < 2 ^ 64)
    (hv : verify (bytecodeWords program) publicInput proof = true) :
    Model.mainVerdictRust ((bytecodeWords program).map BF64.toBitVec) (Model.digestBits publicInput) proof = true :=
  Model.assembly trackGoalsF program publicInput proof hl hv

/-- **`CompleteVerdict` of the faithful image for inputs of fewer than `W ≤ 2^24` words.** -/
theorem completeVerdictW_image {W : Nat} (hW : W ≤ 2 ^ 24) :
    CompleteVerdictW W GenF.image := by
  intro words s hlen hl program publicInput proof hd hv
  have hlen' : words.length < 2 ^ 24 := by omega
  have hacc : MainAcc words :=
    ⟨_, _, _, hd, modelCompleteF program publicInput proof (Proof.Walk.decodeInput_leafIndex hd) hv⟩
  obtain ⟨n, v, hh, hv0⟩ := halts_of_mainC hlen' hl (V := fun v => v = 0)
    (fun _ _ h => h.2 hacc)
    (fun _ _ _ _ hs => absurd hs
      (mainStopC_decodable NoFail.walkNoFail walkBudget (envF_alloc ▸ AllocEnv.image_guest) hd hlen'))
  exact ⟨n, hv0 ▸ hh⟩

/-- **Completeness for the faithful image**: `CompleteVerdict GenF.image` at the trusted statement's
`maxInputWords`, with no hypothesis. -/
theorem completeVerdict_image : CompleteVerdict GenF.image :=
  (completeVerdict_iff _).2 (completeVerdictW_image maxInputWords_le)

end Rv64mc.FinalF

/-- info: 'Rv64mc.FinalF.trackGoalsF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.FinalF.trackGoalsF

/-- info: 'Rv64mc.FinalF.modelCompleteF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.FinalF.modelCompleteF

/-- info: 'Rv64mc.FinalF.completeVerdictW_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.FinalF.completeVerdictW_image

/-- info: 'Rv64mc.FinalF.completeVerdict_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.FinalF.completeVerdict_image
