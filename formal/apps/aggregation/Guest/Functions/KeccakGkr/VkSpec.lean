/-
  Guest.Functions.KeccakGkr.VkSpec

  `verifyKeccak` as a run on the carried sponge, from its parts.
-/

module

import Guest.Functions.KeccakGkr.LayerSpec
public import Guest.Functions.KeccakGkr.InterfaceP
import Guest.Functions.Gkr.Spec
import Guest.Functions.Common.Run
import Mathlib.Tactic.Ring

/-!
# `verify_keccak`'s specification on the carried sponge

* `runsTo_sumcheck3`: `sumcheck v 3 (replicate n none)` is `plainRun` (`keccak_plain_rounds`);
* `plainRun_append`: plain rounds one block after another;
* `runsTo_keccakLayers_nil`, `runsTo_keccakLayers_cons`: the layers, one after the other;
* `vk_runsTo`: `verifyKeccak` runs, reading the committed outputs' value, the layers' words, the
  opening's rounds and the slices, once its check (`vkCheck`) holds.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier
  Common.Parameters Common.Transcript
open Common Common.Grinding


@[expose] public section

/-- A plain round of degree two grinds nothing. -/
theorem sumcheckRoundPoly_three (claim : E) :
    sumcheckRoundPoly 3 claim none = VerifierProgram.readScalar >>= fun constant ↦
      VerifierProgram.readScalars 1 >>= fun tail ↦
        pure (constant :: (claim + sumE tail) :: tail) := by
  simp (disch := omega) only [sumcheckRoundPoly, Tables.grindingBits_le_eight,
    VerifierProgram.grindProofOfWork, ↓reduceIte]
  rfl

/-- **Plain rounds of degree two** are `plainRun`. -/
theorem runsTo_sumcheck3 :
    ∀ (ms : List (E × E)) (v : E) (s : Fs),
      RunsTo (sumcheck v 3 (List.replicate ms.length none)) s (ms.flatMap fun m ↦ [m.1, m.2])
        ((plainRun ms v s).1, (plainRun ms v s).2.1) (plainRun ms v s).2.2
  | [], v, s => runsTo_ret _ _
  | (c0, c2) :: ms, v, s => by
    have hmsg : RunsTo (sumcheckRoundPoly 3 v none) s [c0, c2]
        [c0, v + sumE [c2], c2] ((s.absorb c0 dsObserve).absorb c2 dsObserve) := by
      have h0 := runsTo_readE s c0
      have h1 := runsTo_readN (s.absorb c0 dsObserve) [c2]
      have h2 := h1.bind (f := fun tail ↦ (pure (c0 :: (v + sumE tail) :: tail) : VerifierProgram
          (List E)))
        (runsTo_ret _ _)
      have h3 := h0.bind (f := fun constant ↦ VerifierProgram.readScalars 1 >>= fun tail ↦
        (pure (constant :: (v + sumE tail) :: tail) : VerifierProgram (List E))) h2
      rw [sumcheckRoundPoly_three]
      simpa [Fs.absorbAll] using h3
    set q := ((s.absorb c0 dsObserve).absorb c2 dsObserve).squeeze with hq
    have hs := runsTo_sampleE ((s.absorb c0 dsObserve).absorb c2 dsObserve)
    rw [← hq] at hs
    have hev : polyEval [c0, v + sumE [c2], c2] q.1 = c0 + q.1 * ((v + c2) + q.1 * c2) := by
      simp [polyEval, sumE]
      ring
    have hrest := runsTo_sumcheck3 ms (c0 + q.1 * ((v + c2) + q.1 * c2)) q.2
    have key : sumcheck v 3 (List.replicate ((c0, c2) :: ms).length none) =
        (sumcheckRoundPoly 3 v none >>= fun message ↦ VerifierProgram.sampleChallenge >>=
            fun challenge ↦
          sumcheck (polyEval message challenge) 3 (List.replicate ms.length none) >>= fun x ↦
            (pure (challenge :: x.1, x.2) : VerifierProgram (List E × E))) := rfl
    rw [key]
    have h3 := hrest.bind (f := fun x ↦ (pure (q.1 :: x.1, x.2) : VerifierProgram (List E × E)))
      (runsTo_ret _ _)
    rw [← hev] at h3
    have h2 := hs.bind (f := fun challenge ↦
      sumcheck (polyEval [c0, v + sumE [c2], c2] challenge) 3 (List.replicate ms.length none) >>=
        fun x ↦ (pure (challenge :: x.1, x.2) : VerifierProgram (List E × E))) h3
    have h1 := hmsg.bind (f := fun message ↦ VerifierProgram.sampleChallenge >>= fun challenge ↦
          sumcheck (polyEval message challenge) 3 (List.replicate ms.length none) >>= fun x ↦
            (pure (challenge :: x.1, x.2) : VerifierProgram (List E × E))) h2
    simpa [plainRun, ← hq, hev] using h1

/-- **Plain rounds, one block after another.** -/
theorem plainRun_append : ∀ (as bs : List (E × E)) (v : E) (s : Fs),
    plainRun (as ++ bs) v s =
      let a := plainRun as v s
      let b := plainRun bs a.2.1 a.2.2
      (a.1 ++ b.1, b.2.1, b.2.2)
  | [], bs, v, s => rfl
  | (c0, c2) :: as, bs, v, s => by
    simp only [List.cons_append, plainRun]
    rw [plainRun_append as bs]

theorem plainRun_length : ∀ (ms : List (E × E)) (v : E) (s : Fs), (plainRun ms v s).1.length = ms.length
  | [], _, _ => rfl
  | (c0, c2) :: ms, v, s => by simp [plainRun, plainRun_length ms]

/-- **The layers**, one after the other. -/
theorem runsTo_keccakLayers_cons {L a : ℕ} {rest : List ℕ} {c c' c'' : KeccakClaim}
    {s s' s'' : Fs} {xs ys : List E} (h1 : RunsTo (verifyKeccakLayer L a c) s xs c' s')
    (h2 : RunsTo (keccakLayers L rest c') s' ys c'' s'') :
    RunsTo (keccakLayers L (a :: rest) c) s (xs ++ ys) c'' s'' :=
  h1.bind (f := fun c ↦ keccakLayers L rest c) h2

theorem runsTo_keccakLayers_nil (L : ℕ) (c : KeccakClaim) (s : Fs) :
    RunsTo (keccakLayers L [] c) s [] c s := runsTo_ret _ _

theorem keccakSegments_eq : keccakSegments = 2 := rfl
theorem keccakSegmentBits_eq : keccakSegmentBits = 1 := by decide
theorem qkeccakSlotBits_eq' : qkeccakSlotBits = 6 := by decide

/-- The weights `verifyKeccak` checks the slices against, at the opening's point `point`. -/
def vkWeights (τ : ℕ) (inst : List E) (inputs : List E × E) (first claim : KeccakClaim) (gamma : E)
    (point : List E) : List E :=
  let step := point.take τ
  let slots := eqKernel (point.drop τ)
  let onInputs := multilinearEval claim.mu (step.take 4) * eqEval (claim.point.take (τ - 4)) (step.drop 4)
  let onInstance := eqEval inst step
  let inputsRow := keccakSlotRow τ claim 0 keccakSegments slots
  let committedRow := keccakSlotRow τ first 1 (keccakSegments - 1) slots
  let wordsRow := keccakInputSliceWeights inputs.1 slots
  (List.range kBits).map fun z ↦ onInputs * inputsRow.getD z 0 +
    onInstance * gamma * (committedRow.getD z 0 + gamma * wordsRow.getD z 0)

/-- `verifyKeccak` with its `0`-bit grinds and its one-coordinate segment. -/
theorem verifyKeccak_eq (τ : ℕ) (inst : List E) (output inputs : List E × E) :
    verifyKeccak τ inst output inputs =
      (VerifierProgram.sampleChallenges 1 >>= fun segment ↦
        VerifierProgram.readScalar >>= fun committed ↦
        keccakLayers τ (List.range keccakDepth) (keccakFirstClaim inst segment output committed) >>=
          fun claim ↦
        VerifierProgram.sampleChallenge >>= fun gamma ↦
        sumcheck (claim.value + gamma * (committed + gamma * inputs.2)) 3
          (List.replicate (τ + qkeccakSlotBits) none) >>= fun x ↦
        VerifierProgram.readScalars kBits >>= fun slices ↦
        VerifierProgram.require (dot (vkWeights τ inst inputs
          (keccakFirstClaim inst segment output committed) claim gamma x.1) slices = x.2) >>=
          fun _ ↦ (pure (x.1, slices) : VerifierProgram (List E × List E))) := by
  simp only [verifyKeccak, keccakSegmentBits_eq, vkWeights,
    show grindingBits 1 = 0 by decide, show grindingBits 2 = 0 by decide,
    VerifierProgram.grindProofOfWork, ↓reduceIte]
  rfl

/-- **`verifyKeccak` on the carried sponge**: it ends with the 64 slices absorbed. -/
theorem vk_runsTo (τ : ℕ) (inst : List E) (output inputs : List E × E) {s0 s1 : Fs} {S2 : KeccakState}
    {seg committed gamma val : E} {xsL pt slices : List E} {claim : KeccakClaim} {s3 s4 : Fs}
    {ms : List (E × E)}
    (h1 : s0.squeeze = (seg, s1))
    (hL : RunsTo (keccakLayers τ (List.range keccakDepth)
      (keccakFirstClaim inst [seg] output committed)) (s1.absorb committed dsObserve) xsL claim ⟨S2, []⟩)
    (hg : (⟨S2, []⟩ : Fs).squeeze = (gamma, s3))
    (hms : ms.length = τ + qkeccakSlotBits)
    (hP : plainRun ms (claim.value + gamma * (committed + gamma * inputs.2)) s3 = (pt, val, s4))
    (hsl : slices.length = 64)
    (hfin : dot (vkWeights τ inst inputs (keccakFirstClaim inst [seg] output committed) claim gamma pt)
      slices = val) :
    RunsTo (verifyKeccak τ inst output inputs) s0
      ([committed] ++ xsL ++ ms.flatMap (fun m ↦ [m.1, m.2]) ++ slices) (pt, slices)
      (s4.absorbAll slices dsObserve) := by
  have r1 : RunsTo (VerifierProgram.sampleChallenges 1) s0 [] [seg] s1 := by
    have := runsTo_sampleN 1 s0
    simpa [Fs.squeezeN, h1] using this
  have r2 := runsTo_readE s1 committed
  have rg : RunsTo VerifierProgram.sampleChallenge (⟨S2, []⟩ : Fs) [] gamma s3 := by
    have := runsTo_sampleE (⟨S2, []⟩ : Fs)
    simpa [hg] using this
  have rP : RunsTo (sumcheck (claim.value + gamma * (committed + gamma * inputs.2)) 3
      (List.replicate (τ + qkeccakSlotBits) none)) s3 (ms.flatMap fun m ↦ [m.1, m.2]) (pt, val) s4 := by
    have := runsTo_sumcheck3 ms (claim.value + gamma * (committed + gamma * inputs.2)) s3
    rw [hms, hP] at this
    exact this
  have rsl := runsTo_readN s4 slices
  rw [hsl] at rsl
  rw [verifyKeccak_eq]
  refine RunsTo.of_eq (xs := [] ++ ([committed] ++ (xsL ++ ([] ++ (ms.flatMap (fun m ↦ [m.1, m.2]) ++
    (slices ++ ([] ++ [])))))))
    ?main rfl ?hx rfl rfl
  case main =>
    refine RunsTo.bind r1 ?_
    refine RunsTo.bind r2 ?_
    refine RunsTo.bind hL ?_
    refine RunsTo.bind rg ?_
    refine RunsTo.bind rP ?_
    refine RunsTo.bind rsl ?_
    refine RunsTo.bind (Tables.tb_runsTo_require hfin _) ?_
    exact runsTo_ret _ _
  case hx => simp

end
end LeanVM.Guest.Functions.VerifySub
