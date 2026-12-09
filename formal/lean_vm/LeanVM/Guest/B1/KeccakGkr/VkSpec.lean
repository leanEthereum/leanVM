/-
  LeanVM.Guest.B1.KeccakGkr.VkSpec

  `verifyKeccak` as a run on the carried sponge, from its parts.
-/

module

import LeanVM.Guest.B1.KeccakGkr.LayerSpec
public import LeanVM.Protocol.Keccak.SlotWeights
public import LeanVM.Guest.B1.KeccakGkr.InterfaceP
import LeanVM.Guest.B1.Gkr.Spec
import LeanVM.Guest.B1.Common.Run

/-!
# `verify_keccak`'s specification on the carried sponge

* `runsTo_sumcheck3`: `sumcheck v 3 (replicate n none)` is `plainRun` (`keccak_plain_rounds`);
* `runsTo_keccakLayers_nil`, `runsTo_keccakLayers_cons`: the layers, one after the other;
* `vk_runsTo`: `verifyKeccak` runs, reading the layers' words, the input opening's rounds and the
  slices, once its check holds.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr


@[expose] public section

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
      simpa (disch := omega) [sumcheckRoundPoly, Fs.absorbAll, Tables.grindingBits_le_eight,
        VerifierProgram.grindProofOfWork] using h3
    set q := ((s.absorb c0 dsObserve).absorb c2 dsObserve).squeeze with hq
    have hs := runsTo_sampleE ((s.absorb c0 dsObserve).absorb c2 dsObserve)
    rw [← hq] at hs
    have hev : polyEval [c0, v + sumE [c2], c2] q.1 = c0 + q.1 * ((v + c2) + q.1 * c2) := by
      simp [polyEval, sumE]; ring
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

/-- **The layers**, one after the other. -/
theorem runsTo_keccakLayers_cons {a : ℕ} {rest : List ℕ} {c c' c'' : KeccakClaim}
    {s s' s'' : Fs} {xs ys : List E} (h1 : RunsTo (verifyKeccakLayer a c) s xs c' s')
    (h2 : RunsTo (keccakLayers rest c') s' ys c'' s'') :
    RunsTo (keccakLayers (a :: rest) c) s (xs ++ ys) c'' s'' :=
  h1.bind (f := fun c ↦ keccakLayers rest c) h2

theorem runsTo_keccakLayers_nil (c : KeccakClaim) (s : Fs) :
    RunsTo (keccakLayers [] c) s [] c s := runsTo_ret _ _

/-- `verifyKeccak` with its `0`-bit grind taken. -/
theorem verifyKeccak_eq (inst outs : List E) :
    verifyKeccak inst outs =
      (VerifierProgram.sampleChallenges keccakOutputWordBits >>= fun wp ↦
        keccakLayers (List.range 24) (keccakFirstClaim inst wp outs) >>= fun claim ↦
        sumcheck claim.value 3 (List.replicate 4 none) >>= fun x ↦
        sumcheck x.2 3 (List.replicate keccakLaneBits none) >>= fun y ↦
        VerifierProgram.readScalars kBits >>= fun slices ↦
        VerifierProgram.require
          (multilinearEval claim.mu x.1 * dot (keccakSlotWeights y.1 claim.weights) slices = y.2) >>=
            fun _ ↦
        (pure (x.1 ++ claim.point ++ y.1, slices) : VerifierProgram (List E × List E))) := rfl

/-- **`verifyKeccak` on the carried sponge**: it ends with the 64 slices absorbed, a full queue. -/
theorem vk_runsTo (inst outs : List E) {s0 s1 s3 s5 s6 : Fs} {wp : List E} {valL valI : E}
    {claim : KeccakClaim} {xsL low slot slices : List E} {mI mS : List (E × E)}
    (h1 : s0.squeezeN keccakOutputWordBits = (wp, s1))
    (hL : RunsTo (keccakLayers (List.range 24) (keccakFirstClaim inst wp outs)) s1 xsL claim s3)
    (hmI : mI.length = 4) (hI : plainRun mI claim.value s3 = (low, valL, s5))
    (hmS : mS.length = keccakLaneBits) (hS : plainRun mS valL s5 = (slot, valI, s6))
    (hsl : slices.length = 64)
    (hfin : multilinearEval claim.mu low * dot (keccakSlotWeights slot claim.weights) slices = valI) :
    RunsTo (verifyKeccak inst outs) s0
      (xsL ++ mI.flatMap (fun m ↦ [m.1, m.2]) ++ mS.flatMap (fun m ↦ [m.1, m.2]) ++ slices)
      (low ++ claim.point ++ slot, slices) (s6.absorbAll slices dsObserve) := by
  have r1 := runsTo_sampleN keccakOutputWordBits s0
  rw [h1] at r1
  have rI := runsTo_sumcheck3 mI claim.value s3
  rw [hmI, hI] at rI
  have rS := runsTo_sumcheck3 mS valL s5
  rw [hmS, hS] at rS
  have rsl := runsTo_readN s6 slices
  rw [hsl] at rsl
  rw [verifyKeccak_eq]
  refine RunsTo.of_eq (xs := xsL ++ (mI.flatMap (fun m ↦ [m.1, m.2]) ++
    (mS.flatMap (fun m ↦ [m.1, m.2]) ++ (slices ++ [])))) ?main rfl ?hx rfl rfl
  case main =>
    refine RunsTo.bind_nil r1 ?_
    refine RunsTo.bind hL ?_
    refine RunsTo.bind rI ?_
    refine RunsTo.bind rS ?_
    refine RunsTo.bind rsl ?_
    refine RunsTo.bind_nil (runsTo_require hfin _) ?_
    exact runsTo_ret _ _
  case hx => simp

end
end LeanVM.Guest.B1.VerifySub
