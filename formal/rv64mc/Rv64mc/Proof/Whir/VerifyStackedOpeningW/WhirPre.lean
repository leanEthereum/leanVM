/-
  Rv64mc.Proof.Whir.VerifyStackedOpeningW.WhirPre

  `verify_whir`'s partial precondition at its call from `verify_stacked_opening` (66, template step 88), from 66's
  `StackedOpening.PreAl` through `Kp` (`whirPreAl_of`): the transcript at the sampled state (`TranscriptAt.through`,
  the sponge the one `sample` left), its proof's address, safety and leaves' alignment kept, the root kept (in a
  caller's frame, apart from the transcript), the target's limbs from `dot`, and the closure's captures at
  `sp + 0x18`: the claims' pointer (kept below the entry's `NEXT`) and count, the scales' `Vec` at `sp`.

  ## Main results

  * `whirPreAl_of`
-/

import Rv64mc.Proof.Whir.VerifyStackedOpeningW.Keep

namespace Rv64mc.Proof.Whir.VerifyStackedOpeningW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Whir
open Rv64mc.Spec.Whir.RingWeight (EVecAt)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`verify_whir`'s partial precondition at the call** (step 88), the leaves aligned. -/
theorem whirPreAl_of {top : Word} {regs r : Reg → Word} {m X : MachineState} {t : Model.TState}
    {root : List (BitVec 8)} {cs : List (Model.StackWeightRust × E)} {scales : List E} {target : E}
    (hpa : StackedOpening.PreAl env t root cs regs m) (hpt : VerifyStackedOpeningT.PreT env regs m)
    (hre : regs .x2 = top) (hK : Kp env top m X (regs .x10) Layouts.Sponge.byteSize)
    (hS : SpongeAt X (regs .x10 + BitVec.ofNat 64 0) (t1Of t).sponge)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 128 ≤ top.toNat)
    (h2 : r .x2 = top + 18446744073709551488#64) (h10 : r .x10 = regs .x10) (h15 : r .x15 = regs .x11)
    (h13 : r .x13 = (Model.limbs target).1) (h14 : r .x14 = (Model.limbs target).2)
    (h16 : r .x16 = top + 18446744073709551512#64)
    (hX0 : X.getMem (top + 18446744073709551512#64) = regs .x14)
    (hX8 : X.getMem (top + 18446744073709551512#64 + 8#64) = regs .x15)
    (hX16 : X.getMem (top + 18446744073709551512#64 + 16#64) = top + 18446744073709551488#64)
    (hsv : EVecAt env X (top + 18446744073709551488#64) scales) :
    StackedOpening.WhirPreAl env (t1Of t) target root cs scales r X := by
  obtain ⟨⟨⟨hT, hTf, hPs, hD, hDf, hn, hC⟩, hA1, hA2⟩, hAl⟩ := hpa
  have hra : (regs .x11).toNat % 8 = 0 := hpt.2.2.2.2.2.1
  rw [hre] at hTf hPs hDf
  have hlay := env.layout
  have hm := hK.1
  have hlimm : (env.next m).toNat ≤ top.toNat := by omega
  unfold InFrame at hTf hDf
  simp only [Layouts.Transcript.byteSize, Layouts.Digest.byteSize] at hTf hDf
  have s1 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
  have s2 : (top + 18446744073709551512#64).toNat = top.toNat - 104 := by tn
  -- the proof's address and its bytes
  have e328 : (regs .x10 + BitVec.ofNat 64 328).toNat = (regs .x10).toNat + 328 := toNat_add_ofNat (by omega)
  have hpa' : proofAddr X (regs .x10) = proofAddr m (regs .x10) := by
    unfold proofAddr
    simp only [Layouts.Transcript.proof]
    exact kp_get hK (by rw [e328]; omega) fun h => by
      unfold InRange at h; rw [e328] at h; simp only [Layouts.Sponge.byteSize] at h; omega
  have hap := hT.proof_apart
  unfold Apart at hap
  simp only [Layouts.Proof.byteSize, Layouts.Transcript.byteSize, Layouts.Transcript.proof] at hap
  have hPk : Keeps m X (proofAddr m (regs .x10)) Layouts.Proof.byteSize := by
    refine kp_keeps hK fun b hb => ⟨fun h => ?_, ?_⟩
    · unfold InRange at h hb; unfold proofAddr at hb
      simp only [Layouts.Sponge.byteSize, Layouts.Proof.byteSize, Layouts.Transcript.proof] at h hb; omega
    · unfold ProofSafe proofAddr Env.Live at hPs
      unfold InRange proofAddr at hb
      simp only [Layouts.Proof.byteSize, Layouts.Transcript.proof] at hPs hb
      rcases hPs with h | h
      · exact .inl (by omega)
      · exact .inr (by omega)
  have hH : HeapKept env m X := hK.heap (fun b hb => by
    unfold InRange at hb; simp only [Layouts.Sponge.byteSize] at hb; omega) hlimm
  have hT1 : TranscriptAt env X (regs .x10) (t1Of t) :=
    hT.through hS (by simp only [Layouts.Transcript.byteSize]; omega) hTf.1 hPs hm hnx (by omega) hK.2
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [h10]; exact hT1
  · rw [h2, h10]; unfold InFrame; simp only [Layouts.Transcript.byteSize]; omega
  · rw [h2, h10]
    unfold ProofSafe
    rw [hpa']
    unfold ProofSafe at hPs
    rcases hPs with h | h
    · exact .inl (hH.live h)
    · exact .inr (by omega)
  · exact h13
  · exact h14
  · rw [h15]
    exact kp_digest hK hD ⟨hDf.1, by simp only [Layouts.Digest.byteSize]; omega⟩ hra (by
      unfold Apart at hA1 ⊢; simp only [Layouts.Transcript.byteSize, Layouts.Sponge.byteSize] at hA1 ⊢; omega)
  · rw [h2, h15]; unfold InFrame; simp only [Layouts.Digest.byteSize]; omega
  · rw [h2, h16]
    unfold StackedOpening.BasisEnvAt
    simp only [StackedOpening.basisClaims, StackedOpening.basisCount, StackedOpening.basisScales,
      StackedOpening.basisBytes, BitVec.add_zero]
    rw [hX0, hX8, hX16]
    refine ⟨⟨by omega, by omega⟩, claims_keep hH hC, hn,
      ⟨by omega, by simp only [Layouts.Vec.byteSize]; omega⟩, hsv⟩
  · rw [h15, h10]; exact hA1
  · rw [h15, h10]; unfold proofAddr at hpa' ⊢; rw [hpa']; exact hA2
  · rw [h16, h10]
    unfold StackedOpening.CapApart Apart
    simp only [StackedOpening.basisBytes, StackedOpening.basisScales, Layouts.Vec.byteSize,
      Layouts.Transcript.byteSize]
    rw [hX16]
    omega
  · rw [h16, h15]
    unfold StackedOpening.CapApart Apart
    simp only [StackedOpening.basisBytes, StackedOpening.basisScales, Layouts.Vec.byteSize,
      Layouts.Digest.byteSize]
    rw [hX16]
    omega
  · rw [h10]
    show TranscriptAl X (regs .x10) t
    exact TranscriptAl.keep hT hAl hpa' hPk hH

end Rv64mc.Proof.Whir.VerifyStackedOpeningW
