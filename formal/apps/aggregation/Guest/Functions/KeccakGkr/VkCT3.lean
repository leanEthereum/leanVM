/-
  Guest.Functions.KeccakGkr.VkCT3

  `verify_keccak`'s twelve steps on its layout.
-/

module

public import Guest.Functions.KeccakGkr.VkCT2
public import Guest.Functions.KeccakGkr.VkCQ
import Guest.Functions.KeccakGkr.VkCX
import Guest.Functions.KeccakGkr.VkChecks
import Guest.Functions.KeccakGkr.PackComplete
import Guest.Functions.KeccakGkr.LayerCG
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The steps, on the layout

`stepS_mem`: step `s ≥ 1` is in the steps. `ct_claimRec`: on the layout, with the callees' words in
memory, claim `s ≥ 1`'s record at `claims·g^(22 s)` (from layer `s`'s words). `ct_steps`: the
twelve steps hold on the honest valuation.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Guest.Memory LeanVM.Guest.Functions.ForwardEval
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common.Parameters
open Common.Transcript

@[expose] public section

theorem stepS_mem {s : ℕ} (h1 : 1 ≤ s) (h2 : s < 12) {st : Stmt} (hst : st ∈ stepS s) : st ∈ vkStepsT := by
  rw [vkStepsT_eq]
  interval_cases s
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hst))))))))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hst)))))))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hst))))))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hst)))))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hst))))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hst)))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hst))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hst)))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hst))
  · exact List.mem_append_left _ (List.mem_append_right _ hst)
  · exact List.mem_append_right _ hst

theorem stepT0_mem {st : Stmt} (hst : st ∈ stepT0) : st ∈ vkStepsT := by
  rw [vkStepsT_eq]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (hst)))))))))))

namespace VkData

variable {D : VkData} {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {rd : Reader} {A : VkAt} {fp : ℕ}
  {fps : List ℕ} {outs : List (List E × Main.Layout)} {dems : List Main.Layout}

theorem layer0_S : (D.layer 0).S = D.s0.perm := rfl

/-- **Claim `s ≥ 1`'s record**, from layer `s`'s words. -/
theorem ct_claimRec (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems)
    (hl : Main.MemL rd (Kid.lins (D.kidsAt fs cert A fp fps outs dems))) {s : ℕ} (h1 : 1 ≤ s) (h2 : s < 12) :
    ClaimRec rd false (D.σA fs cert rd A fp outs (.n 84) * gen ^ (22 * s)) (D.layer s).c (D.τ - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have hm := ct_layLin hc hl (k := k + 1) h2
  have hr := ClaimLay.claimRec (CL_ok h fp A.rhoE A.wtsE (fps.take (k + 1)) (k := k + 1) (by omega))
    (memL_sub hm fun q hq ↦ by simp only [layerLin, List.mem_append]; exact Or.inl (Or.inr hq))
  rw [ct_σ84, ptr_mul_gen_pow, ← D.layer_y h (k := k + 1) (by omega)]
  simpa [CL, firstOf] using hr

/-- **The twelve steps on the layout.** -/
theorem ct_steps (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems)
    (hl : Main.MemL rd (Kid.lins (D.kidsAt fs cert A fp fps outs dems)))
    (h12 : D.σA fs cert rd A fp outs (.n 12) = gen ^ (D.τ - 4))
    (hrun : RunOf (D.σA fs cert rd A fp outs) (vRun 68 13) D.s0.perm)
    (h161 : D.σA fs cert rd A fp outs (.n 161) = 1 + challengeOf D.s0.perm)
    (h162 : D.σA fs cert rd A fp outs (.n 162) = challengeOf D.s0.perm) :
    ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd (D.σA fs cert rd A fp outs) vkStepsT next kret := by
  have hτ1 := h.1
  obtain ⟨-, -, -, -, p4, -, -, -, -, -, -⟩ := σA_params (D := D) (fs := fs) (cert := cert) (rd := rd)
    (A := A) (fp := fp) (outs := outs)
  have gS : ∀ st ∈ vkStepsT, GoodS rd vkSt (D.w fs cert fp outs) (D.σA fs cert rd A fp outs) st :=
    fun st hst ↦ σA_good (mem_vkT_steps hst) (noPin_steps hst)
  -- the first step
  have hptL := c0_point h
  have hpt : D.c0.point.getD (D.τ - 4) 0 = challengeOf D.s0.perm := by
    have hl4 : (D.inst.drop 4).length = D.τ - 4 := by simp [inst_length h]
    rw [c0, keccakFirstClaim, List.getD_append_right _ _ _ _ (by rw [hl4]), hl4, Nat.sub_self]
    rfl
  have hA : (Atom.frameAddr (.n step0I) (vRun 68 13)).Holds rd (D.σA fs cert rd A fp outs) := by
    have g0 : GoodS rd vkSt (D.w fs cert fp outs) (D.σA fs cert rd A fp outs) (addrT step0I (vRun 68 13)) :=
      gS _ (by rw [vkStepsT_eq]; simp [stepT0])
    have e0 : D.σA fs cert rd A fp outs (.n step0I) = ptr (fp + cert fn_idx% «verify_keccak» (.n 68)) := by
      rw [show D.σA fs cert rd A fp outs (.n step0I) = D.w fs cert fp outs step0I from g0]
      simp (config := { decide := true }) [w]
    refine frameAddr_of_stateAt (by simp) (by rw [e0]; exact stateAt_of_readsAt (ct_r68 hc)) ?_
    exact runOf_cells hrun
  obtain ⟨-, -, -, -, H0⟩ := step0_complete (c := D.c0) σA_idx (fun st hst ↦ gS st (stepT0_mem hst))
    hτ1 h12 hptL (by rw [h161, hpt, (eqKernel1 _).1]) (by rw [h162, hpt, (eqKernel1 _).2])
    h.2.2.2.1 (by rw [p4]; exact (readsAt_append.mp (ct_wts hc)).1) (by simp only [c0, keccakFirstClaim, output]) hA
  -- the later steps
  have H : ∀ s, 1 ≤ s → s < 12 → ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd (D.σA fs cert rd A fp outs) (stepS s) next kret := by
    intro s h1 h2 next kret hn
    obtain ⟨-, -, hcb, hpn, -⟩ := step_nums s h1 h2
    exact (step_complete h1 h2 hcb hpn σA_idx (fun st hst ↦ gS st (stepS_mem h1 h2 hst)) hτ1 h12
      (ct_claimRec h hc hl h1 h2)).2.2.2.2.2.2 hn
  intro next kret hn
  rw [vkStepsT_eq]
  simp only [holdsList_append]
  exact H0 (H 1 (by norm_num) (by norm_num) (H 2 (by norm_num) (by norm_num) (H 3 (by norm_num) (by norm_num) (H 4 (by norm_num) (by norm_num) (H 5 (by norm_num) (by norm_num) (H 6 (by norm_num) (by norm_num) (H 7 (by norm_num) (by norm_num) (H 8 (by norm_num) (by norm_num) (H 9 (by norm_num) (by norm_num) (H 10 (by norm_num) (by norm_num) (H 11 (by norm_num) (by norm_num) hn)))))))))))

end VkData

end
end LeanVM.Guest.Functions.VerifySub
