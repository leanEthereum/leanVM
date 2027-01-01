/-
  LeanVM.Guest.B1.KeccakGkr.VkCT3

  `verify_keccak`'s twelve steps on its layout.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCT2
public import LeanVM.Guest.B1.KeccakGkr.VkCQ
import LeanVM.Guest.B1.KeccakGkr.VkCX
import LeanVM.Guest.B1.KeccakGkr.VkChecks
import LeanVM.Guest.B1.KeccakGkr.PackComplete
import LeanVM.Guest.B1.KeccakGkr.LayerCG
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import LeanVM.Guest.B1.KeccakGkr.VkCU1
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»

/-!
# The steps, on the layout

`step_rec`: on the layout, with the callees' words in
memory, claim `s ≥ 1`'s record at `claims·g^(22 s)` (from layer `s`'s words). `ct_steps`: the
twelve steps hold on the honest valuation.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_keccak"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

namespace VkData

variable {D : VkData} {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {rd : Reader} {A : VkAt} {fp : ℕ}
  {fps : List ℕ} {outs : List (List E × Main.Layout)} {dems : List Main.Layout}

/-- **The twelve steps on the layout.** -/
theorem ct_steps (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems)
    (hl : Main.MemL rd (Kid.lins (D.kidsAt fs cert A fp fps outs dems)))
    (h11 : D.σA fs cert rd A fp outs (.n v% "pack_g") = gen ^ (D.τ - 4))
    (hrun : RunOf (D.σA fs cert rd A fp outs) (vRun v% "seg_run" 13) D.s0.perm)
    (h169 : D.σA fs cert rd A fp outs (.n v% "seg_w[0]") = 1 + challengeOf D.s0.perm)
    (h170 : D.σA fs cert rd A fp outs (.n v% "seg_w[1]") = challengeOf D.s0.perm) :
    ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd (D.σA fs cert rd A fp outs) vkStepsT next kret := by
  have hτ1 := h.1
  obtain ⟨-, -, -, -, p4, -, -, -, -, -⟩ := σA_params (D := D) (fs := fs) (cert := cert) (rd := rd)
    (A := A) (fp := fp) (outs := outs)
  have gS : ∀ st ∈ vkStepsT, GoodS rd vkSt (D.w fs cert fp outs) (D.σA fs cert rd A fp outs) st :=
    fun st hst ↦ σA_good (mem_vkT_steps hst) (noPin_steps hst)
  -- the first step
  have hptL := c0_point h
  have hpt : D.c0.point.getD (D.τ - 4) 0 = challengeOf D.s0.perm := by
    have hl4 : (D.inst.drop 4).length = D.τ - 4 := by simp [inst_length h]
    rw [c0, keccakFirstClaim, List.getD_append_right _ _ _ _ (by rw [hl4]), hl4, Nat.sub_self]
    rfl
  have hA : (Atom.frameAddr (.n step0I) (vRun v% "seg_run" 13)).Holds rd (D.σA fs cert rd A fp outs) := by
    have g0 : GoodS rd vkSt (D.w fs cert fp outs) (D.σA fs cert rd A fp outs) (addrT step0I (vRun v% "seg_run" 13)) :=
      gS _ (by refine mem_stepT0 ?_; simp [stepT0])
    have e0 : D.σA fs cert rd A fp outs (.n step0I) = ptr (fp + cert fn_idx% «verify_keccak» (.n v% "seg_run")) := by
      rw [show D.σA fs cert rd A fp outs (.n step0I) = D.w fs cert fp outs step0I from g0]
      simp (config := { decide := true }) [w]
    refine frameAddr_of_stateAt (by simp) (by rw [e0]; exact stateAt_of_readsAt (ct_r67 hc)) ?_
    exact runOf_cells hrun
  obtain ⟨-, -, -, -, H0⟩ := step0_complete (c := D.c0) σA_idx (fun st hst ↦ gS st (mem_stepT0 hst))
    hτ1 h11 hptL (by rw [h169, hpt, (eqKernel1 _).1]) (by rw [h170, hpt, (eqKernel1 _).2])
    h.2.2.2.1 (by rw [p4]; exact (readsAt_append.mp (ct_wts hc)).1) (by simp only [c0, keccakFirstClaim, output]) hA
  -- the later steps
  have H : ∀ s, 1 ≤ s → s < 12 → ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd (D.σA fs cert rd A fp outs) (stepS s) next kret := by
    intro s h1 h2 next kret hn
    obtain ⟨-, -, hcb, hpn⟩ := step_nums s h1 h2
    exact (step_complete h1 h2 hcb hpn σA_idx (fun st hst ↦ gS st (mem_stepS h1 h2 hst)) hτ1 h11
      (step_rec h hc hl h1 h2)).2.2.2.2.2.2 hn
  have HL : ∀ l : List ℕ, (∀ s ∈ l, 1 ≤ s ∧ s < 12) → ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd (D.σA fs cert rd A fp outs) (l.map stepS).flatten next kret := by
    intro l hl next kret hn
    induction l with
    | nil => exact hn
    | cons s l ih =>
      rw [List.map_cons, List.flatten_cons, holdsList_append]
      exact H s (hl s (by simp)).1 (hl s (by simp)).2 (ih fun s hs ↦ hl s (by simp [hs]))
  intro next kret hn
  rw [vkStepsT, holdsList_append]
  exact H0 (HL _ (fun s hs ↦ by have := List.mem_range'_1.1 hs; omega) hn)

end VkData

end
end LeanVM.Guest.B1.VerifySub
