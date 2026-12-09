/-
  LeanVM.Guest.B1.KeccakGkr.VkCT

  `verify_keccak`'s body on its layout, whole, and its layers' calls.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCQ
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.B1.KeccakGkr.VkCM
import LeanVM.Guest.B1.KeccakGkr.VkCO
import LeanVM.Guest.B1.KeccakGkr.PackComplete
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The body, whole

`body_holds`: on the layout, the honest valuation satisfies the whole body and returns the capacity
after the slices' full queue is permuted and the cursor past the words read. `body_sizes`,
`body_bases`: the buffers' sizes and bases are the layout's. `layer_call`: layer `s`'s call names
its callee, its arguments are the ones `layKid` gives and its returns are the layer's honest ones.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

namespace VkData

variable {D : VkData} {rd : Reader} {B curE chiE owE ipE slE tbE stE : ℕ} {ls : ℕ → ℕ}

/-- **The body, on the layout.** -/
theorem body_holds (h : D.Ok) (hm : D.Mem rd B curE chiE owE ipE slE tbE ls) {σ : Val}
    (hσd : σ = D.val rd B curE chiE owE ipE slE tbE stE) :
    Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkT False
      (fun r ↦ r = capOf D.sF.perm ++ [ptr curE * gen ^ D.xs.length]) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, HF⟩ := head_first h hm hσd
  obtain ⟨-, -, -, HS⟩ := steps_on h hm hσd
  obtain ⟨-, -, -, -, -, -, hcp, HI⟩ := in_on h hm hσd
  obtain ⟨-, -, -, -, HFn⟩ := fin_on h hm hσd
  rw [vkT, holdsList_append, holdsList_append, holdsList_append]
  refine HF (HS (HI (HFn ?_)))
  rw [← hcp, ptr_mul_gen, ptr_mul_gen, xs_length h, show curE + D.lcur 24 + 18 + 64 = curE + (D.lcur 24 + 82) by omega]

/-- **The buffers' sizes.** -/
theorem body_sizes {σ : Val} :
    (vkPre.filterMap Main.Stmt.allocSz).map (fun x ↦ x.2.elim id fun s ↦ logG (σ s)) = D.sizes := by
  rw [vkPre_kernel.2.2.1]
  rfl

/-- **The buffers' bases.** -/
theorem body_bases (h : D.Ok) {σ : Val} (hσd : σ = D.val rd B curE chiE owE ipE slE tbE stE) :
    ((vkPre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
      (bases B D.sizes).map (fun b ↦ ofK (Parameters.addressOfIndex b)) := by
  have ha : ∀ x ∈ vkAllocs, σ x.1 = D.w B curE x.1.idx := by subst hσd; exact val_alloc h
  have e : vkAllocs.map (σ ∘ Prod.fst) = vkAllocs.map (fun x ↦ D.w B curE x.1.idx) :=
    List.map_congr_left (fun x hx ↦ ha x hx)
  rw [vkPre_kernel.2.2.1, List.map_map, e, bases_eq]
  simp only [vkAllocs, List.map_cons, List.map_nil, w_rword, w_claims, w_mu, w_word, w_low]

/-- Layer `s`'s carried capacity, as the layer before returned it. -/
theorem layer_cap_rets (h : D.Ok) {σ : Val} (hσd : σ = D.val rd B curE chiE owE ipE slE tbE stE) {s : ℕ}
    (h1 : 1 ≤ s) (hs : s < 24) : (cap5 (vkRetB (s - 1))).map σ = (D.layer s).cap := by
  obtain ⟨a, b, c, d, e, hc⟩ := five_of_length (D.layer_cap h hs)
  have hr : ∀ j < 5, σ (.n (vkRetB (s - 1) + j)) = (D.layer s).cap.getD j 0 := fun j hj ↦ by
    rw [step_rets h hσd (by omega) (by omega), rets_cap h (by omega) hj, show s - 1 + 1 = s by omega]
    rfl
  rw [hc]
  simp only [cap5, List.map_cons, List.map_nil]
  have h0 := hr 0 (by norm_num); have h1 := hr 1 (by norm_num); have h2 := hr 2 (by norm_num)
  have h3 := hr 3 (by norm_num); have h4 := hr 4 (by norm_num)
  rw [hc] at h0 h1 h2 h3 h4
  simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3 h4
  rw [h0, h1, h2, h3, h4]

theorem krStep_eq : krStep = 8 := rfl

theorem vkStepB_ge : ((List.range 25).all fun s ↦ Nat.ble 6 (vkStepB s)) = true := by decide +kernel

/-- **Layer `s`'s call**: its callee, its arguments and its returns, as the callee is placed. -/
theorem layer_call (h : D.Ok) (hm : D.Mem rd B curE chiE owE ipE slE tbE ls) {σ : Val}
    (hσd : σ = D.val rd B curE chiE owE ipE slE tbE stE) {s : ℕ} (hs : s < 24) (fs : FnId → ℕ)
    (ps : List ℕ) :
    (layerCall s).1 = none ∧ (layerCall s).2.1 = D.lname s ∧
      (layerCall s).2.2.1.map σ = (D.layKid fs B chiE curE tbE stE s).args ps ∧
      (layerCall s).2.2.2.map σ = (D.layer s).rets (ptr (curE + D.lcur s)) := by
  have hτ1 := h.τ_ge
  obtain ⟨p5, -, -, -, -, -, p11, p12, h17, h33, h47, aC, -, -, hS0, -⟩ := head_first h hm hσd
  obtain ⟨e0, eL, hio, -⟩ := steps_on h hm hσd
  have hy := D.layer_y h hs.le
  have hrets : (layerCall s).2.2.2.map σ = (D.layer s).rets (ptr (curE + D.lcur s)) := by
    rw [layerCall_rets hs, List.map_map]
    apply List.ext_getElem (by simp [rets_length])
    intro j h1 h2
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range, Function.comp_apply, ← List.getD_eq_getElem _ 0 h2,
      step_rets h hσd hs h1]
  refine ⟨by unfold layerCall; split <;> rfl, by unfold layerCall lname firstOf; split_ifs <;> rfl,
    ?_, hrets⟩
  rw [krStep_eq] at h33 h47
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · simp only [layerCall, ↓reduceIte, step0Call, layerArgs, layKid, List.map_append, List.map_cons,
      List.map_nil]
    rw [hS0]
    congr 1
    simp only [List.cons.injEq, and_true]
    refine ⟨by rw [p5, lcur, zero_mul, Nat.add_zero], by rw [h17, hy], by rw [h33, hy], by rw [h47, hy],
      by rw [aC, Nat.mul_zero], by rw [e0, aC, ptr_mul_gen, Nat.mul_one], ?_, p11, p12⟩
    exact hio 0 (by norm_num)
  · have hne : s ≠ 0 := by omega
    obtain ⟨e2, e4⟩ := eL s hs0 hs
    have hcur : σ (.n (vkStepB s - 1)) = ptr (curE + D.lcur s) := by
      have h6 : 6 ≤ vkStepB s := by
        have := List.all_eq_true.mp vkStepB_ge s (List.mem_range.mpr (by omega)); simpa using this
      have := step_rets h hσd (s := s - 1) (by omega) (j := 5) (by norm_num)
      rw [rets_cur h (by omega), show s - 1 + 1 = s by omega] at this
      rw [show vkStepB s - 1 = vkRetB (s - 1) + 5 by simp only [vkRetB, show s - 1 + 1 = s by omega]; omega]
      exact this
    have hcap : (cap5 (vkStepB s - 6)).map σ = (D.layer s).cap := by
      rw [← layer_cap_rets h hσd hs0 hs]
      simp only [vkRetB, show s - 1 + 1 = s by omega]
    simp only [layerCall, hne, ↓reduceIte, stepLCall, layerArgs, layKid, List.map_append, List.map_cons,
      List.map_nil]
    rw [hcap]
    congr 1
    simp only [List.cons.injEq, and_true]
    refine ⟨hcur, by rw [h17, hy], by rw [h33, hy], by rw [h47, hy],
      by rw [e2, aC, ptr_mul_gen], by rw [e4, aC, ptr_mul_gen], ?_, p11, p12⟩
    have := hio s hs
    simp only [vkIotaV, hne, ↓reduceIte] at this
    exact this

end VkData

end
end LeanVM.Guest.B1.VerifySub
