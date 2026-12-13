/-
  Guest.Functions.KeccakGkr.VkCV

  `verify_keccak` complete and placed on the honest data, with its callees' demands composed.
-/

module

public import Guest.Functions.KeccakGkr.VkCM
public import Guest.Functions.KeccakGkr.VkCK
import Guest.Functions.KeccakGkr.VkCS
import Guest.Functions.KeccakGkr.VkCT
import Guest.Functions.KeccakGkr.VkCU
import Guest.Functions.KeccakGkr.VkCR
import Guest.Functions.KeccakGkr.VkBody
import Guest.Functions.KeccakGkr.VkHoldsOf
import Guest.Memory.Straight
import Guest.Functions.KeccakGkr.VkCE
import Mathlib.Data.List.GetD

/-!
# `verify_keccak` on the honest data

`vk_completeAtDem`: for a `VkData` `D` with `D.Ok` and the caller's addresses `A`, `verify_keccak`
is complete with no demand (`completeAt_flatDemO`): its buffers' words `D.own`, its fifteen
callees `D.kids` (`kids_dem`), its frame runs (`vk_runs`), its honest valuation `D.σA` on the
layout (`body_holds`), its frames (`calls_match`) and loads (`loads_in`). It returns the run of the
slices' last permutation (with its callees' returned layouts) and the cursor past the words read.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Memory LeanVM.Guest.Functions.ForwardEval
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common.Parameters
open LeanVM.Protocol.KeccakGkr Finset
open LeanVM.Guest.Functions.Main (MemL RegionL)

@[expose] public section

/-- The atoms the body's own facts come from. -/
theorem vk_mems :
    Stmt.atom (.hint (.allocDyn (.n 54) (.n 53))) ∈ vkT ∧ Stmt.atom (.hint (.alloc (.n 84) 286)) ∈ vkT ∧
    Stmt.atom (.hint (.alloc (.n 88) 30)) ∈ vkT ∧ addrT step0I (vRun 68 13) ∈ vkT ∧
    addrT 668 (vRun 650 13) ∈ vkT ∧ addrT (vkE + 6) (vRun (slP 715 15) 13) ∈ vkT := by
  have h : [Stmt.atom (.hint (.allocDyn (.n 54) (.n 53))), .atom (.hint (.alloc (.n 84) 286)),
      .atom (.hint (.alloc (.n 88) 30)), addrT step0I (vRun 68 13), addrT 668 (vRun 650 13),
      addrT (vkE + 6) (vRun (slP 715 15) 13)].all (fun t ↦ vkT.any fun s ↦ stmtEqb s t) = true := by
    decide +kernel
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  exact ⟨mem_of_any h.1, mem_of_any h.2.1, mem_of_any h.2.2.1, mem_of_any h.2.2.2.1,
    mem_of_any h.2.2.2.2.1, mem_of_any h.2.2.2.2.2⟩

theorem vk_params : (fn% «verify_keccak»).params = (List.range 11).map V.n := by decide +kernel

namespace VkData

variable {D : VkData} {fs : FnId → ℕ} {cert : FnId → V → ℕ}

theorem kidsOBound_kids (A : VkAt) (KP KR fp : ℕ) :
    kidsOBound fs (D.kidsA fs cert A fp) (D.Bs fs KP KR) = (D.Bs fs KP KR).sum := by
  simp [kidsA, kids, kidsOBound, layKid, kid4, kidL, kid6, Bs, List.range_succ, Nat.add_assoc]

theorem w_eq {fp : ℕ} {outs : List (List E × Main.Layout)} :
    D.w fs cert fp outs 54 = ptr (vkB54 fs fp) ∧ D.w fs cert fp outs 84 = ptr (D.b84 fs fp) ∧
    D.w fs cert fp outs 88 = ptr (D.b88 fs fp) ∧
    D.w fs cert fp outs step0I = ptr (fp + cert fn_idx% «verify_keccak» (.n 68)) ∧
    D.w fs cert fp outs 668 = ptr (fp + cert fn_idx% «verify_keccak» (.n 650)) ∧
    D.w fs cert fp outs (vkE + 6) = ptr (fp + cert fn_idx% «verify_keccak» (.n (slP 715 15))) := by
  simp (config := { decide := true }) [w]

/-- **`verify_keccak` on the honest data**, complete with no demand, by the node at the honest
valuation whose callees' trees are exact. -/
theorem vk_completeAtDem (h : D.Ok) (hfit : Lift.RunsFit fs cert)
    (hri : ∀ f fn, coreProgram.find? f = some fn → ∀ p r rs p' r' rs',
      Atom.frameAddr p (r :: rs) ∈ Lift.blockAtoms fn.body →
      Atom.frameAddr p' (r' :: rs') ∈ Lift.blockAtoms fn.body →
      ∀ (k : ℕ) (hk : k < (r :: rs).length) (k' : ℕ) (hk' : k' < (r' :: rs').length),
        cert f r + k = cert f r' + k' → (r :: rs)[k] = (r' :: rs')[k'])
    {κ : ℕ} (hκ : 11 ≤ κ) {KP KR : ℕ} (hKP : ∀ first < 2, fs (packLoopName first) ≤ KP)
    (hKR : ∀ first < 2, fs (remLoopName first) ≤ KR) (htk : ∀ f, fs (tailKey f) ≤ fs f) (A : VkAt) :
    CompleteAtDem fs cert κ fn_idx% «verify_keccak» (fun _ ↦ D.linA A) (D.argsA A)
      (fun fp r L Ld ↦ (∃ L₂, L = D.Lret cert fp ++ L₂) ∧ r = D.rets cert A.curE fp ∧ Ld = [])
      (fun rd t ↦ ∃ (fp : ℕ) (_ : List ℕ) (σ : Val) (ks : List Tree), t = .node fn_idx% «verify_keccak» σ D.vkSizes ks ∧ True ∧
        KidsT (flatCalls vkPre σ) ((D.kidsA fs cert A fp).map fun _ => exT rd) ks)
      (fs fn_idx% «verify_keccak» + D.vkSizes.sum + (D.Bs fs KP KR).sum) := by
  have hruns := vk_runs (D := D) hfit hri
  refine completeAt_flatDemO find_vk vk_loop κ (fun _ ↦ D.linA A) (D.argsA A)
    (by rw [vk_body, vkT_pre]) vkPre_kernel.1 vkPre_kernel.2.1 D.vkSizes
    (fun fp _ ↦ D.Lret cert fp) (fun fp _ ↦ D.Lfr cert fp) (fun fp _ ↦ hruns.1 fp) (fun fp _ ↦ hruns.2.1 fp)
    (D.kidsA fs cert A) (D.Bs fs KP KR) _ exT
    (fun fp ↦ kids_dem h hfit hri hκ hKP hKR htk _ _ _ _ _ _ fp)
    (fun fp ↦ (kidsOBound_kids A KP KR fp).le) (fun _ ↦ D.ownA fs A)
    (fun _ _ _ _ ↦ by
      simp only [ownA, own, vkSizes]
      exact .cons (List.length_take_le _ _) (.cons (List.length_take_le _ _)
        (.cons (List.length_take_le _ _) .nil)))
    (fun fp _ _ _ ↦ D.rets cert A.curE fp) (fun _ _ _ _ ↦ []) _ (fun _ _ _ _ ↦ True) ?_
  intro fp fps outs dems hl hol hdl hge ho _
  refine ⟨⟨⟨_, rfl⟩, rfl, rfl⟩, fun rd hlow hR hB hLin _ hT ↦ ?_⟩
  have hk := kids_length (D := D) (fs := fs) (cert := cert) A.curE A.rhoE A.wtsE A.zvE A.tbE A.stream fp
  have hc : D.Ctx fs cert κ rd A fp fps outs dems :=
    ⟨by rw [hl]; exact hk, by rw [hol]; exact hk, by rw [hdl]; exact hk, hge, ho, hlow, hR, hB, hLin, hT⟩
  obtain ⟨hlins, hreg⟩ := kids_lins h hc
  obtain ⟨hh, h53⟩ := body_holds h hc hlins
  have hal : (D.argsA A).length = vkNParams := rfl
  have gd := fun {s} (hs : s ∈ vkT) (hp : pinB s = false) ↦
    vk_good (rd := rd) (w := D.w fs cert fp outs) hal hs hp
  obtain ⟨m54, m84, m88, m68, m650, mL⟩ := vk_mems
  obtain ⟨w54, w84, w88, w68, w650, wL⟩ := w_eq (D := D) (fs := fs) (cert := cert) (fp := fp) (outs := outs)
  have hy : 5 * D.ny < 2 ^ 64 - 1 := by have := h.2.1; simp only [ny]; omega
  refine ⟨hlins, hreg, D.σA fs cert rd A fp outs, ?_, vkPre_disp _, by rw [vk_body]; exact hh, ?_, ?_, ?_,
    hruns.2.2 _ fp, calls_match h hc hlins, loads_in h hc, trivial⟩
  · rw [vk_params]
    refine List.ext_getElem (by simp [argsA, vkArgs]) fun i h1 _ ↦ ?_
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    rw [σA, vk_param hal h1, List.getD_eq_getElem]
  · rw [vkPre_kernel.2.2.2.1]
    simp [vkAllocs, vkSizes, h53, logG_gen_pow hy]
  · rw [vkPre_kernel.2.2.2.1]
    have e54 : D.σA fs cert rd A fp outs (.n 54) = _ := gd m54 rfl
    have e84 : D.σA fs cert rd A fp outs (.n 84) = _ := gd m84 rfl
    have e88 : D.σA fs cert rd A fp outs (.n 88) = _ := gd m88 rfl
    simp only [vkAllocs, List.map_cons, List.map_nil, vkSizes, bases]
    rw [e54, e84, e88]
    simp only [w54, w84, w88, vkB54, b84, b88, ptr, Nat.add_assoc]
  · rw [vkPre_kernel.2.2.1]
    have e68 : D.σA fs cert rd A fp outs (.n step0I) = _ := gd m68 rfl
    have e650 : D.σA fs cert rd A fp outs (.n 668) = _ := gd m650 rfl
    have eL : D.σA fs cert rd A fp outs (.n (vkE + 6)) = _ := gd mL rfl
    simp only [vkAddrs, List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl)
    · rw [e68]; exact w68
    · rw [e650]; exact w650
    · rw [eL]; exact wL

end VkData

end
end LeanVM.Guest.Functions.VerifySub
