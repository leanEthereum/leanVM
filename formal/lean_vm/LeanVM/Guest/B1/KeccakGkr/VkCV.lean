/-
  LeanVM.Guest.B1.KeccakGkr.VkCV

  `verify_keccak` complete, placed, within its bound.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCW
public import LeanVM.Guest.B1.KeccakGkr.VkCU
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.B1.KeccakGkr.VkCM
import LeanVM.Guest.B1.KeccakGkr.VkCR
import LeanVM.Guest.B1.KeccakGkr.VkCT
import LeanVM.Guest.B1.KeccakGkr.VkBody
import LeanVM.Guest.B1.KeccakGkr.VkHolds
import LeanVM.Protocol.Verifier.EqKernel
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases

/-!
# `verify_keccak`, complete and placed

`verify_keccak_completeAtB_fs`: `VkCompleteAtBK B2C.fs cert κ vkBound` (`VkCW`). The run is read back as a
`VkData` (`vkData_of_run`); the body is flat (`completeAt_flatGB`): its five buffers' words
(`VkData.own`, `own_fit`), its twenty-seven callees (`VkData.kids`, complete within their words by
`kids_completeB_fs`, at most `77582` words by `kidsB_fs_le`), and what the flat body asks (`vk_obl`):
its honest valuation on the layout (`body_holds`), its frames (`calls_match`) and loads (`loads_in`),
the callees' words in memory and in its regions (`kids_lin_mem`, `kids_lin_region`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

theorem vk_noLoadIte : vkPre.all noLoadIte = true := by decide +kernel

theorem vk_loop : coreProgram.loop fn_idx% «verify_keccak» = false := by decide +kernel

namespace VkData

variable {D : VkData}

theorem own_fit (h : D.Ok) (B chiE : ℕ) (ls : ℕ → ℕ) :
    List.Forall₂ (fun c s ↦ c.length ≤ s) (D.own B chiE ls) D.sizes := by
  have hτ := h.τ_ge
  have e1 : (eqLevels (D.chis.take 4) 4).length = 30 := by
    rw [eqLevels_length (by simp; have := h.chis_len; omega)]; rfl
  have e2 : (eqLevels D.wp 6).length = 126 := by rw [eqLevels_length (by rw [wp_length])]; rfl
  have e3 : (eqLevels D.I.1 4).length = 30 := by rw [eqLevels_length (by rw [I1_length h])]; rfl
  simp only [own, sizes, List.forall₂_cons, List.Forall₂.nil, and_true]
  exact ⟨by rw [wp_length], by rw [claims_length h], by rw [e1], by rw [e2], by rw [e3]⟩

theorem sizes_sum : D.sizes.sum = 742 := rfl

end VkData

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

open VkData in
-- The linter puts each named binder's type in weak head normal form: here the callees' list.
set_option linter.constructorNameAsVariable false in
/-- **What `completeAt_flatGB` asks of `verify_keccak`'s body**, on an honest run's data. -/
theorem vk_obl {D : VkData} (h : D.Ok) (curE chiE owE ipE slE tbE stE fp : ℕ) (fps : List ℕ)
    (outs : List (List E × Main.Layout))
    (hlen : fps.length = (D.kids fs (fp + fs fn_idx% «verify_keccak») curE chiE owE ipE slE tbE stE).length)
    (hout : OutsOk (atAllG [] (D.kids fs (fp + fs fn_idx% «verify_keccak») curE chiE owE ipE slE tbE stE) fps) outs)
    (rd : Reader)
    (hB : MemL rd (bufL (fp + fs fn_idx% «verify_keccak») D.sizes
      (D.own (fp + fs fn_idx% «verify_keccak») chiE (D.lsOf fs fps))))
    (hLin : MemL rd (D.lin curE chiE owE ipE slE tbE))
    (hto : MemL rd (takenOuts
      (atAllG [] (D.kids fs (fp + fs fn_idx% «verify_keccak») curE chiE owE ipE slE tbE stE) fps) outs)) :
    MemL rd (Kid.lins (atAllG [] (D.kids fs (fp + fs fn_idx% «verify_keccak») curE chiE owE ipE slE tbE stE) fps)) ∧
    RegionsOk (fun i ↦ RegionL (D.lin curE chiE owE ipE slE tbE) i ∨
        RegionL (bufL (fp + fs fn_idx% «verify_keccak») D.sizes
          (D.own (fp + fs fn_idx% «verify_keccak») chiE (D.lsOf fs fps))) i)
      (fun _ ↦ False) (atAllG [] (D.kids fs (fp + fs fn_idx% «verify_keccak») curE chiE owE ipE slE tbE stE) fps)
      outs ∧
    ∃ σ : Val, (fn% «verify_keccak»).params.map σ = D.args curE chiE owE ipE slE tbE stE ∧
      (∀ s ∈ vkPre, DispOk σ s) ∧
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ (fn% «verify_keccak»).body False
        (fun r ↦ r = capOf D.sF.perm ++ [ptr curE * gen ^ D.xs.length]) ∧
      (vkPre.filterMap Main.Stmt.allocSz).map (fun x ↦ x.2.elim id fun s ↦ logG (σ s)) = D.sizes ∧
      ((vkPre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
        (bases (fp + fs fn_idx% «verify_keccak») D.sizes).map (fun b ↦ ofK (Parameters.addressOfIndex b)) ∧
      CallsMatch σ ((vkPre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ))
        (atAllG [] (D.kids fs (fp + fs fn_idx% «verify_keccak») curE chiE owE ipE slE tbE stE) fps) outs ∧
      ∀ q ∈ vkPre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * Parameters.addressOfIndex q.2 =
        Parameters.addressOfIndex i ∧
        (RegionL (D.lin curE chiE owE ipE slE tbE) i ∨
          RegionL (bufL (fp + fs fn_idx% «verify_keccak») D.sizes
            (D.own (fp + fs fn_idx% «verify_keccak») chiE (D.lsOf fs fps))) i ∨
          outRegion (atAllG [] (D.kids fs (fp + fs fn_idx% «verify_keccak») curE chiE owE ipE slE tbE stE) fps)
            outs i) := by
  generalize fp + fs fn_idx% «verify_keccak» = B at hB hout hto hlen ⊢
  have hk := kids_length (D := D) fs B curE chiE owE ipE slE tbE stE
  have hfl : fps.length = 27 := by rw [hlen, hk]
  have hlenA : (atAllG [] (D.kids fs B curE chiE owE ipE slE tbE stE) fps).length = 27 := by
    rw [atAllG_length, hk, hfl]; rfl
  obtain ⟨hol, hoi⟩ := outsOk_getElem hout
  have hto' := memL_takenOuts hto
  have hol' : outs.length = 27 := by rw [hol, hlenA]
  have hlayK : ∀ s (hs : s < 24), (D.kids fs B curE chiE owE ipE slE tbE stE)[s]'(by omega) =
      D.layKid fs B chiE curE tbE stE s := fun s hs ↦ by
    simp [kids, List.getElem_append_left (by simpa using hs : s < ((List.range 24).map _).length)]
  -- the layers' buffers
  have hlay : ∀ s (hs : s < 24), (outs[s]'(by omega)).2 =
      layerBufs (D.layer s) (ptr (curE + D.lcur s)) (D.lsOf fs fps s) := by
    intro s hs
    have := hoi s (by omega) (by omega) (by rw [atAllG_getElem]; simp [hlayK s hs, layKid])
    rw [atAllG_getElem] at this
    simp only [hlayK s hs, layKid, List.nil_append] at this
    rw [this.2, take_last (by omega)]
    rfl
  have hm : D.Mem rd B curE chiE owE ipE slE tbE (D.lsOf fs fps) := ⟨hB, hLin, fun s hs ↦ by
    rw [← hlay s hs]
    exact hto' s (by omega) (by omega) (by rw [atAllG_getElem]; simp [hlayK s hs, layKid])⟩
  have hσd : D.val rd B curE chiE owE ipE slE tbE stE = D.val rd B curE chiE owE ipE slE tbE stE := rfl
  have hcm := calls_match h hm hσd hfl hout
  refine ⟨memL_lins_of fun i hi ↦ ?_, regionsOk_ofI fun i hi ht x hx ↦ ?_,
    D.val rd B curE chiE owE ipE slE tbE stE, ?_, vkPre_disp _, ?_, body_sizes, body_bases h hσd, by rw [vkPre_callSF]; exact hcm, ?_⟩
  · rw [atAllG_getElem]
    have := kids_lin_mem h hm hfl i (by rw [hlenA] at hi; rw [hk]; exact hi)
    simpa using this
  · rw [atAllG_getElem] at hx
    simp only [List.nil_append] at hx
    refine kids_lin_region h hfl (T := fun i x ↦ (RegionL (D.lin curE chiE owE ipE slE tbE) x ∨
        RegionL (bufL B D.sizes (D.own B chiE (D.lsOf fs fps))) x) ∨ False ∨
        ∃ j, ∃ hjk : j < (atAllG [] (D.kids fs B curE chiE owE ipE slE tbE stE) fps).length,
          ∃ hjo : j < outs.length, j < i ∧
            (atAllG [] (D.kids fs B curE chiE owE ipE slE tbE stE) fps)[j].taken = true ∧
            RegionL (outs[j]).2 x)
      (fun j x hx ↦ Or.inl (Or.inl hx)) (fun j x hx ↦ Or.inl (Or.inr hx))
      (fun k hk j hkj x hx ↦ Or.inr (Or.inr ⟨k, by omega, by omega, hkj,
        by rw [atAllG_getElem]; simp [hlayK k hk, layKid], by rw [hlay k hk]; exact hx⟩))
      i (by rw [hlenA] at hi; rw [hk]; exact hi) x hx
  · rw [show (fn% «verify_keccak»).params = (List.range 13).map V.n from rfl]
    have hpar := (val_good (rd := rd) (B := B) (curE := curE) (chiE := chiE) (owE := owE) (ipE := ipE)
      (slE := slE) (tbE := tbE) (stE := stE) h).2.2
    apply List.ext_getElem (by simp [args_length h])
    intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 h2,
      ← hpar i h1]
  · exact vk_body ▸ body_holds h hm hσd
  · exact loads_in h hm hσd (T := fun i ↦ RegionL (D.lin curE chiE owE ipE slE tbE) i ∨
        RegionL (bufL B D.sizes (D.own B chiE (D.lsOf fs fps))) i ∨
        outRegion (atAllG [] (D.kids fs B curE chiE owE ipE slE tbE stE) fps) outs i)
      (fun i hi ↦ Or.inl hi) (fun i hi ↦ Or.inr (Or.inl hi))
      (fun s hs i hi ↦ Or.inr (Or.inr (outRegion_ofI s (by omega) (by omega)
        (by rw [atAllG_getElem]; simp [hlayK s hs, layKid]) (by rw [hlay s hs]; exact hi))))

open VkData in
/-- **`verify_keccak` is complete, placed, within `vkBound` words at `B2C.fs`.** -/
theorem verify_keccak_completeAtB_fs {κ : ℕ} (hκ : 11 ≤ κ) :
    VkCompleteAtBK LeanVM.Guest.B2C.fs cert κ vkBound := by
  intro τ f chis outs xs point slices s' curE chiE owE ipE slE tbE stE hτ1 hτ2 hchis houts hf hc hrun
  obtain ⟨D, rfl, rfl, rfl, rfl, rfl, h, rfl, rfl, rfl⟩ := vkData_of_run hτ1 hτ2 hchis houts hf hc hrun
  refine (completeAt_flatGB (fs := LeanVM.Guest.B2C.fs) (cert := cert) find_vk vk_loop κ
    (D.lin curE chiE owE ipE slE tbE) (D.args curE chiE owE ipE slE tbE stE)
    (capOf D.sF.perm ++ [ptr curE * gen ^ D.xs.length]) (vk_body.trans vkT_pre)
    vkPre_kernel.1 vkPre_kernel.2.1 vk_noLoadIte D.sizes
    (fun fp fps ↦ D.own (fp + LeanVM.Guest.B2C.fs fn_idx% «verify_keccak») chiE (D.lsOf LeanVM.Guest.B2C.fs fps))
    (fun fp fps ↦ own_fit h _ _ _)
    (fun fp ↦ D.kids LeanVM.Guest.B2C.fs (fp + LeanVM.Guest.B2C.fs fn_idx% «verify_keccak») curE chiE owE ipE
      slE tbE stE)
    (D.kidsB LeanVM.Guest.B2C.fs 234 56 116 138 15) 77582
    (fun fp ↦ kids_completeB_fs h hκ _ curE chiE owE ipE slE tbE stE)
    (fun fp ↦ (kids_boundB _ curE chiE owE ipE slE tbE stE 234 56 116 138 15).trans (kidsB_fs_le h))
    (fun fp fps outs hlen _ hout rd _ hB hLin hto ↦
      vk_obl h curE chiE owE ipE slE tbE stE fp fps outs hlen hout rd hB hLin hto)).mono le_rfl ?_
  rw [sizes_sum]
  rfl

end
end LeanVM.Guest.B1.VerifySub
