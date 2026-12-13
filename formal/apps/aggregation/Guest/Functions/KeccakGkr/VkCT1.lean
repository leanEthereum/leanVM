/-
  Guest.Functions.KeccakGkr.VkCT1

  `verify_keccak`'s layout in memory: the caller's words, the buffers, the frame runs, the callees'
  words and returned layouts.
-/

module

public import Guest.Functions.KeccakGkr.VkCN
import Guest.Functions.KeccakGkr.WinTab
import Mathlib.Data.List.GetD

/-!
# The layout in memory

On the layout (`Ctx`), with the callees' words in memory: the caller's words (`ct_fs`, `ct_cur`,
`ct_rho`, `ct_wts`, `ct_zv`, `ct_sl`), the buffers (`ct_b54`, `ct_b84`, `ct_b88`), the frame runs
(`ct_r68`, `ct_r650`, `ct_rL`), a callee's returned layout (`ct_out`), layer `k`'s words
(`ct_layLin`); the buffers' bases and the frame runs' addresses in the honest valuation.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Guest.Memory LeanVM.Guest.Functions.ForwardEval
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common.Parameters

@[expose] public section

namespace VkData

variable {D : VkData} {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {rd : Reader} {A : VkAt} {fp : ℕ}
  {fps : List ℕ} {outs : List (List E × Main.Layout)} {dems : List Main.Layout}

/-! ## The caller's words -/

theorem ct_lin (hc : D.Ctx fs cert κ rd A fp fps outs dems) {b : ℕ} {ws : List E} (hq : (b, ws) ∈ D.linA A) :
    ReadsAt rd (ptr b) ws :=
  memL_entry hc.lin hq

theorem ct_fs (hc : D.Ctx fs cert κ rd A fp fps outs dems) : ReadsAt rd (ptr A.fsE) (cellsList D.S) :=
  ct_lin hc (by simp [linA, vkLin])

theorem ct_cur (hc : D.Ctx fs cert κ rd A fp fps outs dems) : ReadsAt rd (ptr A.curE) D.xs :=
  ct_lin hc (by simp [linA, vkLin])

theorem ct_rho (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    ReadsAt rd (ptr A.rhoE) (D.chis.take D.τ ++ (D.s0.squeezeN 1).1) :=
  ct_lin hc (by simp [linA, vkLin, s0])

theorem ct_wts (hc : D.Ctx fs cert κ rd A fp fps outs dems) : ReadsAt rd (ptr A.wtsE) (D.cs ++ D.es) :=
  ct_lin hc (by simp [linA, vkLin])

theorem ct_zv (hc : D.Ctx fs cert κ rd A fp fps outs dems) : ReadsAt rd (ptr A.zvE) D.point :=
  ct_lin hc (by simp [linA, vkLin])

theorem ct_sl (hc : D.Ctx fs cert κ rd A fp fps outs dems) : ReadsAt rd (ptr A.slE) D.slices :=
  ct_lin hc (by simp [linA, vkLin])

/-! ## The buffers and the frame runs -/

theorem ct_b54 (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    ReadsAt rd (ptr (vkB54 fs fp)) ((D.rec0 A.curE outs ++ ((dems.getD 13 []).headD (0, [])).2).take (5 * D.ny)) :=
  memL_entry hc.bufs (by rw [bufA_eq]; simp)

theorem ct_b84 (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    ReadsAt rd (ptr (D.b84 fs fp)) ((D.claims fs A.rhoE A.wtsE fps).take 286) :=
  memL_entry hc.bufs (by rw [bufA_eq]; simp)

theorem ct_b88 (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    ReadsAt rd (ptr (D.b88 fs fp)) ((vkEqTab (D.inst.take 4) 4).take 30) :=
  memL_entry hc.bufs (by rw [bufA_eq]; simp)

theorem ct_r68 (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    ReadsAt rd (ptr (fp + cert fn_idx% «verify_keccak» (.n 68))) (cellsList (D.layer 0).S) :=
  memL_entry hc.runs (by simp [Lret, Lfr])

theorem ct_r650 (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    ReadsAt rd (ptr (fp + cert fn_idx% «verify_keccak» (.n 650))) (cellsList D.S4) :=
  memL_entry hc.runs (by simp [Lret, Lfr])

theorem ct_rL (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    ReadsAt rd (ptr (fp + cert fn_idx% «verify_keccak» (.n (slP 715 15)))) (cellsList D.sF.perm) :=
  memL_entry hc.runs (by simp [Lret, Lfr])

/-! ## The callees -/

/-- **Callee `k`'s returned layout is in memory.** -/
theorem ct_out (hc : D.Ctx fs cert κ rd A fp fps outs dems) {k : ℕ} (hk : k < 15) {b : ℕ} {ws : List E}
    (hq : (b, ws) ∈ (outs.getD k ([], [])).2) : ReadsAt rd (ptr b) ws := by
  have hko : k < outs.length := by rw [hc.outs_len]; exact hk
  rw [List.getD_eq_getElem _ _ hko] at hq
  exact memL_entry hc.taken (takenOuts_atAllO_get (D.kidsA fs cert A fp) [] [] [] fps outs dems k
    (by rw [kidsA_length]; exact hk) (by rw [hc.fps_len]; exact hk) hko (by rw [hc.dems_len]; exact hk)
    (kidsA_taken _) _ hq)

theorem take_succ_split {l : List ℕ} {k : ℕ} (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l.getD k 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.getD_eq_getElem _ _ hk]; rfl

/-- **Layer `k`'s words are in memory.** -/
theorem ct_layLin (hc : D.Ctx fs cert κ rd A fp fps outs dems)
    (hl : Main.MemL rd (Kid.lins (D.kidsAt fs cert A fp fps outs dems))) {k : ℕ} (hk : k < 12) :
    Main.MemL rd (layerLin (D.layer k) (firstOf k) (D.CL fs fp A.rhoE A.wtsE (fps.take k) k)
      (layerSp cert fp (fps.take k) k) (A.curE + D.lcur k) (D.b84 fs fp + 22 * (k + 1)) A.tbE
      (fps.getD k 0 + fs (layerName (firstOf k)))) := by
  have hkf : k < fps.length := by rw [hc.fps_len]; omega
  intro q hq
  refine hl q (lins_atAllO_get (D.kidsA fs cert A fp) [] [] [] fps outs dems k
    (by rw [kidsA_length]; omega) hkf (by rw [hc.outs_len]; omega) (by rw [hc.dems_len]; omega) q ?_)
  simp only [kidsA, kids_layer _ _ _ _ _ _ _ hk, layKid, List.nil_append, take_succ_split hkf,
    List.dropLast_concat, lastFp_concat]
  exact hq

/-! ## The bases and the runs' addresses -/

theorem ct_σ54 : D.σA fs cert rd A fp outs (.n 54) = ptr (vkB54 fs fp) := by
  rw [σA_allocDyn (n := 53) (by simp [vkT, vkHeadT, vkRoundsT])]
  simp [w]

theorem ct_σ84 : D.σA fs cert rd A fp outs (.n 84) = ptr (D.b84 fs fp) := by
  rw [σA_alloc (n := 286) (by simp [vkT, vkFirstT])]
  simp [w]

theorem ct_σ88 : D.σA fs cert rd A fp outs (.n 88) = ptr (D.b88 fs fp) := by
  rw [σA_alloc (n := 30) (by simp [vkT, vkFirstT])]
  simp [w]

end VkData

end
end LeanVM.Guest.Functions.VerifySub
