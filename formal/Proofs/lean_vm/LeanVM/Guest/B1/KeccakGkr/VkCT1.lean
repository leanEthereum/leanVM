/-
  LeanVM.Guest.B1.KeccakGkr.VkCT1

  `verify_keccak`'s layout in memory: the caller's words, the buffers, the frame runs, the callees'
  words and returned layouts.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCN
import LeanVM.Guest.B1.KeccakGkr.WinTab
import Mathlib.Data.List.GetD
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»

/-!
# The layout in memory

On the layout (`Ctx`), with the callees' words in memory: the caller's words (`ct_fs`, `ct_cur`,
`ct_rho`, `ct_wts`, `ct_zv`, `ct_sl`), the buffers (`ct_b53`, `ct_b92`, `ct_b96`), the frame runs
(`ct_r67`, `ct_r612`, `ct_rL`), a callee's returned layout (`ct_out`), layer `k`'s words
(`layer_lin_mem`); the buffers' bases and the frame runs' addresses in the honest valuation.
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

theorem ct_b53 (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    ReadsAt rd (ptr (vkB53 fs fp)) ((D.rec0 A.curE outs ++ ((dems.getD 13 []).headD (0, [])).2).take (5 * D.ny)) :=
  memL_entry hc.bufs (by rw [bufA_eq]; simp)

theorem ct_b92 (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    ReadsAt rd (ptr (D.b92 fs fp)) ((D.claims fs A.rhoE A.wtsE fps).take 286) :=
  memL_entry hc.bufs (by rw [bufA_eq]; simp)

theorem ct_b96 (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    ReadsAt rd (ptr (D.b96 fs fp)) ((vkEqTab (D.inst.take 4) 4).take 30) :=
  memL_entry hc.bufs (by rw [bufA_eq]; simp)

theorem ct_r67 (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    ReadsAt rd (ptr (fp + cert fn_idx% «verify_keccak» (.n v% "seg_run"))) (cellsList (D.layer 0).S) :=
  memL_entry hc.runs (by simp [Lret, Lfr])

theorem ct_r612 (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    ReadsAt rd (ptr (fp + cert fn_idx% «verify_keccak» (.n v% "gamma_run"))) (cellsList D.S4) :=
  memL_entry hc.runs (by simp [Lret, Lfr])

theorem ct_rL (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    ReadsAt rd (ptr (fp + cert fn_idx% «verify_keccak» (.n (slP v% "slice" 15)))) (cellsList D.sF.perm) :=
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
theorem layer_lin_mem (hc : D.Ctx fs cert κ rd A fp fps outs dems)
    (hl : Main.MemL rd (Kid.lins (D.kidsAt fs cert A fp fps outs dems))) {k : ℕ} (hk : k < 12) :
    Main.MemL rd (layerLin (D.layer k) (firstOf k) (D.CL fs fp A.rhoE A.wtsE (fps.take k) k)
      (layerSp cert fp (fps.take k) k) (A.curE + D.lcur k) (D.b92 fs fp + 22 * (k + 1))
      (fps.getD k 0 + fs (layerName (firstOf k)))) := by
  have hkf : k < fps.length := by rw [hc.fps_len]; omega
  intro q hq
  refine hl q (lins_atAllO_get (D.kidsA fs cert A fp) [] [] [] fps outs dems k
    (by rw [kidsA_length]; omega) hkf (by rw [hc.outs_len]; omega) (by rw [hc.dems_len]; omega) q ?_)
  simp only [kidsA, kids_layer _ _ _ _ _ _ hk, layKid, List.nil_append, take_succ_split hkf,
    List.dropLast_concat, lastFp_concat]
  exact hq

/-! ## The bases and the runs' addresses -/

theorem ct_σ53 : D.σA fs cert rd A fp outs (.n v% "rounds") = ptr (vkB53 fs fp) := by
  rw [σA_allocDyn (n := 52) (by simp [vkT, vkHeadT, vkRoundsT])]
  simp [w]

theorem ct_σ92 : D.σA fs cert rd A fp outs (.n v% "claims") = ptr (D.b92 fs fp) := by
  rw [σA_alloc (n := 286) (by simp [vkT, vkFirstT])]
  simp [w]

theorem ct_σ96 : D.σA fs cert rd A fp outs (.n v% "inst_tree") = ptr (D.b96 fs fp) := by
  rw [σA_alloc (n := 30) (by simp [vkT, vkFirstT])]
  simp [w]

end VkData

end
end LeanVM.Guest.B1.VerifySub
