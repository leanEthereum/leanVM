/-
  LeanVM.Guest.B1.KeccakGkr.VkCU2

  `verify_keccak` on its layout: the values its opening computes.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCU1
public import LeanVM.Guest.B1.KeccakGkr.VkCO
import LeanVM.Guest.B1.KeccakGkr.Lib
import Mathlib.Data.List.GetD
import LeanVM.Guest.B1.KeccakGkr.VkCT1
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»

/-!
# The opening on the layout

`σA_retIdx`: a call's return `j` is its callee's result `j`. `u_kid4`, `u_kidL`: the plain rounds
over the pack's and the opening loop's results. `u_open`: on the layout (`Ctx`), with the callees'
words in memory, the values the opening's calls read (`vkOpen_complete`): the cursor after the
layers, the batch, the loop's condition and arguments, the last record's words, the slot point.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_keccak"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The returned values the opening reads. -/
theorem retIdx_vals : retIdx 11 0 = v% "layers_fs" ∧ retIdx 11 1 = v% "cursor@13" ∧ retIdx 12 0 = v% "fs0@13" ∧
    retIdx 12 1 = v% "cursor@14" ∧
    retIdx 12 2 = v% "value@2" ∧ (vkCalls.getD 11 default).2.2.2.length = 2 ∧
    (vkCalls.getD 12 default).2.2.2.length = 3 := by
  decide +kernel

namespace VkData

variable {D : VkData} {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {rd : Reader} {A : VkAt} {fp : ℕ}
  {fps : List ℕ} {outs : List (List E × Main.Layout)} {dems : List Main.Layout}

theorem σA_retIdx {k : ℕ} (hk : k < 15) {j : ℕ} (hj : j < ((vkCalls.getD k default).2.2.2).length) :
    D.σA fs cert rd A fp outs (.n (retIdx k j)) = (outs.getD k ([], [])).1.getD j 0 := by
  rw [retIdx, ← σA_idx]; exact σA_ret hk hj

/-- **The plain rounds over the pack's results**: the address of their run, the cursor, the claim. -/
theorem u_kid4 (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    (outs.getD 12 ([], [])).1 =
      [ptr (tE4 outs), ptr (A.curE + D.lcur 12) * gen ^ (2 * 4), D.P4.2.1] := by
  have ho := ctx_out hc (k := 12) (by omega)
  simp only [kidsA, kids_12, kid4, RunOut] at ho
  obtain ⟨⟨q, h1, h2⟩, -⟩ := ho
  simp only [tE4, h2, List.headD_cons]
  simpa using h1

/-- **The opening loop's results**: its demand's words, the last record's. -/
theorem u_kidL (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    ∃ ws : List E, dems.getD 13 [] = [(vkB53 fs fp + 5, ws)] ∧ ws.length = 5 * D.rounds.length ∧
      ws.drop (5 * (D.rounds.length - 1)) =
        [ptr (olEnd fs cert D.rounds.length 0 (fps.getD 13 0)),
          ptr (A.curE + D.lcur 12 + 8) * gen ^ (2 * D.rounds.length), D.P13.2.1,
          eqEval (D.lps.take D.rounds.length) D.P13.1,
          D.e0 * eqEval (D.pts.take D.rounds.length) D.P13.1] := by
  have ho := ctx_out hc (k := 13) (by omega)
  have hfl : 13 < fps.length := by rw [hc.fps_len]; omega
  simp only [kidsA, kids_13, kidL, OlOut, lastFp_take hfl] at ho
  obtain ⟨-, tE', ws, rfl, -, h3, h4, h5⟩ := ho
  exact ⟨ws, h3, h4, h5⟩

theorem rounds_len (h : D.Ok) : D.rounds.length = D.nm := by
  have hms := h.2.2.2.2.2.2.1
  simp [rounds, nm, hms]; omega

/-- The layers' end: the sponge after the last layer is its `β` run's state, nothing waiting. -/
theorem L2_eq (h : D.Ok) : D.L.2 = ⟨(D.layer 11).betaSt 0, []⟩ := by
  rw [← chain_12 h, D.layer_succ h (k := 11) (by norm_num)]
  rfl

theorem L1_eq (h : D.Ok) : D.L.1 = (D.layer 11).next 0 := by
  rw [← chain_12 h, D.layer_succ h (k := 11) (by norm_num)]
  rfl

/-- **The opening's values on the layout.** -/
theorem u_open (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems)
    (hl : Main.MemL rd (Kid.lins (D.kidsAt fs cert A fp fps outs dems))) :
    D.σA fs cert rd A fp outs (.n v% "cursor@13") = ptr (A.curE + D.lcur 12) ∧
    D.σA fs cert rd A fp outs (.n v% "value@1") = D.v4 ∧ D.σA fs cert rd A fp outs (.n v% "s45#1") ≠ 0 ∧
    D.σA fs cert rd A fp outs (.n v% "s45#2") = 1 ∧ D.σA fs cert rd A fp outs (.n v% "s45#4") = ptr (A.zvE + 4) ∧
    D.σA fs cert rd A fp outs (.n v% "s45#6") = ptr (A.rhoE + 4) ∧
    D.σA fs cert rd A fp outs (.n v% "last_point") = ptr (layBase fs (fps.take 13) 11) ∧
    D.σA fs cert rd A fp outs (.n v% "slot_z") = ptr (A.zvE + D.τ) ∧
    D.σA fs cert rd A fp outs (.n v% "opened_fs") = ptr (D.tEnd fs cert (fps.take 14)) ∧
    D.σA fs cert rd A fp outs (.n v% "sp@2~4") = ptr (A.curE + D.lcur 12 + 8 + 2 * D.nm) ∧
    D.σA fs cert rd A fp outs (.n v% "opened_value") = D.P13.2.1 := by
  have hτ1 := h.1
  have hτ2 := h.2.1
  have hchL := h.2.2.1
  obtain ⟨h11, -, -, -, hpad, h83, -⟩ := u_head h hc
  obtain ⟨-, -, p2, p3, -, p5, -, p7, -⟩ := σA_params (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A)
    (fp := fp) (outs := outs)
  obtain ⟨b53, b92, -, b679⟩ := u_bases (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp)
    (outs := outs)
  obtain ⟨r651, r652, r680, r681, r682, l10, l11⟩ := retIdx_vals
  have hfl : 11 < fps.length := by rw [hc.fps_len]; omega
  -- the last layer's results
  obtain ⟨hL, rp, hLout⟩ := ctx_layer hc (k := 11) (by norm_num)
  have hy := D.layer_y h (k := 11) (by norm_num)
  have e651 : D.σA fs cert rd A fp outs (.n v% "layers_fs") = ptr (layRunAt cert 0 (fps.getD 11 0)) := by
    rw [← r651, σA_retIdx (k := 11) (j := 0) (by norm_num) (by rw [l10]; norm_num), hL]; rfl
  have e652 : D.σA fs cert rd A fp outs (.n v% "cursor@13") = ptr (A.curE + D.lcur 12) := by
    rw [← r652, σA_retIdx (k := 11) (j := 1) (by norm_num) (by rw [l10]; norm_num), hL]
    simp only [LayerData.rets, List.getD_cons_succ, List.getD_cons_zero, ptr_mul_gen_pow, hy]
    exact congrArg ptr (by simp only [lcur, ny]; omega)
  have hβ : ReadsAt rd (ptr (layRunAt cert 0 (fps.getD 11 0))) (cellsList ((D.layer 11).betaSt 0)) := by
    have ht : ((D.kidsA fs cert A fp)[11]'(by rw [kidsA_length]; omega)).taken = true := kidsA_taken _
    have hq := takenOuts_atAllO_get (D.kidsA fs cert A fp) [] [] [] fps outs dems 11
      (by rw [kidsA_length]; omega) hfl (by rw [hc.outs_len]; omega) (by rw [hc.dems_len]; omega) ht
      (layRunAt cert 0 (fps.getD 11 0), cellsList ((D.layer 11).betaSt 0))
      (by rw [← List.getD_eq_getElem _ ([], []), hLout]; simp [firstOf])
    exact hc.taken _ hq
  have hS2 : PtrAt rd (D.σA fs cert rd A fp outs (.n v% "layers_fs")) ((D.layer 11).betaSt 0) := by
    rw [e651]; exact ptrAt_of_reads hβ
  have h679 : StateAt rd (D.σA fs cert rd A fp outs (.n v% "fs0@13~4")) (⟨(D.layer 11).betaSt 0, []⟩ : Fs).perm := by
    rw [b679]
    have := hc.runs (fp + cert fn_idx% «verify_keccak» (.n v% "gamma_run"), cellsList D.S4) (by simp [Lret, Lfr])
    rw [show D.S4 = (⟨(D.layer 11).betaSt 0, []⟩ : Fs).perm by rw [← L2_eq h]; rfl] at this
    exact stateAt_of_readsAt this
  -- the last claim's record, in layer 11's words
  have hm := layer_lin_mem hc hl (k := 11) (by norm_num)
  have hrec := memL_entry hm (b := D.b92 fs fp + 22 * (11 + 1))
    (ws := (D.layer 11).outW (firstOf 11) (ptr (fps.getD 11 0 + fs (layerName (firstOf 11))))
      (ptr (fps.getD 11 0 + fs (layerName (firstOf 11)) + (D.layer 11).y + 44))
      (ptr (fps.getD 11 0 + fs (layerName (firstOf 11)) + (D.layer 11).y + 33))
      (ptr (fps.getD 11 0 + fs (layerName (firstOf 11)) + (D.layer 11).y + 69))) (by simp [layerLin])
  rw [← ptr_mul_gen_pow, ← b92] at hrec
  have hv : LoadHolds rd (D.σA fs cert rd A fp outs (.n v% "claims")) 264 ((D.layer 11).next 0).value := by
    have := hrec 0 (by simp [LayerData.outW])
    rw [loadHolds_mul_gen_pow] at this
    simpa [LayerData.outW, firstOf] using this
  have hpp : LoadHolds rd (D.σA fs cert rd A fp outs (.n v% "claims")) 266
      (ptr (fps.getD 11 0 + fs (layerName 0))) := by
    have := hrec 2 (by simp [LayerData.outW])
    rw [loadHolds_mul_gen_pow] at this
    simpa [LayerData.outW, firstOf] using this
  -- the instance and the point
  have hrs := lin_rho hc
  rw [← p3] at hrs
  have hrsL : 4 ≤ (D.chis.take D.τ ++ ((⟨D.S, []⟩ : Fs).squeezeN 1).1).length := by simp; omega
  have hptL := point_len h
  have hzs : ReadsAt rd (D.σA fs cert rd A fp outs (.n v% "z_vals")) (D.point.take 4) := fun k hk ↦ by
    rw [p7]
    have := ct_zv hc k (by simp at hk; omega)
    simpa using this
  have hzsL : (D.point.take 4).length = 4 := by simp; omega
  -- the records
  obtain ⟨ws, hd, hwl, hwd⟩ := u_kidL hc
  have hr := rounds_len h
  have hbuf : ReadsAt rd (ptr (vkB53 fs fp)) (D.rec0 A.curE outs ++ ws) := by
    have := memL_entry hc.bufs (b := vkB53 fs fp)
      (ws := (D.rec0 A.curE outs ++ ((dems.getD 13 []).headD (0, [])).2).take (5 * D.ny))
      (by rw [bufA_eq]; simp)
    rwa [hd, List.headD_cons, List.take_of_length_le (by simp [rec0, hwl, hr, ny, nm]; omega)] at this
  have e4 : D.chis.take D.τ ++ ((⟨D.S, []⟩ : Fs).squeezeN 1).1 = D.inst ++ D.q.1 := rfl
  have hpt4 : D.point.take 4 = D.P4.1 := by
    simp only [point, P_split]
    rw [List.take_append_of_le_length (by rw [P4_length h]),
      List.take_of_length_le (by rw [P4_length h])]
  have h53 : ReadsAt rd (D.σA fs cert rd A fp outs (.n v% "rounds"))
      [D.σA fs cert rd A fp outs (.n v% "fs0@13"), D.σA fs cert rd A fp outs (.n v% "cursor@14"),
        D.σA fs cert rd A fp outs (.n v% "value@2"), 1,
        eqEval ((D.chis.take D.τ ++ ((⟨D.S, []⟩ : Fs).squeezeN 1).1).take 4) (D.point.take 4)] := by
    rw [← r680, ← r681, ← r682, σA_retIdx (k := 12) (j := 0) (by norm_num) (by rw [l11]; norm_num),
      σA_retIdx (k := 12) (j := 1) (by norm_num) (by rw [l11]; norm_num),
      σA_retIdx (k := 12) (j := 2) (by norm_num) (by rw [l11]; norm_num), u_kid4 hc, b53, e4, hpt4,
      List.take_append_of_le_length (by simp [inst]; omega)]
    have := (readsAt_append.mp hbuf).1
    simpa [rec0, e0, ptr_mul_gen_pow, inst] using this
  have hrm : ReadsAt rd (D.σA fs cert rd A fp outs (.n v% "rounds") * gen ^ (5 * (D.τ - 4)))
      (ws.drop (5 * (D.rounds.length - 1))) := by
    have h1 := (readsAt_append.mp hbuf).2
    rw [← List.take_append_drop (5 * (D.rounds.length - 1)) ws, readsAt_append] at h1
    have h2 := h1.2
    rw [List.length_take, Nat.min_eq_left (by omega), mul_assoc, ← pow_add] at h2
    rw [b53, show 5 * (D.τ - 4) = (D.rec0 A.curE outs).length + 5 * (D.rounds.length - 1) by
      simp [rec0, hr, nm]; omega]
    exact h2
  obtain ⟨-, e673, e678, -, e706, -, n709, e710, e712, e714, -, e719, e720, -⟩ :=
    vkOpen_complete (rs := D.chis.take D.τ ++ ((⟨D.S, []⟩ : Fs).squeezeN 1).1) σA_idx
      (fun s hs hp ↦ σA_good (mem_vkT_open hs) hp) hτ1 hτ2 h11 p2 hpad hS2 h679 hv hpp hrsL hzsL hrs hzs
      h53 (by rw [hwd]; simp) hrm
  have hg1 : D.g.1 = challengeOf (⟨(D.layer 11).betaSt 0, []⟩ : Fs).perm := by
    show challengeOf D.L.2.perm = _; rw [L2_eq h]
  refine ⟨e652, ?_, n709, e710, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e678, e673, h83, p5, v4, ← hg1, L1_eq h]
  · rw [e712, p7, ptr_mul_gen_pow]
  · rw [e714, p3, ptr_mul_gen_pow]
  · rw [e706, layBase, getD_take_lt (n := 13) (k := 11) (by norm_num)]; rfl
  · rw [e719, p7, ptr_mul_gen_pow]
  · have f : D.σA fs cert rd A fp outs (.n v% "opened_fs") = _ := e720 0 (by norm_num)
    rw [f, hwd, tEnd, getD_take_lt (n := 14) (k := 13) (by norm_num), hr]; rfl
  · have f : D.σA fs cert rd A fp outs (.n v% "sp@2~4") = _ := e720 1 (by norm_num)
    rw [f, hwd, hr]
    simp [ptr_mul_gen_pow, Nat.add_assoc]
  · have f : D.σA fs cert rd A fp outs (.n v% "opened_value") = _ := e720 2 (by norm_num)
    rw [f, hwd]; rfl

end VkData

end
end LeanVM.Guest.B1.VerifySub
