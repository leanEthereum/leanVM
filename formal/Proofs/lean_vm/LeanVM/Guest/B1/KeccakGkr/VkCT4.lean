/-
  LeanVM.Guest.B1.KeccakGkr.VkCT4

  `verify_keccak`'s opening, slices, final check and return on its layout.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCT2
public import LeanVM.Guest.B1.KeccakGkr.VkCO
public import LeanVM.Guest.B1.KeccakGkr.VkCX
import LeanVM.KernelRfl
import LeanVM.Guest.B1.KeccakGkr.VkCRV
import LeanVM.Guest.B1.KeccakGkr.VkChecks
import LeanVM.Guest.B1.KeccakGkr.LayerCG
import LeanVM.Guest.B1.KeccakGkr.LayerW
import LeanVM.Guest.B1.KeccakGkr.Lib
import Mathlib.Data.List.GetD
import LeanVM.Guest.B1.Tables.Perms
import LeanVM.Guest.B1.KeccakGkr.VkCU1
import LeanVM.Facts.LayoutNumbers
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»

/-!
# The opening, the slices, the final check, on the layout

`ct_rest`: on the layout, with the head's values, the opening up to the slices (`vkOpen_complete`),
the slices (`slices_complete`) and the final check (`vkFin_complete`) hold on the honest valuation,
and the body returns the address of the slices' last run and the cursor past the words read.
Pieces: the last claim's record (`ct_claim12`), the run the layers end on (`L_snd`).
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

/-- The sponge the layers end on: the run of the last layer's `β`. -/
theorem L_snd (h : D.Ok) : D.L.2 = ⟨(D.layer 11).betaSt (firstOf 11), []⟩ := by
  rw [← chain_12 h, D.layer_succ h (k := 11) (by norm_num)]
  rfl

/-- The claims' records: the first, the first eleven layers' next claims, the last. -/
theorem claims_split (pre : List ℕ) (rhoE wtsE : ℕ) :
    D.claims fs rhoE wtsE pre =
      (D.cw0 rhoE wtsE ++ (List.range 11).flatMap (D.outWs fs pre)) ++ D.outWs fs pre 11 := by
  simp [claims, List.range_succ]

theorem outWs_length (pre : List ℕ) (k : ℕ) : (D.outWs fs pre k).length = 22 := by
  have hmu : ((D.layer k).next (firstOf k)).mu.length = 16 :=
    LeanVM.Protocol.KeccakGkr.keccakInstanceWeights_length _
  simp [outWs, LayerData.outW, hmu]

theorem exV {rd : Reader} {p : E} {L : List E} (h : ReadsAt rd p L) {off : ℕ} (ho : off < L.length) :
    ∃ v, LoadHolds rd p off v :=
  ⟨_, ClaimLay.getD_load h ho⟩

/-- **Layer `pack_g`'s buffers in memory.** -/
theorem ct_buf11 (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    ∃ rp : ℕ → E, ∀ b ws, (b, ws) ∈ layerBufs (D.layer 11) (firstOf 11) (ptr (A.curE + D.lcur 11)) rp
      (layBase fs fps 11) → ReadsAt rd (ptr b) ws := by
  obtain ⟨-, rp, hrp⟩ := ctx_layer hc (k := 11) (by norm_num)
  exact ⟨rp, fun b ws hm ↦ ct_out hc (k := 11) (by norm_num) (by rw [hrp]; exact List.mem_append_left _ hm)⟩

/-- **The last claim's record** at `claims·g^264`. -/
theorem ct_claim12 (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    ClaimRec rd ((0 : ℕ) = 1) (D.σA fs cert rd A fp outs (.n v% "claims") * gen ^ (22 * 12)) (D.chain 12).1
      (D.τ - 3) := by
  obtain ⟨rp, hB⟩ := ct_buf11 hc
  have hok := CL_ok (fs := fs) h fp A.rhoE A.wtsE fps (k := 12) le_rfl
  have hw := hok.2.2.2.2.2.2.2.2
  rw [show firstOf 12 = 0 from rfl, ite_eq_right (by decide)] at hw
  have hpt12 : (D.layer 12).c.point = (D.layer 11).chs (firstOf 11) := by
    show (D.chain 12).1.point = _
    rw [D.layer_succ h (k := 11) (by norm_num)]
    rfl
  have hC := ct_b92 hc
  rw [List.take_of_length_le (by rw [claims_len h]), claims_split] at hC
  obtain ⟨hC1, hC2⟩ := readsAt_append.mp hC
  have hl : (D.cw0 A.rhoE A.wtsE ++ (List.range 11).flatMap (D.outWs fs fps)).length = 22 * 12 := by
    rw [List.length_append, cw0_length h, List.length_flatMap,
      List.map_congr_left (fun k _ ↦ outWs_length (D := D) (fs := fs) fps k), List.map_const',
      List.sum_replicate, List.length_range, smul_eq_mul]
  rw [hl, ptr_mul_gen_pow] at hC2
  have hm : Main.MemL rd ((D.CL fs fp A.rhoE A.wtsE fps 12).L (firstOf 12) (D.layer 12).c) := by
    intro q hq
    simp [CL, ClaimLay.L, firstOf] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact hC2
    · rw [hpt12]; exact hB _ _ (by rw [layerBufs_eq]; simp)
    · exact hB _ _ (by rw [layerBufs_eq]; simp [firstOf])
    · exact hB _ _ (by rw [layerBufs_eq]; simp [firstOf])
    · rw [hw.2.2.2.2]; exact hB _ _ (by rw [layerBufs_eq]; simp [CL, firstOf])
  have hr := ClaimLay.claimRec hok hm
  rw [ct_σ92, ptr_mul_gen_pow, ← D.layer_y h (k := 12) le_rfl]
  exact hr

/-- **The opening, the slices, their last challenge, the final check and the return, on the
layout.** -/
theorem ct_rest (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems)
    (h11 : D.σA fs cert rd A fp outs (.n v% "pack_g") = gen ^ (D.τ - 4))
    (hpad : PadRunOk (D.σA fs cert rd A fp outs) v% "pad[0]")
    (h169 : D.σA fs cert rd A fp outs (.n v% "seg_w[0]") = 1 + challengeOf D.s0.perm) :
    Stmt.HoldsList (fun _ _ _ ↦ True) rd (D.σA fs cert rd A fp outs) (vkOpenT ⧺ slSec ⧺ slChT ⧺ vkFinT) False
      (fun r ↦ r = D.rets cert A.curE fp) := by
  have hτ1 := h.1
  have hτ2 := h.2.1
  have hchL := h.2.2.1
  have hslL : D.slices.length = 64 := h.2.2.2.2.2.2.2.1
  have hny : D.ny = D.nm + 1 := by simp only [ny, nm]; omega
  obtain ⟨-, -, p2, p3, p4, -, -, p7, p8, -⟩ := σA_params (D := D) (fs := fs) (cert := cert) (rd := rd)
    (A := A) (fp := fp) (outs := outs)
  have e53 := ct_σ53 (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp) (outs := outs)
  have e92 := ct_σ92 (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp) (outs := outs)
  have hcr := ct_claim12 h hc
  -- the returns of the calls the opening reads
  have r651 := σA_ret (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp) (outs := outs)
    (k := 11) (j := 0) (by norm_num) (by decide)
  have r680 := σA_ret (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp) (outs := outs)
    (k := 12) (j := 0) (by norm_num) (by decide)
  have r681 := σA_ret (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp) (outs := outs)
    (k := 12) (j := 1) (by norm_num) (by decide)
  have r682 := σA_ret (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp) (outs := outs)
    (k := 12) (j := 2) (by norm_num) (by decide)
  have r723 := σA_ret (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp) (outs := outs)
    (k := 14) (j := 0) (by norm_num) (by decide)
  have r724 := σA_ret (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp) (outs := outs)
    (k := 14) (j := 1) (by norm_num) (by decide)
  have r725 := σA_ret (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp) (outs := outs)
    (k := 14) (j := 2) (by norm_num) (by decide)
  rw [show (vkCalls.getD 11 default).2.2.2.getD 0 (.n 0) = .n v% "layers_fs" by kernel_rfl] at r651
  rw [show (vkCalls.getD 12 default).2.2.2.getD 0 (.n 0) = .n v% "fs0@13" by kernel_rfl] at r680
  rw [show (vkCalls.getD 12 default).2.2.2.getD 1 (.n 0) = .n v% "cursor@14" by kernel_rfl] at r681
  rw [show (vkCalls.getD 12 default).2.2.2.getD 2 (.n 0) = .n v% "value@2" by kernel_rfl] at r682
  rw [show (vkCalls.getD 14 default).2.2.2.getD 0 (.n 0) = .n v% "slot_fs" by kernel_rfl] at r723
  rw [show (vkCalls.getD 14 default).2.2.2.getD 1 (.n 0) = .n v% "slot_cursor" by kernel_rfl] at r724
  rw [show (vkCalls.getD 14 default).2.2.2.getD 2 (.n 0) = .n v% "final_claim" by kernel_rfl] at r725
  have gO : ∀ s ∈ vkOpenT, pinB s = false →
      GoodS rd vkSt (D.w fs cert fp outs) (D.σA fs cert rd A fp outs) s := fun s hs hp ↦
    σA_good (mem_vkT_open hs) hp
  have g668 : D.σA fs cert rd A fp outs (.n v% "fs0@13~4") = D.w fs cert fp outs v% "fs0@13~4" :=
    gO (addrT v% "fs0@13~4" (vRun v% "gamma_run" 12)) (by simp [vkOpenT]) rfl
  have gE6 : D.σA fs cert rd A fp outs (.n (vkE + 6)) = D.w fs cert fp outs (vkE + 6) :=
    σA_good (s := addrT (vkE + 6) (vRun (slP v% "slice" 15) 12))
      (mem_vkT_fin (by rw [vkFinT]; exact List.mem_append_right _ (by simp [vkFinTail]))) rfl
  -- the last layer's run
  set S2 := (D.layer 11).betaSt (firstOf 11) with hS2d
  obtain ⟨hL11, rp, hrp⟩ := ctx_layer hc (k := 11) (by norm_num)
  have hS2 : PtrAt rd (D.σA fs cert rd A fp outs (.n v% "layers_fs")) S2 := by
    rw [r651, hL11]
    exact ptrAt_of_reads (ct_out hc (k := 11) (by norm_num)
      (by rw [hrp]; exact List.mem_append_right _ (List.mem_singleton_self _)))
  have hS4 : D.S4 = (⟨S2, []⟩ : Fs).perm := by
    show D.g.2.state = _
    rw [g, L_snd h]
    rfl
  have h679 : StateAt rd (D.σA fs cert rd A fp outs (.n v% "fs0@13~4")) (⟨S2, []⟩ : Fs).perm := by
    rw [g668, show D.w fs cert fp outs v% "fs0@13~4" = ptr (fp + cert fn_idx% «verify_keccak» (.n v% "gamma_run")) by
      kernel_rfl, ← hS4]
    exact stateAt_of_readsAt (ct_r612 hc)
  -- the claims' buffer
  have hC := ct_b92 hc
  rw [List.take_of_length_le (by rw [claims_len h])] at hC
  have hv : LoadHolds rd (D.σA fs cert rd A fp outs (.n v% "claims")) 264
      ((D.claims fs A.rhoE A.wtsE fps).getD 264 0) := by
    rw [e92]; exact ClaimLay.getD_load hC (by rw [claims_len h]; norm_num)
  have hpp : LoadHolds rd (D.σA fs cert rd A fp outs (.n v% "claims")) 266
      ((D.claims fs A.rhoE A.wtsE fps).getD 266 0) := by
    rw [e92]; exact ClaimLay.getD_load hC (by rw [claims_len h]; norm_num)
  -- `rho`, the point
  set rs := D.chis.take D.τ ++ (D.s0.squeezeN 1).1 with hrsd
  have hrsL : 4 ≤ rs.length := by simp [hrsd]; omega
  have hrs : ReadsAt rd (D.σA fs cert rd A fp outs (.n v% "rho")) rs := by rw [p3]; exact ct_rho hc
  have hptL := point_len h
  have hP4 := P4_length h
  have hpt : D.point = D.P4.1 ++ (D.P13.1 ++ D.P6.1) := by rw [point, P_split]
  have hzv := ct_zv hc
  have hzs : ReadsAt rd (D.σA fs cert rd A fp outs (.n v% "z_vals")) (D.point.take 4) := by
    rw [p7]; rw [← List.take_append_drop 4 D.point] at hzv; exact (readsAt_append.mp hzv).1
  have hsp : ReadsAt rd (ptr A.zvE * gen ^ D.τ) (D.point.drop D.τ) := by
    rw [← List.take_append_drop D.τ D.point] at hzv
    have := (readsAt_append.mp hzv).2
    rwa [List.length_take, Nat.min_eq_left (by omega)] at this
  -- the plain rounds over the pack and the loop
  have ho12 := ctx_out hc (k := 12) (by norm_num)
  simp only [kidsA, kids_12, kid4, RunOut] at ho12
  obtain ⟨⟨q4, hq4r, hq4L⟩, -⟩ := ho12
  have ho13 := ctx_out hc (k := 13) (by norm_num)
  simp only [kidsA, kids_13, kidL, OlOut] at ho13
  obtain ⟨-, tE', ws, -, -, hdem, hwsL, hwsD⟩ := ho13
  have hr : D.rounds.length = D.nm := by
    have hms := h.2.2.2.2.2.2.1
    simp only [rounds, nm, List.length_take, List.length_drop, hms, slotBits6]; omega
  rw [hr] at hwsL hwsD
  have hb54 := ct_b53 hc
  rw [hdem, List.headD_cons, List.take_of_length_le (by simp [rec0, hwsL, hny]; omega)] at hb54
  obtain ⟨hR0, hRw⟩ := readsAt_append.mp hb54
  have he0 : eqEval (rs.take 4) (D.point.take 4) = D.e0 := by
    rw [e0, hpt, List.take_left' hP4, hrsd, List.take_append_of_le_length (by simp; omega), inst]
  have ht4 : tE4 outs = q4 := by rw [tE4, hq4L]; rfl
  have hR0' : D.rec0 A.curE outs = [ptr q4, ptr (A.curE + D.lcur 12) * gen ^ (2 * 4), D.P4.2.1, 1, D.e0] := by
    rw [rec0, ht4, ptr_mul_gen_pow]
  have h53 : ReadsAt rd (D.σA fs cert rd A fp outs (.n v% "rounds"))
      [D.σA fs cert rd A fp outs (.n v% "fs0@13"), D.σA fs cert rd A fp outs (.n v% "cursor@14"),
        D.σA fs cert rd A fp outs (.n v% "value@2"), 1, eqEval (rs.take 4) (D.point.take 4)] := by
    rw [e53, r680, r681, r682, hq4r, he0]
    simp only [List.nil_append, List.getD_cons_zero, List.getD_cons_succ]
    rw [← hR0']
    exact hR0
  have hrm : ReadsAt rd (D.σA fs cert rd A fp outs (.n v% "rounds") * gen ^ (5 * (D.τ - 4)))
      (ws.drop (5 * (D.nm - 1))) := by
    rw [← List.take_append_drop (5 * (D.nm - 1)) ws] at hRw
    have := (readsAt_append.mp hRw).2
    rw [e53, ptr_mul_gen_pow, show vkB53 fs fp + 5 * (D.τ - 4) = vkB53 fs fp + 5 + 5 * (D.nm - 1) by
      simp only [nm]; omega]
    rwa [List.length_take, Nat.min_eq_left (by omega), show (D.rec0 A.curE outs).length = 5 by simp [rec0],
      ptr_mul_gen_pow, ptr_mul_gen_pow] at this
  obtain ⟨-, h673, -, -, h706, -, -, -, -, -, h718, h719, -, HO⟩ :=
    vkOpen_complete σA_idx gO hτ1 hτ2 h11 p2 hpad hS2 h679 hv hpp hrsL (by simp; omega) hrs hzs h53
      (by rw [hwsD]; simp) hrm
  -- the slices
  obtain ⟨q6, hq6r, hq6L⟩ := ctx_kid6 hc
  have hpendP6 : D.P6.2.2 = ⟨D.P6.2.2.state, []⟩ := by
    refine Fs.eq_of_pend ?_
    obtain ⟨c, rest, hcr6⟩ : ∃ c rest, D.ms6 = c :: rest := by
      refine List.exists_cons_of_length_pos ?_
      simp only [ms6, List.length_drop, ms_len h, nm]; omega
    rw [P6, hcr6]; exact plainRun_pend _ _ _ _
  have hp6 : PtrAt rd (D.σA fs cert rd A fp outs (.n v% "slot_fs")) D.P6.2.2.state := by
    rw [r723, hq6r]
    exact ptrAt_of_reads (ct_out hc (k := 14) (by norm_num) (by rw [hq6L]; simp))
  have hxsP : ([D.committed] ++ D.Ts.flatMap ltXs ++ D.ms.flatMap (fun m ↦ [m.1, m.2])).length =
      D.lcur 12 + 2 * (D.τ + 6) := by
    have := xs_len h; simp only [xs, List.length_append] at this ⊢; omega
  have e724 : D.σA fs cert rd A fp outs (.n v% "slot_cursor") = ptr (A.curE + (D.lcur 12 + 2 * (D.τ + 6))) := by
    rw [r724, hq6r]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ptr_mul_gen_pow]
    exact congrArg ptr (by simp only [nm]; omega)
  have hcurS : ReadsAt rd (D.σA fs cert rd A fp outs (.n v% "slot_cursor")) D.slices := by
    have hx := ct_cur hc
    rw [xs] at hx
    have := (readsAt_append.mp hx).2
    rwa [hxsP, ptr_mul_gen_pow, ← e724] at this
  have hsl := ct_sl hc
  obtain ⟨-, -, hrunS, HS⟩ := slices_complete σA_idx (fun s hs ↦ σA_good (mem_vkT_sl hs) (noPin_sl hs))
    hslL hcurS hp6
    (fun z hz ↦ by rw [p8]; exact ClaimLay.getD_load hsl (by omega))
  -- the final check
  obtain ⟨rp', hB⟩ := ct_buf11 hc
  have hy11 : (D.layer 11).y = D.τ - 3 := D.layer_y h (by norm_num)
  have hok11 := D.layer_ok h (k := 11) (by norm_num)
  have hchs : ((D.layer 11).chs (firstOf 11)).length = D.τ - 3 := by
    rw [LayerData.chs_length hok11.pack_len, hy11]
  have hB1 := hB (layBase fs fps 11) ((D.layer 11).chs (firstOf 11)) (by rw [layerBufs_eq]; simp)
  have hB3 := hB (layBase fs fps 11 + (D.layer 11).y + 33) ((D.layer 11).locPt (firstOf 11))
    (by rw [layerBufs_eq]; simp)
  have hB4 := hB (layBase fs fps 11 + (D.layer 11).y + 44)
    (lanesOut ((D.layer 11).locPt (firstOf 11)) ((D.layer 11).beta (firstOf 11)).1) (by rw [layerBufs_eq]; simp)
  rw [hy11] at hB3 hB4
  have hW : ∀ q ∈ finPs, ∀ off, q.2.1 ≤ off → off < q.2.2 → ∃ v,
      LoadHolds rd (D.σA fs cert rd A fp outs q.1) off v := by
    intro q hq off h1 h2
    simp only [finPs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at h1 h2 ⊢
    · have hl : lit% nVirtualCols ≤ keccakOutputWords + keccakInputWords := by decide
      rw [p4]
      exact exV (ct_wts hc) (by rw [List.length_append, h.2.2.2.1, h.2.2.2.2.1]; omega)
    · exact exV hzs (by rw [List.length_take, hptL]; omega)
    · rw [p8]
      exact exV hsl (by rw [hslL]; omega)
    · rw [e92]
      exact exV hC (by rw [claims_len h]; omega)
    · rw [h718]
      exact exV hrm (by rw [hwsD]; simp only [List.length_cons, List.length_nil]; omega)
    · rw [h719, p7]
      exact exV hsp (by rw [List.length_drop, hptL]; omega)
    · rw [valLastPt h hc, ← ptr_mul_gen_pow]
      obtain ⟨v, hv⟩ := exV hB1 (off := D.τ - 4 + off) (by rw [hchs]; omega)
      exact ⟨v, (loadHolds_mul_gen_pow _ _ _ _ _).2 hv⟩
    · rw [valLastLocal h hc]
      exact exV hB3 (by rw [locPt_length h (by norm_num)]; omega)
    · rw [valLastLanes h hc]
      exact exV hB4 (by rw [lanesOut_length]; omega)
  have h706' : ReadsAt rd (D.σA fs cert rd A fp outs (.n v% "last_point")) (D.chain 12).1.point := by
    obtain ⟨-, -, -, -, -, ⟨pp', hpp', hR⟩, -⟩ := hcr
    rw [loadHolds_mul_gen_pow] at hpp'
    rw [h706, loadHolds_unique hpp hpp']
    exact hR
  have wE6 : D.w fs cert fp outs (vkE + 6) = ptr (fp + cert fn_idx% «verify_keccak» (.n (slP v% "slice" 15))) := by
    kernel_rfl
  have hA : (Atom.frameAddr (.n (vkE + 6)) (vRun (slP v% "slice" 15) 12)).Holds rd (D.σA fs cert rd A fp outs) := by
    refine frameAddr_of_stateAt (by simp) ?_ (runOf_cells hrunS)
    rw [gE6, wE6]
    have := ct_rL hc
    rw [sF, P_split, hpendP6] at this
    exact stateAt_of_readsAt this
  have h673' : D.σA fs cert rd A fp outs (.n v% "gamma") = D.g.1 := by rw [h673, g, L_snd h]; rfl
  have h725' : D.σA fs cert rd A fp outs (.n v% "final_claim") = D.P6.2.1 := by rw [r725, hq6r]; rfl
  have h169' : D.σA fs cert rd A fp outs (.n v% "seg_w[0]") = 1 + D.q.1.getD 0 0 := by rw [h169]; rfl
  have hsp' : ReadsAt rd (D.σA fs cert rd A fp outs (.n v% "slot_z")) (D.point.drop D.τ) := by rw [h719, p7]; exact hsp
  have h707a : LoadHolds rd (D.σA fs cert rd A fp outs (.n v% "opened")) 3 (eqEval (D.lps.take D.nm) D.P13.1) := by
    rw [h718]; have := ClaimLay.getD_load hrm (k := 3) (by rw [hwsD]; simp); rwa [hwsD] at this
  have h707b : LoadHolds rd (D.σA fs cert rd A fp outs (.n v% "opened")) 4 (D.e0 * eqEval (D.pts.take D.nm) D.P13.1) :=
      by
    rw [h718]; have := ClaimLay.getD_load hrm (k := 4) (by rw [hwsD]; simp); rwa [hwsD] at this
  obtain ⟨e7, e10, e11, HF⟩ := vkFin_complete h σA_idx (fun s hs ↦ σA_good (mem_vkT_fin hs) (noPin_fin hs)) h11
    h673' h725' h169' hsp' hcr h706' (by rw [p8]; exact hsl) hzs (by rw [p4]; exact ct_wts hc) h707a h707b hW hA
  -- the slices' last challenge
  have gc : ∀ x, Stmt.atom x ∈ slChT → Good rd vkSt (D.w fs cert fp outs) (D.σA fs cert rd A fp outs) x :=
    fun x hx ↦ σA_good (mem_vkT_ch hx) (noPin_ch hx)
  have c0 : D.σA fs cert rd A fp outs (.n (slP v% "slice" 15 + 12)) = word 0 0 1 :=
    gc (.const (.n (slP v% "slice" 15 + 12)) _) (by simp [challengeT])
  have m1 := good_mulN (by simp) (by simp)
    (gc (.mul (.n (slP v% "slice" 15 + 12 + 1)) (.n (slP v% "slice" 15 + 12)) (.n (slP v% "slice" 15 + 1)))
        (by simp [challengeT]))
  have a2 : D.σA fs cert rd A fp outs (.n (slP v% "slice" 15 + 12 + 2)) = D.σA fs cert rd A fp outs
      (.n (slP v% "slice" 15)) +
      D.σA fs cert rd A fp outs (.n (slP v% "slice" 15 + 12 + 1)) :=
    gc (.add (.n (slP v% "slice" 15 + 12 + 2)) (.n (slP v% "slice" 15)) (.n (slP v% "slice" 15 + 12 + 1)))
        (by simp [challengeT])
  have hch : ChallengeOk (D.σA fs cert rd A fp outs) (.n (slP v% "slice" 15)) (.n (slP v% "slice" 15 + 1))
      (slP v% "slice" 15 + 12) :=
    ⟨c0, m1, a2⟩
  have hcv := Tables.runOf_challenge hrunS hch
  rw [holdsList_append, holdsList_append, holdsList_append]
  refine HO (HS ((holds_challengeT _ _ _ _ _).2 ⟨hch, HF ?_⟩))
  have hsF : D.sF.perm = (((⟨D.P6.2.2.state, []⟩ : Fs).absorbAll D.slices dsObserve).perm) := by
    rw [sF, P_split, hpendP6]
  rw [e7, e10, e11, gE6, wE6, e724, rets, xs_len h, ← ptr_mul_gen_pow, ← ptr_mul_gen_pow, mul_assoc, ← pow_add,
    hsF, ← hcv]

end VkData

end
end LeanVM.Guest.B1.VerifySub
