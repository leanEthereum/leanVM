/-
  Guest.Functions.KeccakGkr.VkCT4

  `verify_keccak`'s opening, slices, final check and return on its layout.
-/

module

public import Guest.Functions.KeccakGkr.VkCT2
public import Guest.Functions.KeccakGkr.VkCO
public import Guest.Functions.KeccakGkr.VkCX
import Guest.Functions.KeccakGkr.VkCRV
import Guest.Functions.KeccakGkr.VkChecks
import Guest.Functions.KeccakGkr.LayerCG
import Guest.Functions.KeccakGkr.LayerW
import Guest.Functions.KeccakGkr.Lib
import Mathlib.Data.List.GetD

/-!
# The opening, the slices, the final check, on the layout

`ct_rest`: on the layout, with the head's values, the opening up to the slices (`vkOpen_complete`),
the slices (`slices_complete`) and the final check (`vkFin_complete`) hold on the honest valuation,
and the body returns the address of the slices' last run and the cursor past the words read.
Pieces: the last claim's record (`ct_claim12`), the run the layers end on (`L_snd`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Guest.Memory LeanVM.Guest.Functions.ForwardEval
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common.Parameters
open Common.Transcript Iop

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

/-- **Layer `11`'s buffers in memory.** -/
theorem ct_buf11 (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    ∃ rp : ℕ → E, ∀ b ws, (b, ws) ∈ layerBufs (D.layer 11) (firstOf 11) (ptr (A.curE + D.lcur 11)) rp
      (layBase fs fps 11) → ReadsAt rd (ptr b) ws := by
  obtain ⟨-, rp, hrp⟩ := ctx_layer hc (k := 11) (by norm_num)
  exact ⟨rp, fun b ws hm ↦ ct_out hc (k := 11) (by norm_num) (by rw [hrp]; exact List.mem_append_left _ hm)⟩

/-- **The last claim's record** at `claims·g^264`. -/
theorem ct_claim12 (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    ClaimRec rd ((0 : ℕ) = 1) (D.σA fs cert rd A fp outs (.n 84) * gen ^ (22 * 12)) (D.chain 12).1
      (D.τ - 3) := by
  obtain ⟨rp, hB⟩ := ct_buf11 hc
  have hok := CL_ok (fs := fs) h fp A.rhoE A.wtsE fps (k := 12) le_rfl
  have hw := hok.2.2.2.2.2.2.2.2
  rw [show firstOf 12 = 0 from rfl, ite_eq_right (by decide)] at hw
  have hpt12 : (D.layer 12).c.point = (D.layer 11).chs (firstOf 11) := by
    show (D.chain 12).1.point = _
    rw [D.layer_succ h (k := 11) (by norm_num)]
    rfl
  have hC := ct_b84 hc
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
  rw [ct_σ84, ptr_mul_gen_pow, ← D.layer_y h (k := 12) le_rfl]
  exact hr

/-- **The opening, the slices, the final check and the return, on the layout.** -/
theorem ct_rest (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems)
    (h12 : D.σA fs cert rd A fp outs (.n 12) = gen ^ (D.τ - 4))
    (hpad : PadRunOk (D.σA fs cert rd A fp outs) 63)
    (h161 : D.σA fs cert rd A fp outs (.n 161) = 1 + challengeOf D.s0.perm) :
    Stmt.HoldsList (fun _ _ _ ↦ True) rd (D.σA fs cert rd A fp outs) (vkOpenT ⧺ slSec ⧺ vkFinT) False
      (fun r ↦ r = D.rets cert A.curE fp) := by
  have hτ1 := h.1
  have hτ2 := h.2.1
  have hchL := h.2.2.1
  have hslL : D.slices.length = 64 := h.2.2.2.2.2.2.2.1
  have hny : D.ny = D.nm + 1 := by simp only [ny, nm]; omega
  obtain ⟨-, -, p2, p3, p4, -, -, p7, p8, -, -⟩ := σA_params (D := D) (fs := fs) (cert := cert) (rd := rd)
    (A := A) (fp := fp) (outs := outs)
  have e54 := ct_σ54 (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp) (outs := outs)
  have e84 := ct_σ84 (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp) (outs := outs)
  have hcr := ct_claim12 h hc
  -- the returns of the calls the opening reads
  have r643 := σA_ret (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp) (outs := outs)
    (k := 11) (j := 0) (by norm_num) (by decide)
  have r669 := σA_ret (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp) (outs := outs)
    (k := 12) (j := 0) (by norm_num) (by decide)
  have r670 := σA_ret (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp) (outs := outs)
    (k := 12) (j := 1) (by norm_num) (by decide)
  have r671 := σA_ret (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp) (outs := outs)
    (k := 12) (j := 2) (by norm_num) (by decide)
  have r712 := σA_ret (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp) (outs := outs)
    (k := 14) (j := 0) (by norm_num) (by decide)
  have r713 := σA_ret (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp) (outs := outs)
    (k := 14) (j := 1) (by norm_num) (by decide)
  have r714 := σA_ret (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp) (outs := outs)
    (k := 14) (j := 2) (by norm_num) (by decide)
  rw [show (vkCalls.getD 11 default).2.2.2.getD 0 (.n 0) = .n 643 by decide] at r643
  rw [show (vkCalls.getD 12 default).2.2.2.getD 0 (.n 0) = .n 669 by decide] at r669
  rw [show (vkCalls.getD 12 default).2.2.2.getD 1 (.n 0) = .n 670 by decide] at r670
  rw [show (vkCalls.getD 12 default).2.2.2.getD 2 (.n 0) = .n 671 by decide] at r671
  rw [show (vkCalls.getD 14 default).2.2.2.getD 0 (.n 0) = .n 712 by decide] at r712
  rw [show (vkCalls.getD 14 default).2.2.2.getD 1 (.n 0) = .n 713 by decide] at r713
  rw [show (vkCalls.getD 14 default).2.2.2.getD 2 (.n 0) = .n 714 by decide] at r714
  have gO : ∀ s ∈ vkOpenT, pinB s = false →
      GoodS rd vkSt (D.w fs cert fp outs) (D.σA fs cert rd A fp outs) s := fun s hs hp ↦
    σA_good (mem_vkT_open hs) hp
  have g668 : D.σA fs cert rd A fp outs (.n 668) = D.w fs cert fp outs 668 :=
    gO (addrT 668 (vRun 650 13)) (by simp [vkOpenT]) rfl
  have gE6 : D.σA fs cert rd A fp outs (.n (vkE + 6)) = D.w fs cert fp outs (vkE + 6) :=
    σA_good (s := addrT (vkE + 6) (vRun (slP 715 15) 13))
      (mem_vkT_fin (by rw [vkFinT_split]; exact List.mem_append_right _ (by simp [vkFinTail]))) rfl
  -- the last layer's run
  set S2 := (D.layer 11).betaSt (firstOf 11) with hS2d
  obtain ⟨hL11, rp, hrp⟩ := ctx_layer hc (k := 11) (by norm_num)
  have hS2 : PtrAt rd (D.σA fs cert rd A fp outs (.n 643)) S2 := by
    rw [r643, hL11]
    exact ptrAt_of_readsAt (ct_out hc (k := 11) (by norm_num)
      (by rw [hrp]; exact List.mem_append_right _ (List.mem_singleton_self _)))
  have hS4 : D.S4 = (⟨S2, []⟩ : Fs).perm := by
    show D.g.2.state = _
    rw [g, L_snd h]
    rfl
  have h668 : StateAt rd (D.σA fs cert rd A fp outs (.n 668)) (⟨S2, []⟩ : Fs).perm := by
    rw [g668, show D.w fs cert fp outs 668 = ptr (fp + cert fn_idx% «verify_keccak» (.n 650)) by
      simp (config := { decide := true }) [w], ← hS4]
    exact stateAt_of_readsAt (ct_r650 hc)
  -- the claims' buffer
  have hC := ct_b84 hc
  rw [List.take_of_length_le (by rw [claims_len h])] at hC
  have hv : LoadHolds rd (D.σA fs cert rd A fp outs (.n 84)) 264 ((D.claims fs A.rhoE A.wtsE fps).getD 264 0) := by
    rw [e84]; exact ClaimLay.getD_load hC (by rw [claims_len h]; norm_num)
  have hpp : LoadHolds rd (D.σA fs cert rd A fp outs (.n 84)) 266 ((D.claims fs A.rhoE A.wtsE fps).getD 266 0) := by
    rw [e84]; exact ClaimLay.getD_load hC (by rw [claims_len h]; norm_num)
  -- `rho`, the point
  set rs := D.chis.take D.τ ++ (D.s0.squeezeN 1).1 with hrsd
  have hrsL : 4 ≤ rs.length := by simp [hrsd]; omega
  have hrs : ReadsAt rd (D.σA fs cert rd A fp outs (.n 3)) rs := by rw [p3]; exact ct_rho hc
  have hptL := point_len h
  have hP4 := P4_length h
  have hpt : D.point = D.P4.1 ++ (D.P13.1 ++ D.P6.1) := by rw [point, P_split]
  have hzv := ct_zv hc
  have hzs : ReadsAt rd (D.σA fs cert rd A fp outs (.n 7)) (D.point.take 4) := by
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
  have hb54 := ct_b54 hc
  rw [hdem, List.headD_cons, List.take_of_length_le (by simp [rec0, hwsL, hny]; omega)] at hb54
  obtain ⟨hR0, hRw⟩ := readsAt_append.mp hb54
  have he0 : eqEval (rs.take 4) (D.point.take 4) = D.e0 := by
    rw [e0, hpt, List.take_left' hP4, hrsd, List.take_append_of_le_length (by simp; omega), inst]
  have ht4 : tE4 outs = q4 := by rw [tE4, hq4L]; rfl
  have hR0' : D.rec0 A.curE outs = [ptr q4, ptr (A.curE + D.lcur 12) * gen ^ (2 * 4), D.P4.2.1, 1, D.e0] := by
    rw [rec0, ht4, ptr_mul_gen_pow]
  have h54 : ReadsAt rd (D.σA fs cert rd A fp outs (.n 54)) [D.σA fs cert rd A fp outs (.n 669), D.σA fs cert rd A fp outs (.n 670), D.σA fs cert rd A fp outs (.n 671), 1, eqEval (rs.take 4) (D.point.take 4)] := by
    rw [e54, r669, r670, r671, hq4r, he0]
    simp only [List.nil_append, List.getD_cons_zero, List.getD_cons_succ]
    rw [← hR0']
    exact hR0
  have hrm : ReadsAt rd (D.σA fs cert rd A fp outs (.n 54) * gen ^ (5 * (D.τ - 4))) (ws.drop (5 * (D.nm - 1))) := by
    rw [← List.take_append_drop (5 * (D.nm - 1)) ws] at hRw
    have := (readsAt_append.mp hRw).2
    rw [e54, ptr_mul_gen_pow, show vkB54 fs fp + 5 * (D.τ - 4) = vkB54 fs fp + 5 + 5 * (D.nm - 1) by
      simp only [nm]; omega]
    rwa [List.length_take, Nat.min_eq_left (by omega), show (D.rec0 A.curE outs).length = 5 by simp [rec0],
      ptr_mul_gen_pow, ptr_mul_gen_pow] at this
  obtain ⟨-, h650, -, -, h695, -, -, -, -, -, h707, h708, -, HO⟩ :=
    vkOpen_complete σA_idx gO hτ1 hτ2 h12 p2 hpad hS2 h668 hv hpp hrsL (by simp; omega) hrs hzs h54
      (by rw [hwsD]; simp) hrm
  -- the slices
  obtain ⟨q6, hq6r, hq6L⟩ := ctx_kid6 hc
  have hpendP6 : D.P6.2.2 = ⟨D.P6.2.2.state, []⟩ := by
    refine Fs.eq_of_pend ?_
    obtain ⟨c, rest, hcr6⟩ : ∃ c rest, D.ms6 = c :: rest := by
      refine List.exists_cons_of_length_pos ?_
      simp only [ms6, List.length_drop, ms_len h, nm]; omega
    rw [P6, hcr6]; exact plainRun_pend _ _ _ _
  have hp6 : PtrAt rd (D.σA fs cert rd A fp outs (.n 712)) D.P6.2.2.state := by
    rw [r712, hq6r]
    exact ptrAt_of_readsAt (ct_out hc (k := 14) (by norm_num) (by rw [hq6L]; simp))
  have hxsP : ([D.committed] ++ D.Ts.flatMap ltXs ++ D.ms.flatMap (fun m ↦ [m.1, m.2])).length =
      D.lcur 12 + 2 * (D.τ + 6) := by
    have := xs_len h; simp only [xs, List.length_append] at this ⊢; omega
  have e713 : D.σA fs cert rd A fp outs (.n 713) = ptr (A.curE + (D.lcur 12 + 2 * (D.τ + 6))) := by
    rw [r713, hq6r]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ptr_mul_gen_pow]
    exact congrArg ptr (by simp only [nm]; omega)
  have hcurS : ReadsAt rd (D.σA fs cert rd A fp outs (.n 713)) D.slices := by
    have hx := ct_cur hc
    rw [xs] at hx
    have := (readsAt_append.mp hx).2
    rwa [hxsP, ptr_mul_gen_pow, ← e713] at this
  have hsl := ct_sl hc
  obtain ⟨-, -, hrunS, HS⟩ := slices_complete σA_idx (fun s hs ↦ σA_good (mem_vkT_sl hs) (noPin_sl hs))
    ⟨hpad.2.1, hpad.2.2.1⟩ hslL hcurS hp6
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
  have hW : ∀ q ∈ finPs, ∀ off, q.2.1 ≤ off → off < q.2.2 → ∃ v, LoadHolds rd (D.σA fs cert rd A fp outs q.1) off v := by
    intro q hq off h1 h2
    simp only [finPs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at h1 h2 ⊢
    · have hl : 56 ≤ keccakOutputWords + keccakInputWords := by decide
      rw [p4]
      exact exV (ct_wts hc) (by rw [List.length_append, h.2.2.2.1, h.2.2.2.2.1]; omega)
    · exact exV hzs (by rw [List.length_take, hptL]; omega)
    · rw [p8]
      exact exV hsl (by rw [hslL]; omega)
    · rw [e84]
      exact exV hC (by rw [claims_len h]; omega)
    · rw [h707]
      exact exV hrm (by rw [hwsD]; simp only [List.length_cons, List.length_nil]; omega)
    · rw [h708, p7]
      exact exV hsp (by rw [List.length_drop, hptL]; omega)
    · rw [val1253 h hc, ← ptr_mul_gen_pow]
      obtain ⟨v, hv⟩ := exV hB1 (off := D.τ - 4 + off) (by rw [hchs]; omega)
      exact ⟨v, (loadHolds_mul_gen_pow _ _ _ _ _).2 hv⟩
    · rw [val1358 h hc]
      exact exV hB3 (by rw [locPt_length h (by norm_num)]; omega)
    · rw [val2611 h hc]
      exact exV hB4 (by rw [lanesOut_length]; omega)
  have h695' : ReadsAt rd (D.σA fs cert rd A fp outs (.n 695)) (D.chain 12).1.point := by
    obtain ⟨-, -, -, -, -, ⟨pp', hpp', hR⟩, -⟩ := hcr
    rw [loadHolds_mul_gen_pow] at hpp'
    rw [h695, loadHolds_unique hpp hpp']
    exact hR
  have wE6 : D.w fs cert fp outs (vkE + 6) = ptr (fp + cert fn_idx% «verify_keccak» (.n (slP 715 15))) := by
    simp (config := { decide := true }) [w]
  have hA : (Atom.frameAddr (.n (vkE + 6)) (vRun (slP 715 15) 13)).Holds rd (D.σA fs cert rd A fp outs) := by
    refine frameAddr_of_stateAt (by simp) ?_ (runOf_cells hrunS)
    rw [gE6, wE6]
    have := ct_rL hc
    rw [sF, P_split, hpendP6] at this
    exact stateAt_of_readsAt this
  have h650' : D.σA fs cert rd A fp outs (.n 650) = D.g.1 := by rw [h650, g, L_snd h]; rfl
  have h714' : D.σA fs cert rd A fp outs (.n 714) = D.P6.2.1 := by rw [r714, hq6r]; rfl
  have h161' : D.σA fs cert rd A fp outs (.n 161) = 1 + D.q.1.getD 0 0 := by rw [h161]; rfl
  have hsp' : ReadsAt rd (D.σA fs cert rd A fp outs (.n 708)) (D.point.drop D.τ) := by rw [h708, p7]; exact hsp
  have h707a : LoadHolds rd (D.σA fs cert rd A fp outs (.n 707)) 3 (eqEval (D.lps.take D.nm) D.P13.1) := by
    rw [h707]; have := ClaimLay.getD_load hrm (k := 3) (by rw [hwsD]; simp); rwa [hwsD] at this
  have h707b : LoadHolds rd (D.σA fs cert rd A fp outs (.n 707)) 4 (D.e0 * eqEval (D.pts.take D.nm) D.P13.1) := by
    rw [h707]; have := ClaimLay.getD_load hrm (k := 4) (by rw [hwsD]; simp); rwa [hwsD] at this
  obtain ⟨e7, e10, HF⟩ := vkFin_complete h σA_idx (fun s hs ↦ σA_good (mem_vkT_fin hs) (noPin_fin hs)) h12
    h650' h714' h161' hsp' hcr h695' (by rw [p8]; exact hsl) hzs (by rw [p4]; exact ct_wts hc) h707a h707b hW hA
  rw [holdsList_append, holdsList_append]
  refine HO (HS (HF ?_))
  rw [e7, e10, gE6, wE6, e713, rets, xs_len h, ← ptr_mul_gen_pow, ← ptr_mul_gen_pow, mul_assoc, ← pow_add]

end VkData

end
end LeanVM.Guest.Functions.VerifySub
