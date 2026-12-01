/-
  Rv64mc.Proof.Bus.BusBalB.PCB6

  The block's inner loop with no abort (template labels 715 to 727): `BusBalT.SideB7`'s `il_loop` through
  `add_scaled`'s no-abort contract over lengths (`AddScaledBG.SpecBG` at `lo = Nc`, `D = 2`). Each coordinate's
  `add_scaled` into the block form: its precondition (`pre725B`: `self` the block form's Model value, `other` the
  coordinate's terms read from the entry's `Layout`, `othV_coord`, the heap `asB 81 5 2` within the block's
  budget), and after it `CnMem` and `CX` at the next coordinate (`post725B`). The weights are no fewer than the
  coordinates (`ILInvB`), so `panic_bounds_check` at label 917 is not reached.

  ## Main definitions

  * `AS7PreB`

  ## Main results

  * `wOf_le`, `pre725B`, `post725B`, `il_loopB`
-/

import Rv64mc.Proof.Bus.BusBalB.PCB5

namespace Rv64mc.Proof.Bus.BusBalB.PC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx BMem BB RW BKeep CC CnMem NCm CPm blk_at crd_ok crd_form wts_ok cmem_bmem
  win_w win_c cur_c dec22 pre725 cmem_add cc_buf base_m)
open Rv64mc.Proof.Layout.AddScaledBG (asB asBS PreBG PostBG SpecBG)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PairT (KeptOrFresh)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- `add_scaled`'s precondition into the block form, sealed so that the executor leaves it as one goal. -/
@[irreducible] def AS7PreB (env : Env) (lo : Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreBG env lo 2 regs m

variable {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- Every table width below `2^64`. -/
theorem wOf_le (o : Nat) : wOf o ≤ 2 ^ 64 := by
  have h : ∀ x ∈ Model.tableWidthsRust, x ≤ 2 ^ 64 := by decide +kernel
  unfold wOf
  rw [List.getD_eq_getElem?_getD]
  rcases e : Model.tableWidthsRust[o]? with _ | x
  · simp
  · exact h x (List.mem_of_getElem? e)

/-- **An inner `add_scaled` within the budget**: coordinate `i < 16` of block `j < 51`. -/
theorem inner_fit {k j i F O : Nat} (hk : k < 3) (hj : j < 51) (hi : i < 16) (hF : F ≤ 81) (hO : O ≤ 5) :
    bud k j + 47 + i * asB 81 5 2 + asB F O 2 ≤ bbB := by
  have h0 := bud_fit hk hj
  unfold blkB at h0
  have h1 := inner_le hF hO
  have h2 : (i + 1) * asB 81 5 2 ≤ 16 * asB 81 5 2 := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at h2
  generalize asB 81 5 2 = A at *
  generalize i * A = P at *
  omega

/-- **The `ExtraF` of coordinate `i`'s `add_scaled`** (label 725): `self` the block form's Model value at `Nc`,
    `other` coordinate `i`'s terms (read through the entry's `Layout`), the weight the call's `a3`, `a4`; with the
    sizes the budget and the next `BFM` need. -/
theorem extra725 {k j c i : Nat} {M1 M : MachineState} {t1 t2 t3 cnt : Word} {l : Model.LayoutRust} {Nc : Word}
    {R' : Reg → Word} (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hk3 : k < 3)
    (hM : CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc.toNat M) (hX : CX env top regs m k M1 j c l Nc i M)
    (hi : i < (NCm top k M1 j m).toNat) (h10 : R' .x10 = CC top)
    (h11 : R' .x11 = M.getMem (CPm top k M1 j m + BitVec.ofNat 64 (24 * i) + 8#64))
    (h12 : R' .x12 = M.getMem (CPm top k M1 j m + BitVec.ofNat 64 (24 * i) + 16#64)) :
    ∃ (bf : LeanVM.Protocol.Verifier.Form) (hj : j < (sideBl l k).length)
      (hi' : i < (sideBl l k)[j].coordinates.length),
      Layout.AddScaledF.ExtraF env bf (sideBl l k)[j].coordinates[i].terms (Model.ofLimbsW (R' .x13, R' .x14)) Nc
        0#64 (env.next m) R' M ∧
      bf.terms.length ≤ CT (sideBl l k)[j].coordinates i ∧ (∀ x ∈ bf.terms, x.1.length ≤ 2) ∧
      Layout.LayoutOkB.FormIdxOk (wOf (sideBl l k)[j].owner) bf ∧
      (∀ t ∈ (sideBl l k)[j].coordinates[i].terms, t.1.length ≤ 2) ∧
      Layout.LayoutOkB.FormIdxOk (wOf (sideBl l k)[j].owner) (sideBl l k)[j].coordinates[i] ∧
      (∀ c ∈ (sideBl l k)[j].coordinates, c.terms.length ≤ 5) ∧ (sideBl l k)[j].coordinates.length ≤ 16 := by
  obtain ⟨⟨-, -, -, -, ⟨-, -, -, hOk, -⟩, -⟩, hj, hb, bf, hS, hbl, hbm, hbx⟩ := hX
  have hlay := env.layout
  have hhe : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.1.1.1.2.1
  have hn0 : (env.next m).toNat ≤ (env.next M).toNat := hM.1.1.1.1.1
  have hmN : (env.next m).toNat ≤ Nc.toNat := hM.2.2.2.2.2.2.1
  have hNM : Nc.toNat ≤ (env.next M).toNat := hM.2.2.2.2.2.2.2.1
  have hn : (NCm top k M1 j m).toNat = (sideBl l k)[j].coordinates.length := by
    obtain ⟨⟨ptr, cap, hv, -⟩, -⟩ := hb
    simp only [Layouts.BusBlock.coordinates, BitVec.add_zero] at hv
    show (m.getMem (BB top k M1 j + 16#64)).toNat = _
    rw [← Runtime.VecHdrT.vecLen_eq, hv.len_eq, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := hv.len_le; have := hv.cap_lt; omega)
  have hi' : i < (sideBl l k)[j].coordinates.length := by omega
  obtain ⟨hF, hh, -⟩ := coord_at hb hi'
  have hkm : ∀ b : Word, b.toNat < (env.next m).toNat → M.getMem b = m.getMem b := fun b hb' =>
    base_m hC hlim hM.1.1 hb'
  obtain ⟨hc5, hc2, hcx⟩ := coord_ok hOk hk3 hj (List.getElem_mem hi')
  obtain ⟨-, hcs16, hcs⟩ := blk_bounds hOk hj
  have eC : (CC top).toNat = top.toNat - 176 := by tn
  have hcb := cc_buf hM
  have hO := othV_coord (a := CC top) hF hh hkm (by omega) hcx (wOf_le _) (by omega)
    (hcb.imp id fun h => by omega)
  have e8 : M.getMem (CPm top k M1 j m + BitVec.ofNat 64 (24 * i) + 8#64) =
      vecPtr M (vecPtr m (BB top k M1 j) + BitVec.ofNat 64 (24 * i)) := rfl
  have e16 : M.getMem (CPm top k M1 j m + BitVec.ofNat 64 (24 * i) + 16#64) =
      vecLen m (vecPtr m (BB top k M1 j) + BitVec.ofNat 64 (24 * i)) := by
    rw [Runtime.VecHdrT.vecLen_eq]
    show M.getMem (vecPtr m (BB top k M1 j) + BitVec.ofNat 64 (24 * i) + 16#64) = _
    have hnl := (env.next m).isLt
    exact hkm _ (by rw [toNat_add_ofNat (by omega)]; omega)
  have hlen : (vecLen m (vecPtr m (BB top k M1 j) + BitVec.ofNat 64 (24 * i))).toNat =
      (sideBl l k)[j].coordinates[i].terms.length := by
    obtain ⟨q, cap, hv, -⟩ := hF
    rw [hv.len_eq, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := hv.len_le; have := hv.cap_lt; omega)
  refine ⟨bf, hj, hi', ⟨by rw [h10]; exact hS, hNM, by rw [h10, h11, e8]; exact hO, by rw [h12, e16, hlen],
    by rw [Model.limbs_ofLimbsW], by rw [Model.limbs_ofLimbsW]⟩, hbl, hbm, hbx, hc2, hcx,
    fun c hc => (hcs c hc).1, hcs16⟩

/-- The sizes of coordinate `i`'s `add_scaled`: `self` at most `81` terms, `other` at most `5`, the block `j < 51`,
    `i < 16`. -/
theorem sizes725 {k j c i : Nat} {M1 M : MachineState} {t1 t2 t3 cnt : Word} {l : Model.LayoutRust} {Nc : Word}
    {R' : Reg → Word} (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hk3 : k < 3)
    (hM : CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc.toNat M) (hX : CX env top regs m k M1 j c l Nc i M)
    (hi : i < (NCm top k M1 j m).toNat) (h10 : R' .x10 = CC top)
    (h11 : R' .x11 = M.getMem (CPm top k M1 j m + BitVec.ofNat 64 (24 * i) + 8#64))
    (h12 : R' .x12 = M.getMem (CPm top k M1 j m + BitVec.ofNat 64 (24 * i) + 16#64)) :
    (vecLen M (R' .x10)).toNat ≤ 81 ∧ (R' .x12).toNat ≤ 5 ∧ j < 51 ∧ i < 16 := by
  obtain ⟨bf, hj, hi', hE, hbl, -, -, -, -, hc5, h16⟩ := extra725 hC hlim hk3 hM hX hi h10 h11 h12
  have hOk := hX.1.2.2.2.2.1.choose_spec.choose_spec.2.1
  refine ⟨?_, ?_, lt_of_lt_of_le hj (by rw [sideBl_length hOk]; exact shp_len k), by omega⟩
  · rw [(Layout.AddScaledVals.selfV_parts hE.1).1]; exact le_trans hbl (ct_le hc5 (by omega))
  · rw [hE.2.2.2.1]; exact hc5 _ (List.getElem_mem hi')

/-- **`add_scaled`'s precondition** at coordinate `i` (label 725), its heap within the block's budget. -/
theorem pre725B {k j i : Nat} {M1 M : MachineState} {t1 t2 t3 cnt : Word} {l : Model.LayoutRust} {Nc : Word}
    {R' : Reg → Word} (hC : Ctx env top regs m) (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hCB : CtxB env top regs m) (hk3 : k < 3)
    (hM : CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc.toNat M)
    (hX : CX env top regs m k M1 j (bud k j + 47 + i * asB 81 5 2) l Nc i M)
    (hi : i < (NCm top k M1 j m).toNat) (h2 : R' .x2 = top + 18446744073709550464#64) (h10 : R' .x10 = CC top)
    (h11 : R' .x11 = M.getMem (CPm top k M1 j m + BitVec.ofNat 64 (24 * i) + 8#64))
    (h12 : R' .x12 = M.getMem (CPm top k M1 j m + BitVec.ofNat 64 (24 * i) + 16#64)) :
    AS7PreB env Nc R' M := by
  obtain ⟨bf, hj, hi', hE, -, hbm, -, hc2, -⟩ := extra725 hC hlim hk3 hM hX hi h10 h11 h12
  obtain ⟨sF, sO, sj, si⟩ := sizes725 hC hlim hk3 hM hX hi h10 h11 h12
  obtain ⟨-, -, -, hFc, hTc⟩ := crd_form hC hlim hM hk3 hi
  have hmN : (env.next m).toNat ≤ Nc.toNat := hM.2.2.2.2.2.2.1
  have hT := hX.1.1.2
  have hfit := hCB.fit
  have hb := inner_fit hk3 sj si sF sO
  unfold AS7PreB PreBG
  refine ⟨pre725 hW hlim hM (Layout.FormReprT.vecT_buf hFc.1).1 hFc.2 (hTc.imp id fun h => by omega) h2 h10
    h11 h12, Layout.AddScaledF.hide_iff.mpr ⟨bf, _, _, _, _, hE, Layout.AddScaledBG.monoBound_le hbm hc2⟩, ?_⟩
  unfold Fits asBS
  generalize asB (vecLen M (R' .x10)).toNat (R' .x12).toNat 2 = X at *
  generalize i * asB 81 5 2 = P at *
  omega

/-- **After coordinate `i`'s `add_scaled`** (label 725): `CnMem` (`BusBalT.cmem_add`) and `CX` at `i + 1`, the
    block form the call's value. -/
theorem post725B {k j i : Nat} {M1 M X : MachineState} {t1 t2 t3 cnt : Word} {l : Model.LayoutRust} {Nc : Word}
    {R' : Reg → Word} (hC : Ctx env top regs m) (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hk3 : k < 3)
    (hM : CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc.toNat M)
    (hX : CX env top regs m k M1 j (bud k j + 47 + i * asB 81 5 2) l Nc i M)
    (hi : i < (NCm top k M1 j m).toNat) (h10 : R' .x10 = CC top)
    (h11 : R' .x11 = M.getMem (CPm top k M1 j m + BitVec.ofNat 64 (24 * i) + 8#64))
    (h12 : R' .x12 = M.getMem (CPm top k M1 j m + BitVec.ofNat 64 (24 * i) + 16#64))
    (hf : env.Frame (top + 18446744073709550464#64) (Layout.AddScaledT.OutT R' M) M X) (hs : env.Static X)
    (hFT : FormT env X (CC top)) (hkf : KeptOrFresh env M X (CC top))
    (hg : Layout.AddScaledFreshT.Ghost env M (CC top) X)
    (hb : (env.next X).toNat ≤ (env.next M).toNat + asBS 2 R' M)
    (hS : Layout.AddScaledF.Hide (∀ f os w lo2 hi2, Layout.AddScaledF.ExtraF env f os w Nc lo2 hi2 R' M →
      SelfV env Nc (CC top) X (Model.addScaledRust f ⟨os⟩ w).terms))
    (hc : X.code = M.code)
    (hk1 : ∀ a : Word, top + 18446744073709550464#64 ≤ a → ¬ Layout.AddScaledT.OutT R' M a →
      X.getMem a = M.getMem a)
    (hk2 : ∀ a : Word, a.toNat < (env.next M).toNat ∨ (top + 18446744073709550464#64).toNat ≤ a.toNat →
      ¬ Layout.AddScaledT.OutT R' M a → X.getMem a = M.getMem a) :
    CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc.toNat X ∧
      CX env top regs m k M1 j (bud k j + 47 + (i + 1) * asB 81 5 2) l Nc (i + 1) X := by
  obtain ⟨bf, hj, hi', hE, hbl, hbm, hbx, hc2, hcx, -⟩ := extra725 hC hlim hk3 hM hX hi h10 h11 h12
  obtain ⟨sF, sO, -, -⟩ := sizes725 hC hlim hk3 hM hX hi h10 h11 h12
  have hlay := env.layout
  have hSV := Layout.AddScaledF.hide_iff.mp hS bf _ _ _ _ hE
  have hout : ∀ a, Layout.AddScaledT.OutT R' M a →
      InRange (CC top) 24 a ∨ InRange (vecPtr M (CC top)) (40 * (vecCap M (CC top)).toNat) a := fun a h => by
    unfold Layout.AddScaledT.OutT at h; rw [h10] at h; exact h
  have hM2 := cmem_add hC hW hlim hM hf hc hs hout hk1 hFT hkf hg
  have hNM : Nc.toNat ≤ (env.next M).toNat := hM.2.2.2.2.2.2.2.1
  have hhe : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.1.1.1.2.1
  have hcb := cc_buf hM
  have eC : (CC top).toNat = top.toNat - 176 := by tn
  have esp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  have sk : SK top (regs .x12) Nc.toNat M X := sk_call hC.hT (by omega) (fun a h => by
      rcases hout a h with h | h
      · unfold InRange at h; exact .inl (by omega)
      · unfold InRange at h
        rcases hcb with h0 | ⟨h1, h2⟩
        · omega
        · exact .inr (by omega))
    (fun a ha hno => hk2 a (by rw [esp]; omega) hno)
  have hnX := hf.1
  have hA := inner_le sF sO
  have hT := hX.1.1.2
  have hXC := bxc_keep hX.1 sk (by omega) hnX (c' := bud k j + 47 + (i + 1) * asB 81 5 2) (by
    unfold asBS at hb; rw [Nat.succ_mul]
    generalize asB (vecLen M (R' .x10)).toNat (R' .x12).toNat 2 = Y at *
    generalize i * asB 81 5 2 = P at *
    omega) (by omega)
  obtain ⟨_, hbb, -⟩ := hX.2
  obtain ⟨b1, b2, b3⟩ := bf_step hi' hbl hbm hbx hc2 hcx (Model.ofLimbsW (R' .x13, R' .x14))
  exact ⟨hM2, hXC, hj, hbb, _, hSV, b1, b2, b3⟩

set_option rv_sym.heap true in
/-- **The inner loop** (labels 715 to 727), `CX` carried. -/
theorem il_loopB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nS : Nat} (hnS : 1152 + nS ≤ need)
    (hadd : SpecBG env p L.addScaled.idx nS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word)
    (j : Nat)
    (hnext : ∀ R M, BFInvB env ret top regs m k M1 t1 t2 t3 cnt j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1454, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ c, c + d = (NCm top k M1 j m).toNat ∧ ILInvB env ret top regs m k M1 t1 t2 t3 cnt j c R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1430, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa) _ fun d R M ⟨c, hcd, hI⟩ ih => ?_
  obtain ⟨h2, h8, hk3, h24, h9, h20, h22, h26, h23, h21, hcn, hcw, Nc, l, hM, hCX⟩ := hI
  have hadd' : HoldsT env p L.addScaled.idx nS (AS7PreB env Nc) (PostBG env Nc 2)
      Layout.AddScaledT.OutT := by unfold AS7PreB; exact hadd Nc 2
  have hB := hM.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x24 = BitVec.ofNat 64 j ∧
      R .x9 = BitVec.ofNat 64 k ∧ R .x20 = BB top k M1 j ∧
      R .x26 = RW top k 48 M1 + 8#64 + BitVec.ofNat 64 (16 * c) ∧
      R .x23 = CPm top k M1 j m + 16#64 + BitVec.ofNat 64 (24 * c) := ⟨h2, h8, h24, h9, h20, h26, h23⟩
  obtain ⟨q1, q2, q3, hFc, hTc⟩ := crd_form hC hlim hM hk3 hcn
  have hww := wts_ok hM hk3
  have hwl := inWindow_iff.mp hww.1
  have hhe := hW.heapEnd_le
  have hcw' : c < (RW top k 56 M1).toNat := by omega
  have hn16 := (nc_le hk3 (by omega) hM hCX).2
  have hY := PLift.up (And.intro (win_w hww.1 hww.2 (c := c)) (And.intro
    (win_c q1 (by omega) q3 hcn) (And.intro hFc (And.intro hTc hwl))))
  have hX := PLift.up (And.intro hM hCX)
  clear hB h2 h8 h24 h9 h20 h26 h23 hM hCX q1 q2 q3 hFc hTc hww hwl
  generalize hQd : RW top k 48 M1 + 8#64 + BitVec.ofNat 64 (16 * c) = Qw at hR
  generalize hCd : CPm top k M1 j m + 16#64 + BitVec.ofNat 64 (24 * c) = Cw at hR
  generalize hBd : BB top k M1 j = B at hR
  generalize hr22 : R .x22 = w22 at h22
  generalize hr21 : R .x21 = w21 at h21
  rv_introT hR
  rv_symT hp stop [1430, 1454] with [hL, hlim, hnS] using [hadd']
  all_goals
    obtain ⟨hqw, hcw2, -, -, hwl⟩ := hY.down
    subst hQd hCd hBd
    have hW1 : (RW top k 56 M1).toNat + 1 < 2 ^ 64 := by omega
    obtain ⟨c1, c2⟩ := cur_c (CPm top k M1 j m) c
  · have e : (w22 + 18446744073709551615#64).toNat = (RW top k 56 M1).toNat - c := by
      rw [BitVec.toNat_add, h22, BitVec.toNat_ofNat]; omega
    rw [hr22] at hc
    rw [hc] at e
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at e
    omega
  · exact (hqw hcw').1
  · exact (hqw hcw').2.1
  · exact (hqw hcw').2.2.1
  · exact (hqw hcw').2.2.2
  · exact hcw2.1
  · exact hcw2.2.1
  · exact hcw2.2.2.1
  · exact hcw2.2.2.2
  · refine pre725B hC hW hlim hCB hk3 hX.down.1 hX.down.2 hcn ?_ ?_ ?_ ?_ <;>
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq,
        ite_false]
    · rw [c1]
    · rw [c2]
  all_goals
    obtain ⟨hM2, hCX2⟩ := post725B hC hW hlim hk3 hX.down.1 hX.down.2 hcn
      (by simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false])
      (by simp only [updReg, Tactic.rf_get_x11, reduceCtorEq, ite_false]; rw [c1])
      (by simp only [updReg, Tactic.rf_get_x12, reduceCtorEq, ite_false]; rw [c2]) hret2_14 hret2_15
      ⟨⟨hret2_16, ⟨hret2_17, hret2_18, hret2_19, hret2_20⟩, hret2_21⟩, hret2_22⟩ hret2_23 hret2_24 hret2_25
      hret2_26 hret2_27 keep2_1 keep2_2
    obtain ⟨hcW, e22⟩ := dec22 h22 (by omega) hW1 (by rw [← hr22]; exact hc_1)
  · have hc1 : c + 1 < (NCm top k M1 j m).toNat := by
      by_contra hn
      exact hc (by rw [hr22, hr21]; exact BitVec.eq_of_toNat_eq (by rw [e22, h21]; omega))
    refine ih (d - 1) _ _ (by omega) ⟨c + 1, by omega, ⟨rfl, rfl, hk3, rfl, rfl, rfl, ?_, ?_, ?_, ?_, hc1,
      hcw, Nc, l, hM2, hCX2⟩⟩
    · simp only [Tactic.rf_get_x22]; rw [hr22, e22]; omega
    · simp only [Tactic.rf_get_x26]; apply BitVec.eq_of_toNat_eq; tn
    · simp only [Tactic.rf_get_x23]; apply BitVec.eq_of_toNat_eq; tn
    · simp only [Tactic.rf_get_x21]; rw [hr21]; exact h21
  · have hc1 : c + 1 = (NCm top k M1 j m).toNat := by
      have := congrArg BitVec.toNat hc
      rw [hr22, hr21, e22, h21] at this
      omega
    refine hnext _ _ ⟨rfl, rfl, hk3, rfl, rfl, rfl, Nc, l, hM2, ?_⟩
    rw [← hc1]
    refine ⟨bxc_mono hCX2.1 ?_, hCX2.2⟩
    have := Nat.mul_le_mul_right (asB 81 5 2) (show c + 1 ≤ 16 by omega)
    omega

end Rv64mc.Proof.Bus.BusBalB.PC

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.il_loopB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.il_loopB
