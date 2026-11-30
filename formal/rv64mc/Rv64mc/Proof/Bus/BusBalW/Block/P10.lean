/-
  Rv64mc.Proof.Bus.BusBalW.Block.P10

  Side `k`'s block loop with values (template labels 674 to 794, `Joins.BLoopH`): one block (`block_okH`) chains
  `b1_0g` to `b1_5bg`, the memory since the block's start `M0` fixed through the first three (they store nothing),
  the selector `T2[j]` and the side's weights read through `VB` at `M0`, `VB` carried to label 727 by `Low` and from
  label 741 by `KC`; at the next head or the tail the mirror's step (`fold_succ`, `sideStepRust`), `VLowP` and the
  totals by `KO` since `M0` and `BKeep`. The loop (`bloop_okH`) by induction on the blocks left, as
  `BusBalT.bloop`.

  ## Main results

  * `block_okH`, `bloop_okH`
-/

import Rv64mc.Proof.Bus.BusBalW.Block.P1
import Rv64mc.Proof.Bus.BusBalW.Block.P9

namespace Rv64mc.Proof.Bus.BusBalW.Block

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Bus.BusBalB.PC (sideBl)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)
open LeanVM.Parameters (E)
open LeanVM.Protocol.Verifier (Form BusBlock)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- **One block with values**: from `BLInvH` at block `j` to `BLInvH` at `j + 1` or `TlInvH`. -/
theorem block_okH (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nS nP nM nF nB nI : Nat} (hnC : 1152 + Spec.Layout.Constant.need ≤ need)
    (hnS : 1152 + nS ≤ need) (hnP : 1152 + nP ≤ need) (hnM : 1152 + nM ≤ need) (hnF : 1152 + nF ≤ need)
    (hnB : 1152 + nB ≤ need) (hnI : 1152 + nI ≤ need)
    (hcon : Layout.ConstantAlT.specT env p L.constant.idx)
    (hadd : Layout.AddScaledFreshT.SpecT env p L.addScaled.idx nS)
    (haddF : Layout.AddScaledF.SpecF env p L.addScaled.idx nS)
    (hpw : Multilinear.PaddingWeightOwnT.specT env p L.paddingWeight.idx nP)
    (hmul : Field.EMulT.specT env p L.mul.idx nM)
    (hev : Layout.FormEvaluateWE.EvalF env p L.form_Evaluate.idx nF)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx nB) (hsf : Runtime.Aborts env p L.sliceIndexFail.idx nI)
    (a : Arg) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hc : Common env a p i need Q ret top rest regs m) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j : Nat)
    (htail : ∀ R M, TlInvH env a ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩)
    (hloop : ∀ R M, BLInvH env a ret top regs m k M1 t1 t2 t3 cnt (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BLInvH env a ret top regs m k M1 t1 t2 t3 cnt j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩ := by
  intro R M0 ⟨hI, x, W, hFx, hcnt, hVB, h19, h18, hVL, hTot, hPW, hBE⟩
  obtain ⟨hstop, hstk, h16, hW, hC, hPre, -, -, -⟩ := hc
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hl1 : 1152 ≤ top.toNat := by omega
  have hn : 1152 ≤ need := by omega
  have hk3 : k < 3 := hI.2.2.2.1
  have hjc : j < cnt.toNat := hI.2.2.2.2.2.2.1
  have hD0 := hI.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hBK0, W0, hF0, hBF0, hTO0⟩ := dmem_pieces hD0
  obtain ⟨R1, hLI⟩ := hD0.2.1
  have hSB : SB env a top k M1 t1 t2 x := hBE.2.1
  have hjp : j < (x.prs a k).length := by omega
  have hjt : j < x.tabSel.length := by
    have := hjp; simp only [Fix.prs, List.length_zip] at this; omega
  have hjb : j < (x.s a k).blocks.length := by
    have := hjp; simp only [Fix.prs, List.length_zip] at this; omega
  have hjs : j < (sideBl a.l k).length := by rw [← blocks_eq a x hk3]; exact hjb
  have hb : Spec.Bus.BusBlockAt env m (BB top k M1 j) (x.s a k).blocks[j] := by
    rw [List.getElem_of_eq (blocks_eq a x hk3) hjb]; exact blk_model hk3 hPre hLI hjs
  have hIm := mono_model x hk3 hPre.2 (List.getElem_mem hjb)
  have eacc : x.acc a k (j + 1) = Model.sideStepRust a.l.tables x.v.point k (x.s a k).weights (x.s a k).beta
      (x.acc a k j) (x.tabSel[j], (x.s a k).blocks[j]) := by
    have e := fold_succ (Model.sideStepRust a.l.tables x.v.point k (x.s a k).weights (x.s a k).beta)
      (x.forms, 0) (x.prs a k) j hjp
    have ep : (x.prs a k)[j] = (x.tabSel[j], (x.s a k).blocks[j]) := List.getElem_zip
    rw [ep] at e
    exact e
  generalize (x.s a k).blocks[j] = b at hb hIm eacc
  have hS1 := hFx.1.2.2.2.1
  obtain ⟨hwl, hbeta⟩ := sval_k hk3 hS1
  have hptl := ptl_k hS1
  have hsel := elist_get hVB.2.1.1 hjt
  have hsb : ∀ c, InRange (RW top k 48 M1) (16 * (x.s a k).weights.length) c → env.heapEnd.toNat ≤ c.toNat →
      c.toNat < env.stackLimit.toNat ∧ c ≠ env.nextAddr := fun c hc hh => hSB c (.inr (.inr (.inr hc))) hh
  -- From label 727: `add_scaled` into the owner's form, the block's weight, its end.
  have h1454 : ∀ R M, BFInvG env ret top regs m k M1 t1 t2 t3 cnt j M0 b (x.s a k).weights (x.s a k).beta R M →
      R .x19 = (Model.limbs (x.acc a k j).2).1 → R .x18 = (Model.limbs (x.acc a k j).2).2 →
      R .x27 = (Model.limbs x.tabSel[j]).1 → R .x25 = (Model.limbs x.tabSel[j]).2 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1454, ret, top⟩ :: rest, R, M⟩ := by
    intro R7 M7 hG7 g19 g18 g27 g25
    have hN7 : (env.next M0).toNat ≤ (env.next M7).toNat := hG7.2.1.2.2.2.2.2.2.2.1
    have hLo7 := hG7.2.2.1
    have hKO7 : KO env top M0 M7 := ko_of_low hLo7 hN7 hF0 hBF0 hl1
    have hVB7 := vb_low hVB hF0 hBF0 hN7 le_rfl hl1 hLo7 hSB
    refine b1_4g env p i L hp hL hnS hadd haddF hstop hstk h16 hW hC a k M1 t1 t2 t3 cnt j M0 b
      (x.s a k).weights (x.s a k).beta x.tabSel[j] x (x.acc a k j).1 _ _ M7 hb hIm hSB ?_ R7 hG7 hVB7
      g19 g18 g27 g25
    intro R8 X hBG hKO8 f19 f18 f27 f25
    obtain ⟨hBGI, hVBX, hSVX⟩ := hBG
    have hDX := hBGI.2.2.2.2.2.2.2.2.2.1.1
    obtain ⟨hBKX, WX, hFX, hBFX, -⟩ := dmem_pieces hDX
    have hpt : EListAt X (X.getMem (top + 18446744073709550704#64)) (x.v.point.map Model.limbs) := by
      rw [hBKX.2.1 _ (by tn) (by tn)]; exact hVBX.2.2.1.1
    have hpl : (X.getMem (top + 18446744073709550696#64)).toNat = x.v.point.length := by
      rw [hBKX.2.1 _ (by tn) (by tn)]; exact hptl
    refine b1_5ag env p i L hp hL hnP hnM hnB hnI hpw hmul hpb hsf hstop hstk h16 hW hC k M1 t1 t2 t3 cnt j b
      x.v.point x.tabSel[j] _ _ X hb hpt hpl ?_ R8 hBGI f19 f18 f27 f25
    intro R9 X2 hBH hKC2 e19 e18 e10 e11
    have hSV2 : SelfV env (env.next M0) (CC top) X2
        (Model.blockFormRust b (x.s a k).weights (x.s a k).beta).terms :=
      selfV_foot hSVX (fun jj hj => hKC2.2.1 _ (.inr (by simp only [CC]; tn)))
        (fun c hc => hKC2.2.1 c (.inl (foot_in hSVX.1 hc).2)) hKC2.1
    have htb : Spec.Bus.TableAt env m (TB top regs k M1 j m) (a.l.tables.getD b.owner default) := by
      rw [← owm_eq hb]; exact tab_model hPre hBH.2.2.2.2.2.2.2.1
    have hk0 : X2.getMem (top + 18446744073709550480#64) = (Model.limbs x.known).1 :=
      (hKC2.2.1 _ (.inr (by tn))).trans hVBX.2.2.2.2.1
    have hk1 : X2.getMem (top + 18446744073709550488#64) = (Model.limbs x.known).2 :=
      (hKC2.2.1 _ (.inr (by tn))).trans hVBX.2.2.2.2.2.1
    refine b1_5bg env p i L hp hL hnM hnF hmul hev hstop hstk h16 hW hC k M1 t1 t2 t3 cnt j (env.next M0)
      (Model.blockFormRust b (x.s a k).weights (x.s a k).beta) (a.l.tables.getD b.owner default)
      (x.tabSel[j] * Model.paddingWeightRust (x.v.point.take b.logRows) (BitVec.ofNat 64 b.rows))
      (x.acc a k j).2 x.known X2 hSV2 (blockForm_monoOk b _ _ hIm) htb hk0 hk1 ?_ ?_ R9 hBH e19 e18 e10 e11
    · intro R3 X3 hBL hKC3 g19' g18'
      obtain ⟨hBK3, -⟩ := dmem_pieces hBL.2.2.2.2.2.2.2.2.2.1
      have hKC := hKC2.trans hKC3
      have hKO3 : KO env top M0 X3 := hKO7.trans (hKO8.trans (ko_of_kc hKC hFX hBFX hl1))
      refine hloop R3 X3 ⟨hBL, x, W, hFx, hcnt, ?_, ?_, ?_, vlowp_ko hVL hKO3 (bkeep_of hBK0 hBK3) hl1,
        evec_ko hTot hTO0 hKO3 hl1, hPW, hBE⟩
      · rw [eacc]; exact vb_low hVBX hFX hBFX hKC.1 le_rfl hl1 (kc_low hKC) hSB
      · rw [eacc]; exact g19'
      · rw [eacc]; exact g18'
    · intro R3 X3 hTl hKC3 hj1 g22 g21
      obtain ⟨hBK3, -⟩ := dmem_pieces hTl.2.2.2.2.2.2.2.2.1
      have hKC := hKC2.trans hKC3
      have hKO3 : KO env top M0 X3 := hKO7.trans (hKO8.trans (ko_of_kc hKC hFX hBFX hl1))
      have hpl1 : (x.prs a k).length = j + 1 := by omega
      refine htail R3 X3 ⟨hTl, x, W, hFx, ?_, ?_, ?_, vlowp_ko hVL hKO3 (bkeep_of hBK0 hBK3) hl1,
        evec_ko hTot hTO0 hKO3 hl1, hPW, trivial, hBE.2.2⟩
      · rw [hpl1, eacc]; exact (vb_low hVBX hFX hBFX hKC.1 le_rfl hl1 (kc_low hKC) hSB).toT
      · rw [hpl1, eacc]; exact g22
      · rw [hpl1, eacc]; exact g21
  -- Labels 674 to 727: the block's address, the owner's forms, `T2[j]`, `constant(beta)`, the coordinates.
  refine b1_0g env p i L hp hstk hn h16 hW k M1 t1 t2 t3 cnt j (· = M0) _ _ ?_ R M0 hI (dmem_nlo hD0) rfl
    h19 h18
  intro Ra Ma ha hNa hVa a19 a18
  refine b1_1g env p i L hp hL hnB hpb hstop hstk h16 hW hC k M1 t1 t2 t3 cnt j (· = M0) _ _ ?_ Ra Ma ha hNa hVa
    a19 a18
  intro Rb Mb hbI hNb hVb b19 b18
  refine b1_2g env p i L hp hL hnB hpb hstop hstk h16 hW k M1 t1 t2 t3 cnt j (· = M0) _ _ ?_ Rb Mb hbI hNb hVb
    b19 b18
  intro Rc Mc hcI hVc c19 c18
  have hVc' : Mc = M0 := hVc
  rw [hVc'] at hcI ⊢
  refine b1_3ag env p i L hp hL hnC hcon hstop hstk h16 hW hC k M1 t1 t2 t3 cnt j (x.s a k).beta x.tabSel[j] _ _
    hbeta Rc M0 ?_ hcI hsel.1 hsel.2 c19 c18
  intro Re Me he e19 e18 e27 e25
  obtain ⟨g2, g8, g23, gk, g24, g9, g20, gCn, gLo, gSV⟩ := he
  refine b1_3bg env p i L hp hstk hn h16 hW hC k M1 t1 t2 t3 cnt j
    (fun M' => CnMem env ret top regs m k M1 t1 t2 t3 cnt j (env.next M0).toNat M' ∧
      Low env (env.next M0).toNat top M0 M' ∧
      SelfV env (env.next M0) (CC top) M' (Model.constantRust (x.s a k).beta).terms) _ _ _ _ ?_ ?_ Re Me
    ⟨g2, g8, g23, gk, g24, g9, g20, _, gCn⟩ ⟨gCn, gLo, gSV⟩ e19 e18 e27 e25
  · intro Rf Mf hf hVf f19 f18 f27 f25
    exact il_loopG env p i L hp hL hnS hnB hadd haddF hpb hstop hstk h16 hW hC k M1 t1 t2 t3 cnt j M0 b
      (x.s a k).weights (x.s a k).beta _ _ _ _ hb hIm hVB.2.2.2.1.1 hVB.2.2.2.1.2.1 hsb hwl h1454
      (NCm top k M1 j m).toNat Rf Mf ⟨0, Nat.zero_add _, ⟨hf, hVf.1, hVf.2.1, hVf.2.2⟩, f19, f18, f27, f25⟩
  · intro Rf Mf hf hVf h0 f19 f18 f27 f25
    have hcl : b.coordinates.length = 0 := by rw [← ncm_len hb]; exact h0
    refine h1454 Rf Mf ⟨hf, hVf.1, hVf.2.1, ?_⟩ f19 f18 f27 f25
    rw [← bfPart_all, hcl]
    exact hVf.2.2

/-- **Side `k`'s block loop with values** (`Joins.BLoopH`), by induction on the blocks left. -/
theorem bloop_okH (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nS nP nM nF nB nI : Nat} (hnC : 1152 + Spec.Layout.Constant.need ≤ need)
    (hnS : 1152 + nS ≤ need) (hnP : 1152 + nP ≤ need) (hnM : 1152 + nM ≤ need) (hnF : 1152 + nF ≤ need)
    (hnB : 1152 + nB ≤ need) (hnI : 1152 + nI ≤ need)
    (hcon : Layout.ConstantAlT.specT env p L.constant.idx)
    (hadd : Layout.AddScaledFreshT.SpecT env p L.addScaled.idx nS)
    (haddF : Layout.AddScaledF.SpecF env p L.addScaled.idx nS)
    (hpw : Multilinear.PaddingWeightOwnT.specT env p L.paddingWeight.idx nP)
    (hmul : Field.EMulT.specT env p L.mul.idx nM)
    (hev : Layout.FormEvaluateWE.EvalF env p L.form_Evaluate.idx nF)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx nB) (hsf : Runtime.Aborts env p L.sliceIndexFail.idx nI) :
    BLoopH env p i need := by
  intro a Q ret top rest regs m hc k M1 t1 t2 t3 cnt htail
  suffices h : ∀ d R M, (∃ j, j + d = cnt.toNat ∧ BLInvH env a ret top regs m k M1 t1 t2 t3 cnt j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩ from
    fun R M hI => h cnt.toNat R M ⟨0, by omega, hI⟩
  refine Total.loop (I := rvIsa) _ fun d R M ⟨j, hjd, hI⟩ ih => ?_
  exact block_okH env p i L hp hL hnC hnS hnP hnM hnF hnB hnI hcon hadd haddF hpw hmul hev hpb hsf a hc k M1 t1 t2 t3
    cnt j htail (fun R' M' h' => ih (d - 1) R' M' (by have := h'.1.2.2.2.2.2.2.1; omega)
      ⟨j + 1, by have := h'.1.2.2.2.2.2.2.1; omega, h'⟩) R M hI

end Rv64mc.Proof.Bus.BusBalW.Block

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Block.block_okH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Block.block_okH

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Block.bloop_okH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Block.bloop_okH
