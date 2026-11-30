/-
  Rv64mc.Proof.Bus.BusBalW.Head.Gk

  From the depth's check (instruction 52) of `verify_bus_balance` to the batched GKR's return (instruction 100), with
  values: `BusBalT.gk_ok`'s steps over the callees' functional contracts (`GkCalls`), from `AFB` to `GF` or to
  `grind_check`'s error with the mirror failing (`XInvF 122`).

  ## Main results

  * `gk_okG`
-/

import Rv64mc.Proof.Bus.BusBalW.Head.GkV
import Rv64mc.Proof.Bus.BusBalW.Head.KP

namespace Rv64mc.Proof.Bus.BusBalW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (BaseM Ctx AInv GInv GbPre GcPre TrPost SlPre SaPost GkPre GkPost FSlot FR BL3 slot_al
  bs_slot bl3_keep next_slot)
open Rv64mc.Proof.Transcript.TranscriptReprT (OwnedT)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- A word below `2^32` survives the code's truncation to `u32`. -/
theorem shr32 {x : Word} (h : x.toNat < 2 ^ 32) : x <<< 32 >>> 32 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- **The grind's bit count** as the code passes it to `grind_check`. -/
theorem bits_eq {l : Model.LayoutRust} (hd : (pl l).depth < 64) :
    BitVec.ofNat 64 (Model.busGrindingBitsRust (BitVec.ofNat 64 (pl l).depth).toNat) <<< 32 >>> 32 =
      BitVec.ofNat 64 (Model.busGrindingBitsRust (pl l).depth) ∧
    (BitVec.ofNat 64 (Model.busGrindingBitsRust (pl l).depth)).toNat = Model.busGrindingBitsRust (pl l).depth := by
  have hb := bgb_le (pl l).depth
  have e : (BitVec.ofNat 64 (pl l).depth).toNat = (pl l).depth := by rw [BitVec.toNat_ofNat]; omega
  have e2 : (BitVec.ofNat 64 (Model.busGrindingBitsRust (pl l).depth)).toNat = Model.busGrindingBitsRust (pl l).depth :=
    by rw [BitVec.toNat_ofNat]; omega
  rw [e]
  exact ⟨shr32 (by omega), e2⟩

theorem saS_run' (t : Model.TState) : (Model.TM.samples 16).run t = some ((saS t).1, (saS t).2) := by
  rw [saS_run, Prod.mk.eta]

theorem smS_proof (t : Model.TState) : (smS t).proof = t.proof := rfl

/-- `HB` across a call with `BaseM` on both sides and `HKeep`. -/
theorem hb_call {env : Env} {ret top : Word} {regs : Reg → Word} {m X Y : MachineState} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hX : BaseM env ret top regs m X) (hY : BaseM env ret top regs m Y)
    (hK : Rv64mc.Proof.Bus.GkrT.HKeep env m X Y) (hn : (env.next X).toNat ≤ (env.next Y).toNat) : HB env X Y :=
  ⟨hn, hk_of hC hlim hX hY hK⟩

/-- `HB` across a store into the frame at `top + c`. -/
theorem HB.slot {env : Env} {top : Word} {M X : MachineState} (h : HB env M X)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) {c v : Word} (hc1 : 18446744073709550464 ≤ c.toNat)
    (hnX : (env.next X).toNat ≤ env.heapEnd.toNat) : HB env M (X.setMem (top + c) v) := by
  have hl := env.layout
  have hcl := c.isLt
  have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
  exact h.set (by omega) (BusBalT.next_slot hlim hc1)

-- The linter times out reducing the executor's state types; the proof does not depend on it.
set_option linter.constructorNameAsVariable false in
set_option rv_sym.heap true in
/-- **From the depth's check to the GKR's return, with values**: `GF`, or `grind_check`'s error with the mirror
    failing. -/
theorem gk_okG (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needG needS needM needK : Nat} (hnB : 1152 + needB ≤ need)
    (hnG : 1152 + needG ≤ need) (hnS : 1152 + needS ≤ need) (hnM : 1152 + needM ≤ need)
    (hnK : 1152 + needK ≤ need)
    (hgb : BusGrindingBitsT.specT env p L.busGrindingBits.idx needB)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needG)
    (hgcP : GrindCheck.spec env p L.grindCheck.idx needG)
    (hsa : Transcript.SamplesT.specT env p L.samples.idx needS) (hsaP : Samples.spec env p L.samples.idx needS)
    (hsm : Transcript.SampleT.specT env p L.sample.idx needM) (hsmP : Sample.spec env p L.sample.idx needM)
    (hgk : GkrL env p L.verifyGkrGrandProducts.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hcm : Common env a p i need Q ret top rest regs m)
    (hnext : ∀ R M, GF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, AFB env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hstop, hstk, h16, hW, hC, hA, hx2, -, herr⟩ := hcm
  rintro R M ⟨⟨⟨h2, h8, h22, h23, h19, h18, h24, h26, h27, h20, h21, h25, h10, hB, hL3⟩, hTr, hdx, hG⟩, hB3, hdw⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hq : ProofSafe env m top (regs .x12) := by have := hA.1.2.1; rwa [hx2] at this
  have hgb' := gbG (ret := ret) hgb hC.tO hlim
  have hgc' := gcG (ret := ret) hgc hgcP hC hq hlim a.t
  have hsa' := saG (ret := ret) hsa hsaP hC hq hlim hW.top_le (gcS a.l a.t)
  have hsm' := smpG (ret := ret) hsm hsmP hC hq hlim (saS (gcS a.l a.t)).2
  have hgk' := gkG (ret := ret) hgk hC hq hlim hW.top_le (smS (saS (gcS a.l a.t)).2)
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 ∧ R .x10 = BitVec.ofNat 64 (pl a.l).depth := ⟨h2, h8, h22, h23, hdx⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB hL3)
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h19 (And.intro h18 (And.intro h24 (And.intro h26 (And.intro h27
    (And.intro h20 (And.intro h21 h25)))))))
  have hV := PLift.up (And.intro hTr (And.intro hG (And.intro hB3 (And.intro hdw (And.intro hA hq)))))
  have hdl : (pl a.l).depth < 64 := (depth_lt hdx).1 h10
  clear hB h2 h8 h22 h23 hC hL3 h19 h18 h24 h26 h27 h20 h21 h25 hTr hG hB3 hdw hA hq hdx
  rv_introT hR
  rv_symT hp stop [122, 200] with [hL, hlim, h10, hdl] using [hgb', hgc', hsa', hsm', hgk']
  · unfold GbPre
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, reduceCtorEq, ite_false]
    exact ⟨trivial, by rw [BitVec.toNat_ofNat]; omega, hX.down.1⟩
  · unfold GbPostG TrPost at hret1_16
    simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hret1_16
    obtain ⟨⟨hB1, -, -⟩, e10, hK1⟩ := hret1_16
    unfold GcPreG GcPre
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
    rw [e10, (bits_eq hdl).1, (bits_eq hdl).2]
    exact ⟨⟨trivial, trivial, hB1⟩, tr_step hV.down.2.2.2.2.1 hx2 hCX.down (by omega) hX.down.1 hV.down.1.1 hK1,
      by have := bgb_le (pl a.l).depth; omega⟩
  · unfold GbPostG at hret1_16
    simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hret1_16
    have e11 := hret1_16.2.1
    unfold GcPostG TrPost at hret2_16
    simp only [updReg, Tactic.rf_get_x11, reduceCtorEq, ite_false] at hret2_16
    rw [e11, (bits_eq hdl).1, (bits_eq hdl).2] at hret2_16
    obtain ⟨⟨hB2, -, -⟩, hM2⟩ := hret2_16
    unfold SaPreG SlPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
    refine ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial, hB2⟩, ?_⟩
    rcases hg : (Model.TM.grindCheck (Model.busGrindingBitsRust (pl a.l).depth)).run a.t with _ | ⟨⟨⟩, t1⟩ <;>
      rw [hg] at hM2
    · exact absurd hc hM2
    · rw [gcS_some hg]; exact hM2.2
  · unfold SaPostG at hret3_16
    simp only [updReg, Tactic.rf_get_x12, reduceCtorEq, ite_false] at hret3_16
    obtain ⟨hP3, hM3⟩ := hret3_16
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hM3
    unfold SaPost at hP3
    unfold SmpPreG GcPre
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, reduceCtorEq, ite_false]
    exact ⟨⟨trivial, trivial, hP3.1⟩, (hM3 _ _ (saS_run' _)).2⟩
  · unfold SmpPostG TrPost at hret4_16
    obtain ⟨⟨hB4, -, -⟩, -, -, hT4⟩ := hret4_16
    have hn4 := hB4.1.1.2.1
    unfold GkPreG GkPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x12, reduceCtorEq, ite_false]
    exact ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial,
      bs_slot hCX.down.tO hlim (by decide) (by decide) (bs_slot hCX.down.tO hlim (by decide) (by decide) hB4)⟩,
      tr_step hV.down.2.2.2.2.1 hx2 hCX.down (by omega) hB4 hT4 (trK_slot (trK_slot TrK.refl hlim (by decide) hn4)
        hlim (by decide) (by rw [BusBalT.next_slot hlim (by decide)]; exact hn4))⟩
  · unfold GbPostG at hret1_16
    simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hret1_16
    obtain ⟨hP1, e11, -⟩ := hret1_16
    unfold GcPostG at hret2_16
    simp only [updReg, Tactic.rf_get_x11, reduceCtorEq, ite_false] at hret2_16
    rw [e11, (bits_eq hdl).1, (bits_eq hdl).2] at hret2_16
    obtain ⟨hP2, hM2⟩ := hret2_16
    rcases hg : (Model.TM.grindCheck (Model.busGrindingBitsRust (pl a.l).depth)).run a.t with _ | ⟨⟨⟩, t1⟩ <;>
      rw [hg] at hM2
    · exact absurd hc hM2
    rw [gcS_some hg] at hret3_16 hret4_16 hret5_16
    unfold SaPostG at hret3_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, reduceCtorEq, ite_false] at hret3_16
    obtain ⟨hP3, hM3⟩ := hret3_16
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hM3
    obtain ⟨hW3', -⟩ := hM3 _ _ (saS_run' t1)
    unfold SmpPostG at hret4_16
    obtain ⟨hP4, q10, q11, -⟩ := hret4_16
    unfold GkPostG Spec.Bus.VerifyGkr.Post LivePt at hret5_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq, ite_false] at hret5_16
    obtain ⟨hP5, hV5, hL5⟩ := hret5_16
    unfold TrPost at hP1 hP2 hP4
    unfold SaPost at hP3
    unfold GkPost at hP5
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, reduceCtorEq, ite_false] at hP3 hP5
    obtain ⟨hB1, hF1, hH1⟩ := hP1
    obtain ⟨hB2, hF2, hH2⟩ := hP2
    obtain ⟨hB3, hF3, hH3, hW3, hl3⟩ := hP3
    obtain ⟨hB4, hF4, hH4⟩ := hP4
    obtain ⟨hB5, hF5, hH5, hR5⟩ := hP5
    have hC := hCX.down
    have hn4 := hB4.1.1.2.1
    have ns : env.next ((MachineState.setMem m4 (top + 18446744073709550720#64) (r4 .x10)).setMem
        (top + 18446744073709550712#64) (r4 .x11)) = env.next m4 := by nxf
    have n5 := hret5_14.1
    rw [ns] at n5
    have hB4' : BaseM env ret top regs m ((MachineState.setMem m4 (top + 18446744073709550720#64) (r4 .x10)).setMem
        (top + 18446744073709550712#64) (r4 .x11)) :=
      bs_slot hC.tO hlim (by decide) (by decide) (bs_slot hC.tO hlim (by decide) (by decide) hB4)
    have hb4 : HB env m4 ((MachineState.setMem m4 (top + 18446744073709550720#64) (r4 .x10)).setMem
        (top + 18446744073709550712#64) (r4 .x11)) :=
      (HB.refl.slot hlim (by decide) hn4).slot hlim (by decide) (by rw [BusBalT.next_slot hlim (by decide)]; exact hn4)
    have hb35 : HB env m3 m5 := ((hb_call hC (by omega) hB3 hB4 hH4 hret4_14.1).trans hb4).trans
      (hb_call hC (by omega) hB4' hB5 hH5 (by rw [ns]; exact n5))
    have hbM5 : HB env M m5 := (((hb_call hC (by omega) hX.down.1 hB1 hH1 hret1_14.1).trans
      (hb_call hC (by omega) hB1 hB2 hH2 hret2_14.1)).trans (hb_call hC (by omega) hB2 hB3 hH3 hret3_14.1)).trans hb35
    obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ := hY.down
    have frA : FR (top.toNat - 1152 + 288) (top.toNat - 1152 + 448) M m4 :=
      ((((FR.refl.fk hF1 (by omega) (by omega) (.inr (Nat.zero_le _))).fk hF2 (by omega) (by omega)
        (.inr (Nat.zero_le _))).fk hF3 (by omega) (by omega) (.inl (by tn))).fk hF4 (by omega) (by omega)
        (.inr (Nat.zero_le _)))
    have fr5 : FR (top.toNat - 1152 + 288) (top.toNat - 1152 + 448) M m5 :=
      ((frA.set (by tn)).set (by tn)).fk hF5 (by omega) (by omega) (.inl (by tn))
    have k3 : FR (top.toNat - 1152 + 456) (top.toNat - 1152 + 480) m3 m5 :=
      ((((FR.refl.fk hF4 (by omega) (by omega) (.inr (Nat.zero_le _))).set (by tn)).set (by tn)).fk hF5 (by omega)
        (by omega) (.inl (by tn)))
    have hdw4 : m4.getMem (top + 18446744073709550800#64) = BitVec.ofNat 64 (pl a.l).depth := by
      rw [frA _ (by tn) (by tn)]; exact hV.down.2.2.2.1
    have hdn : (BitVec.ofNat 64 (pl a.l).depth).toNat = (pl a.l).depth := by rw [BitVec.toNat_ofNat]; omega
    rw [hdw4, hdn] at hV5 hL5
    have eW : (top + 18446744073709550920#64).toNat = top.toNat - 696 := by tn
    refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, y7, y8, rfl, hB5, ?_,
      k3.vecT hW3 hb35.1 (by tn) (by tn), ?_, hR5⟩, b3_keep hV.down.2.2.1 (by omega) fr5 hbM5.1 hbM5.2,
      (saS t1).1, (saS t1).2.sponge.sample.1, smS (saS t1).2, hV.down.2.1.trans (g_r3 hg),
      (ve_of_fresh hW3').keep (by omega) (fun x h1 h2 => k3 x (by omega) (by omega)) hb35, ?_, ?_, ?_⟩
    · exact bl3_keep hX.down.2 fr5 hbM5.1 hlim
    · rw [k3.len (Layout.FormReprT.vecT_lt hW3) (by tn) (by tn)]; exact hl3
    · rw [hF5 _ (by tn) (by tn) (.inl (by tn))]
      simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off]
      exact q10
    · rw [hF5 _ (by tn) (by tn) (.inl (by tn))]
      simp only [MachineState.getMem_setMem_eq]
      exact q11
    · rcases hgk : (Model.verifyGkrRust (pl a.l).depth).run (smS (saS t1).2) with _ | ⟨⟨cr, pt, tv⟩, t'⟩ <;>
        rw [hgk] at hV5 hL5 <;> dsimp only at hV5 hL5 ⊢
      · simpa only [Layouts.ResultGkr.tagOffset, Layouts.ResultGkr.Err.tag, BitVec.add_zero] using hV5
      · have e24 : top + 18446744073709551176#64 + 24#64 = top + 18446744073709551200#64 := by
          rw [BitVec.add_assoc]; rfl
        have e40 : top + 18446744073709551176#64 + 40#64 = top + 18446744073709551216#64 := by
          rw [BitVec.add_assoc]; rfl
        rw [e24, e40] at hV5
        refine ⟨ve_of_fresh hV5.1, hV5.2.1, ve_of_fresh hV5.2.2.1, ?_, ⟨hV5.2.2.2, ?_⟩, ?_⟩
        · have h1 := hV5.1
          unfold Spec.Multilinear.FreshVecE at h1
          obtain ⟨ptr, cap, hv, -⟩ := h1
          have hc := hv.cap_eq
          have hl := hv.cap_lt
          rw [Runtime.VecHdrT.vecCap_eq] at hc
          rw [hc]
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this
          omega
        · rw [kp_verifyGkr _ _ _ _ hgk, smS_proof, kp_samples 16 _ _ _ (saS_run' t1), kp_grindCheck _ _ _ _ hg]
        · exact hL5
  · unfold GbPostG at hret1_16
    simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hret1_16
    obtain ⟨hP1, e11, -⟩ := hret1_16
    unfold GcPostG at hret2_16
    simp only [updReg, Tactic.rf_get_x11, reduceCtorEq, ite_false] at hret2_16
    rw [e11, (bits_eq hdl).1, (bits_eq hdl).2] at hret2_16
    obtain ⟨hP2, hM2⟩ := hret2_16
    unfold TrPost at hP2
    refine herr 122 (by unfold ErrPc; decide) _ _ ⟨⟨rfl, rfl, hP2.1, fun _ => rfl, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ?_⟩
    rcases hg : (Model.TM.grindCheck (Model.busGrindingBitsRust (pl a.l).depth)).run a.t with _ | ⟨⟨⟩, t1⟩ <;>
      rw [hg] at hM2
    · exact hV.down.2.1.trans (g_gc_none hg)
    · exact absurd hM2.1 hc

end Rv64mc.Proof.Bus.BusBalW.Head

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Head.gk_okG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Head.gk_okG
