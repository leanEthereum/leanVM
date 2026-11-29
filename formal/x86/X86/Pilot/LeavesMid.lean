module

public import X86.Pilot.LeavesHeadI
import all X86.Pilot.LeavesWalks

/-!
# `leaf::Formula::leaves`: a column after `partial`, an index term's weight and factors

Back from `partial` on a column, `mul_base_unreduced` (`cqStep`); back from `g_pow`, the weight's halves times
`g_pow(z)` and `try_map`'s reduction (`i2Step`, to `I3`); then `G_POWERS` and `mul_base_unreduced` (`i3Step`).
-/

namespace X86.Pilot.LeavesMid

open X86.Sym X86.Code.F.Leaves X86.Pilot.LeavesWalks X86.Pilot.LeavesModel X86.Pilot.LeavesInv
  X86.Pilot.LeavesGeo X86.Pilot.LeavesCalls X86.Pilot.LeavesLoop X86.Pilot.LeavesTail X86.Pilot.LeavesVec
  X86.Pilot.LeavesHeadKit X86.Pilot.LeavesHeadF
open X86.Pilot.XmulXAt (mulF64 pS prod_lane0 prod_lane1)

@[expose] public section

theorem wCQ_ok : (wCQ.S0.reg .rsp == some (.ptr 0 120) && wCQ.S0.reg .rdi == some (.reg .r12) &&
    wCQ.S0.reg .rsi == some (.ptr 0 544) && wCQ.S0.reg .rbx == some (.ptr 0 192) &&
    wCQ.S0.reg .r14 == some (.reg .r15) && keeps wCQ.S0 [.r13, .rbp] &&
    wCQ.S0.vreg .mm0 == some (ld4 0 256) && wCQ.S0.vreg .mm1 == some (ld4 0 288) &&
    splatS wCQ.S0 (.reg .r14) (.reg .rbx) && writesWithin wCQ.S0 [(0, 120, 128), (0, 544, 672)] &&
    wCQ.S0.regions == [1024]) = true := by decide +kernel

/-- A clmul's half through the low 128 bits. -/
def pW (a b : Sym) (j : Nat) : Sym := .vlane (.un .low .W128 (pS a b)) j

theorem wI2_ok : (wI2.S0.reg .rsp == some (.ptr 0 120) && wI2.S0.reg .rdi == some (.ptr 0 256) &&
    wI2.S0.reg .rsi == some (.ptr 0 544) && wI2.S0.reg .rbx == some (.ptr 0 192) &&
    wI2.S0.reg .r12 == some (.ptr 0 256) && keeps wI2.S0 [.r13, .rbp] &&
    loadSym wI2.S0.mem 0 544 8 == pW (.reg .r14) (.reg .rax) 0 && loadSym wI2.S0.mem 0 552 8 == pW (.reg .r14)
        (.reg .rax) 1 &&
    loadSym wI2.S0.mem 0 560 8 == pW (.reg .r15) (.reg .rax) 0 && loadSym wI2.S0.mem 0 568 8 == pW (.reg .r15)
        (.reg .rax) 1 &&
    writesWithin wI2.S0 [(0, 120, 128), (0, 192, 208), (0, 240, 288), (0, 528, 576)] &&
    wI2.S0.regions == [1024]) = true := by decide +kernel

theorem wI3_ok : (wI3.S0.reg .rsp == some (.ptr 0 120) && wI3.S0.reg .rdi == some (.reg .r12) &&
    wI3.S0.reg .rsi == some (.ptr 0 544) && wI3.S0.reg .r14 == some (.load 0 168 8) &&
    keeps wI3.S0 [.r13, .rbx, .rbp] &&
    wI3.S0.vreg .mm0 == some (.lanes4 (.lit 1) (.lit 2) (.lit 4) (.lit 8)) &&
    wI3.S0.vreg .mm1 == some (.lanes4 (.lit 16) (.lit 32) (.lit 64) (.lit 128)) &&
    splatS wI3.S0 (.load 0 256 8) (.load 0 264 8) && writesWithin wI3.S0 [(0, 120, 128), (0, 544, 672)] &&
    wI3.S0.regions == [1024, 4, 4]) = true := by decide +kernel

theorem pW_eval [Labels] (E : Env) (a b : Sym) {j : Nat} (hj : j < 2) :
    (pW a b j).eval E = (BitVec.clmul (a.eval E) (b.eval E)).extractLsb' (64 * j) 64 := by
  have h : (pW a b j).eval E = (Sym.vlane (pS a b) j).eval E := by
    simp only [pW, Sym.eval, VSym.eval, VUn.apply]
    rw [lane_vext, lane_vlow _ _ _ (by simp [AvxWidth.bits]; omega)]
  rw [h]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · exact prod_lane0 E a b
  · exact prod_lane1 E a b

/-- The loop flag `movb $1, %cl` sets, tested by `testb $1, %sil` after `movl %ecx, %esi`. -/
def flagC : SBool :=
  .not (.cmp .eq .W8 (.bin .and .W8 (.un .trunc .W32 (.bin .merge .W8 (.reg .rcx) (.lit 1))) (.lit 1)) (.lit 0))

theorem flag_set [Labels] (E : Env) : flagC.eval E = true := by
  show (!(low .W8 (BinOp.apply .and .W8 (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 (E.regs .rcx)
    (BitVec.ofNat 64 1))) (BitVec.ofNat 64 1)) == low .W8 (BitVec.ofNat 64 0))) = true
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]
  intro h
  have := congrArg (fun v => v.getLsbD 0) h
  simp [BinOp.apply, UnOp.apply, low, ext, BitVec.replaceLow, Width.bits] at this
  rw [BitVec.getElem_append] at this
  simp at this

theorem knownP3 : knownOk 1 p3Bytes [⟨1, 0, 4, .lit 0x80402010⟩] = true := by decide +kernel
theorem knownP4 : knownOk 2 p4Bytes [⟨2, 0, 4, .lit 0x08040201⟩] = true := by decide +kernel

theorem gpow_lits : ∀ e < 8, ([Sym.lit 1, .lit 2, .lit 4, .lit 8, .lit 16, .lit 32, .lit 64, .lit 128].getD e
    (.lit 0)) =
    .lit (2 ^ e) := by decide

variable [Host]

/-- **A column after `partial`**: `mul_base_unreduced` of its words. -/
theorem cqStep {k : Nat} (hp : Placed code k) (hmbu : Spec (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.PostS)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hQ : CQ k m t st) :
    Eventually (step1 Host.exe) (AM k m t) st := by
  have hC := hQ.ctx
  have hB := hC.base
  obtain ⟨hmF, hnF⟩ := mapFB hpre hB.cf.kept
  let E := Env.ofMachine st.data [(FB m, 1024)] (fun _ => 0) (Host.addrOf (k + 235)).toBitVec
  have hwf : E.WF := envF hpre hB _
  have h0 : Match E (init [1024] [(.rsp, .ptr 0 128)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hQ.rsp.trans (eval_ptr rfl 128).symm, trivial⟩ trivial trivial trivial
  have hm : Match E SQ st.data := h0.withAlign (alignF hpre rfl)
  ok_split wCQ_ok with c_sp c_di c_si c_bx c_14 c_kp c_m0 c_m1 c_bc c_ww c_rg
  refine walk_then hp wCQ hwf (by walk_ret) hQ.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  refine mbuCall hmbu hpre hpc1 ⟨⟨hC.zr, hC.tl, (keeps_reg hm1 c_kp (by simp)).trans hC.r13,
    spill_keep hpre hC.spill (X86.Match.sameOutside_lim hm1 hwf c_ww (r := 0) rfl hnF (by decide))
      fun p hp => lim_below hpre (by decide) (by decide) hp,
    base_walk hpre hB hm1 hwf rfl c_ww (by decide) (by rw [wordsAvoid_cws]; decide) (keeps_reg hm1 c_kp (by simp))⟩,
    (hm1.regs .rsp _ c_sp).trans (eval_ptr rfl 120), (hm1.regs .rdi _ c_di).trans hQ.r12,
    (hm1.regs .rsi _ c_si).trans (eval_ptr rfl 544), (hm1.regs .rbx _ c_bx).trans (eval_ptr rfl 192),
    (hm1.regs .r14 _ c_14).trans hQ.r15,
    bc_of hm1 hwf rfl (by rw [c_rg]; rfl) c_bc
        (by show st.data.regs.get64 .r14 = _; rw [hQ.r14]; unfold wT; simp [hQ.kind])
      (by show st.data.regs.get64 .rbx = _; rw [hQ.rbx]; unfold wT; simp [hQ.kind]), fun e he => ?_⟩
  rw [fac_of (hm1.vregs _ _ c_m0) (hm1.vregs _ _ c_m1) he, ld4_getD 0 256 he, loadF rfl hmF (by omega), hQ.ld8 e he]
  unfold kT
  simp [hQ.kind]

/-- **Back from `g_pow`**: the weight times `g_pow(z)`, reduced by `try_map`. -/
theorem i2Step {k : Nat} (hp : Placed code k) (htm : Spec (Labels.label tmapL) ReduceMap.Pre ReduceMap.Post)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hI : I2 k m t st) :
    Eventually (step1 Host.exe) (I3 k m t) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hC := hI.ctx
  have hB := hC.base
  have hk := hB.cf.kept
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  let E := Env.ofMachine st.data [(FB m, 1024)] (fun _ => 0) (Host.addrOf (k + 148)).toBitVec
  have hwf : E.WF := envF hpre hB _
  have h0 : Match E (init [1024] [(.rsp, .ptr 0 128), (.rbx, .ptr 0 192)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hI.rsp.trans (eval_ptr rfl 128).symm, hI.rbx.trans (eval_ptr rfl 192).symm,
      trivial⟩ trivial trivial trivial
  have hm : Match E SI2 st.data := h0.withAlign (alignF hpre rfl)
  ok_split wI2_ok with i_sp i_di i_si i_bx i_12 i_kp i0 i1 i2 i3 i_ww i_rg
  refine walk_then hp wI2 hwf (by simp only [AllOf, Stop.RetOk, and_true, and_self]; rfl)
    hI.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, fun st1 ⟨_, hc, _⟩ =>
      absurd (show flagC.eval E = false from hc.1) (by rw [flag_set]; simp), trivial⟩
  have hB1 : Base m st1 := base_walk hpre hB hm1 hwf rfl i_ww (by decide) (by rw [wordsAvoid_cws]; decide)
    (keeps_reg hm1 i_kp (by simp))
  have hsp1 : rspOf st1.data = FB m + BitVec.ofNat 64 120 := (hm1.regs .rsp _ i_sp).trans (eval_ptr rfl 120)
  have hdi : st1.data.regs.get64 .rdi = FB m + BitVec.ofNat 64 256 := (hm1.regs .rdi _ i_di).trans (eval_ptr rfl 256)
  have hsi : st1.data.regs.get64 .rsi = FB m + BitVec.ofNat 64 544 := (hm1.regs .rsi _ i_si).trans (eval_ptr rfl 544)
  have hk1 := hB1.cf.kept
  have eO := fb_add hpre (o := 256) (by decide)
  have eI := fb_add hpre (o := 544) (by decide)
  have eZ := fb_add hpre (o := 104) (by decide)
  have hz : ReduceMap.zOf st1.data = FB m + BitVec.ofNat 64 104 := by
    unfold ReduceMap.zOf
    rw [hsp1, show (120 : Nat) = 104 + 16 from rfl, ← fb_off, BitVec.add_sub_cancel]
  have hP : ReduceMap.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try simp only [ReduceMap.outOf, ReduceMap.inOf, hdi, hsi, hz])
    · exact (mapF hpre hk1 (by decide)).1
    · exact (mapF hpre hk1 (by decide)).2
    · exact (mapF hpre hk1 (by decide)).1
    · exact (mapF hpre hk1 (by decide)).2
    · rw [hsp1, fb_add hpre (by decide)]; omega
    · exact (mapF hpre hk1 (by decide)).1
    · exact (mapF hpre hk1 (by decide)).2
    · unfold Apart; rw [eO, eI]; omega
    · unfold Apart; rw [eO, eZ]; omega
    · unfold Apart; rw [eI, eZ]; omega
  have hw : ∀ o, o + 8 ≤ 1024 → word st1.data.dmem (FB m + BitVec.ofNat 64 o) = (loadSym wI2.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 1024) (by rw [i_rg]; rfl) rfl ho
  refine call_leaf hpc1 htm hP fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hout, hfr, hsv⟩ := hQ
  simp only [ReduceMap.outOf, ReduceMap.inOf, hdi, hsi, hz] at hout hfr
  have hX : ∀ p, (InRange (FB m + BitVec.ofNat 64 256) 16 p ∨ InRange (FB m + BitVec.ofNat 64 104) 16 p) →
      InRange (FB m) 1024 p := fun p hp => hp.elim (inF_fb hpre (by decide)) (inF_fb hpre (by decide))
  have hmx : ∀ c < 2, (BitVec.clmul (tw m t (24 + 8 * c)) (gz m)).extractLsb' 0 64 = word st1.data.dmem
      (FB m + BitVec.ofNat 64 (544 + 16 * c)) ∧ (BitVec.clmul (tw m t (24 + 8 * c)) (gz m)).extractLsb' 64 64 =
      word st1.data.dmem (FB m + BitVec.ofNat 64 (544 + (16 * c + 8))) := by
    intro c hc
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · rw [hw _ (by decide), hw _ (by decide), i0, i1, pW_eval _ _ _ (by decide), pW_eval _ _ _ (by decide)]
      exact ⟨by rw [show (Sym.reg .r14).eval E = _ from hI.r14, show (Sym.reg .rax).eval E = _ from hI.rax],
        by rw [show (Sym.reg .r14).eval E = _ from hI.r14, show (Sym.reg .rax).eval E = _ from hI.rax]⟩
    · rw [hw _ (by decide), hw _ (by decide), i2, i3, pW_eval _ _ _ (by decide), pW_eval _ _ _ (by decide)]
      exact ⟨by rw [show (Sym.reg .r15).eval E = _ from hI.r15, show (Sym.reg .rax).eval E = _ from hI.rax],
        by rw [show (Sym.reg .r15).eval E = _ from hI.r15, show (Sym.reg .rax).eval E = _ from hI.rax]⟩
  refine ⟨hpc2, ⟨hC.zr, hC.tl, (hsv.1 .r13 rfl).trans ((keeps_reg hm1 i_kp (by simp)).trans hC.r13),
    spill_keep hpre (spill_keep hpre hC.spill (X86.Match.sameOutside_lim hm1 hwf i_ww (r := 0) rfl hnF (by decide))
      fun p hp => lim_below hpre (by decide) (by decide) hp) hfr fun p hp => by
        have := fb_in hpre (hX p hp)
        rcases hp with h | h <;> (have := inF hpre (by decide) h; omega),
    base_call hpre hB1 hsv hfr hX fun q hq j hj hx => hx.elim
      (cws_off hpre (by rw [wordsOff_cws]; decide) (by decide) q hq j hj)
      (cws_off hpre (by rw [wordsOff_cws]; decide) (by decide) q hq j hj)⟩,
    hI.kind, rsp_back hsp1 hsp2, (hsv.1 .rbx rfl).trans ((hm1.regs .rbx _ i_bx).trans (eval_ptr rfl 192)),
    (hsv.1 .r12 rfl).trans ((hm1.regs .r12 _ i_12).trans (eval_ptr rfl 256)), fun c hc => ?_⟩
  have h := hout c hc
  rw [fb_off] at h
  unfold fwd
  rw [h, show 16 * c + 8 = 16 * c + 8 from rfl, fb_off, fb_off, ← (hmx c hc).1, ← (hmx c hc).2]
  unfold wT mulF64
  simp [hI.kind]

/-- **Back from `try_map`**: `G_POWERS` and `mul_base_unreduced`. -/
theorem i3Step {k : Nat} (hp : Placed code k) (hmbu : Spec (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.PostS)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hI : I3 k m t st) :
    Eventually (step1 Host.exe) (AM k m t) st := by
  have hC := hI.ctx
  have hB := hC.base
  have hk := hB.cf.kept
  have hS := sep hpre
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have hp3 : BytesAt st.data.dmem p3T p3Bytes := hpre.p3At.of_sameOutside hB.fr fun i hi hx => by
    have t3 := hS.tP3
    have n3 := hpre.p3Nw
    have hi' : i < 4 := hi
    unfold Apart at t3
    unfold NoWrap at n3
    rw [inRange_iff (by have := (geo hpre).2.2.2.2.2; have := (geo hpre).2.1; omega), toNat_add_ofNat _ _
        (by omega)] at hx
    omega
  have hp4 : BytesAt st.data.dmem p4T p4Bytes := hpre.p4At.of_sameOutside hB.fr fun i hi hx => by
    have t4 := hS.tP4
    have n4 := hpre.p4Nw
    have hi' : i < 4 := hi
    unfold Apart at t4
    unfold NoWrap at n4
    rw [inRange_iff (by have := (geo hpre).2.2.2.2.2; have := (geo hpre).2.1; omega), toNat_add_ofNat _ _
        (by omega)] at hx
    omega
  have a3 := fbApart hpre hS.tP3.symm
  have a4 := fbApart hpre hS.tP4.symm
  let E := Env.ofMachine st.data [(FB m, 1024), (p3T, 4), (p4T, 4)] (fun _ => 0) (Host.addrOf (k + 235)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨Mapped.of_bytesAt hp3, hpre.p3Nw⟩, ⟨Mapped.of_bytesAt hp4, hpre.p4Nw⟩,
    trivial⟩ (by simp [E, a3, a4, hS.p34])
  have h0 : Match E (init [1024, 4, 4] [(.rsp, .ptr 0 128)] [(p3L, 1), (p4L, 2)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hI.rsp.trans (eval_ptr rfl 128).symm, trivial⟩
      ⟨Env.base_eq rfl, Env.base_eq rfl, trivial⟩ trivial trivial
  have hb3 : BytesAt E.mem0 (E.base 1) p3Bytes := by rw [Env.base_eq (b := p3T) (n := 4) rfl]; exact hp3
  have hb4 : BytesAt E.mem0 (E.base 2) p4Bytes := by rw [Env.base_eq (b := p4T) (n := 4) rfl]; exact hp4
  have hm : Match E SI3 st.data := ((h0.withAlign
      (alignF hpre rfl)).withKnownTable hb3 knownP3).withKnownTable hb4 knownP4
  ok_split wI3_ok with j_sp j_di j_si j_14 j_kp j_m0 j_m1 j_bc j_ww j_rg
  refine walk_then hp wI3 hwf (by walk_ret) hI.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hl0 : ∀ o, o + 8 ≤ 1024 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => loadF rfl hmF ho
  refine mbuCall hmbu hpre hpc1 ⟨⟨hC.zr, hC.tl, (keeps_reg hm1 j_kp (by simp)).trans hC.r13,
    spill_keep hpre hC.spill (X86.Match.sameOutside_lim hm1 hwf j_ww (r := 0) rfl hnF (by decide))
      fun p hp => lim_below hpre (by decide) (by decide) hp,
    base_walk hpre hB hm1 hwf rfl j_ww (by decide) (by rw [wordsAvoid_cws]; decide) (keeps_reg hm1 j_kp (by simp))⟩,
    (hm1.regs .rsp _ j_sp).trans (eval_ptr rfl 120), (hm1.regs .rdi _ j_di).trans hI.r12,
    (hm1.regs .rsi _ j_si).trans (eval_ptr rfl 544), (keeps_reg hm1 j_kp (by simp)).trans hI.rbx,
    (hm1.regs .r14 _ j_14).trans ((hl0 168 (by decide)).trans ((cst_at hB (by simp [cws])).trans (toN _))),
    bc_of hm1 hwf rfl (by rw [j_rg]; rfl) j_bc ((hl0 256 (by decide)).trans (hI.wt 0 (by decide)))
      ((hl0 264 (by decide)).trans (hI.wt 1 (by decide))), fun e he => ?_⟩
  rw [fac_of (hm1.vregs _ _ j_m0) (hm1.vregs _ _ j_m1) he, gpow_lits e he]
  unfold kT
  simp only [hI.kind, Nat.reduceEqDiff, ↓reduceIte]
  rfl

end

end X86.Pilot.LeavesMid
