module

public import X86.Cfg.SpecWLeavesB

/-!
# `leaf::leaves`, every step's writes confined: the loop, the middle steps, the products

The pilot's `cqStep`, `i2Step` (`try_map` into the frame), `i3Step`, `a2Step`, `bStep`, `p1Step`, `p2Step`
over `wstep (Wt m)`.
-/

namespace X86.Pilot.LeavesMid

open X86.Sym X86.Code.F.Leaves_4f5325c5 X86.Pilot.LeavesWalks X86.Pilot.LeavesModel X86.Pilot.LeavesInv
  X86.Pilot.LeavesGeo X86.Pilot.LeavesCalls X86.Pilot.LeavesLoop X86.Pilot.LeavesTail X86.Pilot.LeavesVec
  X86.Pilot.LeavesHeadKit X86.Pilot.LeavesHeadF
open X86.Pilot.XmulXAt (mulF64 pS prod_lane0 prod_lane1)

@[expose] public section

section
variable [XHostV]

/-- **A column after `partial`**: `mul_base_unreduced` of its words. -/
theorem cqStepW {k : Nat} (hp : Placed code k)
  (hmbu : SpecW (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hQ : CQ k m t st) :
    Eventually (wstep (Wt m)) (AM k m t) st := by
  have hC := hQ.ctx
  have hB := hC.base
  obtain ⟨hmF, hnF⟩ := mapFB hpre hB.cf.kept
  let E := Env.ofMachine st.data [(FB m, 1024)] (fun _ => 0) (Host.addrOf (k + 235)).toBitVec
  have hwf : E.WF := envF hpre hB _
  have h0 : Match E (init [1024] [(.rsp, .ptr 0 128)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hQ.rsp.trans (eval_ptr rfl 128).symm, trivial⟩ trivial trivial trivial
  have hm : Match E SQ st.data := h0.withAlign (alignF hpre rfl)
  ok_split wCQ_ok with c_sp c_di c_si c_bx c_14 c_kp c_m0 c_m1 c_bc c_ww c_rg
  refine walk_thenW hp wCQ hwf (by walk_ret)
    (allWithin_box wCQ wCQ_w (r := 0) (lo := 0) (hi := 1024) rfl (by decide) (covF hpre)) hQ.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  refine mbuCallW hmbu hpre hpc1 ⟨⟨hC.zr, hC.tl, (keeps_reg hm1 c_kp (by simp)).trans hC.r13,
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
theorem i2StepW {k : Nat} (hp : Placed code k)
  (htm : SpecW (Labels.label tmapL) ReduceMap.Pre ReduceMap.Wt ReduceMap.Post)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hI : I2 k m t st) :
    Eventually (wstep (Wt m)) (I3 k m t) st := by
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
  refine walk_thenW hp wI2 hwf (by simp only [AllOf, Stop.RetOk, and_true, and_self]; rfl)
    (allWithin_box wI2 wI2_w (r := 0) (lo := 0) (hi := 1024) rfl (by decide) (covF hpre))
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
  refine call_leafW hpc1 htm hP (fun p h => h.elim
      (fun h => fbW hpre (o := 256) (n := 16) (by decide) hdi p h)
      (fun h => fbW hpre (o := 104) (n := 16) (by decide) hz p h)) fun st2 hpc2 hsp2 hQ => .done _ ?_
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
theorem i3StepW {k : Nat} (hp : Placed code k)
  (hmbu : SpecW (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hI : I3 k m t st) :
    Eventually (wstep (Wt m)) (AM k m t) st := by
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
  refine walk_thenW hp wI3 hwf (by walk_ret)
    (allWithin_box wI3 wI3_w (r := 0) (lo := 0) (hi := 1024) rfl (by decide) (covF hpre)) hI.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hl0 : ∀ o, o + 8 ≤ 1024 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => loadF rfl hmF ho
  refine mbuCallW hmbu hpre hpc1 ⟨⟨hC.zr, hC.tl, (keeps_reg hm1 j_kp (by simp)).trans hC.r13,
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

end

end X86.Pilot.LeavesMid

namespace X86.Pilot.LeavesProd

open X86.Sym X86.Code.F.Leaves_4f5325c5 X86.Pilot.LeavesWalks X86.Pilot.LeavesModel X86.Pilot.LeavesInv
  X86.Pilot.LeavesGeo X86.Pilot.LeavesCalls X86.Pilot.LeavesLoop X86.Pilot.LeavesTail X86.Pilot.LeavesVec
  X86.Pilot.LeavesHeadKit X86.Pilot.LeavesHeadF X86.Pilot.LeavesHeadQ
open X86.Pilot.XmulXAt (mulF64)

@[expose] public section

section
variable [XHostV]

/-- **A product's checks, `n ≥ 8`**: column `j`'s length, column `i`'s words to YMM3 and YMM6. -/
theorem a2StepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState)
    (hP : P78 k m t st) : Eventually (wstep (Wt m)) (P85 k m t) st := by
  have hC0 := hP.ctx
  have hB := hC0.base
  have hk := hB.cf.kept
  have hT := hpre.terms hC0.zr t hC0.tl
  have hCi := hT.colI (by rw [hP.kind]; decide)
  have hCj := hT.colJ hP.kind
  have hwn : wn m = 8 := Nat.min_eq_right hP.big
  have dMap : Mapped m.dmem (dataA m (tI m t)) 64 := by have h := hCi.dMap; rwa [hwn] at h
  have dNw : NoWrap (dataA m (tI m t)) 64 := by have h := hCi.dNw; rwa [hwn] at h
  have dT : Apart (dataA m (tI m t)) 64 (T m) 1112 := by have h := hCi.dT; rwa [hwn] at h
  have hjd : Apart (hA m (tJ m t)) 16 (dataA m (tI m t)) 64 := by have h := hT.hjdi hP.kind; rwa [hwn] at h
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have a1 := fbApart hpre hCj.hT
  have a2 := fbApart hpre dT
  let E := Env.ofMachine st.data [(FB m, 1024), (hA m (tJ m t), 16), (dataA m (tI m t), 64)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hCj.hMap.of_kept hk, hCj.hNw⟩, ⟨dMap.of_kept hk, dNw⟩, trivial⟩
    (by simp [E, a1, a2, hjd])
  have hl0 : ∀ o, o + 8 ≤ 1024 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => loadF rfl hmF ho
  have hhd : ∀ o, o + 8 ≤ 16 → (Sym.load 1 o 8).eval E = word m.dmem (hA m (tJ m t) + BitVec.ofNat 64 o) :=
    fun o ho => loadIn hpre hB.fr hk (r := 1) rfl hCj.hMap hCj.hNw hCj.hT ho
  have hdd : ∀ o, o + 8 ≤ 64 → (Sym.load 2 o 8).eval E = word m.dmem (dataA m (tI m t) + BitVec.ofNat 64 o) :=
    fun o ho => loadIn hpre hB.fr hk (r := 2) rfl dMap dNw dT ho
  have h144 : (Sym.load 0 144 8).eval E = zW m := (hl0 144 (by decide)).trans (cst_at hB (by simp [cws]))
  have hm : Match E SA2 st.data := by
    have h0 : Match E (init [1024, 16, 64] [(.rsp, .ptr 0 128)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hP.rsp.trans (eval_ptr rfl 128).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlign (alignF hpre rfl)).withAlias ?_).withAlias ?_
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BinOp.apply .shl .W64 (st.data.regs.get64 .r12)
        (BitVec.ofNat 64 4)) = _
      rw [hP.rdi, hP.r12, toN (tw m t 16), shl4, Env.base_eq (b := hA m (tJ m t)) (n := 16) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BinOp.apply .mul .W64 ((Sym.load 0 144 8).eval E)
        (BitVec.ofNat 64 8)) = _
      rw [hP.rsi, h144, Env.base_eq (b := dataA m (tI m t)) (n := 64) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
  have hlen := hCj.len
  rw [hwn] at hlen
  have h160 : (Sym.load 0 160 8).eval E = BitVec.ofNat 64 (zN m + 8) := by
    rw [hl0 160 (by decide), cst_at hB (o := 160) (v := BinOp.apply .add .W64 (BitVec.ofNat 64 8) (zW m))
      (by simp [cws]), toN (zW m)]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add, Nat.add_comm]
    rfl
  have hcl : colLen m (tJ m t) < 2 ^ 64 := (word m.dmem (hA m (tJ m t) + BitVec.ofNat 64 8)).isLt
  have eL : (SBool.and (.not (.cmp .ult .W64 (.load 0 160 8) (.load 1 8 8)))
      (.not (.cmp .eq .W64 (.load 0 160 8) (.load 1 8 8)))).eval E = decide (colLen m (tJ m t) < zN m + 8) := by
    show (!CmpOp.apply .ult .W64 ((Sym.load 0 160 8).eval E) ((Sym.load 1 8 8).eval E) &&
      !CmpOp.apply .eq .W64 ((Sym.load 0 160 8).eval E) ((Sym.load 1 8 8).eval E)) = _
    rw [h160, hhd 8 (by decide)]
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show zN m + 8 < 2 ^ 64 by
      unfold zN colLen at *; omega)]
    rw [bv_beq_ofNat (by unfold zN colLen at *; omega)]
    unfold colLen
    rcases h : decide ((word m.dmem (hA m (tJ m t) + BitVec.ofNat 64 8)).toNat < zN m + 8) with _ | _ <;> simp_all <;>
      omega
  ok_split wA2_ok with a_cx a_12 a_sp a_kp a_m3 a_m6 a_mem
  refine walk_thenW hp wA2 hwf (by walk_ret)
    (allWithin_cov wA2 wA2_w (fun _ h => by simp at h)) hP.pc hm
      ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm', _, hpc'⟩ => ?_, trivial⟩
  · have h := hc.1
    dsimp only at h
    rw [eL] at h
    simp at h
    omega
  · have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf a_mem
    have hB' : Base m st' := base_walk hpre hB hm' hwf rfl (lim := []) (by simp [writesWithin, a_mem]) rfl rfl
      (keeps_reg hm' a_kp (by simp))
    have hbig := hP.big
    have hy : ∀ o, o % 8 = 0 → o + 32 ≤ 64 → (ld4 2 o).eval E = (v4 (o / 8)).eval
        (Env.ofMachine st'.data [] (fun i => ld m (tI m t) i) 0) := fun o h8 ho => by
      simp only [ld4, v4, VSym.eval]
      rw [hdd o (by omega), hdd (o + 8) (by omega), hdd (o + 16) (by omega), hdd (o + 24) (by omega)]
      simp only [Sym.eval]
      show _ = BitVec.zeroExtend 512 (ld m (tI m t) (o / 8 + 3) ++ ld m (tI m t) (o / 8 + 2) ++
        (ld m (tI m t) (o / 8 + 1) ++ ld m (tI m t) (o / 8)))
      unfold ld
      simp only [show o / 8 < nN m by omega, show o / 8 + 1 < nN m by omega, show o / 8 + 2 < nN m by omega,
        show o / 8 + 3 < nN m by omega, ↓reduceIte]
      rw [show 8 * (o / 8) = o by omega, show 8 * (o / 8 + 1) = o + 8 by omega, show 8 * (o / 8 + 2) = o + 16 by omega,
        show 8 * (o / 8 + 3) = o + 24 by omega]
    refine .done _ ⟨hpc', ⟨hC0.zr, hC0.tl, (keeps_reg hm' a_kp (by simp)).trans hC0.r13, by rw [hd]; exact hC0.spill,
        hB'⟩,
      hP.kind, hP.big, (hm'.regs .rsp _ a_sp).trans (eval_ptr rfl 128), (keeps_reg hm' a_kp (by simp)).trans hP.rbx,
      (keeps_reg hm' a_kp (by simp)).trans hP.rdi, (hm'.regs .rcx _ a_cx).trans h144, ?_,
      (keeps_reg hm' a_kp (by simp)).trans hP.r9, (keeps_reg hm' a_kp (by simp)).trans hP.r15,
      (hm'.vregs _ _ a_m3).trans (hy 0 (by decide) (by decide)), (hm'.vregs _ _ a_m6).trans (hy 32 (by decide)
          (by decide))⟩
    rw [hm'.regs .r12 _ a_12]
    show BinOp.apply .shl .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 4) = _
    rw [hP.r12, toN (tw m t 16), shl4]
    rfl

/-- **A product, `n ≥ 8`**: column `j`'s words, the product, `mul_base_unreduced`. -/
theorem bStepW {k : Nat} (hp : Placed code k)
  (hmbu : SpecW (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hP : P85 k m t st) :
    Eventually (wstep (Wt m)) (AM k m t) st := by
  have hC0 := hP.ctx
  have hB := hC0.base
  have hk := hB.cf.kept
  have hT := hpre.terms hC0.zr t hC0.tl
  have hCj := hT.colJ hP.kind
  have hS := sep hpre
  have hwn : wn m = 8 := Nat.min_eq_right hP.big
  have hbig := hP.big
  have dMap : Mapped m.dmem (dataA m (tJ m t)) 64 := by have h := hCj.dMap; rwa [hwn] at h
  have dNw : NoWrap (dataA m (tJ m t)) 64 := by have h := hCj.dNw; rwa [hwn] at h
  have dT : Apart (dataA m (tJ m t)) 64 (T m) 1112 := by have h := hCj.dT; rwa [hwn] at h
  have hd : Apart (hA m (tJ m t)) 16 (dataA m (tJ m t)) 64 := by have h := hCj.hd; rwa [hwn] at h
  have dg : Apart (dataA m (tJ m t)) 64 gT 16 := by have h := hCj.dg; rwa [hwn] at h
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have a1 := fbApart hpre hCj.hT
  have a2 := fbApart hpre dT
  have a3 := fbApart hpre hS.tG.symm
  let E := Env.ofMachine st.data [(FB m, 1024), (hA m (tJ m t), 16), (dataA m (tJ m t), 64), (gT, 16)]
    (fun i => ld m (tI m t) i) (Host.addrOf (k + 235)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hCj.hMap.of_kept hk, hCj.hNw⟩, ⟨dMap.of_kept hk, dNw⟩,
    ⟨mapG hpre hB.fr, hpre.gNw⟩, trivial⟩ (by simp [E, a1, a2, a3, hd, hCj.hg, dg])
  have hl0 : ∀ o, o + 8 ≤ 1024 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => loadF rfl hmF ho
  have hhd : ∀ o, o + 8 ≤ 16 → (Sym.load 1 o 8).eval E = word m.dmem (hA m (tJ m t) + BitVec.ofNat 64 o) :=
    fun o ho => loadIn hpre hB.fr hk (r := 1) rfl hCj.hMap hCj.hNw hCj.hT ho
  have hdd : ∀ o, o + 8 ≤ 64 → (Sym.load 2 o 8).eval E = word m.dmem (dataA m (tJ m t) + BitVec.ofNat 64 o) :=
    fun o ho => loadIn hpre hB.fr hk (r := 2) rfl dMap dNw dT ho
  have hm : Match E SB st.data := by
    have h0 : Match E (init [1024, 16, 64, 16] [(.rsp, .ptr 0 128)] [(gL, 3)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hP.rsp.trans (eval_ptr rfl 128).symm, trivial⟩
        ⟨Env.base_eq rfl, trivial⟩ trivial trivial
    have hb3 : BytesAt E.mem0 (E.base 3) gBytes := by
      rw [Env.base_eq (b := gT) (n := 16) rfl]; exact gAt_of hpre hB.fr
    refine (((((h0.withAlign (alignF hpre rfl)).withAlias ?_).withAlias ?_).withVReg .mm3 ?_).withVReg .mm6
      ?_).withKnownTable hb3 knownG
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (st.data.regs.get64 .r12) = _
      rw [hP.rdi, hP.r12, Env.base_eq (b := hA m (tJ m t)) (n := 16) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 ((Sym.load 1 0 8).eval E) (BinOp.apply .mul .W64 (st.data.regs.get64 .rcx)
        (BitVec.ofNat 64 8)) = _
      have h10 := hhd 0 (by decide)
      rw [BitVec.add_zero] at h10
      rw [h10, hP.rcx, Env.base_eq (b := dataA m (tJ m t)) (n := 64) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · rw [hP.y3]; rfl
    · rw [hP.y6]; rfl
  ok_split wB_ok with b_sp b_di b_si b_14 b_kp b_m0 b_m1 b_bc b_ww b_rg
  refine walk_thenW hp wB hwf (by walk_ret)
    (allWithin_box wB wB_w (r := 0) (lo := 0) (hi := 1024) rfl (by decide) (covF hpre)) hP.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  refine mbuCallW hmbu hpre hpc1 ⟨⟨hC0.zr, hC0.tl, (keeps_reg hm1 b_kp (by simp)).trans hC0.r13,
    spill_keep hpre hC0.spill (X86.Match.sameOutside_lim hm1 hwf b_ww (r := 0) rfl hnF (by decide))
      fun p hp => lim_below hpre (by decide) (by decide) hp,
    base_walk hpre hB hm1 hwf rfl b_ww (by decide) (by rw [wordsAvoid_cws]; decide) (keeps_reg hm1 b_kp (by simp))⟩,
    (hm1.regs .rsp _ b_sp).trans (eval_ptr rfl 120), (hm1.regs .rdi _ b_di).trans (eval_ptr rfl 256),
    (hm1.regs .rsi _ b_si).trans (eval_ptr rfl 544), (keeps_reg hm1 b_kp (by simp)).trans hP.rbx,
    (hm1.regs .r14 _ b_14).trans ((hl0 168 (by decide)).trans ((cst_at hB (by simp [cws])).trans (toN _))),
    bc_of hm1 hwf rfl (by rw [b_rg]; rfl) b_bc
        (by show st.data.regs.get64 .r9 = _; rw [hP.r9]; unfold wT; simp [hP.kind])
      (by show st.data.regs.get64 .r15 = _; rw [hP.r15]; unfold wT; simp [hP.kind]), fun e he => ?_⟩
  rw [facP (hm1.vregs _ _ b_m0) (hm1.vregs _ _ b_m1) he, getD_v8 he, getD_ld8 2 0 32 he]
  unfold kT
  simp only [hP.kind, Nat.one_ne_zero, ↓reduceIte]
  congr 1
  split
  · rw [hdd _ (by omega)]
    unfold ld
    simp [show e < nN m by omega]
  · rw [hdd _ (by omega)]
    unfold ld
    simp only [show e < nN m by omega, ↓reduceIte]
    rw [show 32 + 8 * (e - 4) = 8 * e by omega]

/-- **A product's first column after `partial`, `n < 8`**: its words kept, `partial` of column `j`. -/
theorem p1StepW {k : Nat} (hp : Placed code k) (hpart : SpecW (Labels.label partL) Partial.Pre Partial.Wt Partial.Post)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hP : P1 k m t st) :
    Eventually (wstep (Wt m)) (P2 k m t) st := by
  have hC0 := hP.ctx
  have hB := hC0.base
  have hk := hB.cf.kept
  have hT := hpre.terms hC0.zr t hC0.tl
  have hCj := hT.colJ hP.kind
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have a1 := fbApart hpre hCj.hT
  let E := Env.ofMachine st.data [(FB m, 1024), (hA m (tJ m t), 16)] (fun _ => 0) (Host.addrOf (k + 176)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hCj.hMap.of_kept hk, hCj.hNw⟩, trivial⟩ (by simp [E, a1])
  have hl0 : ∀ o, o + 8 ≤ 1024 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => loadF rfl hmF ho
  have hhd : ∀ o, o + 8 ≤ 16 → (Sym.load 1 o 8).eval E = word m.dmem (hA m (tJ m t) + BitVec.ofNat 64 o) :=
    fun o ho => loadIn hpre hB.fr hk (r := 1) rfl hCj.hMap hCj.hNw hCj.hT ho
  have h184 : (Sym.load 0 184 8).eval E = colsP m := (hl0 184 (by decide)).trans (cst_at hB (by simp [cws]))
  have hm : Match E SP1 st.data := by
    have h0 : Match E (init [1024, 16] [(.rsp, .ptr 0 128)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hP.rsp.trans (eval_ptr rfl 128).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (alignF hpre rfl)).withAlias ?_
    show BinOp.apply .add .W64 ((Sym.load 0 184 8).eval E) (BinOp.apply .shl .W64 (st.data.regs.get64 .r12)
      (BitVec.ofNat 64 4)) = _
    rw [h184, hP.r12, toN (tw m t 16), shl4, Env.base_eq (b := hA m (tJ m t)) (n := 16) rfl]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.add_zero _).symm
  have hcn : colsN m < 2 ^ 64 := (m.regs.get64 .rcx).isLt
  have eJ := cUlt (E := E) (x := .reg .r12) (y := .load 0 152 8) (a := tJ m t) (b := colsN m)
    (by show st.data.regs.get64 .r12 = _; rw [hP.r12]; exact toN _)
    ((hl0 152 (by decide)).trans ((cst_at hB (by simp [cws])).trans (toN _))) (by unfold tJ; exact (tw m t 16).isLt) hcn
  have hj := hCj.lt
  ok_split wP1_ok with p_sp p_di p_si p_dx p_cx p_8 p_kp p_cp p_ww p_rg
  refine walk_thenW hp wP1 hwf (by walk_ret)
    (allWithin_box wP1 wP1_w (r := 0) (lo := 0) (hi := 1024) rfl (by decide) (covF hpre)) hP.pc hm
      ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · have h := hc.1
    dsimp only at h
    rw [eJ] at h
    simp at h
    omega
  have hB1 : Base m st1 := base_walk hpre hB hm1 hwf rfl p_ww (by decide) (by rw [wordsAvoid_cws]; decide)
    (keeps_reg hm1 p_kp (by simp))
  have h10 := hhd 0 (by decide)
  rw [BitVec.add_zero] at h10
  obtain ⟨hPre, hQ⟩ := partPre hpre hCj hP.small hB1.cf.kept hB1.fr ((hm1.regs .rdi _ p_di).trans (eval_ptr rfl 256))
    ((hm1.regs .rsi _ p_si).trans h10) ((hm1.regs .rdx _ p_dx).trans (hhd 8 (by decide)))
    ((hm1.regs .rcx _ p_cx).trans ((hl0 144 (by decide)).trans (cst_at hB (by simp [cws]))))
    ((hm1.regs .r8 _ p_8).trans hP.r14) ((hm1.regs .rsp _ p_sp).trans (eval_ptr rfl 120))
  have hw1 : ∀ o, o + 8 ≤ 1024 → word st1.data.dmem (FB m + BitVec.ofNat 64 o) = (loadSym wP1.S1.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 1024) (by rw [p_rg]; rfl) rfl ho
  have hf1 := X86.Match.sameOutside_lim hm1 hwf p_ww (r := 0) rfl hnF (by decide)
  refine call_leafW hpc1 hpart hPre (fun p h => h.elim
          (fun h => fbW hpre (o := 256) (n := 64) (by decide) ((hm1.regs .rdi _ p_di).trans (eval_ptr rfl 256)) p h)
          (fun h => rspW hpre (r := 120) (z := 64) (n := 64) ((hm1.regs .rsp _ p_sp).trans (eval_ptr rfl 120))
            (by decide) (by decide) p h)) fun st2 hpc2 hsp2 hQ2 => .done _ ?_
  obtain ⟨hld, hfr, hsv⟩ := hQ st2.data hQ2
  have hX : ∀ p, (InRange (FB m + BitVec.ofNat 64 256) 64 p ∨ InRange (FB m + BitVec.ofNat 64 56) 64 p) →
      ((FB m).toNat + 256 ≤ p.toNat ∧ p.toNat < (FB m).toNat + 320) ∨
        ((FB m).toNat + 56 ≤ p.toNat ∧ p.toNat < (FB m).toNat + 120) := fun p hp =>
    hp.elim (fun h => .inl (by have := inF hpre (by decide) h; omega))
      (fun h => .inr (by have := inF hpre (by decide) h; omega))
  have hkp : ∀ o, (o + 8 ≤ 56 ∨ (120 ≤ o ∧ o + 8 ≤ 256) ∨ 320 ≤ o) → o + 8 ≤ 1024 →
      fwd m st2.data.dmem o = fwd m st1.data.dmem o := fun o h1 h2 => by
    have g := fbNw hpre
    unfold NoWrap at g
    unfold fwd
    exact hfr.word fun i hi hx => by
      have := hX _ hx
      rw [toNat_add_ofNat _ _ (by rw [fb_add hpre (by omega)]; omega), fb_add hpre (by omega)] at this
      omega
  have hcp : ∀ e < 4, fwd m st1.data.dmem (704 + 8 * e) = fwd m st.data.dmem (256 + 8 * e) ∧
      fwd m st1.data.dmem (672 + 8 * e) = fwd m st.data.dmem (288 + 8 * e) := fun e he => by
    have hq := List.all_eq_true.mp p_cp e (List.mem_range.mpr he)
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    unfold fwd
    rw [hw1 _ (by omega), hq.1, hw1 _ (by omega), hq.2]
    exact ⟨hl0 _ (by omega), hl0 _ (by omega)⟩
  refine ⟨hpc2, ⟨hC0.zr, hC0.tl, (hsv.1 .r13 rfl).trans ((keeps_reg hm1 p_kp (by simp)).trans hC0.r13),
    spill_keep hpre (spill_keep hpre hC0.spill hf1 fun p hp => lim_below hpre (by decide) (by decide) hp) hfr
      fun p hp => by have := hX p hp; omega,
    base_call hpre hB1 hsv hfr (fun p hp => hp.elim (inF_fb hpre (by decide)) (inF_fb hpre (by decide)))
      fun q hq j hj hx => hx.elim (cws_off hpre (by rw [wordsOff_cws]; decide) (by decide) q hq j hj)
        (cws_off hpre (by rw [wordsOff_cws]; decide) (by decide) q hq j hj)⟩,
    hP.kind, rsp_back ((hm1.regs .rsp _ p_sp).trans (eval_ptr rfl 120)) hsp2,
    (hsv.1 .rbx rfl).trans ((keeps_reg hm1 p_kp (by simp)).trans hP.rbx),
    (hsv.1 .r15 rfl).trans ((keeps_reg hm1 p_kp (by simp)).trans hP.r15), ?_, fun e he => ?_, fun e he => ?_, hld⟩
  · rw [hkp 224 (by omega) (by decide)]
    unfold fwd
    rw [hf1.word fun i hi hx => lim_miss hpre (by decide) (by decide) hi hx]
    exact hP.w224
  · rw [hkp _ (by omega) (by omega), (hcp e he).1]
    exact hP.ld8 e (by omega)
  · rw [hkp _ (by omega) (by omega), (hcp e he).2, show 288 + 8 * e = 256 + 8 * (4 + e) by omega]
    exact hP.ld8 (4 + e) (by omega)

/-- **A product after `partial`, `n < 8`**: the product of the two columns' words, `mul_base_unreduced`. -/
theorem p2StepW {k : Nat} (hp : Placed code k)
  (hmbu : SpecW (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hP : P2 k m t st) :
    Eventually (wstep (Wt m)) (AM k m t) st := by
  have hC0 := hP.ctx
  have hB := hC0.base
  have hk := hB.cf.kept
  have hS := sep hpre
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have a3 := fbApart hpre hS.tG.symm
  let E := Env.ofMachine st.data [(FB m, 1024), (gT, 16)] (fun _ => 0) (Host.addrOf (k + 235)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨mapG hpre hB.fr, hpre.gNw⟩, trivial⟩ (by simp [E, a3])
  have hl0 : ∀ o, o + 8 ≤ 1024 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => loadF rfl hmF ho
  have hm : Match E SP2 st.data := by
    have h0 : Match E (init [1024, 16] [(.rsp, .ptr 0 128)] [(gL, 1)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hP.rsp.trans (eval_ptr rfl 128).symm, trivial⟩
        ⟨Env.base_eq rfl, trivial⟩ trivial trivial
    have hb1 : BytesAt E.mem0 (E.base 1) gBytes := by
      rw [Env.base_eq (b := gT) (n := 16) rfl]; exact gAt_of hpre hB.fr
    exact (h0.withAlign (alignF hpre rfl)).withKnownTable hb1 knownG1
  ok_split wP2_ok with q_sp q_di q_si q_14 q_kp q_m0 q_m1 q_bc q_ww q_rg
  refine walk_thenW hp wP2 hwf (by walk_ret)
    (allWithin_box wP2 wP2_w (r := 0) (lo := 0) (hi := 1024) rfl (by decide) (covF hpre)) hP.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  refine mbuCallW hmbu hpre hpc1 ⟨⟨hC0.zr, hC0.tl, (keeps_reg hm1 q_kp (by simp)).trans hC0.r13,
    spill_keep hpre hC0.spill (X86.Match.sameOutside_lim hm1 hwf q_ww (r := 0) rfl hnF (by decide))
      fun p hp => lim_below hpre (by decide) (by decide) hp,
    base_walk hpre hB hm1 hwf rfl q_ww (by decide) (by rw [wordsAvoid_cws]; decide) (keeps_reg hm1 q_kp (by simp))⟩,
    (hm1.regs .rsp _ q_sp).trans (eval_ptr rfl 120), (hm1.regs .rdi _ q_di).trans (eval_ptr rfl 256),
    (hm1.regs .rsi _ q_si).trans (eval_ptr rfl 544), (keeps_reg hm1 q_kp (by simp)).trans hP.rbx,
    (hm1.regs .r14 _ q_14).trans ((hl0 168 (by decide)).trans ((cst_at hB (by simp [cws])).trans (toN _))),
    bc_of hm1 hwf rfl (by rw [q_rg]; rfl) q_bc
      ((hl0 224 (by decide)).trans (by rw [hP.w224]; unfold wT; simp [hP.kind]))
      (by show st.data.regs.get64 .r15 = _; rw [hP.r15]; unfold wT; simp [hP.kind]), fun e he => ?_⟩
  rw [facP (hm1.vregs _ _ q_m0) (hm1.vregs _ _ q_m1) he, getD_ld8 0 704 672 he, getD_ld8 0 256 288 he]
  unfold kT
  simp only [hP.kind, Nat.one_ne_zero, ↓reduceIte]
  split
  · rw [hl0 _ (by omega), hl0 _ (by omega), hP.ldI0 e (by omega), hP.ldJ e (by omega)]
  · rw [hl0 _ (by omega), hl0 _ (by omega), hP.ldI1 (e - 4) (by omega), show 288 + 8 * (e - 4) = 256 + 8 * e by omega,
      hP.ldJ e he, show 4 + (e - 4) = e by omega]

end

end

end X86.Pilot.LeavesProd
