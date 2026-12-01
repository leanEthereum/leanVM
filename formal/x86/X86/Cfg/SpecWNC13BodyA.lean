module

public import X86.Cfg.SpecWNC13BodyF

/-!
# `gkr::Layer::pass`' pool task, every step's writes confined: `add_message` and the half groups' `lanes`

The pilot's `add_step`, `s246`, `s286`, `s270_lanes`, `s270'`, `s270` over `wstep (Wt m)`.
-/

namespace X86.Pilot.NC13BodyA

open X86.Sym X86.Cfg X86.Code.F.New_call_48a0ed0b X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv
  X86.Pilot.NC13Steps1 X86.Pilot.NC13Steps2 X86.Pilot.NC13Task X86.Pilot.NC13Steps3 X86.Pilot.NC13Steps3b
  X86.Pilot.NC13BodyInv X86.Pilot.NC13BodyKit X86.Pilot.NC13BodyN
open X86.Pilot.GkrMsgModel (V8 A8 addA add8 mul8 mulU8 message accOff)

@[expose] public section

section
variable [XHostV]

/-- **`add_message` called from the frame** (RSP at 24): the group's 1024 bytes in RDI, apart from the stack;
`eq.lanes` at 1056, `acc` at 1312, `acc += message`. -/
theorem add_stepW {k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m : MachineData}
    (hpre : PreX m) (hcf : CallFrame m (SA m) (svWs m) st.data) (hpc : Stop.Ok env k st (.call addL i))
    (hadd : SpecW (Labels.label addL) GkrMsgModel.Pre GkrMsgModel.Wt GkrMsgModel.Post)
    (hsp : rspOf st.data = G m + BitVec.ofNat 64 24) {g : BitVec 64}
    (hdi : st.data.regs.get64 .rdi = g) (hsi : st.data.regs.get64 .rsi = G m + BitVec.ofNat 64 1056)
    (hdx : st.data.regs.get64 .rdx = G m + BitVec.ofNat 64 1312)
    (hgM : Mapped st.data.dmem g 1024) (hgN : NoWrap g 1024) (hgZ : Apart g 1024 (Z m) 8200)
    (hT0 : word st.data.dmem AccReduce.T = BitVec.ofNat 64 VecLanes.G0)
    (hT1 : word st.data.dmem (AccReduce.T + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = G m + BitVec.ofNat 64 32 →
      (∀ c < 4, ∀ e < 8, ∀ c' < 2, ∀ q < 2, fwd m st'.data.dmem (1312 + (256 * c + accOff e c' q)) =
        fwd m st.data.dmem (1312 + (256 * c + accOff e c' q)) ^^^
          message (fun e h => fwd m st.data.dmem (1056 + 16 * e + 8 * h))
            (fun j e h => word st.data.dmem (g + BitVec.ofNat 64 (16 * (8 * e + j) + 8 * h))) c e c' q) →
      SameOutside st.data.dmem st'.data.dmem (AddX m) → CallFrame m (SA m) (svWs m) st'.data →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually (wstep (Wt m)) R st') :
    Eventually (wstep (Wt m)) R st := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hk : Kept m.dmem st.data.dmem := hcf.kept
  have e24 := g_add hP (o := 24) (by decide)
  have e1056 := g_add hP (o := 1056) (by decide)
  have e1312 := g_add hP (o := 1312) (by decide)
  have hG' : (GkrMsgModel.G st.data).toNat = (G m).toNat - 4832 := by
    unfold GkrMsgModel.G GkrMsgModel.SA
    rw [hsp, BitVec.toNat_sub, and_m32, BitVec.toNat_sub, e24, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hSA' : (GkrMsgModel.SA st.data).toNat = (G m).toNat - 24 := by
    unfold GkrMsgModel.SA
    rw [hsp, BitVec.toNat_sub, e24, BitVec.toNat_ofNat]
    omega
  have hzG : Mapped st.data.dmem (GkrMsgModel.G st.data) 4896 ∧ NoWrap (GkrMsgModel.G st.data) 4896 :=
    part_ok hP.kMap hP.kNw hk (by rw [hG']; omega) (by rw [hG']; omega)
  obtain ⟨heM, heN⟩ := mapG hP hk (o := 1056) (n := 128) (by decide)
  obtain ⟨haM, haN⟩ := mapG hP hk (o := 1312) (n := 1024) (by decide)
  have hgz := hgZ
  unfold Apart at hgz
  have hTG : Apart AccReduce.T 16 (GkrMsgModel.G st.data) 4896 := by
    have hn := hzG.2
    refine apart_of_pt hP.tNw hn (by decide) (by decide) fun p hp => (hpre.zRd p ?_).2.1
    rw [inRange_iff hn, hG'] at hp
    rw [inRange_iff (by omega)]
    omega
  have hPre : GkrMsgModel.Pre st.data :=
    { kLo := by rw [hsp, e24]; omega
      kMap := hzG.1
      kNw := hzG.2
      eMap := by unfold GkrMsgModel.eqP; rw [hsi]; exact heM
      eNw := by unfold GkrMsgModel.eqP; rw [hsi]; exact heN
      aMap := by unfold GkrMsgModel.accP; rw [hdx]; exact haM
      aNw := by unfold GkrMsgModel.accP; rw [hdx]; exact haN
      gMap := by unfold GkrMsgModel.grpP; rw [hdi]; exact hgM
      gNw := by unfold GkrMsgModel.grpP; rw [hdi]; exact hgN
      eAl := by unfold GkrMsgModel.eqP; rw [hsi, e1056]; omega
      aAl := by unfold GkrMsgModel.accP; rw [hdx, e1312]; omega
      tMap := hP.tMap.of_kept hk
      tNw := hP.tNw
      t0 := hT0
      t1 := hT1
      eK := by unfold Apart GkrMsgModel.eqP; rw [hsi, e1056, hG']; omega
      aK := by unfold Apart GkrMsgModel.accP; rw [hdx, e1312, hG']; omega
      gK := by unfold Apart GkrMsgModel.grpP; rw [hdi, hG']; omega
      tK := hTG
      ea := by unfold Apart GkrMsgModel.eqP GkrMsgModel.accP; rw [hsi, hdx, e1056, e1312]; omega
      eg := by unfold Apart GkrMsgModel.eqP GkrMsgModel.grpP; rw [hsi, hdi, e1056]; omega
      ag := by unfold Apart GkrMsgModel.accP GkrMsgModel.grpP; rw [hdx, hdi, e1312]; omega }
  have hXn : ∀ p, (InRange (GkrMsgModel.accP st.data) 1024 p ∨ GkrMsgModel.Fr st.data p) → AddX m p := by
    intro p hp
    unfold AddX
    rcases hp with hp | hp | hp
    · unfold GkrMsgModel.accP at hp
      rw [hdx, inRange_iff (by rw [e1312]; omega), e1312] at hp
      omega
    · rw [inRange_iff (by rw [hG']; omega), hG'] at hp
      omega
    · rw [inRange_iff (by rw [hSA']; omega), hSA'] at hp
      omega
  refine CallFrame.stepW hcf hpc hadd hPre (fun p h => by
      rcases hXn p h with h | h
      · exact gW hpre.toPre (lo := 0) (hi := 2368) (by omega) (by omega) (by decide) (by decide)
      · exact gW hpre.toPre (lo := 4832) (hi := 24) (by omega) (by omega) (by decide) (by decide))
    (X := fun p => InRange (GkrMsgModel.accP st.data) 1024 p ∨ GkrMsgModel.Fr st.data p)
    (fun d' hq => ⟨hq.2.1, hq.2.2⟩) (fun p hp j hj h => ?_) fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  · have := svWs_in hP p hp j hj
    have := hXn _ h
    unfold AddX at this
    omega
  refine cont st2 hpc2 (rsp_back hsp hsp2) (fun c hc e he c' hc' q hq' => ?_) (hq.2.1.mono hXn) hcf2 hcs2
  have h1 := hq.1 c hc e he c' hc' q hq'
  have heq : GkrMsgModel.eqOf st.data = fun e h => fwd m st.data.dmem (1056 + 16 * e + 8 * h) := by
    funext e h
    unfold GkrMsgModel.eqOf GkrMsgModel.eqP fwd
    rw [hsi, offG, Nat.add_assoc]
  have hg : GkrMsgModel.gOf st.data =
      fun j e h => word st.data.dmem (g + BitVec.ofNat 64 (16 * (8 * e + j) + 8 * h)) := by
    funext j e h
    unfold GkrMsgModel.gOf GkrMsgModel.grpP
    rw [hdi]
  rw [heq, hg] at h1
  unfold GkrMsgModel.accOf GkrMsgModel.accP at h1
  unfold fwd
  rw [hdx, offG] at h1
  exact h1

/-- **Through `add_message` after the fold** (`wL`): group `j` done. -/
theorem s246W {k : Nat} (hp : Placed code k)
    (hadd : SpecW (Labels.label addL) GkrMsgModel.Pre GkrMsgModel.Wt GkrMsgModel.Post) :
    S246W k := by
  intro m hpre b task t j st h
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hgi := h.gi
  have htc := hgi.tc
  have hgw := hgi.gw
  have hk : Kept m.dmem st.data.dmem := htc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  let E := Env.ofMachine st.data [(G m, 2368)] (fun _ => 0) (Host.addrOf (k + 250)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (by simp [E])
  have hm : Match E SL st.data := by
    have h0 : Match E (init [2368] [(.rsp, .ptr 0 32), (.r14, .ptr 0 1056)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨htc.rsp.trans (eval_ptr rfl 32).symm, h.r14.trans (eval_ptr rfl 1056).symm,
        trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)
  ok_split wL_ok with kp dx si di sp r14 ret ww rg
  refine walk_thenW hp wL hwf (by walk_ret)
    (allWithin_box wL wL_cw (r := 0) (lo := 0) (hi := 2368) rfl (by decide) (covG hpre.toPre)) h.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf ww (by decide) htc.cf
  have hg := grp_of htc hgw.t3 hgw.jlt
  have hfr1 := htc.frame.trans hf1
  obtain ⟨hT0, hT1⟩ := tWords hpre hfr1 fun p hp => wr_lim hP hp
  have hgn := hP.gNw b task t j hg
  have hgz := hpre.zGrp b task t j hg
  unfold NoWrap at hgn
  unfold Apart at hgz
  -- Frame words at or past 32 and group words, kept by the walk.
  have hfw1 : ∀ o, o + 8 ≤ 2368 → 32 ≤ o → fwd m st1.data.dmem o = fwd m st.data.dmem o := fun o ho h32 =>
    fwd_keep hP hf1 ho fun p hp => by
      rw [limX_cons] at hp
      rcases hp with hp | hp
      · simp only at hp
        omega
      · exact absurd hp limX_nil
  have hgw1 : ∀ q < 128, word st1.data.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) =
      word st.data.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) := fun q hq => by
    have e : (grA m t task j + BitVec.ofNat 64 (8 * q)).toNat = (grA m t task j).toNat + 8 * q :=
      toNat_add_ofNat _ _ (by omega)
    refine keepW hf1 (by rw [e]; omega) fun p hp => ?_
    rw [limX_cons] at hp
    rcases hp with hp | hp
    · simp only at hp
      rw [e]
      omega
    · exact absurd hp limX_nil
  refine add_stepW hpre hcf1 hpc1 hadd ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 24)) (g := grA m t task j)
    ((hm1.regs .rdi _ di).trans h.r15) ((hm1.regs .rsi _ si).trans (eval_ptr rfl 1056))
    ((hm1.regs .rdx _ dx).trans (eval_ptr rfl 1312)) ((hP.gMap b task t j hg).of_kept (hk.trans (hm1.kept hwf)))
    (hP.gNw b task t j hg) (hpre.zGrp b task t j hg) hT0 hT1 fun st2 hpc2 hsp2 hacc hf2 hcf2 hcs2 => .done _ ?_
  have hf12 := hf1.trans hf2
  have hfw : ∀ o, o + 8 ≤ 1312 → 32 ≤ o → fwd m st2.data.dmem o = fwd m st.data.dmem o := fun o ho h32 =>
    fwd_keep hP hf12 (by omega) fun p hp => by
      have := addX_z hP hp
      rcases hp with hp | hp
      · rw [limX_cons] at hp
        rcases hp with hp | hp
        · simp only at hp
          omega
        · exact absurd hp limX_nil
      · unfold AddX at hp
        omega
  refine ⟨hpc2, tc_keep hpre (tc_next htc h.out) hf12 (fun p hp => addX_z hP hp) hsp2
    ((hcs2 .rbp rfl).trans ((keep_reg hm1 kp .rbp (by simp)).trans htc.rbp)) hcf2,
    ⟨hgw.t3, hgw.jlt, (hfw 64 (by decide) (by decide)).trans hgw.w64, (hfw 72 (by decide) (by decide)).trans hgw.w72,
      (hfw 88 (by decide) (by decide)).trans hgw.w88, (hfw 176 (by decide) (by decide)).trans hgw.w176⟩,
    (hfw 40 (by decide) (by decide)).trans hgi.w40, fun c hc e he c' hc' q hq => ?_,
    (hcs2 .rbx rfl).trans ((keep_reg hm1 kp .rbx (by simp)).trans h.rbx),
    (hcs2 .r13 rfl).trans ((keep_reg hm1 kp .r13 (by simp)).trans h.r13),
    (hcs2 .r15 rfl).trans ((keep_reg hm1 kp .r15 (by simp)).trans h.r15)⟩
  rw [hacc c hc e he c' hc' q hq, accTo_succ, grpAcc_some h.np h.rs h.eq,
    hfw1 _ (by unfold accOff; omega) (by omega), h.acc c hc e he c' hc' q hq]
  simp only [addA]
  refine congrArg (accTo m t task j c e c' q ^^^ ·)
    (message_congr (e := e) (fun hh hh2 => ?_) (fun j' hj' hh hh2 => ?_) c c' q)
  · rw [hfw1 _ (by omega) (by omega)]
    exact h.lanes e he hh hh2
  · show word st1.data.dmem _ = _
    rw [show 16 * (8 * e + j') + 8 * hh = 8 * (2 * (8 * e + j') + hh) by omega, hgw1 _ (by omega)]
    exact h.out _ (by omega)

/-- **Through the `None` arm's `add_message`** (`wD`): half group `i`'s terms in `acc`. -/
theorem s286W {k : Nat} (hp : Placed code k)
    (hadd : SpecW (Labels.label addL) GkrMsgModel.Pre GkrMsgModel.Wt GkrMsgModel.Post) :
    S286W k := by
  intro m hpre b task t j i st h
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hgi := h.gi
  have htc := hgi.tc
  have hgw := hgi.gw
  have hk : Kept m.dmem st.data.dmem := htc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  let E := Env.ofMachine st.data [(G m, 2368)] (fun _ => 0) (Host.addrOf (k + 291)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (by simp [E])
  have hm : Match E SD st.data := by
    have h0 : Match E (init [2368] [(.rsp, .ptr 0 32), (.r13, .ptr 0 1056)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨htc.rsp.trans (eval_ptr rfl 32).symm, h.r13.trans (eval_ptr rfl 1056).symm,
        trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)
  ok_split wD_ok with kp dx si di sp r13 ret ww rg
  refine walk_thenW hp wD hwf (by walk_ret)
    (allWithin_box wD wD_cw (r := 0) (lo := 0) (hi := 2368) rfl (by decide) (covG hpre.toPre)) h.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf ww (by decide) htc.cf
  have hfr1 := htc.frame.trans hf1
  obtain ⟨hT0, hT1⟩ := tWords hpre hfr1 fun p hp => wr_lim hP hp
  obtain ⟨eR, hR⟩ := rowsH hP hgw.t3 h.i2 h.np
  have hrn := hP.rNw t hgw.t3
  unfold NoWrap at hrn
  have hgN : NoWrap (rowsP m t + (kH m task j i <<< 10)) 1024 := by unfold NoWrap; rw [eR]; omega
  have hgM : Mapped st1.data.dmem (rowsP m t + (kH m task j i <<< 10)) 1024 :=
    (part_ok (hP.rMap t hgw.t3) (hP.rNw t hgw.t3) (hk.trans (hm1.kept hwf)) (by rw [eR]; omega)
      (by rw [eR]; omega)).1
  have hgZ : Apart (rowsP m t + (kH m task j i <<< 10)) 1024 (Z m) 8200 := by
    refine apart_of_pt hgN (by unfold NoWrap; omega) (by decide) (by decide) fun p hp hin => ?_
    refine ((hpre.zRd p hp).1 t hgw.t3).1 ?_
    rw [inRange_iff hgN, eR] at hin
    rw [inRange_iff (by omega)]
    omega
  -- The rows' words: their entry values.
  have hrw : ∀ o, o + 8 ≤ 1024 → word st1.data.dmem (rowsP m t + (kH m task j i <<< 10) + BitVec.ofNat 64 o) =
      at8 m (rowsP m t + (kH m task j i <<< 10)) o := fun o ho => by
    unfold at8
    have e2 : rowsP m t + (kH m task j i <<< 10) + BitVec.ofNat 64 o =
        rowsP m t + BitVec.ofNat 64 ((kH m task j i <<< 10).toNat + o) := by
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]
    rw [e2]
    exact rdW hfr1 (fun p hp => ((wr_rd hpre (wr_lim hP hp)).1 t hgw.t3).1) (hP.rNw t hgw.t3) (by omega)
  have hfw1 : ∀ o, o + 8 ≤ 2368 → 32 ≤ o → fwd m st1.data.dmem o = fwd m st.data.dmem o := fun o ho h32 =>
    fwd_keep hP hf1 ho fun p hp => by
      rw [limX_cons] at hp
      rcases hp with hp | hp
      · simp only at hp
        omega
      · exact absurd hp limX_nil
  refine add_stepW hpre hcf1 hpc1 hadd ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 24))
    (g := rowsP m t + (kH m task j i <<< 10)) ((hm1.regs .rdi _ di).trans h.r14)
    ((hm1.regs .rsi _ si).trans (eval_ptr rfl 1056)) ((hm1.regs .rdx _ dx).trans (eval_ptr rfl 1312)) hgM hgN hgZ
    hT0 hT1 fun st2 hpc2 hsp2 hacc hf2 hcf2 hcs2 => .done _ ?_
  have hf12 := hf1.trans hf2
  have hfw : ∀ o, o + 8 ≤ 1312 → 32 ≤ o → fwd m st2.data.dmem o = fwd m st.data.dmem o := fun o ho h32 =>
    fwd_keep hP hf12 (by omega) fun p hp => by
      rcases hp with hp | hp
      · rw [limX_cons] at hp
        rcases hp with hp | hp
        · simp only at hp
          omega
        · exact absurd hp limX_nil
      · unfold AddX at hp
        omega
  refine ⟨hpc2, ⟨⟨tc_keep hpre htc hf12 (fun p hp => addX_z hP hp) hsp2
    ((hcs2 .rbp rfl).trans ((keep_reg hm1 kp .rbp (by simp)).trans htc.rbp)) hcf2,
    ⟨hgw.t3, hgw.jlt, (hfw 64 (by decide) (by decide)).trans hgw.w64, (hfw 72 (by decide) (by decide)).trans hgw.w72,
      (hfw 88 (by decide) (by decide)).trans hgw.w88, (hfw 176 (by decide) (by decide)).trans hgw.w176⟩,
    (hfw 40 (by decide) (by decide)).trans hgi.w40, (hfw 80 (by decide) (by decide)).trans hgi.w80⟩, h.np, h.rs, h.eq,
    (hfw 56 (by decide) (by decide)).trans h.w56, (hfw 400 (by decide) (by decide)).trans h.w400,
    (hfw 408 (by decide) (by decide)).trans h.w408, ?_,
    (hcs2 .r15 rfl).trans ((keep_reg hm1 kp .r15 (by simp)).trans h.r15)⟩, h.i2, fun c hc e he c' hc' q hq => ?_,
    (hcs2 .r12 rfl).trans ((keep_reg hm1 kp .r12 (by simp)).trans h.r12)⟩
  · rw [hcs2 .r13 rfl, hm1.regs .r13 _ r13]
    exact (load_eq rfl hmG (by decide)).trans hgw.w88
  rw [hacc c hc e he c' hc' q hq, accH_succ, hfw1 _ (by unfold accOff; omega) (by omega), h.acc c hc e he c' hc' q hq]
  simp only [addA, halfA, h.nk, Bool.false_eq_true, ↓reduceIte]
  refine congrArg (accH m t task j i c e c' q ^^^ ·)
    (message_congr (e := e) (fun hh hh2 => ?_) (fun j' hj' hh hh2 => ?_) c c' q)
  · rw [hfw1 _ (by omega) (by omega)]
    exact h.lanes e he hh hh2
  · exact hrw _ (by omega)

end

end

end X86.Pilot.NC13BodyA

namespace X86.Pilot.NC13BodyA2

open X86.Sym X86.Cfg X86.Code.F.New_call_48a0ed0b X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv
  X86.Pilot.NC13Steps1 X86.Pilot.NC13Steps2 X86.Pilot.NC13Task X86.Pilot.NC13Steps3 X86.Pilot.NC13Steps3b
  X86.Pilot.NC13BodyInv X86.Pilot.NC13BodyKit X86.Pilot.NC13BodyN X86.Pilot.NC13BodyA
open X86.Pilot.GkrMsgModel (addA)

@[expose] public section

section
variable [XHostV]

/-- `SplitEq::lanes` called from the frame , confined (`NC13BodyLanes.lanes_stepW`'s statement). -/
def LanesOkW : Prop :=
  ∀ {k i : Nat} {m : MachineData}, PreX m → EqPre m → ∀ {b task t j : Nat}, Grp m b task t j → eqS m ≠ 0 →
    ∀ {kk : BitVec 64}, kk ∈ [gK m task j, gK m task j * 2, gK m task j * 2 + 1] → ∀ {env : Env} {st : MachineState},
    CallFrame m (SA m) (svWs m) st.data → Stop.Ok env k st (.call lanesL i) →
    rspOf st.data = G m + BitVec.ofNat 64 24 → st.data.regs.get64 .rdi = G m + BitVec.ofNat 64 1056 →
    st.data.regs.get64 .rsi = eqS m → st.data.regs.get64 .rdx = kk → ∀ {X : BitVec 64 → Prop},
    SameOutside m.dmem st.data.dmem X → (∀ p, X p → Wr m p) →
    SpecW (Labels.label lanesL) SplitEqLanes.Pre SplitEqLanes.Wt SplitEqLanes.Post → ∀ {R : MachineState → Prop},
    (∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = G m + BitVec.ofNat 64 32 →
      SameOutside st.data.dmem st'.data.dmem (fun p => (G m).toNat - 744 ≤ p.toNat ∧ p.toNat < (G m).toNat + 24 ∨
        (G m).toNat + 1056 ≤ p.toNat ∧ p.toNat < (G m).toNat + 1184) →
      CallFrame m (SA m) (svWs m) st'.data →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      (∀ e < 8, ∀ c < 2, fwd m st'.data.dmem (1056 + 16 * e + 8 * c) = eqL m kk e c) →
      Eventually (wstep (Wt m)) R st') → Eventually (wstep (Wt m)) R st

/-- The lanes leaf of `wC i`: through `SplitEq::lanes` to its return (286). -/
theorem s270_lanesW {k : Nat} (hL : LanesOkW)
    (hln : SpecW (Labels.label lanesL) SplitEqLanes.Pre SplitEqLanes.Wt SplitEqLanes.Post)
    {m : MachineData} (hpre : PreX m) (heqp : EqPre m) {b task t j i : Nat} {st : MachineState}
    (h : At270 k m b task t j i st) {S : SState} {st1 : MachineState} (hm1 : Match (ET k m t st) S st1.data)
    (hwf : (ET k m t st).WF) (hpc1 : Stop.Ok (ET k m t st) k st1 (.call lanesL 286))
    (kp : keeps S [.rbp, .r15] = true) (dx : S.reg .rdx = some (.reg .rbx)) (si : S.reg .rsi = some (.load 0 56 8))
    (di : S.reg .rdi = some (.ptr 0 1056)) (sp : S.reg .rsp = some (.ptr 0 24)) (r12 : S.reg .r12 = some (.lit i))
    (r13 : S.reg .r13 = some (.ptr 0 1056))
    (r14 : S.reg .r14 = some (.bin .add .W64 (.load 1 8 8) (.bin .shl .W64 (.bin .shl .W64 (.reg .rbx) (.lit 6))
      (.lit 4))))
    (ww : writesWithin S [(0, 24, 32)] = true)
    (hnk : GkrKnown.known m.dmem (onesP m t) (onesN m t) (kH m task j i <<< 4) 16 = false) :
    Eventually (wstep (Wt m)) (At286 k m b task t j i) st1 := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hni := h.ni
  have hgi := hni.gi
  have htc := hgi.tc
  have hgw := hgi.gw
  have ht := hgw.t3
  have hk : Kept m.dmem st.data.dmem := htc.cf.kept
  obtain ⟨hmG, -⟩ := mapG0 hP hk
  obtain ⟨-, hmT, -, -⟩ := treeRA hP hk ht
  obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf ww (by decide) htc.cf
  have hg := grp_of htc ht hgw.jlt
  have hkk : kH m task j i ∈ [gK m task j, gK m task j * 2, gK m task j * 2 + 1] := by
    unfold kH
    split <;> simp
  have hrP : (Sym.load 1 8 8).eval (ET k m t st) = rowsP m t :=
    (load_eq (r := 1) rfl hmT (by decide)).trans (treeWA hP htc.frame ht (by decide))
  refine hL hpre heqp hg hni.eq hkk hcf1 hpc1 ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 24))
    ((hm1.regs .rdi _ di).trans (eval_ptr rfl 1056))
    ((hm1.regs .rsi _ si).trans ((load_eq rfl hmG (by decide)).trans hni.w56))
    ((hm1.regs .rdx _ dx).trans h.rbx) (htc.frame.trans hf1) (fun p hp => wr_lim hP hp) hln
    fun st2 hpc2 hsp2 hf2 hcf2 hcs2 hlanes => .done _ ?_
  have hf12 := hf1.trans hf2
  have hfw : ∀ o, o + 8 ≤ 2368 → 32 ≤ o → (o + 8 ≤ 1056 ∨ 1184 ≤ o) →
      fwd m st2.data.dmem o = fwd m st.data.dmem o := fun o ho h32 h2 =>
    fwd_keep hP hf12 ho fun p hp => by
      rcases hp with hp | hp
      · rw [limX_cons] at hp
        rcases hp with hp | hp
        · simp only at hp
          omega
        · exact absurd hp limX_nil
      · omega
  refine ⟨hpc2, ⟨tc_keep hpre htc hf12 (fun p hp => lanesX_z hP hp) hsp2
    ((hcs2 .rbp rfl).trans ((keep_reg hm1 kp .rbp (by simp)).trans htc.rbp)) hcf2,
    ⟨ht, hgw.jlt, (hfw 64 (by decide) (by decide) (by decide)).trans hgw.w64,
      (hfw 72 (by decide) (by decide) (by decide)).trans hgw.w72,
      (hfw 88 (by decide) (by decide) (by decide)).trans hgw.w88,
      (hfw 176 (by decide) (by decide) (by decide)).trans hgw.w176⟩,
    (hfw 40 (by decide) (by decide) (by decide)).trans hgi.w40,
    (hfw 80 (by decide) (by decide) (by decide)).trans hgi.w80⟩, hni.np, hni.rs, hni.eq,
    (hfw 56 (by decide) (by decide) (by decide)).trans hni.w56,
    (hfw 400 (by decide) (by decide) (by decide)).trans hni.w400,
    (hfw 408 (by decide) (by decide) (by decide)).trans hni.w408, h.i2,
    fun c hc e he c' hc' q hq => (hfw _ (by unfold GkrMsgModel.accOff; omega) (by omega)
      (by unfold GkrMsgModel.accOff; omega)).trans (h.acc c hc e he c' hc' q hq), hnk, hlanes,
    (hcs2 .r12 rfl).trans ((hm1.regs .r12 _ r12).trans rfl),
    (hcs2 .r13 rfl).trans ((hm1.regs .r13 _ r13).trans (eval_ptr rfl 1056)), ?_,
    (hcs2 .r15 rfl).trans ((keep_reg hm1 kp .r15 (by simp)).trans hni.r15)⟩
  rw [hcs2 .r14 rfl, hm1.regs .r14 _ r14]
  show BinOp.apply .add .W64 ((Sym.load 1 8 8).eval (ET k m t st))
    (BinOp.apply .shl .W64 (BinOp.apply .shl .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 6))
      (BitVec.ofNat 64 4)) = _
  rw [hrP, h.rbx, shl6, shl4, addE, ← BitVec.shiftLeft_add]

/-- **Back from a half group's `known`**: in `ones`, the next half group or the group's end; else `lanes`. -/
theorem s270'W {k : Nat} (hp : Placed code k) (hL : LanesOkW)
    (hln : SpecW (Labels.label lanesL) SplitEqLanes.Pre SplitEqLanes.Wt SplitEqLanes.Post) : S270W k := by
  intro m hpre heqp b task t j i st h
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hni := h.ni
  have hgi := hni.gi
  have htc := hgi.tc
  have hgw := hgi.gw
  have ht := hgw.t3
  have hk : Kept m.dmem st.data.dmem := htc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  obtain ⟨eT, hmT, hnT, haT⟩ := treeRA hP hk ht
  have aGT : Apart (G m) 2368 (treesP m + BitVec.ofNat 64 (48 * t)) 48 := by unfold Apart; omega
  have hwf : (ET k m t st).WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmT, hnT⟩, trivial⟩ (by simp [ET, aGT])
  have hm : ∀ i' : Nat, st.data.regs.get64 .r12 = BitVec.ofNat 64 i' →
      Match (ET k m t st) (((init [2368, 48] [(.rsp, .ptr 0 32), (.r12, .lit i')]).withAlign 0 5).withAlias
        (.reg .r13) 1 0) st.data := fun i' h12 => by
    have h0 : Match (ET k m t st) (init [2368, 48] [(.rsp, .ptr 0 32), (.r12, .lit i')]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨htc.rsp.trans (eval_ptr rfl 32).symm, h12, trivial⟩ trivial
        trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)).withAlias ?_
    rw [Env.base_eq (r := 1) rfl]
    show st.data.regs.get64 .r13 = _
    rw [hni.r13]
    simp
  have hg := grp_of htc ht hgw.jlt
  have hkb := kH_bound hP ht h.i2 hni.np
  have hi2 := h.i2
  have hrN : (Sym.load 1 16 8).eval (ET k m t st) = rowsN m t :=
    (load_eq (r := 1) rfl hmT (by decide)).trans (treeWA hP htc.frame ht (by decide))
  have hrx := h.rbx
  have hknown : ∀ c : Bool,
      (SBool.not (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0))).eval (ET k m t st) = c →
      GkrKnown.known m.dmem (onesP m t) (onesN m t) (kH m task j i <<< 4) 16 = c := fun c hc => by
    have h' : (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax))
      (BitVec.ofNat 64 0)) = c := hc
    rw [al_test h.al, Bool.not_not] at h'
    exact h'
  have hlt : (SBool.cmp .ult .W64 (.load 1 16 8) (.bin .shl .W64 (.reg .rbx) (.lit 6))).eval (ET k m t st) = false := by
    show CmpOp.apply .ult .W64 ((Sym.load 1 16 8).eval (ET k m t st))
      (BinOp.apply .shl .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 6)) = false
    rw [hrN, hrx, shl6]
    simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_false_iff_not]
    omega
  have hle : (SBool.or (SBool.cmp .ult .W64 (.bin .sub .W64 (.load 1 16 8) (.bin .shl .W64 (.reg .rbx) (.lit 6)))
      (.lit 63)) (SBool.cmp .eq .W64 (.bin .sub .W64 (.load 1 16 8) (.bin .shl .W64 (.reg .rbx) (.lit 6)))
      (.lit 63))).eval (ET k m t st) = false := by
    show (CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 ((Sym.load 1 16 8).eval (ET k m t st))
        (BinOp.apply .shl .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 6))) (BitVec.ofNat 64 63) ||
      CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 ((Sym.load 1 16 8).eval (ET k m t st))
        (BinOp.apply .shl .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 6))) (BitVec.ofNat 64 63)) = false
    rw [hrN, hrx, shl6, subE]
    have hs : (rowsN m t - kH m task j i <<< 6).toNat = (rowsN m t).toNat - (kH m task j i <<< 6).toNat := by
      rw [BitVec.toNat_sub]
      have := (kH m task j i <<< 6).isLt
      omega
    simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
    refine ⟨?_, ?_⟩
    · rw [hs, BitVec.toNat_ofNat]
      simp only [Width.bits, Nat.reducePow, Nat.reduceMod]
      omega
    · intro he
      have := congrArg BitVec.toNat he
      rw [hs, BitVec.toNat_ofNat] at this
      omega
  obtain rfl | rfl : i = 0 ∨ i = 1 := by have := h.i2; omega
  · ok_split wC0_ok with kp0 ax0 sp0 r120 mem0 rg0 kp1 ax1 sp1 r121 r141 mem1 rg1 kp2 ax2 sp2 r122 r142 mem2 rg2 kp3
      ax3 dx3 si3 di3 sp3 r123 r133 r143 ret3 ww3 rg3
    refine walk_thenW hp wC0 hwf (by walk_ret)
      (allWithin_box wC0 wC0_cw (r := 0) (lo := 0) (hi := 2368) rfl (by decide) (covG hpre.toPre)) h.pc (hm 0 h.r12)
        ⟨fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
      fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
    · -- Known: the second half group.
      have hkn := hknown _ hc.1
      obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf wC_w.1 (by decide) htc.cf
      have hfw : ∀ o, o + 8 ≤ 2368 → fwd m st1.data.dmem o = fwd m st.data.dmem o :=
        fun o ho => fwd_keep hP hf1 ho fun p hp => absurd hp limX_nil
      refine .done _ (.inl ⟨rfl, hpc1, ⟨⟨tc_keep hpre htc hf1 (fun p hp => absurd hp limX_nil)
        ((hm1.regs .rsp _ sp0).trans (eval_ptr rfl 32)) ((keep_reg hm1 kp0 .rbp (by simp)).trans htc.rbp) hcf1,
        ⟨ht, hgw.jlt, (hfw 64 (by decide)).trans hgw.w64, (hfw 72 (by decide)).trans hgw.w72,
          (hfw 88 (by decide)).trans hgw.w88, (hfw 176 (by decide)).trans hgw.w176⟩,
        (hfw 40 (by decide)).trans hgi.w40, (hfw 80 (by decide)).trans hgi.w80⟩, hni.np, hni.rs, hni.eq,
        (hfw 56 (by decide)).trans hni.w56, (hfw 400 (by decide)).trans hni.w400,
        (hfw 408 (by decide)).trans hni.w408, (keep_reg hm1 kp0 .r13 (by simp)).trans hni.r13,
        (keep_reg hm1 kp0 .r15 (by simp)).trans hni.r15⟩, by decide, fun c hc e he c' hc' q hq => ?_,
        (hm1.regs .rax _ ax0).trans rfl, (hm1.regs .r12 _ r120).trans rfl⟩)
      rw [hfw _ (by unfold GkrMsgModel.accOff; omega), h.acc c hc e he c' hc' q hq, accH_succ]
      simp only [halfA, hkn, ↓reduceIte, addA_zA]
    · exact absurd ((Eq.symm hc.1).trans hlt) (by decide)
    · exact absurd ((Eq.symm hc.1).trans hle) (by decide)
    · exact Eventually.monoW (s270_lanesW hL hln hpre heqp h hm1 hwf hpc1 (keepsSub kp3 (by simp)) dx3 si3 di3 sp3 r123
        r133 r143 ww3 (hknown _ hc.2.2.1)) fun _ h' => .inr (.inr h')
  · ok_split wC1_ok with kp0 ax0 bx0 dx0 sp0 r120 mem0 rg0 kp1 ax1 sp1 r121 r141 mem1 rg1 kp2 ax2 sp2 r122 r142 mem2
      rg2 kp3 ax3 dx3 si3 di3 sp3 r123 r133 r143 ret3 ww3 rg3
    refine walk_thenW hp wC1 hwf (by walk_ret)
      (allWithin_box wC1 wC1_cw (r := 0) (lo := 0) (hi := 2368) rfl (by decide) (covG hpre.toPre)) h.pc (hm 1 h.r12)
        ⟨fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
      fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
    · -- Known: the group's end.
      have hkn := hknown _ hc.1
      obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf wC_w.2 (by decide) htc.cf
      have hfw : ∀ o, o + 8 ≤ 2368 → fwd m st1.data.dmem o = fwd m st.data.dmem o :=
        fun o ho => fwd_keep hP hf1 ho fun p hp => absurd hp limX_nil
      have tc1 := tc_next htc fun q hq => htc.cur t j hg (.inr ⟨hni.np, hni.rs⟩) q hq
      refine .done _ (.inr (.inl ⟨rfl, hpc1, tc_keep hpre tc1 hf1 (fun p hp => absurd hp limX_nil)
        ((hm1.regs .rsp _ sp0).trans (eval_ptr rfl 32)) ((keep_reg hm1 kp0 .rbp (by simp)).trans htc.rbp) hcf1,
        ⟨ht, hgw.jlt, (hfw 64 (by decide)).trans hgw.w64, (hfw 72 (by decide)).trans hgw.w72,
          (hfw 88 (by decide)).trans hgw.w88, (hfw 176 (by decide)).trans hgw.w176⟩,
        fun c hc e he c' hc' q hq => ?_, ?_, ?_, (keep_reg hm1 kp0 .r13 (by simp)).trans hni.r13,
        (keep_reg hm1 kp0 .r15 (by simp)).trans hni.r15⟩))
      · rw [hfw _ (by unfold GkrMsgModel.accOff; omega), h.acc c hc e he c' hc' q hq,
          ← accH_two hni.np hni.rs hni.eq, accH_succ m t task j 1 c]
        simp only [halfA, hkn, ↓reduceIte, addA_zA]
      · rw [hm1.regs .rbx _ bx0]
        exact (load_eq rfl hmG (by decide)).trans htc.w48
      · rw [hm1.regs .rdx _ dx0]
        exact (load_eq rfl hmG (by decide)).trans hgi.w40
    · exact absurd ((Eq.symm hc.1).trans hlt) (by decide)
    · exact absurd ((Eq.symm hc.1).trans hle) (by decide)
    · exact Eventually.monoW (s270_lanesW hL hln hpre heqp h hm1 hwf hpc1 (keepsSub kp3 (by simp)) dx3 si3 di3 sp3 r123
        r133 r143 ww3 (hknown _ hc.2.2.1)) fun _ h' => .inr (.inr h')

end

end

end X86.Pilot.NC13BodyA2

namespace X86.Pilot.NC13BodyA3

open X86.Sym X86.Code.F.New_call_48a0ed0b X86.Pilot.NC13BodyInv X86.Pilot.NC13BodyKit X86.Pilot.NC13BodyA2

@[expose] public section

section
variable [XHostV]

/-- **Back from a half group's `known`**: in `ones`, the next half group or the group's end; else `lanes`. -/
theorem s270W {k : Nat} (hp : Placed code k)
    (hln : SpecW (Labels.label lanesL) SplitEqLanes.Pre SplitEqLanes.Wt SplitEqLanes.Post) :
    S270W k :=
  s270'W hp NC13BodyLanes.lanes_stepW hln

end

end

end X86.Pilot.NC13BodyA3
