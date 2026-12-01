module

public import X86.Pilot.ExpandSpec
public import X86.Cfg.SpecWExpandB

/-!
# The expansion's pool task, every step's writes confined: a term, the products, the contract
-/

namespace X86.Pilot.ExpandTerm

open X86.Sym X86.Code.F.New_call_50580ca7 X86.Pilot.ExpandWalks X86.Pilot.ExpandModel X86.Pilot.ExpandInv
  X86.Pilot.ExpandGeo X86.Pilot.ExpandHead X86.Pilot.ExpandCase X86.Pilot.ExpandLin X86.Pilot.ExpandStore
  X86.Pilot.ExpandCalls2 X86.Pilot.ExpandOdd

@[expose] public section

section
variable [XHostV]

/-- **The term head**: the term's block loaded, or by `partial`. -/
theorem tStepW {k : Nat} (hp : Placed code k) (hpart : SpecW (Labels.label partL) Partial.Pre Partial.Wt Partial.Post)
    {m : MachineData} (hpre : Pre m) {v t : Nat} (st : MachineState) (hH : TH k m v t st) :
    Eventually (X86.wstep (Wt m)) (fun st' => AtV k m v t st' ∨ AtQ k m v t st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hH.base
  have hk := hB.fix.kept
  have hge := hH.ge
  have hlt := hH.lt
  have hTW := hH.tw
  obtain ⟨hcl, hbl, hvl⟩ := cb_lt hpre hlt
  have hrows : 8 * bOf m v < rowsOf m := (hpre.items v hge hlt).rows
  have hrl : rowsOf m < 2 ^ 64 := (word m.dmem (rowsP m)).isLt
  obtain ⟨hC, hwf, hm, hL⟩ := tEnv hpre hH
  have hcn : colsN m < 2 ^ 64 := (cw m 16).isLt
  have hcw : tCol m v t < 2 ^ 64 := BitVec.isLt _
  have hlw : colLen m (tCol m v t) < 2 ^ 64 := BitVec.isLt _
  have hl0 : ∀ o, o + 8 ≤ 896 → (Sym.load 0 o 8).eval (ET k m v t st.data) = fwd m st.data.dmem o :=
    fun o ho => load_eq (r := 0) rfl (mapFB hpre hk).1 ho
  have hnc : (Sym.load 0 120 8).eval (ET k m v t st.data) = BitVec.ofNat 64 (colsN m) := by
    rw [hl0 120 (by decide), hB.cst.c120]; exact toN _
  have h152 : (Sym.load 0 152 8).eval (ET k m v t st.data) = BitVec.ofNat 64 (8 * bOf m v + 7) :=
    (hl0 152 (by decide)).trans hTW.w152
  have h13 : (Sym.reg .r13).eval (ET k m v t st.data) = BitVec.ofNat 64 (8 * bOf m v) := hTW.r13
  ok_split andL wT_ok with s1di s1r14 s1si s1dx s1cx s1r8 s1sp s1kp s1ret s1sp' s1ww s1rg
  ok_split andR wT_ok with s2si s2dx s2di s2sp s2kp s2sp' s2ww s2rg
  refine walk_thenW hp wT hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 896) wT wT_w rfl (by decide) (covF hpre)) hH.pc hm
      ⟨fun _ ⟨_, hc, _⟩ => absurd hc.1 fun h => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun _ ⟨_, hc, _⟩ => absurd hc.1 fun h => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have := notUlt hcw hcn hL.col hnc h
    simp [hC.lt] at this
  · -- `partial`.
    have hn := leCond hrl (by omega) hL.rows h13 hc.1
    have hn' : rowsOf m - 8 * bOf m v < 8 := by
      have : rowsOf m - 8 * bOf m v ≤ 7 := of_decide_eq_true hn.symm
      omega
    have hf := frW hm1 hwf s1ww (r := 0) (b := FB m) (sz := 896) rfl (by decide)
    have hB1 : ExpandGeo.BaseC m v st1 := basec_keep hpre (Nat.le_of_lt hlt) (basec_of hB) hf
      (fun p hp => lwLim (by decide) hp) (keeps_reg hm1 s1kp (by simp)) (keeps_reg hm1 s1kp (by simp)) hm1.df
      (hm1.kept hwf)
    have hTW1 : TW m v t st1 := tw_keep hpre hTW hf (fun p hp => cwLim (by decide) hp) (keeps_reg hm1 s1kp (by simp))
      (keeps_reg hm1 s1kp (by simp)) (keeps_reg hm1 s1kp (by simp))
    have hsp1 := spill_of hwf hm1 s1rg s1sp' hL
    have hrsp1 : rspOf st1.data = FB m + BitVec.ofNat 64 88 := (hm1.regs .rsp _ s1sp).trans (eval_ptr rfl 88)
    obtain ⟨hP, hQ⟩ := partGet hpre hlt hrows hn' hC hB1 ((hm1.regs .rdi _ s1di).trans (eval_ptr rfl 160))
      ((hm1.regs .rsi _ s1si).trans hL.dat) (by rw [hm1.regs .rdx _ s1dx, hL.len, lt64 hlw])
      ((hm1.regs .rcx _ s1cx).trans h13)
      (by
        rw [hm1.regs .r8 _ s1r8]
        show BinOp.apply .sub .W64 ((Sym.load 3 0 8).eval (ET k m v t st.data))
          ((Sym.reg .r13).eval (ET k m v t st.data)) = _
        rw [hL.rows, h13, subW _ (by rw [lt64 hrl]; omega), lt64 hrl]) hrsp1
    refine call_leafW hpc1 hpart hP
      (partWin hpre (o := 160) (by decide) ((hm1.regs .rdi _ s1di).trans (eval_ptr rfl 160)) hrsp1) fun st2 hpc2 hsp2 hq
        => .done _ (.inr ?_)
    obtain ⟨hld, hf2, hsv⟩ := hQ st2 hq
    exact ⟨hpc2, hge, hlt, tw_call hpre hTW1 hf2 (fun p hp => pw_cw hp) hsv,
      (hsv.1 .r14 rfl).trans ((hm1.regs .r14 _ s1r14).trans (eval_ptr rfl 160)), hld,
      spill_keep hpre hsp1 hf2 fun p hp => by unfold PW at hp; omega,
      (basec_call hpre (Nat.le_of_lt hlt) hB1 hf2 (fun p hp => cw_lw (pw_cw hp)) hsv).base
        (hsp2.trans (by rw [hrsp1, BitVec.add_assoc]; rfl))⟩
  · have h1 := notUlt (by omega) hlw h152 hL.len h
    have h2 := leCond hrl (by omega) hL.rows h13 hc.2.1
    have h8 := hC.len8
    have : ¬(rowsOf m - 8 * bOf m v ≤ 7) := fun h' => by simp [h'] at h2
    have : ¬(8 * bOf m v + 7 < colLen m (tCol m v t)) := fun h' => by simp [h'] at h1
    omega
  · -- The block in the column.
    have h2 := leCond hrl (by omega) hL.rows h13 hc.2.1
    have hfull : ¬(rowsOf m - 8 * bOf m v ≤ 7) := fun h' => by simp [h'] at h2
    have hf := frW hm' hwf s2ww (r := 0) (b := FB m) (sz := 896) rfl (by decide)
    exact ⟨hpc', hge, hlt, by omega, tw_keep hpre hTW hf (fun p hp => cwLim (by decide) hp)
        (keeps_reg hm' s2kp (by simp)) (keeps_reg hm' s2kp (by simp)) (keeps_reg hm' s2kp (by simp)),
      (hm'.regs .rsi _ s2si).trans hL.dat, (hm'.regs .rdi _ s2di).trans (eval_ptr rfl 160),
      spill_of hwf hm' s2rg s2sp' hL,
      base_keep hpre (Nat.le_of_lt hlt) hB hf (fun p hp => lwLim (by decide) hp)
        ((hm'.regs .rsp _ s2sp).trans (eval_ptr rfl 96)) (keeps_reg hm' s2kp (by simp))
        (keeps_reg hm' s2kp (by simp)) hm'.df (hm'.kept hwf)⟩

end

end

end X86.Pilot.ExpandTerm

namespace X86.Pilot.ExpandMul

open X86.Sym X86.Code.F.New_call_50580ca7 X86.Pilot.ExpandWalks X86.Pilot.ExpandModel X86.Pilot.ExpandInv
  X86.Pilot.ExpandGeo X86.Pilot.ExpandHead X86.Pilot.ExpandCase X86.Pilot.ExpandLin X86.Pilot.ExpandStore
  X86.Pilot.ExpandCalls2 X86.Pilot.ExpandOdd X86.Pilot.ExpandTerm
open X86.Pilot.VecLanes (lanes4_lane)

@[expose] public section

section
variable [XHostV]

/-- **The block from the column**: `mul_base_unreduced` of term `t`. -/
theorem vStepW {k : Nat} (hp : Placed code k)
  (hmbu : SpecW (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS)
    {m : MachineData} (hpre : Pre m) {v t : Nat} (st : MachineState) (hV : AtV k m v t st) :
    Eventually (X86.wstep (Wt m)) (AtM2 k m v t) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hV.base
  have hk := hB.fix.kept
  have hge := hV.ge
  have hlt := hV.lt
  have hTW := hV.tw
  have hC : ColOk m (tCol m v t) (bOf m v) := ((hpre.items v hge hlt).even hTW.even).2.cols t hTW.tl
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have a1 : Apart (FB m) 896 (colData m (tCol m v t) + BitVec.ofNat 64 (64 * bOf m v)) 64 := fbApart hpre hC.dK.symm
  let E := Env.ofMachine st.data [(FB m, 896), (colData m (tCol m v t) + BitVec.ofNat 64 (64 * bOf m v), 64)]
    (fun _ => 0) (Host.addrOf (k + 109)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hC.dMap.of_kept hk, hC.dNw⟩, trivial⟩ (by simp [E, a1])
  have hm : Match E SV st.data := by
    have h0 : Match E (init [896, 64] [(.rsp, .ptr 0 96)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 96).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := FB m) (n := 896) rfl]; omega
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BinOp.apply .mul .W64 (st.data.regs.get64 .r13)
        (BitVec.ofNat 64 8)) = _
      rw [hV.rsi, hTW.r13, mul8, show 8 * (8 * bOf m v) = 64 * bOf m v by omega,
        Env.base_eq (b := colData m (tCol m v t) + BitVec.ofNat 64 (64 * bOf m v)) (n := 64) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
  ok_split wV_ok with v_si v_sp v_kp v_ret v_m0 v_m1 v_ww v_rg
  refine walk_thenW hp wV hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 896) wV wV_w rfl (by decide) (covF hpre)) hV.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf := frW hm1 hwf v_ww (r := 0) (b := FB m) (sz := 896) rfl (by decide)
  refine mbuStepW hmbu hpre hpc1 hge hlt (basec_keep hpre (Nat.le_of_lt hlt) (basec_of hB) hf
      (fun p hp => lwLim (by decide) hp) (keeps_reg hm1 v_kp (by simp)) (keeps_reg hm1 v_kp (by simp)) hm1.df
      (hm1.kept hwf))
    (tw_keep hpre hTW hf (fun p hp => cwLim (by decide) hp) (keeps_reg hm1 v_kp (by simp))
      (keeps_reg hm1 v_kp (by simp)) (keeps_reg hm1 v_kp (by simp)))
    (spill_keep hpre hV.spill hf fun p hp => by have := inLim (lo := 88) (hi := 96) (by decide) hp; omega)
    ((hm1.regs .rsp _ v_sp).trans (eval_ptr rfl 88)) ((hm1.regs .rsi _ v_si).trans (eval_ptr rfl 416))
    ((keeps_reg hm1 v_kp (by simp)).trans hV.rdi) fun e he => ?_
  rw [fac_eq (o := 0) (hm1.vregs _ _ v_m0) (hm1.vregs _ _ v_m1) he, Nat.zero_add,
    loadIn hpre (Nat.le_of_lt hlt) hB.frame hk (r := 1) rfl hC.dMap hC.dNw hC.dK hC.dO (by omega)]
  unfold ld
  simp only [show e < rowsOf m - 8 * bOf m v by have := hV.full; omega, ↓reduceIte]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 64 * bOf m v + 8 * e = 8 * (8 * bOf m v + e) by omega]
  rfl

/-- **The block after `partial`**: `mul_base_unreduced` of term `t`. -/
theorem qStepW {k : Nat} (hp : Placed code k)
  (hmbu : SpecW (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS)
    {m : MachineData} (hpre : Pre m) {v t : Nat} (st : MachineState) (hQ : AtQ k m v t st) :
    Eventually (X86.wstep (Wt m)) (AtM2 k m v t) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hQ.base
  have hk := hB.fix.kept
  have hge := hQ.ge
  have hlt := hQ.lt
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  let E := Env.ofMachine st.data [(FB m, 896)] (fun _ => 0) (Host.addrOf (k + 109)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SQ st.data := by
    have h0 : Match E (init [896] [(.rsp, .ptr 0 96), (.r14, .ptr 0 160)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 96).symm, hQ.r14.trans (eval_ptr rfl 160).symm,
        trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := FB m) (n := 896) rfl]; omega)
  ok_split wQ_ok with q_si q_di q_sp q_kp q_ret q_m0 q_m1 q_ww q_rg
  refine walk_thenW hp wQ hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 896) wQ wQ_w rfl (by decide) (covF hpre)) hQ.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf := frW hm1 hwf q_ww (r := 0) (b := FB m) (sz := 896) rfl (by decide)
  refine mbuStepW hmbu hpre hpc1 hge hlt (basec_keep hpre (Nat.le_of_lt hlt) (basec_of hB) hf
      (fun p hp => lwLim (by decide) hp) (keeps_reg hm1 q_kp (by simp)) (keeps_reg hm1 q_kp (by simp)) hm1.df
      (hm1.kept hwf))
    (tw_keep hpre hQ.tw hf (fun p hp => cwLim (by decide) hp) (keeps_reg hm1 q_kp (by simp))
      (keeps_reg hm1 q_kp (by simp)) (keeps_reg hm1 q_kp (by simp)))
    (spill_keep hpre hQ.spill hf fun p hp => by have := inLim (lo := 88) (hi := 96) (by decide) hp; omega)
    ((hm1.regs .rsp _ q_sp).trans (eval_ptr rfl 88)) ((hm1.regs .rsi _ q_si).trans (eval_ptr rfl 416))
    ((hm1.regs .rdi _ q_di).trans (eval_ptr rfl 160)) fun e he => ?_
  rw [fac_eq (o := 160) (hm1.vregs _ _ q_m0) (hm1.vregs _ _ q_m1) he]
  exact (load_eq (r := 0) rfl hmF (by omega)).trans (hQ.ld8 e he)

/-- **Back from `mul_base_unreduced`**: the next term's head, or `reduce` after the last. -/
theorem mStepW {k : Nat} (hp : Placed code k)
  (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {v t : Nat} (st : MachineState) (hM : AtM2 k m v t st) :
    Eventually (X86.wstep (Wt m)) (fun st' => TH k m v (t + 1) st' ∨ AtR k m v st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hM.base
  have hk := hB.fix.kept
  have hge := hM.ge
  have hlt := hM.lt
  have hTW := hM.tw
  have htl := hTW.tl
  have hLl : (linOf m (cOf m v)).2 < 2 ^ 64 := by
    have h : NoWrap (linOf m (cOf m v)).1 (24 * (linOf m (cOf m v)).2) :=
      ((hpre.items v hge hlt).even hTW.even).2.tNw
    unfold NoWrap at h
    omega
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  let E := Env.ofMachine st.data [(FB m, 896)] (fun _ => 0) (Host.addrOf (k + 208)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hl0 : ∀ o, o + 8 ≤ 896 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o :=
    fun o ho => load_eq (r := 0) rfl hmF ho
  have hm : Match E SM st.data := by
    have h0 : Match E (init [896] [(.rsp, .ptr 0 96)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 96).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := FB m) (n := 896) rfl]; omega)
  have hx : ∀ w < 32, (Sym.bin .xor .W64 (.load 0 (544 + 8 * w) 8) (.load 0 (160 + 8 * w) 8)).eval E =
      accW m (linOf m (cOf m v)) (bOf m v) (t + 1) w := fun w hw => by
    show BinOp.apply .xor .W64 ((Sym.load 0 (544 + 8 * w) 8).eval E) ((Sym.load 0 (160 + 8 * w) 8).eval E) = _
    rw [hl0 _ (by omega), hl0 _ (by omega), hM.spill.acc w hw, hM.out w hw, accW_succ]
    simp only [BinOp.apply, low_W64, ext_W64]
  have hcnd : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r15) (.lit 1)) (.lit 0))).eval E = b →
      b = !decide (t + 1 = (linOf m (cOf m v)).2) := by
    intro b h
    rw [← h]
    show (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0)) = _
    rw [hTW.r15, subW _ (by rw [lt64 (by omega)]; omega), lt64 (by omega)]
    simp only [CmpOp.apply, low_W64]
    rw [bv_beq_ofNat (by omega), show (BitVec.ofNat 64 0).toNat = 0 from rfl]
    congr 1
    exact decide_eq_decide.mpr (by omega)
  ok_split andL wM_ok with a_12 a_15 a_sp a_kp a_mem a_acc
  ok_split andR wM_ok with b_si b_di b_sp b_12 b_kp b_ret b_out b_ww b_rg
  refine walk_thenW hp wM hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 896) wM wM_w rfl (by decide) (covF hpre)) hM.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc, hpc1⟩ => Eventually.monoW ?_ fun _ h => .inr h, trivial⟩
  · -- The next term.
    have hne : t + 1 ≠ (linOf m (cOf m v)).2 := fun h' => by have := hcnd _ hc.1; simp [h'] at this
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf a_mem
    refine ⟨hpc', hge, hlt, ⟨hTW.even, by omega, by unfold fwd; rw [hd]; exact hTW.w96,
      by unfold fwd; rw [hd]; exact hTW.w152, ?_, (keeps_reg hm' a_kp (by simp)).trans hTW.r13, ?_⟩,
      fun r hr => ?_, base_of_dmem hB hd ((hm'.regs .rsp _ a_sp).trans ((eval_ptr rfl 96).trans hB.rsp.symm))
        (keeps_reg hm' a_kp (by simp)) (keeps_reg hm' a_kp (by simp)) hm'.df⟩
    · rw [hm'.regs .r12 _ a_12]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .r12) = _
      rw [hTW.r12]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * t + 16 + 24 = 24 * (t + 1) + 16 by omega]
    · rw [hm'.regs .r15 _ a_15]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1) = _
      rw [hTW.r15, subW _ (by rw [lt64 (by omega)]; omega), lt64 (by omega), Nat.sub_sub]
    · rw [hm'.vregs _ _ (beq_iff_eq.mp (List.all_eq_true.mp a_acc r (List.mem_range.mpr hr)))]
      refine accLanes fun l hl => (hx _ (by omega)).trans ?_
      show _ = accV m v (t + 1) (4 * r + l)
      unfold accV
      congr 1
      omega
  · -- `reduce` after the last term.
    have hL1 : (linOf m (cOf m v)).2 = t + 1 := by
      have := hcnd _ hc.1
      by_cases h' : t + 1 = (linOf m (cOf m v)).2
      · exact h'.symm
      · simp [h'] at this
    have hf := frW hm1 hwf b_ww (r := 0) (b := FB m) (sz := 896) rfl (by decide)
    refine redStepW hred hpre hpc1 hge hlt (basec_keep hpre (Nat.le_of_lt hlt) (basec_of hB) hf
      (fun p hp => lwLim (by decide) hp) (keeps_reg hm1 b_kp (by simp)) (keeps_reg hm1 b_kp (by simp)) hm1.df
      (hm1.kept hwf)) hTW.even ((keepF hpre hf (o := 96) (by decide) fun p hp => outLim (by decide) hp).trans hTW.w96)
      ((hm1.regs .r12 _ b_12).trans ((hl0 128 (by decide)).trans hB.cst.c128))
      ((hm1.regs .rsp _ b_sp).trans (eval_ptr rfl 88)) ((hm1.regs .rsi _ b_si).trans (eval_ptr rfl 160))
      ((hm1.regs .rdi _ b_di).trans (eval_ptr rfl 416)) fun j hj => ?_
    rw [hL1]
    unfold fwd
    rw [hm1.word hwf (r := 0) (sz := 896) (by rw [b_rg]; rfl) rfl (o := 160 + 8 * j) (by omega),
      beq_iff_eq.mp (List.all_eq_true.mp b_out j (List.mem_range.mpr hj))]
    exact hx j hj

end

end

end X86.Pilot.ExpandMul

namespace X86.Pilot.ExpandSpec

open X86.Sym X86.Code.F.New_call_50580ca7 X86.Pilot.ExpandWalks X86.Pilot.ExpandModel X86.Pilot.ExpandInv
  X86.Pilot.ExpandCase X86.Pilot.ExpandCalls2

@[expose] public section

section
variable [XHostV]

/-- **The term loop**: from any term's head, `reduce`'s return. -/
theorem termLoopW {k : Nat} (hp : Placed code k)
  (hpart : SpecW (Labels.label partL) Partial.Pre Partial.Wt Partial.Post)
    (hmbu : SpecW (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS)
    (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post) {m : MachineData} (hpre : Pre m)
      {v t : Nat}
    {st : MachineState} (hH : TH k m v t st) : Eventually (X86.wstep (Wt m)) (AtR k m v) st := by
  refine Sym.loop (tr := X86.wstep (Wt m)) (Q := AtR k m v)
    (fun n st => ∃ t, TH k m v t st ∧ n = (linOf m (cOf m v)).2 - t)
    (fun n st hI => ?_) ⟨t, hH, rfl⟩
  obtain ⟨t, hH, hn⟩ := hI
  have htl := hH.tw.tl
  have after : ∀ s, AtM2 k m v t s → Eventually (X86.wstep (Wt m))
      (fun s' => AtR k m v s' ∨ ∃ n' < n, ∃ t', TH k m v t' s' ∧ n' = (linOf m (cOf m v)).2 - t') s := fun s hM =>
    Eventually.monoW (ExpandMul.mStepW hp hred hpre s hM) fun s' h => h.elim
      (fun hT => .inr ⟨(linOf m (cOf m v)).2 - (t + 1), by omega, t + 1, hT, rfl⟩) .inl
  exact Eventually.bindW (ExpandTerm.tStepW hp hpart hpre st hH) fun s1 h1 => h1.elim
    (fun hV => Eventually.bindW (ExpandMul.vStepW hp hmbu hpre s1 hV) after)
    (fun hQ => Eventually.bindW (ExpandMul.qStepW hp hmbu hpre s1 hQ) after)

/-- **An item**: from its head, the next item's head or the exit. -/
theorem itemStepW {k : Nat} (hp : Placed code k)
  (hpart : SpecW (Labels.label partL) Partial.Pre Partial.Wt Partial.Post)
    (hmbu : SpecW (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS)
    (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post) {m : MachineData} (hpre : Pre m)
      {v : Nat}
    {st : MachineState} (hO : OH k m v st) :
    Eventually (X86.wstep (Wt m)) (fun st' => OH k m (v + 1) st' ∨ EX k m st') st := by
  have store : ∀ s, AtR k m v s → Eventually (X86.wstep (Wt m)) (fun st' => OH k m (v + 1) st' ∨ EX k m st') s :=
    fun s hR => ExpandStore.rStepW hp hpre s hR
  exact Eventually.bindW (ExpandHead.headStepW hp hpre st hO) fun s1 hD =>
    Eventually.bindW (dStepW hp hpre s1 hD) fun s2 h2 => h2.elim
      (fun hJ => Eventually.bindW (ExpandLin.jStepW hp hred hpre s2 hJ) fun s3 h3 => h3.elim
        (fun hT => Eventually.bindW (termLoopW hp hpart hmbu hred hpre hT) store) (store s3))
      (fun hOd => Eventually.bindW (ExpandOdd.oStepW hp hpart hpre s2 hOd) fun s3 h3 => h3.elim
        (ExpandOdd.o2StepW hp hpre s3) (ExpandOdd.o3StepW hp hpre s3))

/-- **The contract**: placed anywhere, the task writes each item's sixteen words, `partial::<F64>`'s,
`mul_base_unreduced`'s (with its frame) and `reduce`'s contracts assumed. -/
theorem specW {k : Nat} (hp : Placed code k) (hpart : SpecW (Labels.label partL) Partial.Pre Partial.Wt Partial.Post)
    (hmbu : SpecW (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS)
    (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post) : SpecW (Host.addrOf k) Pre Wt Post :=
      by
  intro m hpre
  have done : ∀ s, EX k m s → Eventually (X86.wstep (Wt m)) (Ret m) s := fun s hX => ExpandTask.exitStepW hp hpre s hX
  refine Eventually.bindW (ExpandHead.entryW hp hpre) fun st h => h.elim (fun hO => ?_) (done st)
  refine Sym.loop (tr := X86.wstep (Wt m)) (Q := Ret m) (fun n st => ∃ v, OH k m v st ∧ n = eOf m - v)
    (fun n st hI => ?_) ⟨_, hO, rfl⟩
  obtain ⟨v, hO, hn⟩ := hI
  have hlt := hO.lt
  exact Eventually.bindW (itemStepW hp hpart hmbu hred hpre hO) fun s h => h.elim
    (fun hO' => .done _ (.inr ⟨eOf m - (v + 1), by omega, v + 1, hO', rfl⟩))
    fun hX => Eventually.monoW (done s hX) fun _ h => .inl h

end

end

end X86.Pilot.ExpandSpec
