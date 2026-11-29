module

public import X86.Pilot.ExpandTerm
import all X86.Pilot.ExpandWalks

/-!
# `constraints::expand`'s pool task (`New_call_23`): a term's products

The block's words to YMM0 and YMM1 and `mul_base_unreduced` of the broadcast weight (`vStep` from the column,
`qStep` after `partial`); back from it (`AtM2`, 109), the accumulators the spill XOR the products, the next term's
head (`TH` at `t + 1`) or, after the last, `reduce` (`mStep`).
-/

namespace X86.Pilot.ExpandMul

open X86.Sym X86.Code.F.New_call_23 X86.Pilot.ExpandWalks X86.Pilot.ExpandModel X86.Pilot.ExpandInv
  X86.Pilot.ExpandGeo X86.Pilot.ExpandHead X86.Pilot.ExpandCase X86.Pilot.ExpandLin X86.Pilot.ExpandStore
  X86.Pilot.ExpandCalls2 X86.Pilot.ExpandOdd X86.Pilot.ExpandTerm
open X86.Pilot.VecLanes (lanes4_lane)

@[expose] public section

/-- `mul_base_unreduced`'s factors: YMM0 and YMM1 four words each from `o`. -/
theorem fac_eq [Labels] {d : MachineData} {E : Env} {r o : Nat} (h0 : d.zmms.get512 .mm0 = (ld4 r o).eval E)
    (h1 : d.zmms.get512 .mm1 = (ld4 r (o + 32)).eval E) {e : Nat} (he : e < 8) :
    MulBaseUnreduced.factor d e = (Sym.load r (o + 8 * e) 8).eval E := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 := by omega
  · show (d.zmms.get512 .mm0).extractLsb' (64 * 0) 64 = _
    rw [h0]; exact lanes4_lane E _ _ _ _ (by decide)
  · show (d.zmms.get512 .mm0).extractLsb' (64 * 1) 64 = _
    rw [h0]; exact lanes4_lane E _ _ _ _ (by decide)
  · show (d.zmms.get512 .mm0).extractLsb' (64 * 2) 64 = _
    rw [h0]; exact lanes4_lane E _ _ _ _ (by decide)
  · show (d.zmms.get512 .mm0).extractLsb' (64 * 3) 64 = _
    rw [h0]; exact lanes4_lane E _ _ _ _ (by decide)
  · show (d.zmms.get512 .mm1).extractLsb' (64 * 0) 64 = (Sym.load r (o + 32) 8).eval E
    rw [h1]; exact lanes4_lane E _ _ _ _ (by decide)
  · show (d.zmms.get512 .mm1).extractLsb' (64 * 1) 64 = (Sym.load r (o + 32 + 8) 8).eval E
    rw [h1]; exact lanes4_lane E _ _ _ _ (by decide)
  · show (d.zmms.get512 .mm1).extractLsb' (64 * 2) 64 = (Sym.load r (o + 32 + 16) 8).eval E
    rw [h1]; exact lanes4_lane E _ _ _ _ (by decide)
  · show (d.zmms.get512 .mm1).extractLsb' (64 * 3) 64 = (Sym.load r (o + 32 + 24) 8).eval E
    rw [h1]; exact lanes4_lane E _ _ _ _ (by decide)

/-- An accumulator back in the loop, lane by lane. -/
theorem accLanes [Labels] {E1 E2 : Env} {r : Nat}
    (hl : ∀ l < 4, (Sym.bin .xor .W64 (.load 0 (544 + 8 * (4 * (7 - r) + l)) 8)
      (.load 0 (160 + 8 * (4 * (7 - r) + l)) 8)).eval E1 = E2.vars (4 * r + l)) :
    (accM r).eval E1 = (vz r).eval E2 := by
  have e0 := hl 0 (by decide)
  have e1 := hl 1 (by decide)
  have e2 := hl 2 (by decide)
  have e3 := hl 3 (by decide)
  rw [show 544 + 8 * (4 * (7 - r) + 0) = 544 + 32 * (7 - r) by omega,
    show 160 + 8 * (4 * (7 - r) + 0) = 160 + 32 * (7 - r) by omega, Nat.add_zero] at e0
  rw [show 544 + 8 * (4 * (7 - r) + 1) = 552 + 32 * (7 - r) by omega,
    show 160 + 8 * (4 * (7 - r) + 1) = 168 + 32 * (7 - r) by omega] at e1
  rw [show 544 + 8 * (4 * (7 - r) + 2) = 560 + 32 * (7 - r) by omega,
    show 160 + 8 * (4 * (7 - r) + 2) = 176 + 32 * (7 - r) by omega] at e2
  rw [show 544 + 8 * (4 * (7 - r) + 3) = 568 + 32 * (7 - r) by omega,
    show 160 + 8 * (4 * (7 - r) + 3) = 184 + 32 * (7 - r) by omega] at e3
  unfold accM vz
  simp only [VSym.eval]
  rw [e0, e1, e2, e3]
  rfl

section
variable [Host]

/-- **The block from the column**: `mul_base_unreduced` of term `t`. -/
theorem vStep {k : Nat} (hp : Placed code k) (hmbu : Spec (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.PostS)
    {m : MachineData} (hpre : Pre m) {v t : Nat} (st : MachineState) (hV : AtV k m v t st) :
    Eventually (step1 Host.exe) (AtM2 k m v t) st := by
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
  refine walk_then hp wV hwf (by walk_ret) hV.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf := frW hm1 hwf v_ww (r := 0) (b := FB m) (sz := 896) rfl (by decide)
  refine mbuStep hmbu hpre hpc1 hge hlt (basec_keep hpre (Nat.le_of_lt hlt) (basec_of hB) hf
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
theorem qStep {k : Nat} (hp : Placed code k) (hmbu : Spec (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.PostS)
    {m : MachineData} (hpre : Pre m) {v t : Nat} (st : MachineState) (hQ : AtQ k m v t st) :
    Eventually (step1 Host.exe) (AtM2 k m v t) st := by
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
  refine walk_then hp wQ hwf (by walk_ret) hQ.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf := frW hm1 hwf q_ww (r := 0) (b := FB m) (sz := 896) rfl (by decide)
  refine mbuStep hmbu hpre hpc1 hge hlt (basec_keep hpre (Nat.le_of_lt hlt) (basec_of hB) hf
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
theorem mStep {k : Nat} (hp : Placed code k) (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {v t : Nat} (st : MachineState) (hM : AtM2 k m v t st) :
    Eventually (step1 Host.exe) (fun st' => TH k m v (t + 1) st' ∨ AtR k m v st') st := by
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
  refine walk_then hp wM hwf (by walk_ret) hM.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc, hpc1⟩ => Eventually.mono ?_ fun _ h => .inr h, trivial⟩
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
    refine redStep hred hpre hpc1 hge hlt (basec_keep hpre (Nat.le_of_lt hlt) (basec_of hB) hf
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
