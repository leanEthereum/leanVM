module

public import X86.Cfg.SpecWLiftKit

/-!
# `Terms::lift`'s pool task, every step's writes confined: the runs, the bytes, the stores

The pilot's `iStep` (`field::mul`), `i2Step`, `bStep`, `oStep`, `f1Step` (`memcpy` into the frame), `f2Step`
(`memcpy` into output block `h`), `f3Step`, `exitStep` over `wstep (Wt m)`.
-/

namespace X86.Pilot.LiftSteps2c

open X86.Sym X86.Model X86.Code.F.New_call_31 X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b X86.Pilot.LiftSteps1c X86.Pilot.LiftSteps1e
  X86.Pilot.LiftSteps2 X86.Pilot.LiftSteps2b

@[expose] public section

section
variable [XHost]

/-- **The run's element `j`**: `field::mul(eq_lo[lo + j], e_hi)`. -/
theorem iStepW {k : Nat} (hp : Placed code k) (hfm : SpecW (Labels.label mulL) FieldMul.Pre FieldMul.Wt FieldMul.Post)
    {m : MachineData} (hpre : Pre m) {h i done j : Nat} (st : MachineState) (hJ : AtJ k m h i done j st) :
    Eventually (wstep (Wt m)) (AtJM k m h i done j) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hJ.base
  have hb := hJ.blk
  have hk := hB.cf.kept
  have hs := sep hpre
  have hrf := hJ.rf
  have hjw := hJ.jw
  have hi := hrf.lt
  have hhE : h ≤ eOf m := Nat.le_of_lt hb.lt
  have hz := hpre.loNZ i hi
  have hjl := hjw.jl
  have hrunB : runN m h i done ≤ eqLoN m i - (startN m h i + done) % eqLoN m i := Nat.min_le_left _ _
  have hmod := Nat.mod_lt (startN m h i + done) (Nat.pos_of_ne_zero hz)
  have hix : (startN m h i + done) % eqLoN m i + j < eqLoN m i := by omega
  have hmem : (eqLoP m i, 16 * eqLoN m i) ∈ varObjs m := vRing hi (by simp)
  have hO := hpre.var _ hmem
  have hT : Apart (eqLoP m i) (16 * eqLoN m i) (T m) 2920 := vSep hpre hmem (by simp [fixedObjs])
  have hOO : Apart (eqLoP m i) (16 * eqLoN m i) (outV m (sOf m)) (1024 * (eOf m - sOf m)) :=
    vSep hpre hmem (by simp [fixedObjs])
  let x := (startN m h i + done) % eqLoN m i + j
  have o1 : 16 * x + 16 ≤ 16 * eqLoN m i := by omega
  let E := Env.ofMachine st.data [(G m, 2816), (eqLoP m i + BitVec.ofNat 64 (16 * x), 16)] (fun _ => 0)
    (Host.addrOf (k + 276)).toBitVec
  have m1 := part_ok hO.1 hO.2 hk (b := eqLoP m i + BitVec.ofNat 64 (16 * x)) (n := 16)
    (by rw [part_nat hO.2 o1 (by decide)]; omega) (by rw [part_nat hO.2 o1 (by decide)]; omega)
  have a1 := Apart.part (g_apart hpre hT) (mapG0 hpre hk).2 hO.2 o1 (by decide) (by decide)
  have hwf : E.WF := Env.wf_of ⟨mapG0 hpre hk, m1, trivial⟩ (by simp [E, a1])
  have hmG := (mapG0 hpre hk).1
  have hL0 : ∀ o, o + 8 ≤ 2816 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => ldG rfl hmG ho
  have hL1 : ∀ o, o + 8 ≤ 16 → (Sym.load 1 o 8).eval E = word m.dmem (eqLoP m i + BitVec.ofNat 64 (16 * x + o)) :=
    fun o ho => ldPart hpre hhE hb.frame hk (r := 1) rfl hO.1 hO.2 hT hOO (by omega) ho
  have hm : Match E SI st.data := by
    have h0 : Match E (init [2816, 16] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2816) rfl]; omega)
    show BinOp.apply .add .W64 ((Sym.load 0 192 8).eval E) (BinOp.apply .shl .W64 (st.data.regs.get64 .rbx)
      (BitVec.ofNat 64 4)) = _
    rw [hL0 192 (by decide), hjw.w192, hjw.rbx, shl4N, Env.base_eq (b := eqLoP m i + BitVec.ofNat 64 (16 * x))
      (n := 16) rfl, ofInt0]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [offA]
    congr 2
    omega
  ok_split wI_0 with s0sp s0di s0si s0dx s0cx s015 s0kp s0ret s0ww s0rg
  refine walk_thenW hp wI hwf (by walk_ret)
    (allWithin_box wI wI_w (r := 0) (lo := 0) (hi := 2816) rfl (by decide) (covG hpre)) hJ.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (LW m) := walk_lw hm1 hwf s0ww rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hcf1 : CallFrame m (LiftModel.SA m) (svWs m) st1.data :=
    hB.cf.keep hf1 (fun p hp j hj h => svWs_out hpre p hp j hj h) hm1.df hk1
  have hb1 := blk_keep hpre hb hf1 fun p h => lw_T hpre h
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ s0sp).trans (eval_ptr rfl 24)
  have hPre : FieldMul.Pre st1.data := by
    have kF := hs.kF
    have e24 := g_add hpre (o := 24) (by decide)
    unfold Apart at kF
    refine ⟨(fxF hpre).1.of_kept (hk.trans hk1), (fxF hpre).2, hpre.tAl, ?_, ?_, ?_⟩
    · rw [hsp1]; exact (mapG hpre (hk.trans hk1) (o := 24) (n := 8) (by decide)).1
    · rw [hsp1]; exact (mapG hpre (hk.trans hk1) (o := 24) (n := 8) (by decide)).2
    · rw [hsp1]; unfold Apart; rw [e24]; omega
  refine CallFrame.stepW hcf1 hpc1 hfm hPre (fun _ h => h.elim) (X := fun _ => False)
    (fun d' hq => ⟨fun q _ => by rw [hq.2.2.1],
    hq.2.2.2⟩) (fun _ _ _ _ h => h) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hdx2, hd2, hsv2⟩ := hq
  have hprod : FieldMul.prod st1.data = prodJ m h i done j := by
    rw [prodJ_eq hjl]
    unfold FieldMul.prod FieldMul.a FieldMul.b
    rw [tbl_keep hpre hhE hb1.frame]
    simp only [reg]
    rw [hm1.regs .rsi _ s0si, hm1.regs .rdi _ s0di, hm1.regs .rcx _ s0cx, hm1.regs .rdx _ s0dx, hL1 8 (by decide),
      hL1 0 (by decide), Nat.add_zero, hL0 288 (by decide), hL0 320 (by decide), hjw.w288, hjw.w320]
    rfl
  have av : ∀ o, 32 ≤ o → o + 8 ≤ 2816 → fwd m st2.data.dmem o = fwd m st.data.dmem o := fun o h1 h2 =>
    (fwd_dmem hd2 o).trans (walk_avoid hm1 hwf s0ww rfl (lo := 32) (hi := 2816) (by decide) h1 h2 (by decide))
  have avL : ∀ L : List Nat, (∀ o ∈ L, 32 ≤ o ∧ o + 8 ≤ 2816) →
      ∀ o ∈ L, fwd m st2.data.dmem o = fwd m st.data.dmem o := fun L hL o ho => av o (hL o ho).1 (hL o ho).2
  refine ⟨hpc2, hax.trans (by rw [hprod]), hdx2.trans (by rw [hprod]), ?_,
    jw_keep hjw (avL jwW (by decide)) ((hcs2 .rbx rfl).trans (kp_reg hm1 s0kp .rbx (by simp)))
      ((hcs2 .r13 rfl).trans (kp_reg hm1 s0kp .r13 (by simp))) ((hcs2 .r14 rfl).trans (kp_reg hm1 s0kp .r14 (by simp))),
    rf_keep hrf (avL rfW (by decide)) ((hcs2 .r12 rfl).trans (kp_reg hm1 s0kp .r12 (by simp))),
    outw_dmem hd2 (walk_out hm1 hwf s0ww rfl (by decide) hJ.out), blk_dmem hb1 hd2,
    ⟨rsp_back hsp1 hsp2, (hcs2 .rbp rfl).trans ((kp_reg hm1 s0kp .rbp (by simp)).trans hB.rbp), hcf2,
      cst_dmem hd2 (cst_keep hpre hB.cst hf1 fun p h => h)⟩⟩
  rw [hcs2 .r15 rfl, hm1.regs .r15 _ s015]
  show BinOp.apply .shl .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 4) = _
  rw [hjw.rbx, shl4N]

/-- **Back from the element's `field::mul`**: the product at 1760; no table (to the update), or byte 0. -/
theorem i2StepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h i done j : Nat}
    (st : MachineState) (hM : AtJM k m h i done j st) :
    Eventually (wstep (Wt m)) (fun st' => AtB k m h i done j 0 st' ∨ AtO k m h i done j st') st := by
  have hB := hM.base
  have hb := hM.blk
  have hk := hB.cf.kept
  have hrf := hM.rf
  let E := Env.ofMachine st.data [(G m, 2816)] (fun _ => 0) 0
  have hwf : E.WF := envG hpre hk _ _
  have hm : Match E SM st.data := matchSM hpre hB.rsp _ _
  have hmG := (mapG0 hpre hk).1
  have hL0 : ∀ o, o + 8 ≤ 2816 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => ldG rfl hmG ho
  have e256 : E.load 0 256 8 = BitVec.ofNat 64 (tabN m i) := (hL0 256 (by decide)).trans (hrf.w256.trans (toN _))
  have hcond : ∀ b : Bool, (SBool.cmp .eq .W64 (.load 0 256 8) (.lit 0)).eval E = b → (b = true ↔ tabN m i = 0) := by
    intro b hb'
    rw [← hb', ← decide_eq_true_iff (p := tabN m i = 0)]
    show CmpOp.apply .eq .W64 (E.load 0 256 8) (BitVec.ofNat 64 0) = true ↔ _
    rw [e256, eqN (a := tabN m i) (rgW m i 64).isLt (show 0 < 2 ^ 64 by decide)]
  ok_split wI2_0 with s0sp s0ax s0cx s0kp s01760 s01768 s0ww s0rg
  ok_split wI2_1 with s1sp s1ax s1cx s1si s1dx s1kp s11760 s11768 s1ww s1rg
  -- What both leaves keep.
  have keep : ∀ (S : SState) (st' : MachineState), Match E S st'.data → S.regions = [2816] →
      writesWithin S [(0, 1760, 1776)] = true → kp S [.rbx, .rbp, .r12, .r13, .r14, .r15] = true →
      rspOf st'.data = G m + BitVec.ofNat 64 32 →
      st'.data.regs.get64 .r15 = BitVec.ofNat 64 (16 * j) ∧ JW m h i done j st' ∧ RF m h i st' ∧
        OutW m st'.data.dmem (ringTo m h i (loN m h i + done + j)) ∧ Blk m h st' ∧ Base m st' := by
    intro S st' hm' hrg hww hkp hsp
    have hf := walk_lw hm' hwf hww rfl (by decide)
    have hkeep := walk_keepL hm' hwf hww rfl (L := rfW ++ jwW) (by decide)
    exact ⟨(kp_reg hm' hkp .r15 (by simp)).trans hM.r15,
      jw_keep hM.jw (fun o ho => hkeep o (List.mem_append_right _ ho)) (kp_reg hm' hkp .rbx (by simp))
        (kp_reg hm' hkp .r13 (by simp)) (kp_reg hm' hkp .r14 (by simp)),
      rf_keep hrf (fun o ho => hkeep o (List.mem_append_left _ ho)) (kp_reg hm' hkp .r12 (by simp)),
      walk_out hm' hwf hww rfl (by decide) hM.out, blk_keep hpre hb hf fun p h => lw_T hpre h,
      base_keep hpre hB hf (fun p h => h) hsp (kp_reg hm' hkp .rbp (by simp)) hm'.df (hm'.kept hwf)⟩
  refine walk_thenW hp wI2 hwf (by walk_ret)
    (allWithin_box wI2 wI2_w (r := 0) (lo := 0) (hi := 2816) rfl (by decide) (covG hpre)) hM.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- No table: the weight is zero.
    have h0 := (hcond _ hc.1).mp rfl
    have hr0 : rowsN m i = 0 := by unfold rowsN; rw [h0]; rfl
    obtain ⟨h15, hjw, hrf', hout, hblk, hbase⟩ :=
      keep _ st' hm' s0rg s0ww s0kp ((hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32))
    refine ⟨hpc', ?_, ?_, h15, hjw, hrf', hout, hblk, hbase⟩
    · rw [hm'.regs .rax _ s0ax]; unfold ringT; rw [hr0, foldP_zero]; rfl
    · rw [hm'.regs .rcx _ s0cx]; unfold ringT; rw [hr0, foldP_zero]; rfl
  · -- The byte loop.
    have h0 : tabN m i ≠ 0 := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff] at this
      exact this
    obtain ⟨h15, hjw, hrf', hout, hblk, hbase⟩ :=
      keep _ st' hm' s1rg s1ww s1kp ((hm'.regs .rsp _ s1sp).trans (eval_ptr rfl 32))
    have hw : ∀ o, o + 8 ≤ 2816 → fwd m st'.data.dmem o = (loadSym wI2.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 2816) (by rw [s1rg]; rfl) rfl ho
    refine ⟨hpc', by unfold rowsN; omega, hm'.regs .rsi _ s1si, ?_, ?_, ?_, ?_, ?_, h15, hjw, hrf', hout, hblk,
      hbase⟩
    · rw [hm'.regs .rdx _ s1dx, hL0 224 (by decide), hrf.w224, Nat.mul_zero, BitVec.add_zero]
    · rw [hm'.regs .rax _ s1ax, foldP_zero]; rfl
    · rw [hm'.regs .rcx _ s1cx, foldP_zero]; rfl
    · exact (hw 1760 (by decide)).trans (by rw [s11760]; exact hM.rax)
    · exact (hw 1768 (by decide)).trans (by rw [s11768]; exact hM.rdx)

end

end

end X86.Pilot.LiftSteps2c

namespace X86.Pilot.LiftSteps2d

open X86.Sym X86.Model X86.Code.F.New_call_31 X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b X86.Pilot.LiftSteps1c X86.Pilot.LiftSteps1e
  X86.Pilot.LiftSteps2 X86.Pilot.LiftSteps2b

@[expose] public section

section
variable [XHost]

/-- **`fold_row`'s byte `b`**: table `b`'s entry at the product's byte added; the next byte, or the update. -/
theorem bStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h i done j b : Nat}
    (st : MachineState) (hA : AtB k m h i done j b st) :
    Eventually (wstep (Wt m)) (fun st' => AtB k m h i done j (b + 1) st' ∨ AtO k m h i done j st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hA.base
  have hb := hA.blk
  have hk := hB.cf.kept
  have hrf := hA.rf
  have hi := hrf.lt
  have hbl := hA.bl
  have hhE : h ≤ eOf m := Nat.le_of_lt hb.lt
  have hr16 : rowsN m i ≤ 16 := Nat.min_le_right _ _
  let y := ((prodJ m h i done j).extractLsb' (8 * b) 8).toNat
  have hy : y < 256 := ((prodJ m h i done j).extractLsb' (8 * b) 8).isLt
  have hmem : (tabP m i, 4096 * rowsN m i) ∈ varObjs m := vRing hi (by simp)
  have hO := hpre.var _ hmem
  have hT : Apart (tabP m i) (4096 * rowsN m i) (T m) 2920 := vSep hpre hmem (by simp [fixedObjs])
  have hOO : Apart (tabP m i) (4096 * rowsN m i) (outV m (sOf m)) (1024 * (eOf m - sOf m)) :=
    vSep hpre hmem (by simp [fixedObjs])
  have o1 : 4096 * b + 16 * y + 16 ≤ 4096 * rowsN m i := by omega
  let E := Env.ofMachine st.data [(G m, 2816), (tabP m i + BitVec.ofNat 64 (4096 * b + 16 * y), 16)] (fun _ => 0) 0
  have m1 := part_ok hO.1 hO.2 hk (b := tabP m i + BitVec.ofNat 64 (4096 * b + 16 * y)) (n := 16)
    (by rw [part_nat hO.2 o1 (by decide)]; omega) (by rw [part_nat hO.2 o1 (by decide)]; omega)
  have a1 := Apart.part (g_apart hpre hT) (mapG0 hpre hk).2 hO.2 o1 (by decide) (by decide)
  have hwf : E.WF := Env.wf_of ⟨mapG0 hpre hk, m1, trivial⟩ (by simp [E, a1])
  have hL1 : ∀ o, o + 8 ≤ 16 → (Sym.load 1 o 8).eval E =
      word m.dmem (tabP m i + BitVec.ofNat 64 (4096 * b + 16 * y + o)) :=
    fun o ho => ldPart hpre hhE hb.frame hk (r := 1) rfl hO.1 hO.2 hT hOO (by omega) ho
  have hsi : E.regs .rsi = BitVec.ofNat 64 b := hA.rsi
  have hby : (Sym.loadx 0 1760 (.reg .rsi) 1).eval E = BitVec.ofNat 64 y :=
    ldByte (Env.base_eq rfl) rfl hsi (by omega) (frame_byte hpre hk hA.p0 hA.p1 (by omega)) hy
  have hm : Match E SB st.data := by
    have h0 : Match E (init [2816, 16] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withBound (x := .reg .rsi) (B := 16) ?_).withAlias ?_).withAlign (r := 0) (k := 5)
      (by rw [Env.base_eq (b := G m) (n := 2816) rfl]; omega)
    · show (E.regs .rsi).toNat < 16
      rw [hsi, BitVec.toNat_ofNat]
      omega
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (byS.eval E) = _
      rw [hA.rdx, byS_eval hy hby, Env.base_eq (b := tabP m i + BitVec.ofNat 64 (4096 * b + 16 * y)) (n := 16) rfl,
        ofInt0]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [offA]
  have e12 : E.regs .r12 = BitVec.ofNat 64 (rowsN m i) := hrf.r12
  have hcond : ∀ c : Bool, (SBool.not (SBool.cmp .eq .W64 (.reg .r12) (.bin .add .W64 (.reg .rsi) (.lit 1)))).eval E
      = c → (c = true ↔ b + 1 < rowsN m i) := by
    intro c hc
    rw [← hc]
    show (!CmpOp.apply .eq .W64 (E.regs .r12) (BinOp.apply .add .W64 (E.regs .rsi) (BitVec.ofNat 64 1))) = true ↔ _
    rw [e12, hsi, addN, eqN (show rowsN m i < 2 ^ 64 by omega) (show b + 1 < 2 ^ 64 by omega)]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  have hax : ∀ st' : MachineState, Match E wB.S0 st'.data →
      st'.data.regs.get64 .rax = foldP m i (prodJ m h i done j) (b + 1) 0 := fun st' hm' => by
    ok_split wB_ok with s0ax s0cx s0dx s0si s0mem
    rw [hm'.regs .rax _ s0ax, foldP_succ]
    show BinOp.apply .xor .W64 (st.data.regs.get64 .rax) ((Sym.load 1 0 8).eval E) = _
    rw [xorW, hA.rax, hL1 0 (by decide)]
  have hcx : ∀ st' : MachineState, Match E wB.S0 st'.data →
      st'.data.regs.get64 .rcx = foldP m i (prodJ m h i done j) (b + 1) 1 := fun st' hm' => by
    ok_split wB_ok with s0ax s0cx s0dx s0si s0mem
    rw [hm'.regs .rcx _ s0cx, foldP_succ]
    show BinOp.apply .xor .W64 (st.data.regs.get64 .rcx) ((Sym.load 1 8 8).eval E) = _
    rw [xorW, hA.rcx, hL1 8 (by decide)]
  ok_split wB_ok with s0ax s0cx s0dx s0si s0mem
  ok_split wB_kp with s0sp s0kp s0rg
  refine walk_thenW hp wB hwf (by walk_ret)
    (allWithin_box wB wB_w (r := 0) (lo := 0) (hi := 2816) rfl (by decide) (covG hpre)) hA.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · -- The next byte.
    have hn := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s0mem
    refine ⟨hpc', hn, ?_, ?_, hax st' hm', hcx st' hm', (fwd_dmem hd 1760).trans hA.p0,
      (fwd_dmem hd 1768).trans hA.p1, (kp_reg hm' s0kp .r15 (by simp)).trans hA.r15,
      jw_keep hA.jw (fun o _ => fwd_dmem hd o) (kp_reg hm' s0kp .rbx (by simp)) (kp_reg hm' s0kp .r13 (by simp))
        (kp_reg hm' s0kp .r14 (by simp)),
      rf_keep hrf (fun o _ => fwd_dmem hd o) (kp_reg hm' s0kp .r12 (by simp)), outw_dmem hd hA.out, blk_dmem hb hd,
      base_dmem hB hd ((hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32)) (kp_reg hm' s0kp .rbp (by simp)) hm'.df⟩
    · rw [hm'.regs .rsi _ s0si]
      show BinOp.apply .add .W64 (E.regs .rsi) (BitVec.ofNat 64 1) = _
      rw [hsi, addN]
    · rw [hm'.regs .rdx _ s0dx]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 4096) (st.data.regs.get64 .rdx) = _
      rw [hA.rdx]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, offA, show 4096 * b + 4096 = 4096 * (b + 1) by omega]
  · -- The update.
    have hn : rowsN m i = b + 1 := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_lt] at this
      omega
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s0mem
    refine ⟨hpc', ?_, ?_, (kp_reg hm' s0kp .r15 (by simp)).trans hA.r15,
      jw_keep hA.jw (fun o _ => fwd_dmem hd o) (kp_reg hm' s0kp .rbx (by simp)) (kp_reg hm' s0kp .r13 (by simp))
        (kp_reg hm' s0kp .r14 (by simp)),
      rf_keep hrf (fun o _ => fwd_dmem hd o) (kp_reg hm' s0kp .r12 (by simp)), outw_dmem hd hA.out, blk_dmem hb hd,
      base_dmem hB hd ((hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32)) (kp_reg hm' s0kp .rbp (by simp)) hm'.df⟩
    · rw [hax st' hm', ← hn]
      rfl
    · rw [hcx st' hm', ← hn]
      rfl

end

end

end X86.Pilot.LiftSteps2d

namespace X86.Pilot.LiftSteps2e

open X86.Sym X86.Model X86.Code.F.New_call_31 X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b X86.Pilot.LiftSteps1c X86.Pilot.LiftSteps1e
  X86.Pilot.LiftSteps2 X86.Pilot.LiftSteps2b

@[expose] public section

section
variable [XHost]

/-- **The `out` update** of the run's element `j`: the next element, the next run, the next ring, or the copy-out. -/
theorem oStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h i done j : Nat}
    (st : MachineState) (hO : AtO k m h i done j st) :
    Eventually (wstep (Wt m)) (fun st' => AtJ k m h i done (j + 1) st' ∨ AtD k m h i (done + runN m h i done) st' ∨
      AtR k m h (i + 1) st' ∨ AtE k m h st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hO.base
  have hb := hO.blk
  have hk := hB.cf.kept
  have hrf := hO.rf
  have hjw := hO.jw
  have hi := hrf.lt
  have hne := hrf.ne
  have hdl := hjw.dl
  have hjl := hjw.jl
  have hrunL : runN m h i done ≤ lenN m h i - done := Nat.min_le_right _ _
  have hsl := start_len hne
  have hrE := hpre.rEnd i hi
  have hlo64 : 64 * h ≤ loN m h i := Nat.le_max_left _ _
  have hhi64 : hiN m h i ≤ 64 * h + 64 := Nat.min_le_left _ _
  have hlh : loN m h i + lenN m h i = hiN m h i := by unfold lenN; omega
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = loN m h i - 64 * h + done := ⟨_, rfl⟩
  have hcj : c0 + j < 64 := by omega
  let E := Env.ofMachine st.data [(G m, 2816)] (fun _ => BitVec.ofNat 64 j) 0
  have hwf : E.WF := envG hpre hk _ _
  have hmG := (mapG0 hpre hk).1
  have hL0 : ∀ o, o + 8 ≤ 2816 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => ldG rfl hmG ho
  have hm : Match E (SO c0) st.data := by
    have h0 : Match E (init [2816] [(.rsp, .ptr 0 32), (.r15, .bin .shl .W64 (.var 0) (.lit 4)),
        (.r14, .ptr 0 (736 + 16 * c0))]) st.data := by
      refine match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 32).symm, ?_, ?_, trivial⟩ trivial trivial
        trivial
      · exact hO.r15.trans (by
          show BitVec.ofNat 64 (16 * j) = BinOp.apply .shl .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 4)
          rw [shl4N])
      · exact hjw.r14.trans (by rw [hc0]; exact (eval_ptr rfl _).symm)
    refine (h0.withBound (x := .var 0) (B := 64 - c0) ?_).withAlign (r := 0) (k := 5)
      (by rw [Env.base_eq (b := G m) (n := 2816) rfl]; omega)
    show (BitVec.ofNat 64 j).toNat < 64 - c0
    rw [BitVec.toNat_ofNat]
    omega
  -- The exits' tests.
  have hrun64 : runN m h i done < 2 ^ 64 := by omega
  have eJ : cJ.eval E = decide (j + 1 < runN m h i done) := by
    show CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (E.regs .rbx) (BitVec.ofNat 64 1)) (E.regs .r13) = _
    rw [show E.regs .rbx = _ from hjw.rbx, show E.regs .r13 = _ from hjw.r13, addN,
      ultN (show j + 1 < 2 ^ 64 by omega) hrun64]
  have eD : cD.eval E = decide (done + runN m h i done < lenN m h i) :=
    gtE ((hL0 176 (by decide)).trans hrf.w176) ((hL0 64 (by decide)).trans hjw.w64) (by omega) (by omega)
  have hcr := cond_ring hpre (E := E) hi (x := .load 0 88 8) ((hL0 88 (by decide)).trans hrf.w88)
    ((hL0 112 (by decide)).trans hrf.rw.w112)
  -- The `out` after the update.
  have hupd : ∀ (S : SState) (st' : MachineState), Match E S st'.data → oWr c0 ⟨[], S, .at 0⟩ = true →
      OutW m st'.data.dmem (ringTo m h i (loN m h i + done + j + 1)) ∧ SameOutside st.data.dmem st'.data.dmem (LW m) ∧
        (∀ o ∈ rfW ++ jwW, fwd m st'.data.dmem o = fwd m st.data.dmem o) ∧ Base m st' ∧ Blk m h st' ∧
        st'.data.regs.get64 .rbx = BitVec.ofNat 64 (j + 1) ∧
        st'.data.regs.get64 .r12 = st.data.regs.get64 .r12 ∧ st'.data.regs.get64 .r13 = st.data.regs.get64 .r13 := by
    intro S st' hm' hw
    unfold oWr at hw
    simp only [Bool.and_eq_true, beq_iff_eq] at hw
    obtain ⟨⟨⟨⟨⟨hsp, hbx⟩, hkp⟩, hall⟩, hww⟩, hrg⟩ := hw
    have hww' : writesWithin S [(0, 736 + 16 * c0, 1760)] = true := hww
    have hf := walk_lw hm' hwf hww' rfl (by simp [lwOk] <;> omega)
    have ht : 64 * h + (c0 + j) = loN m h i + done + j := by omega
    have hrx : ∀ w < 2, E.regs (if w = 0 then .rax else .rcx) =
        ringT m i (loN m h i + done + j - rOff m i) w := fun w hw => by
      rw [show loN m h i + done + j - rOff m i = startN m h i + done + j by
        have := lo_start (m := m) (h := h) (i := i) (done + j); omega]
      rcases (show w = 0 ∨ w = 1 by omega) with rfl | rfl
      · exact hO.rax
      · exact hO.rcx
    refine ⟨out_upd hO.out ht (by omega) (by omega)
      (upd_of hm' hwf hww' hrg hall (by omega) hmG hrx), hf, ?_, ?_, blk_keep hpre hb hf fun p h => lw_T hpre h, ?_,
      kp_reg hm' hkp .r12 (by simp), kp_reg hm' hkp .r13 (by simp)⟩
    · intro o ho
      have h1 : o + 8 ≤ 736 := by
        simp only [rfW, jwW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        omega
      exact walk_one hm' hwf hww' rfl (by omega) (by decide) (.inl (by omega)) (by omega)
    · exact base_keep hpre hB hf (fun p h => h) ((hm'.regs .rsp _ hsp).trans (eval_ptr rfl 32))
        (kp_reg hm' hkp .rbp (by simp)) hm'.df (hm'.kept hwf)
    · rw [hm'.regs .rbx _ hbx]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1) = _
      rw [hjw.rbx, addN]
  have hv := o_ok c0 (by omega)
  unfold oOk at hv
  split at hv
  · rename_i l0 l1 l2 l3 hlf
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true] at hv
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs0, hc0'⟩, h014⟩, hs1⟩, hc1⟩, hs2⟩, hc2⟩, hs3⟩, hc3⟩, ⟨⟨⟨hax1, h81⟩, h91⟩, h141⟩,
      ⟨⟨⟨hax2, h82⟩, h92⟩, h142⟩, ⟨⟨⟨hax3, h83⟩, h93⟩, h143⟩⟩, hdx2, hdx3⟩, hw0, hw1, hw2, hw3⟩ := hv
    have wr : ∀ lf : Leaf, oWr c0 lf = true → oWr c0 ⟨[], lf.S, .at 0⟩ = true := fun lf h => h
    refine walk_casesW hp hlf hwf (fun lf hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · rw [hs0]; trivial
      · rw [hs1]; trivial
      · rw [hs2]; trivial
      · rw [hs3]; trivial)
      (fun lf hl => mem_of_allOf (allWithin_box hlf (wO_w c0 (by omega)) (r := 0) (lo := 0) (hi := 2816) rfl (by decide)
        (covG hpre)) hl) hO.pc hm fun lf hl st' ⟨hm', hc, hpc'⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · -- The run's next element.
      rw [hs0] at hpc'
      rw [hc0'] at hc
      have hn : j + 1 < runN m h i done := by
        have := eJ.symm.trans hc.1
        simpa using this
      obtain ⟨hout, -, hkeep, hbase, hblk, hbx, h12, h13⟩ := hupd _ st' hm' (wr _ hw0)
      refine .done _ (.inl ⟨hpc', ⟨hdl, hn, hbx, h13.trans hjw.r13, ?_, (hkeep 64 (by simp [jwW])).trans hjw.w64,
        (hkeep 192 (by simp [jwW])).trans hjw.w192, (hkeep 288 (by simp [jwW])).trans hjw.w288,
        (hkeep 320 (by simp [jwW])).trans hjw.w320⟩,
        rf_keep hrf (fun o ho => hkeep o (List.mem_append_left _ ho)) h12, ?_, hblk, hbase⟩)
      · exact (hm'.regs .r14 _ h014).trans (by rw [hc0]; exact eval_ptr rfl _)
      · rw [show loN m h i + done + (j + 1) = loN m h i + done + j + 1 by omega]
        exact hout
    · -- The next run.
      rw [hs1] at hpc'
      rw [hc1] at hc
      have hd := eD.symm.trans hc.1
      have hj1 : ¬j + 1 < runN m h i done := by
        have := eJ.symm.trans hc.2.1
        simpa using this
      simp only [decide_eq_true_eq] at hd
      obtain ⟨hout, -, hkeep, hbase, hblk, -, h12, -⟩ := hupd _ st' hm' (wr _ hw1)
      have hrf' := rf_keep hrf (fun o ho => hkeep o (List.mem_append_left _ ho)) h12
      refine .done _ (.inr (.inl ⟨hpc', hd, ?_, ?_, ?_, hrf', ?_, hblk, hbase⟩))
      · rw [hm'.regs .rax _ hax1, hL0 64 (by decide), hjw.w64]
      · rw [hm'.regs .r8 _ h81, hL0 176 (by decide), hrf.w176]
      · rw [hm'.regs .r9 _ h91, hL0 168 (by decide), hrf.w168]
      · rw [show loN m h i + (done + runN m h i done) = loN m h i + done + j + 1 by omega]
        exact hout
    · -- The next ring.
      rw [hs2] at hpc'
      rw [hc2] at hc
      have hn := (hcr _ hc.1).mp rfl
      have hd := eD.symm.trans hc.2.1
      have hj1 : ¬j + 1 < runN m h i done := by
        have := eJ.symm.trans hc.2.2.1
        simpa using this
      simp only [decide_eq_false_iff_not] at hd
      obtain ⟨hout, -, hkeep, hbase, hblk, -, -, -⟩ := hupd _ st' hm' (wr _ hw2)
      have hend : loN m h i + done + j + 1 = hiN m h i := by omega
      refine .done _ (.inr (.inr (.inl ⟨hpc', hn, ?_, ?_, ⟨(hkeep 40 (by simp [rfW])).trans hrf.rw.w40,
        (hkeep 80 (by simp [rfW])).trans hrf.rw.w80, (hkeep 112 (by simp [rfW])).trans hrf.rw.w112,
        (hkeep 120 (by simp [rfW])).trans hrf.rw.w120⟩, fun x hx w hw => ?_, hblk, hbase⟩)))
      · rw [hm'.regs .rdx _ hdx2]
        show BinOp.apply .add .W64 (BitVec.ofNat 64 88) ((Sym.load 0 88 8).eval E) = _
        rw [hL0 88 (by decide), hrf.w88, ring_add]
      · rw [hm'.regs .r14 _ h142, hL0 40 (by decide), hrf.rw.w40]
      · rw [hout x hx w hw, hend, ringTo_hi m h i hx]
    · -- The copy-out.
      rw [hs3] at hpc'
      rw [hc3] at hc
      have hn : i + 1 = ringsN m := by
        have := hcr _ hc.1
        simp only [Bool.false_eq_true, false_iff, Nat.not_lt] at this
        omega
      have hd := eD.symm.trans hc.2.1
      have hj1 : ¬j + 1 < runN m h i done := by
        have := eJ.symm.trans hc.2.2.1
        simpa using this
      simp only [decide_eq_false_iff_not] at hd
      obtain ⟨hout, -, hkeep, hbase, hblk, -, -, -⟩ := hupd _ st' hm' (wr _ hw3)
      have hend : loN m h i + done + j + 1 = hiN m h i := by omega
      refine .done _ (.inr (.inr (.inr ⟨hpc', ?_, (hkeep 40 (by simp [rfW])).trans hrf.rw.w40, fun x hx w hw => ?_,
        hblk, hbase⟩)))
      · rw [hm'.regs .r14 _ h143, hL0 40 (by decide), hrf.rw.w40]
      · unfold liftW
        rw [hout x hx w hw, hend, ringTo_hi m h i hx, hn]
  · exact absurd hv (by decide)

end

end

end X86.Pilot.LiftSteps2e

namespace X86.Pilot.LiftSteps2f

open X86.Sym X86.Model X86.Code.F.New_call_31 X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b X86.Pilot.LiftSteps1c X86.Pilot.LiftSteps1e
  X86.Pilot.LiftSteps2 X86.Pilot.LiftSteps2b

@[expose] public section

section
variable [XHost]

/-- **The first copy**: `out` to the scratch at 1760. -/
theorem f1StepW {k : Nat} (hp : Placed code k) (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {h : Nat} (st : MachineState) (hE : AtE k m h st) :
    Eventually (wstep (Wt m)) (AtC1 k m h) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hE.base
  have hb := hE.blk
  have hk := hB.cf.kept
  let E := Env.ofMachine st.data [(G m, 2816)] (fun _ => 0) (Host.addrOf (k + 327)).toBitVec
  have hwf : E.WF := envG hpre hk _ _
  have hm : Match E SM st.data := matchSM hpre hB.rsp _ _
  have hmG := (mapG0 hpre hk).1
  ok_split wF1_0 with s0sp s0di s0si s0dx s0bx s012 s014 s015 s0kp s0ret s0ww s0rg
  refine walk_thenW hp wF1 hwf (by walk_ret)
    (allWithin_box wF1 wF1_w (r := 0) (lo := 0) (hi := 2816) rfl (by decide) (covG hpre)) hE.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (LW m) := walk_lw hm1 hwf s0ww rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hcf1 : CallFrame m (LiftModel.SA m) (svWs m) st1.data :=
    hB.cf.keep hf1 (fun p hp j hj h => svWs_out hpre p hp j hj h) hm1.df hk1
  have hb1 := blk_keep hpre hb hf1 fun p h => lw_T hpre h
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ s0sp).trans (eval_ptr rfl 24)
  have hkm := hk.trans hk1
  have hdst : Memcpy.dst st1.data = G m + BitVec.ofNat 64 1760 := (hm1.regs .rdi _ s0di).trans (eval_ptr rfl 1760)
  have hsrc : Memcpy.src st1.data = G m + BitVec.ofNat 64 736 := (hm1.regs .rsi _ s0si).trans (eval_ptr rfl 736)
  have hlen : Memcpy.len st1.data = 1024 := by
    show (st1.data.regs.get64 .rdx).toNat = 1024
    rw [hm1.regs .rdx _ s0dx]
    rfl
  have hz := zone_nat hpre hsp1
  have e1760 := g_add hpre (o := 1760) (by decide)
  have e736 := g_add hpre (o := 736) (by decide)
  have hP : Memcpy.Pre st1.data := by
    obtain ⟨hzm, hzn⟩ := zone_ok hpre hkm hsp1
    refine ⟨?_, ?_, ?_, ?_, ?_, hzm, hzn, ?_, ?_, ?_, hcf1.df.trans hpre.df⟩
    · rw [hdst, hlen]; exact (mapG hpre hkm (by decide)).1
    · rw [hdst, hlen]; exact (mapG hpre hkm (by decide)).2
    · rw [hsrc, hlen]; exact (mapG hpre hkm (by decide)).1
    · rw [hsrc, hlen]; exact (mapG hpre hkm (by decide)).2
    · rw [hdst, hsrc, hlen]; unfold Apart; rw [e1760, e736]; omega
    · rw [hdst, hlen]; unfold Apart; rw [e1760, hz]; omega
    · rw [hsrc, hlen]; unfold Apart; rw [e736, hz]; omega
    · rw [hsp1, g_add hpre (by decide)]; omega
  have hX : ∀ p, (InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) p ∨ InRange (Memcpy.zone st1.data) 40 p) →
      LW m p := by
    intro p hp
    unfold LW
    rcases hp with hp | hp
    · rw [hdst, hlen, inRange_iff (by rw [e1760]; omega), e1760] at hp
      omega
    · rw [inRange_iff (by rw [hz]; omega), hz] at hp
      omega
  refine CallFrame.stepW hcf1 hpc1 hmc hP (fun p h => .inr (lw_T hpre (hX p h))) (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩)
    (fun p hp j hj h => svWs_out hpre p hp j hj (hX _ h)) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hcopy, -, hf2, hsv2⟩ := hq
  rw [hdst, hsrc, hlen] at hcopy
  have hkm2 := hkm.trans hsv2.2.1
  refine ⟨hpc2, fun x hx w hw => ?_, ?_, ?_, ?_, ?_, blk_keep hpre hb1 hf2 fun p h => lw_T hpre (hX p h),
    ⟨rsp_back hsp1 hsp2, (hcs2 .rbp rfl).trans ((kp_reg hm1 s0kp .rbp (by simp)).trans hB.rbp), hcf2,
      cst_keep hpre (cst_keep hpre hB.cst hf1 fun p h => h) hf2 hX⟩⟩
  · unfold fwd
    rw [show 1760 + 16 * x + 8 * w = 1760 + (16 * x + 8 * w) by omega, ← offA,
      word_of_bytesOf hcopy (mapG hpre hkm (o := 736) (n := 1024) (by decide)).1
        (mapG hpre hkm2 (o := 1760) (n := 1024) (by decide)).1 (o := 16 * x + 8 * w) (by omega), offA]
    show fwd m st1.data.dmem _ = _
    rw [walk_avoid hm1 hwf s0ww rfl (lo := 32) (hi := 2816) (o := 736 + (16 * x + 8 * w)) (by decide) (by omega)
      (by omega) (by decide), show 736 + (16 * x + 8 * w) = 736 + 16 * x + 8 * w by omega]
    exact hE.out x hx w hw
  · rw [hcs2 .rbx rfl, hm1.regs .rbx _ s0bx]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
    rw [hE.r14, addN]
  · exact (hcs2 .r12 rfl).trans ((hm1.regs .r12 _ s012).trans (eval_ptr rfl 1760))
  · rw [hcs2 .r14 rfl, hm1.regs .r14 _ s014]
    show BinOp.apply .add .W64 ((Sym.load 0 96 8).eval E) (BinOp.apply .shl .W64 (st.data.regs.get64 .r14)
      (BitVec.ofNat 64 10)) = _
    rw [ldG rfl hmG (by decide), hB.cst.c96, hE.r14, shl10N]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  · exact (hcs2 .r15 rfl).trans ((hm1.regs .r15 _ s015).trans (eval_ptr rfl 736))

/-- **The second copy**: the scratch to `output[h]`; blocks `s..h + 1` stored. -/
theorem f2StepW {k : Nat} (hp : Placed code k) (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {h : Nat} (st : MachineState) (hC : AtC1 k m h st) :
    Eventually (wstep (Wt m)) (AtC2 k m h) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hC.base
  have hb := hC.blk
  have hk := hB.cf.kept
  have kO := (sep hpre).kO
  have u0 := (fxO hpre).2
  unfold Apart at kO
  unfold NoWrap at u0
  have eh := outV_h hpre hb.ge hb.lt
  have hbnd : 1024 * (h - sOf m) + 1024 ≤ 1024 * (eOf m - sOf m) := by
    have : h - sOf m + 1 ≤ eOf m - sOf m := by have := hb.lt; have := hb.ge; omega
    omega
  let E := Env.ofMachine st.data [(G m, 2816)] (fun _ => 0) (Host.addrOf (k + 331)).toBitVec
  have hwf : E.WF := envG hpre hk _ _
  have hm : Match E SM st.data := matchSM hpre hB.rsp _ _
  ok_split wF2_0 with s0sp s0di s0si s0dx s0kp s0ret s0ww s0rg
  refine walk_thenW hp wF2 hwf (by walk_ret)
    (allWithin_box wF2 wF2_w (r := 0) (lo := 0) (hi := 2816) rfl (by decide) (covG hpre)) hC.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (LW m) := walk_lw hm1 hwf s0ww rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hcf1 : CallFrame m (LiftModel.SA m) (svWs m) st1.data :=
    hB.cf.keep hf1 (fun p hp j hj h => svWs_out hpre p hp j hj h) hm1.df hk1
  have hb1 := blk_keep hpre hb hf1 fun p h => lw_T hpre h
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ s0sp).trans (eval_ptr rfl 24)
  have hkm := hk.trans hk1
  have hdst : Memcpy.dst st1.data = outV m h := (hm1.regs .rdi _ s0di).trans hC.r14
  have hsrc : Memcpy.src st1.data = G m + BitVec.ofNat 64 1760 := (hm1.regs .rsi _ s0si).trans hC.r12
  have hlen : Memcpy.len st1.data = 1024 := by
    show (st1.data.regs.get64 .rdx).toNat = 1024
    rw [hm1.regs .rdx _ s0dx]
    rfl
  have hz := zone_nat hpre hsp1
  have e1760 := g_add hpre (o := 1760) (by decide)
  have hmO : Mapped st1.data.dmem (outV m h) 1024 ∧ NoWrap (outV m h) 1024 :=
    part_ok (fxO hpre).1 (fxO hpre).2 hkm (by omega) (by omega)
  have hP : Memcpy.Pre st1.data := by
    obtain ⟨hzm, hzn⟩ := zone_ok hpre hkm hsp1
    refine ⟨?_, ?_, ?_, ?_, ?_, hzm, hzn, ?_, ?_, ?_, hcf1.df.trans hpre.df⟩
    · rw [hdst, hlen]; exact hmO.1
    · rw [hdst, hlen]; exact hmO.2
    · rw [hsrc, hlen]; exact (mapG hpre hkm (by decide)).1
    · rw [hsrc, hlen]; exact (mapG hpre hkm (by decide)).2
    · rw [hdst, hsrc, hlen]; unfold Apart; rw [eh, e1760]; omega
    · rw [hdst, hlen]; unfold Apart; rw [eh, hz]; omega
    · rw [hsrc, hlen]; unfold Apart; rw [e1760, hz]; omega
    · rw [hsp1, g_add hpre (by decide)]; omega
  have hX : ∀ p, (InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) p ∨ InRange (Memcpy.zone st1.data) 40 p) →
      InRange (outV m h) 1024 p ∨ InRange (T m) 2912 p := by
    intro p hp
    rcases hp with hp | hp
    · rw [hdst, hlen] at hp
      exact .inl hp
    · rw [inRange_iff (by rw [hz]; omega), hz] at hp
      exact .inr ((inRange_iff (by omega)).mpr (by omega))
  have hsvX : ∀ p ∈ svWs m, ∀ j < 8, ¬(InRange (Memcpy.dst st1.data) (Memcpy.len st1.data)
      (LiftModel.SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
      InRange (Memcpy.zone st1.data) 40 (LiftModel.SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)) := by
    intro p hp j hj hin
    have hp1 : p.1 ≤ 48 := by
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have ea : (LiftModel.SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (LiftModel.SA m).toNat + p.1 + j := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    rcases hin with h1 | h1
    · rw [hdst, hlen, inRange_iff (by omega), ea, eh] at h1
      omega
    · rw [inRange_iff (by rw [hz]; omega), ea, hz] at h1
      omega
  refine CallFrame.stepW hcf1 hpc1 hmc hP (fun p hp => (hX p hp).elim (fun h' => .inl (inRange_of_nat u0
        (by rw [inRange_iff (by omega), eh] at h'; omega) (by rw [inRange_iff (by omega), eh] at h'; omega))) .inr)
          (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) hsvX
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hcopy, -, hf2, hsv2⟩ := hq
  rw [hdst, hsrc, hlen] at hcopy
  have hkm2 := hkm.trans hsv2.2.1
  have hnew : ∀ x < 64, ∀ w < 2, word st2.data.dmem (outV m h + BitVec.ofNat 64 (16 * x + 8 * w)) = liftW m h x w := by
    intro x hx w hw
    rw [word_of_bytesOf hcopy (mapG hpre hkm (o := 1760) (n := 1024) (by decide)).1
      (hmO.1.of_kept hsv2.2.1) (o := 16 * x + 8 * w) (by omega), offA]
    show fwd m st1.data.dmem _ = _
    rw [walk_avoid hm1 hwf s0ww rfl (lo := 32) (hi := 2816) (o := 1760 + (16 * x + 8 * w)) (by decide) (by omega)
      (by omega) (by decide), show 1760 + (16 * x + 8 * w) = 1760 + 16 * x + 8 * w by omega]
    exact hC.scr x hx w hw
  obtain ⟨hdone, hfr⟩ := blk_step hpre hb.ge hb.lt hb1.done hb1.frame hf2 hX hnew
  have hcst : Cst m st2.data.dmem := by
    have hc := cst_keep hpre hB.cst hf1 fun p h => h
    have hc1 : ∀ o, (o = 48 ∨ o = 72 ∨ o = 96 ∨ o = 104 ∨ o = 128 ∨ o = 136) →
        fwd m st2.data.dmem o = fwd m st1.data.dmem o := by
      intro o ho
      have e := g_add hpre (o := o) (by omega)
      unfold fwd
      refine keepW hf2 (by rw [e]; omega) fun p hp => ?_
      rw [e]
      rcases hp with hp | hp
      · rw [hdst, hlen, inRange_iff (by omega), eh] at hp
        omega
      · rw [inRange_iff (by rw [hz]; omega), hz] at hp
        omega
    exact ⟨(hc1 48 (by simp)).trans hc.c48, (hc1 72 (by simp)).trans hc.c72, (hc1 96 (by simp)).trans hc.c96,
      (hc1 104 (by simp)).trans hc.c104, (hc1 128 (by simp)).trans hc.c128, (hc1 136 (by simp)).trans hc.c136⟩
  exact ⟨hpc2, hb.ge, hb.lt, (hcs2 .rbx rfl).trans ((kp_reg hm1 s0kp .rbx (by simp)).trans hC.rbx),
    (hcs2 .r15 rfl).trans ((kp_reg hm1 s0kp .r15 (by simp)).trans hC.r15), hfr, hdone,
    ⟨rsp_back hsp1 hsp2, (hcs2 .rbp rfl).trans ((kp_reg hm1 s0kp .rbp (by simp)).trans hB.rbp), hcf2, hcst⟩⟩

/-- **The next block or the exit.** -/
theorem f3StepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h : Nat} (st : MachineState)
    (hC : AtC2 k m h st) : Eventually (wstep (Wt m)) (fun st' => AtH k m (h + 1) st' ∨ EX k m st') st := by
  have hB := hC.base
  have hk := hB.cf.kept
  have heB := hpre.eB
  have hlt := hC.lt
  let E := Env.ofMachine st.data [(G m, 2816)] (fun _ => 0) 0
  have hwf : E.WF := envG hpre hk _ _
  have hm : Match E SM st.data := matchSM hpre hB.rsp _ _
  have hmG := (mapG0 hpre hk).1
  have e104 : (Sym.load 0 104 8).eval E = BitVec.ofNat 64 (eOf m) :=
    (ldG rfl hmG (by decide)).trans (hB.cst.c104.trans (toN _))
  have hcond : ∀ c : Bool, (SBool.not (SBool.cmp .eq .W64 (.reg .rbx) (.load 0 104 8))).eval E = c →
      (c = true ↔ h + 1 ≠ eOf m) := by
    intro c hc
    rw [← hc]
    show (!CmpOp.apply .eq .W64 (st.data.regs.get64 .rbx) ((Sym.load 0 104 8).eval E)) = true ↔ _
    rw [hC.rbx, e104, eqN (a := h + 1) (b := eOf m) (by omega) (by omega)]
    simp
  ok_split wF3_0 with s0sp s0si s0kp s0mem s0rg
  refine walk_thenW hp wF3 hwf (by walk_ret)
    (allWithin_box wF3 wF3_w (r := 0) (lo := 0) (hi := 2816) rfl (by decide) (covG hpre)) hC.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hn := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s0mem
    refine ⟨hpc', (hm'.regs .rsi _ s0si).trans hC.rbx, (kp_reg hm' s0kp .r15 (by simp)).trans hC.r15,
      ⟨by have := hC.ge; omega, by omega, by rw [hd]; exact hC.frame, by rw [hd]; exact hC.done⟩,
      base_dmem hB hd ((hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32)) (kp_reg hm' s0kp .rbp (by simp)) hm'.df⟩
  · have hn : h + 1 = eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff] at this
      omega
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s0mem
    have hb' := base_dmem hB hd ((hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32)) (kp_reg hm' s0kp .rbp (by simp))
      hm'.df
    exact ⟨hpc', hb'.rsp, hb'.rbp, hb'.cf, by rw [hd, ← hn]; exact hC.frame, by rw [hd, ← hn]; exact hC.done⟩

/-- **The exit**: the saves popped, the return. -/
theorem exitStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hX : EX k m st) : Eventually (wstep (Wt m)) (Ret m) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hcf := hX.cf
  have hmS : Mapped st.data.dmem (LiftModel.SA m) 56 :=
    (part_ok (fxK hpre).1 (fxK hpre).2 hcf.kept (by omega) (by omega)).1
  let E := Env.ofMachine st.data [(LiftModel.SA m, 56)] (fun _ => 0) 0
  have hnS : NoWrap (LiftModel.SA m) 56 := by unfold NoWrap; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SX st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  ok_split wX_ok with s0bx s012 s013 s014 s015 s0bp s0sp s0mem
  refine walk_thenW hp wX hwf (by walk_ret)
    (allWithin_cov wX wX_w (fun _ h => by simp at h)) hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s0mem
  have hw : ∀ p ∈ svWs m, word st.data.dmem (LiftModel.SA m + BitVec.ofNat 64 p.1) = p.2 := hcf.words
  refine ⟨exit_ret (sz := 56) (o := 48) rfl hmS (by decide) (hw (48, word m.dmem (rspOf m)) (by simp [svWs])) hpc',
    exit_rsp hm' rfl s0sp (by rw [← sa48 m, BitVec.add_assoc]; rfl),
    fun h' h1 h2 x hx w hw' => ?_, hd ▸ hX.frame.mono fun p h => h,
    exit_saved hm' rfl hmS wX_pops (fun p hp => ?_)
      (fun q hq hn => (hn (by cases q <;> simp_all [calleeSaved, pops])).elim), hd ▸ hcf.kept,
    hm'.df.trans hcf.df⟩
  · rw [hd]
    exact hX.done h' h1 h2 x hx w hw'
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hw (0, m.regs.get64 .rbx) (by simp [svWs])⟩
    · exact ⟨by decide, hw (8, m.regs.get64 .r12) (by simp [svWs])⟩
    · exact ⟨by decide, hw (16, m.regs.get64 .r13) (by simp [svWs])⟩
    · exact ⟨by decide, hw (24, m.regs.get64 .r14) (by simp [svWs])⟩
    · exact ⟨by decide, hw (32, m.regs.get64 .r15) (by simp [svWs])⟩
    · exact ⟨by decide, hw (40, m.regs.get64 .rbp) (by simp [svWs])⟩

end

end

end X86.Pilot.LiftSteps2f
