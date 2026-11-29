module

public import X86.Pilot.LiftSteps2b

/-!
# `stack_open::basis::Terms::lift`'s pool task (`New_call_31`): a run's element

The run's element `j` (`iStep`: `wI`, `eq_lo[lo + j]` a region of its own through the `elS` alias, `field::mul` of it
and `e_hi` through `CallFrame.step`, the product as the model's by `prodJ_eq`); back from `field::mul`, the product
stored at frame 1760, then `fold_row`'s byte loop or, with no table, the `out` update (`i2Step`: `wI2`).
-/

namespace X86.Pilot.LiftSteps2c

open X86.Sym X86.Model X86.Code.F.New_call_31 X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b X86.Pilot.LiftSteps1c X86.Pilot.LiftSteps1e
  X86.Pilot.LiftSteps2 X86.Pilot.LiftSteps2b

@[expose] public section

section
variable [Host]

/-- **The run's element `j`**: `field::mul(eq_lo[lo + j], e_hi)`. -/
theorem iStep {k : Nat} (hp : Placed code k) (hfm : Spec (Labels.label mulL) FieldMul.Pre FieldMul.Post)
    {m : MachineData} (hpre : Pre m) {h i done j : Nat} (st : MachineState) (hJ : AtJ k m h i done j st) :
    Eventually (step1 Host.exe) (AtJM k m h i done j) st := by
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
  refine walk_then hp wI hwf (by walk_ret) hJ.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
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
  refine CallFrame.step hcf1 hpc1 hfm hPre (X := fun _ => False) (fun d' hq => ⟨fun q _ => by rw [hq.2.2.1],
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
theorem i2Step {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h i done j : Nat}
    (st : MachineState) (hM : AtJM k m h i done j st) :
    Eventually (step1 Host.exe) (fun st' => AtB k m h i done j 0 st' ∨ AtO k m h i done j st') st := by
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
  refine walk_then hp wI2 hwf (by walk_ret) hM.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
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
