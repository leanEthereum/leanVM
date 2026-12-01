module

public import X86.Pilot.ExpandOdd
public import X86.Cfg.SpecWExpandA

/-!
# The expansion's pool task, every step's writes confined: the linear part, the store, an odd item
-/

namespace X86.Pilot.ExpandLin

open X86.Sym X86.Code.F.New_call_50580ca7 X86.Pilot.ExpandWalks X86.Pilot.ExpandModel X86.Pilot.ExpandInv
  X86.Pilot.ExpandGeo X86.Pilot.ExpandHead X86.Pilot.ExpandCase X86.Pilot.ExpandCalls2

@[expose] public section

section
variable [XHostV]

/-- **The `Lin`'s header**: empty to `reduce` of zeros, else the term loop's head. -/
theorem jStepW {k : Nat} (hp : Placed code k)
  (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {v : Nat} (st : MachineState) (hA : AtJ2 k m v st) :
    Eventually (X86.wstep (Wt m)) (fun st' => TH k m v 0 st' ∨ AtR k m v st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hA.base
  have hk := hB.fix.kept
  have hge := hA.ge
  have hlt := hA.lt
  have hev := hA.even
  obtain ⟨hcl, hbl, hvl⟩ := cb_lt hpre hlt
  have hrows := (hpre.items v hge hlt).rows
  have hrl : rowsOf m < 2 ^ 64 := (word m.dmem (rowsP m)).isLt
  obtain ⟨hmH, hnH, hTH, hOH, hw8, hw16⟩ := hdr hpre hge hlt hev
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have hTH' := hTH
  have hn' := hnH
  unfold Apart at hTH'
  unfold NoWrap at hn'
  let E := Env.ofMachine st.data [(FB m, 896), (linHdr m (cOf m v), 24)] (fun _ => 0) (Host.addrOf (k + 208)).toBitVec
  have a1 : Apart (FB m) 896 (linHdr m (cOf m v)) 24 := by unfold Apart; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hmH.of_kept hk, hnH⟩, trivial⟩ (by simp [E, a1])
  have hm : Match E SJ st.data := by
    have h0 : Match E (init [896, 24] [(.rsp, .ptr 0 96)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 96).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := FB m) (n := 896) rfl]; omega
    · show st.data.regs.get64 .rax = _
      rw [hA.rax, Env.base_eq (b := linHdr m (cOf m v)) (n := 24) rfl]
      exact (BitVec.add_zero _).symm
  have hl8 : (Sym.load 1 8 8).eval E = (linOf m (cOf m v)).1 :=
    (loadIn hpre (Nat.le_of_lt hlt) hB.frame hk rfl hmH hnH hTH hOH (by decide)).trans hw8
  have hl16 : (Sym.load 1 16 8).eval E = BitVec.ofNat 64 (linOf m (cOf m v)).2 := by
    rw [loadIn hpre (Nat.le_of_lt hlt) hB.frame hk rfl hmH hnH hTH hOH (by decide), ← hw16]
    exact toN _
  have hLl : (linOf m (cOf m v)).2 < 2 ^ 64 := by rw [← hw16]; exact BitVec.isLt _
  ok_split andL wJ_ok with s0si s0di s0sp s0r15 s0kp s0ret s0z s0ww s0rg
  ok_split andR wJ_ok with s1r12 s1r13 s1r15 s1sp s1kp s1w152 s1z s1some s1ww s1rg
  have hr13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (bOf m v) := hA.r13
  refine walk_thenW hp wJ hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 896) wJ wJ_w rfl (by decide) (covF hpre)) hA.pc hm
      ⟨fun st1 ⟨hm1, hc, hpc1⟩ => Eventually.monoW ?_ fun _ h => .inr h,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- An empty `Lin`: `reduce` of zeros.
    have hL0 : (linOf m (cOf m v)).2 = 0 := of_decide_eq_true (zCond hLl hl16 hc.1).symm
    have hf := frW hm1 hwf s0ww (r := 0) (b := FB m) (sz := 896) rfl (by decide)
    refine redStepW hred hpre hpc1 hge hlt (basec_keep hpre (Nat.le_of_lt hlt) (basec_of hB) hf
      (fun p hp => lwLim (by decide) hp) (keeps_reg hm1 s0kp (by simp)) (keeps_reg hm1 s0kp (by simp)) hm1.df
      (hm1.kept hwf)) hev ?_ ((keeps_reg hm1 s0kp (by simp)).trans hA.r12)
      ((hm1.regs .rsp _ s0sp).trans (eval_ptr rfl 88)) ((hm1.regs .rsi _ s0si).trans (eval_ptr rfl 160))
      ((hm1.regs .rdi _ s0di).trans (eval_ptr rfl 416)) fun j hj => ?_
    · exact (keepF hpre hf (o := 96) (by decide) fun p hp => outLim (by decide) hp).trans hA.w96
    · rw [hL0, accW_zero]
      unfold fwd
      rw [hm1.word hwf (r := 0) (sz := 896) (by rw [s0rg]; rfl) rfl (o := 160 + 8 * j) (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp jz0 j (List.mem_range.mpr hj))]
      rfl
  · -- The term loop's head.
    have hLp : (linOf m (cOf m v)).2 ≠ 0 := fun h => by
      have := zCond hLl hl16 hc.1
      simp [h] at this
    have hf := frW hm' hwf s1ww (r := 0) (b := FB m) (sz := 896) rfl (by decide)
    have hw : ∀ o, o + 8 ≤ 896 → word st'.data.dmem (FB m + BitVec.ofNat 64 o) = (loadSym wJ.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 896) (by rw [s1rg]; rfl) rfl ho
    refine ⟨hpc', hge, hlt, ⟨hev, Nat.pos_of_ne_zero hLp,
      (keepF hpre hf (o := 96) (by decide) fun p hp => outLim (by decide) hp).trans hA.w96, ?_, ?_, ?_, ?_⟩,
      fun r hr => ?_, base_keep hpre (Nat.le_of_lt hlt) hB hf (fun p hp => lwLim (by decide) hp)
        ((hm'.regs .rsp _ s1sp).trans (eval_ptr rfl 96)) (keeps_reg hm' s1kp (by simp))
        (keeps_reg hm' s1kp (by simp)) hm'.df (hm'.kept hwf)⟩
    · unfold fwd
      rw [hw 152 (by decide), s1w152]
      show BinOp.apply .add .W64 (BinOp.apply .mul .W64 ((Sym.reg .r13).eval E) (BitVec.ofNat 64 8))
        (BitVec.ofNat 64 7) = _
      rw [hr13, mul8]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    · rw [hm'.regs .r12 _ s1r12]
      show BitVec.ofNat 64 16 + (Sym.load 1 8 8).eval E = _
      rw [hl8, BitVec.add_comm]
    · rw [hm'.regs .r13 _ s1r13]
      show BinOp.apply .shl .W64 ((Sym.reg .r13).eval E) (BitVec.ofNat 64 3) = _
      rw [hr13, shl3, lt64 (n := bOf m v) (by omega)]
    · rw [hm'.regs .r15 _ s1r15, hl16]
      rfl
    · have hv := beq_iff_eq.mp (List.all_eq_true.mp jz r (List.mem_range.mpr hr))
      rw [hm'.vregs _ _ hv]
      rfl

end

end

end X86.Pilot.ExpandLin

namespace X86.Pilot.ExpandStore

open X86.Sym X86.Code.F.New_call_50580ca7 X86.Pilot.ExpandWalks X86.Pilot.ExpandModel X86.Pilot.ExpandInv
  X86.Pilot.ExpandGeo X86.Pilot.ExpandHead X86.Pilot.ExpandCase X86.Pilot.ExpandLin

@[expose] public section

section
variable [XHostV]

/-- **Back from `reduce`**: item `v`'s words to its slot; the next item's head or the exit. -/
theorem rStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {v : Nat} (st : MachineState)
    (hR : AtR k m v st) : Eventually (X86.wstep (Wt m)) (fun st' => OH k m (v + 1) st' ∨ EX k m st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hR.base
  have hk := hB.fix.kept
  have hge := hR.ge
  have hlt := hR.lt
  obtain ⟨hcl, hbl, hvl⟩ := cb_lt hpre hlt
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have hld : ∀ o, o + 8 ≤ 896 → (Sym.load 0 o 8).eval (Env.ofMachine st.data [(FB m, 896), (outV m v, 128)]
      (fun _ => 0) 0) = fwd m st.data.dmem o := fun o ho => load_eq (r := 0) rfl hmF ho
  have h96 := (hld 96 (by decide)).trans hR.w96
  obtain ⟨hwf, hm⟩ := matchSlot hpre hge hlt hk hB.rsp (x := outA) (by
    show BinOp.apply .add .W64 ((Sym.load 0 136 8).eval _) (BinOp.apply .shl .W64 ((Sym.load 0 96 8).eval _)
      (BitVec.ofNat 64 7)) = _
    rw [hld 136 (by decide), hB.cst.c136, h96, shl7, lt64 (n := v) hvl]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl)
  ok_split wR_ok2 with h_si h_15 h_sp h_out h_ww h_rg h_kp
  have hc : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.load 0 96 8) (.lit 1)) (.reg .r12))).eval
      (Env.ofMachine st.data [(FB m, 896), (outV m v, 128)] (fun _ => 0) 0) = b → b = !decide (v + 1 = eOf m) :=
    fun b h => nextCond (y := .reg .r12) hlt h96 hR.r12 h
  have common : ∀ st' : MachineState, Match (Env.ofMachine st.data [(FB m, 896), (outV m v, 128)] (fun _ => 0) 0)
      wR.S0 st'.data → Base m (v + 1) st' := fun st' hm' => by
    have hf := frW hm' hwf h_ww (r := 1) (b := outV m v) (sz := 128) rfl (by decide)
    obtain ⟨hmO, hnO, a1, hal⟩ := slot_ok hpre hge hlt hk
    unfold NoWrap at hnO
    refine base_next hpre hge hlt hB hf (fun p hp => .inr ?_) (fun w hw => ?_)
      ((hm'.regs .rsp _ h_sp).trans (eval_ptr rfl 96)) (keeps_reg hm' h_kp (by simp))
      (keeps_reg hm' h_kp (by simp)) hm'.df (hm'.kept hwf)
    · have := inLim (lo := 0) (hi := 128) (by decide) hp
      rw [inRange_iff (by omega)]
      omega
    · rw [hm'.word hwf (r := 1) (sz := 128) (by rw [h_rg]; rfl) rfl (o := 8 * w) (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp h_out w (List.mem_range.mpr hw)), hld _ (by omega)]
      exact hR.res w hw
  refine walk_thenW hp wR hwf (by walk_ret)
    (allWithin_cov wR wR_w (covFO hpre hge hlt rfl (r := 1) rfl (by decide))) hR.pc hm
      ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hne : v + 1 ≠ eOf m := fun h => by have := hc _ hcd.1; simp [h] at this
    refine ⟨hpc', by omega, by omega, ?_, (keeps_reg hm' h_kp (by simp)).trans hR.r12, ?_, common st' hm'⟩
    · rw [hm'.regs .rsi _ h_si]
      show BinOp.apply .add .W64 ((Sym.load 0 96 8).eval _) (BitVec.ofNat 64 1) = _
      rw [h96]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    · exact (hm'.regs .r15 _ h_15).trans ((hld 136 (by decide)).trans hB.cst.c136)
  · have hB' := common st' hm'
    have he : v + 1 = eOf m := by
      have := hc _ hcd.1
      by_cases h : v + 1 = eOf m
      · exact h
      · simp [h] at this
    exact ⟨hpc', hB'.rsp, hB'.fix, he ▸ hB'.frame, he ▸ hB'.done⟩

end

end

end X86.Pilot.ExpandStore

namespace X86.Pilot.ExpandOdd

open X86.Sym X86.Code.F.New_call_50580ca7 X86.Pilot.ExpandWalks X86.Pilot.ExpandModel X86.Pilot.ExpandInv
  X86.Pilot.ExpandGeo X86.Pilot.ExpandHead X86.Pilot.ExpandCase X86.Pilot.ExpandLin X86.Pilot.ExpandStore
  X86.Pilot.ExpandCalls2

@[expose] public section

section
variable [XHostV]

/-- **The odd path's head**: the group's column, its block loaded or by `partial`. -/
theorem oStepW {k : Nat} (hp : Placed code k) (hpart : SpecW (Labels.label partL) Partial.Pre Partial.Wt Partial.Post)
    {m : MachineData} (hpre : Pre m) {v : Nat} (st : MachineState) (hA : AtOdd k m v st) :
    Eventually (X86.wstep (Wt m)) (fun st' => AtO k m v st' ∨ AtO3 k m v st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hA.base
  have hk := hB.fix.kept
  have hge := hA.ge
  have hlt := hA.lt
  have hodd := hA.odd
  obtain ⟨hcl, hbl, hvl⟩ := cb_lt hpre hlt
  have hrows : 8 * bOf m v < rowsOf m := (hpre.items v hge hlt).rows
  have hrl : rowsOf m < 2 ^ 64 := (word m.dmem (rowsP m)).isLt
  obtain ⟨hj, hC, hwf, hm, hl2, hl30, hl38, hl4, hl140, hl0120⟩ := oEnv hpre hA
  have hgn : grN m < 2 ^ 64 := (fw m 40).isLt
  have hcn : colsN m < 2 ^ 64 := (cw m 16).isLt
  have hcw : oCol m v < 2 ^ 64 := (grW m (cOf m v / 2) 0).isLt
  have hlw : colLen m (oCol m v) < 2 ^ 64 := BitVec.isLt _
  have hshr : (Sym.bin .shr .W64 (.reg .rdx) (.lit 1)).eval (EO k m v st.data) = BitVec.ofNat 64 (cOf m v / 2) :=
    (congrArg (BinOp.apply .shr .W64 · (BitVec.ofNat 64 1)) hA.rdx).trans (shr1 hcl)
  have h8b : (Sym.bin .shl .W64 (.reg .r13) (.lit 3)).eval (EO k m v st.data) = BitVec.ofNat 64 (8 * bOf m v) := by
    show BinOp.apply .shl .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 3) = _
    rw [hA.r13, shl3, lt64 (n := bOf m v) (by omega)]
  have hb7 : (Sym.bin .add .W64 (.bin .shl .W64 (.reg .r13) (.lit 3)) (.lit 7)).eval (EO k m v st.data) =
      BitVec.ofNat 64 (8 * bOf m v + 7) := add7 (by omega) _ hA.r13
  have hcol : (Sym.load 2 0 8).eval (EO k m v st.data) = BitVec.ofNat 64 (oCol m v) := hl2.trans (toN _)
  ok_split andL wO_ok with s2di s2si s2dx s2cx s2r8 s2r13 s2sp s2kp s2ret s2ww s2rg
  ok_split andR wO_ok with s3si s3dx s3r13 s3sp s3kp s3mem s3rg
  refine walk_thenW hp wO hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 896) wO wO_w rfl (by decide) (covF hpre)) hA.pc hm
      ⟨fun _ ⟨_, hc, _⟩ => absurd hc.1 fun h => ?_,
    fun _ ⟨_, hc, _⟩ => absurd hc.1 fun h => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
    fun _ ⟨_, hc, _⟩ => absurd hc.1 fun h => ?_, fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have := notUlt (by omega) hgn hshr hl140 h
    simp [hj] at this
  · have := notUlt hcw hcn hcol hl0120 h
    simp [hC.lt] at this
  · -- `partial`.
    have hn := leCond hrl (by omega) hl4 h8b hc.1
    have hn' : rowsOf m - 8 * bOf m v < 8 := by
      have : rowsOf m - 8 * bOf m v ≤ 7 := of_decide_eq_true hn.symm
      omega
    have hf := frW hm1 hwf s2ww (r := 0) (b := FB m) (sz := 896) rfl (by decide)
    have hB1 : ExpandGeo.BaseC m v st1 := basec_keep hpre (Nat.le_of_lt hlt) (basec_of hB) hf
      (fun p hp => lwLim (by decide) hp) (keeps_reg hm1 s2kp (by simp)) (keeps_reg hm1 s2kp (by simp)) hm1.df
      (hm1.kept hwf)
    have hrsp1 : rspOf st1.data = FB m + BitVec.ofNat 64 88 := (hm1.regs .rsp _ s2sp).trans (eval_ptr rfl 88)
    obtain ⟨hP, hQ⟩ := partGet hpre hlt hrows hn' hC hB1 ((hm1.regs .rdi _ s2di).trans (eval_ptr rfl 160))
      ((hm1.regs .rsi _ s2si).trans hl30) (by rw [hm1.regs .rdx _ s2dx, hl38, lt64 hlw])
      ((hm1.regs .rcx _ s2cx).trans h8b)
      (by
        rw [hm1.regs .r8 _ s2r8]
        show BinOp.apply .sub .W64 ((Sym.load 4 0 8).eval (EO k m v st.data))
          ((Sym.bin .shl .W64 (.reg .r13) (.lit 3)).eval (EO k m v st.data)) = _
        rw [hl4, h8b, subW _ (by rw [lt64 hrl]; omega), lt64 hrl]) hrsp1
    refine call_leafW hpc1 hpart hP
      (partWin hpre (o := 160) (by decide) ((hm1.regs .rdi _ s2di).trans (eval_ptr rfl 160)) hrsp1) fun st2 hpc2 hsp2 hq
        => .done _ (.inr ?_)
    obtain ⟨hld, hf2, hsv⟩ := hQ st2 hq
    exact ⟨hpc2, hge, hlt, hodd, hld, (hsv.1 .r12 rfl).trans ((keeps_reg hm1 s2kp (by simp)).trans hA.r12),
      (hsv.1 .r15 rfl).trans ((keeps_reg hm1 s2kp (by simp)).trans hA.r15),
      (keepF hpre hf2 (o := 96) (by decide) fun p hp => by unfold PW at hp; omega).trans
        ((keepF hpre hf (o := 96) (by decide) fun p hp => outLim (by decide) hp).trans hA.w96),
      (basec_call hpre (Nat.le_of_lt hlt) hB1 hf2 (fun p hp => cw_lw (pw_cw hp)) hsv).base
        (hsp2.trans (by rw [hrsp1, BitVec.add_assoc]; rfl))⟩
  · have h1 := notUlt (by omega) hlw hb7 hl38 h
    have h2 := leCond hrl (by omega) hl4 h8b hc.2.1
    have h8 := hC.len8
    have : ¬(rowsOf m - 8 * bOf m v ≤ 7) := fun h' => by simp [h'] at h2
    have : ¬(8 * bOf m v + 7 < colLen m (oCol m v)) := fun h' => by simp [h'] at h1
    omega
  · -- The block in the column.
    have h2 := leCond hrl (by omega) hl4 h8b hc.2.1
    have hfull : ¬(rowsOf m - 8 * bOf m v ≤ 7) := fun h' => by simp [h'] at h2
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s3mem
    exact ⟨hpc', hge, hlt, hodd, by omega, (hm'.regs .rsi _ s3si).trans hl30, (hm'.regs .r13 _ s3r13).trans h8b,
      (keeps_reg hm' s3kp (by simp)).trans hA.r12, (keeps_reg hm' s3kp (by simp)).trans hA.r15,
      by unfold fwd; rw [hd]; exact hA.w96,
      base_of_dmem hB hd ((hm'.regs .rsp _ s3sp).trans ((eval_ptr rfl 96).trans hB.rsp.symm))
        (keeps_reg hm' s3kp (by simp)) (keeps_reg hm' s3kp (by simp)) hm'.df⟩

/-- **The odd path's store from the block**: the words interleaved with zeros, the next head or the exit. -/
theorem o2StepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {v : Nat} (st : MachineState)
    (hO : AtO k m v st) : Eventually (X86.wstep (Wt m)) (fun st' => OH k m (v + 1) st' ∨ EX k m st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hO.base
  have hk := hB.fix.kept
  have hge := hO.ge
  have hlt := hO.lt
  have hodd := hO.odd
  obtain ⟨hcl, hbl, hvl⟩ := cb_lt hpre hlt
  obtain ⟨hj, hC⟩ : cOf m v / 2 < grN m ∧ ColOk m (oCol m v) (bOf m v) := (hpre.items v hge hlt).odd hodd
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  obtain ⟨hmO, hnO, a1, hal⟩ := slot_ok hpre hge hlt hk
  have dK := hC.dK
  have dO := hC.dO
  have d0 := hC.dNw
  have u0 := hpre.oNw
  have hb := outV_base hpre hge hlt
  unfold Apart at dK dO
  unfold NoWrap at d0 u0
  have hn' := hnO
  unfold NoWrap at hn'
  have a2 : Apart (FB m) 896 (colData m (oCol m v) + BitVec.ofNat 64 (64 * bOf m v)) 64 := by unfold Apart; omega
  have a3 : Apart (colData m (oCol m v) + BitVec.ofNat 64 (64 * bOf m v)) 64 (outV m v) 128 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(FB m, 896), (colData m (oCol m v) + BitVec.ofNat 64 (64 * bOf m v), 64),
    (outV m v, 128)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hC.dMap.of_kept hk, hC.dNw⟩, ⟨hmO, hnO⟩, trivial⟩ (by simp [E, a1, a2, a3])
  have hl0 : ∀ o, o + 8 ≤ 896 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o :=
    fun o ho => load_eq (r := 0) rfl hmF ho
  have hm : Match E SO2 st.data := by
    have h0 : Match E (init [896, 64, 128] [(.rsp, .ptr 0 96)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 96).symm, trivial⟩ trivial trivial trivial
    refine (((h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_).withAlias ?_).withAlign (r := 2) (k := 5) ?_
    · rw [Env.base_eq (b := FB m) (n := 896) rfl]; omega
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BinOp.apply .mul .W64 (st.data.regs.get64 .r13)
        (BitVec.ofNat 64 8)) = _
      rw [hO.rsi, hO.r13, mul8, show 8 * (8 * bOf m v) = 64 * bOf m v by omega,
        Env.base_eq (b := colData m (oCol m v) + BitVec.ofNat 64 (64 * bOf m v)) (n := 64) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BinOp.apply .shl .W64 ((Sym.load 0 96 8).eval E)
        (BitVec.ofNat 64 7)) = _
      rw [hO.r15, hl0 96 (by decide), hO.w96, shl7, lt64 (n := v) hvl, Env.base_eq (b := outV m v) (n := 128) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · rw [Env.base_eq (b := outV m v) (n := 128) rfl]; exact hal
  have h96 := (hl0 96 (by decide)).trans hO.w96
  ok_split wO2_ok2 with h_si h_15 h_sp h_kp h_out h_ww h_rg
  have common : ∀ st' : MachineState, Match E wO2.S0 st'.data →
      (v + 1 ≠ eOf m → st'.pc = Host.addrOf (k + 25)) → (v + 1 = eOf m → st'.pc = Host.addrOf (k + 224)) →
      OH k m (v + 1) st' ∨ EX k m st' := fun st' hm' hpc hpcX => by
    have hf := frW2 hm' hwf h_ww (r0 := 0) (r1 := 2) rfl rfl (by simp)
    refine storeNext hpre hge hlt hB hf (fun p hp => oddX hpre hge hlt hp (by decide)) (fun w hw => ?_)
      ((hm'.regs .rsp _ h_sp).trans (eval_ptr rfl 96)) (keeps_reg hm' h_kp (by simp)) (keeps_reg hm' h_kp (by simp))
      hm'.df (hm'.kept hwf) hpc hpcX ?_ ((keeps_reg hm' h_kp (by simp)).trans hO.r12)
      ((hm'.regs .r15 _ h_15).trans hO.r15)
    · obtain ⟨j, hj⟩ : ∃ j, w = 2 * j ∨ w = 2 * j + 1 := ⟨w / 2, by omega⟩
      have hjo := List.all_eq_true.mp h_out j (List.mem_range.mpr (by omega))
      rcases hj with rfl | rfl
      · rw [show 8 * (2 * j) = 16 * j by omega,
          hm'.word hwf (r := 2) (sz := 128) (by rw [h_rg]; rfl) rfl (o := 16 * j) (by omega),
          beq_iff_eq.mp (andL hjo), (expandW_odd hodd j).1,
          loadIn hpre (Nat.le_of_lt hlt) hB.frame hk (r := 1) rfl hC.dMap hC.dNw hC.dK hC.dO (by omega)]
        unfold ld
        simp only [show j < rowsOf m - 8 * bOf m v by have := hO.full; omega, ↓reduceIte]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 64 * bOf m v + 8 * j = 8 * (8 * bOf m v + j) by omega]
        rfl
      · rw [show 8 * (2 * j + 1) = 16 * j + 8 by omega,
          hm'.word hwf (r := 2) (sz := 128) (by rw [h_rg]; rfl) rfl (o := 16 * j + 8) (by omega),
          beq_iff_eq.mp (andR hjo), (expandW_odd hodd j).2]
        rfl
    · rw [hm'.regs .rsi _ h_si]
      show BinOp.apply .add .W64 ((Sym.load 0 96 8).eval E) (BitVec.ofNat 64 1) = _
      rw [h96]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  have hc : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.load 0 96 8) (.lit 1)) (.reg .r12))).eval E =
      b → b = !decide (v + 1 = eOf m) := fun b h => nextCond (y := .reg .r12) hlt h96 hO.r12 h
  refine walk_thenW hp wO2 hwf (by walk_ret)
    (allWithin_cov wO2 wO2_w (covFO hpre hge hlt rfl (r := 2) rfl (by decide))) hO.pc hm
      ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hcd, hpc'⟩ => .done _ ?_, trivial⟩
  · refine common st' hm' (fun _ => hpc') fun he => ?_
    have := hc _ hcd.1
    simp [he] at this
  · refine common st' hm' (fun hne => ?_) fun _ => hpc'
    have := hc _ hcd.1
    simp [hne] at this

/-- **The odd path's store after `partial`**: the frame's words interleaved with zeros, the next head or the exit. -/
theorem o3StepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {v : Nat} (st : MachineState)
    (hO : AtO3 k m v st) : Eventually (X86.wstep (Wt m)) (fun st' => OH k m (v + 1) st' ∨ EX k m st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hO.base
  have hk := hB.fix.kept
  have hge := hO.ge
  have hlt := hO.lt
  have hodd := hO.odd
  obtain ⟨hcl, hbl, hvl⟩ := cb_lt hpre hlt
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have hl0 : ∀ o, o + 8 ≤ 896 → (Sym.load 0 o 8).eval (Env.ofMachine st.data [(FB m, 896), (outV m v, 128)]
      (fun _ => 0) 0) = fwd m st.data.dmem o := fun o ho => load_eq (r := 0) rfl hmF ho
  have h96 := (hl0 96 (by decide)).trans hO.w96
  obtain ⟨hwf, hm⟩ := matchSlot hpre hge hlt hk hB.rsp (x := outR) (by
    show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BinOp.apply .shl .W64 ((Sym.load 0 96 8).eval _)
      (BitVec.ofNat 64 7)) = _
    rw [hO.r15, h96, shl7, lt64 (n := v) hvl]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl)
  ok_split wO3_ok2 with h_si h_15 h_sp h_kp h_out h_ww h_rg
  have common : ∀ st' : MachineState, Match (Env.ofMachine st.data [(FB m, 896), (outV m v, 128)] (fun _ => 0) 0)
      wO3.S0 st'.data → (v + 1 ≠ eOf m → st'.pc = Host.addrOf (k + 25)) →
      (v + 1 = eOf m → st'.pc = Host.addrOf (k + 224)) → OH k m (v + 1) st' ∨ EX k m st' := fun st' hm' hpc hpcX => by
    have hf := frW2 hm' hwf h_ww (r0 := 0) (r1 := 1) rfl rfl (by simp)
    refine storeNext hpre hge hlt hB hf (fun p hp => oddX hpre hge hlt hp (by decide)) (fun w hw => ?_)
      ((hm'.regs .rsp _ h_sp).trans (eval_ptr rfl 96)) (keeps_reg hm' h_kp (by simp)) (keeps_reg hm' h_kp (by simp))
      hm'.df (hm'.kept hwf) hpc hpcX ?_ ((keeps_reg hm' h_kp (by simp)).trans hO.r12)
      ((hm'.regs .r15 _ h_15).trans hO.r15)
    · obtain ⟨j, hj⟩ : ∃ j, w = 2 * j ∨ w = 2 * j + 1 := ⟨w / 2, by omega⟩
      have hjo := List.all_eq_true.mp h_out j (List.mem_range.mpr (by omega))
      rcases hj with rfl | rfl
      · rw [show 8 * (2 * j) = 16 * j by omega,
          hm'.word hwf (r := 1) (sz := 128) (by rw [h_rg]; rfl) rfl (o := 16 * j) (by omega),
          beq_iff_eq.mp (andL hjo), (expandW_odd hodd j).1, hl0 _ (by omega)]
        exact hO.ld8 j (by omega)
      · rw [show 8 * (2 * j + 1) = 16 * j + 8 by omega,
          hm'.word hwf (r := 1) (sz := 128) (by rw [h_rg]; rfl) rfl (o := 16 * j + 8) (by omega),
          beq_iff_eq.mp (andR hjo), (expandW_odd hodd j).2]
        rfl
    · rw [hm'.regs .rsi _ h_si]
      show BinOp.apply .add .W64 ((Sym.load 0 96 8).eval _) (BitVec.ofNat 64 1) = _
      rw [h96]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  have hc : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.load 0 96 8) (.lit 1)) (.reg .r12))).eval
      (Env.ofMachine st.data [(FB m, 896), (outV m v, 128)] (fun _ => 0) 0) = b → b = !decide (v + 1 = eOf m) :=
    fun b h => nextCond (y := .reg .r12) hlt h96 hO.r12 h
  refine walk_thenW hp wO3 hwf (by walk_ret)
    (allWithin_cov wO3 wO3_w (covFO hpre hge hlt rfl (r := 1) rfl (by decide))) hO.pc hm
      ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hcd, hpc'⟩ => .done _ ?_, trivial⟩
  · refine common st' hm' (fun _ => hpc') fun he => ?_
    have := hc _ hcd.1
    simp [he] at this
  · refine common st' hm' (fun hne => ?_) fun _ => hpc'
    have := hc _ hcd.1
    simp [hne] at this

end

end

end X86.Pilot.ExpandOdd
