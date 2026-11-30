module

public import X86.Cfg.SpecWLiftKit

/-!
# `Terms::lift`'s pool task, every step's writes confined: the prologue, `memset`, the patterns

The pilot's `entry`, `memsetStep`, `zStep`, `pStep`, `fStep`, `gtStep`, `cStep` (`field::mul`, which writes
nothing) over `wstep (Wt m)`.
-/

namespace X86.Pilot.LiftSteps1

open X86.Sym X86.Code.F.New_call_31 X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo X86.Pilot.LiftLemmas

@[expose] public section

section
variable [XHost]

/-- **The entry**: the pushes, the frame, the closure's copies; the first block's head, or no blocks. -/
theorem entryW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (wstep (Wt m)) (fun st => AtH k m (sOf m) st ∨ EX k m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hT := fxK hpre
  have hs := sep hpre
  have hSA : Mapped m.dmem (LiftModel.SA m) 56 ∧ NoWrap (LiftModel.SA m) 56 :=
    part_ok hT.1 hT.2 (Kept.refl _) (by omega) (by omega)
  let E0 := Env.ofMachine m [(LiftModel.SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := Env.wf_of ⟨hSA, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match E0 SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa48 m)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_regs with hsp1 hdi1 hsi1 hdx1 hrg1
  refine walk_thenW hp wE hwf0 (by walk_ret)
    (allWithin_box wE wE_w (r := 0) (lo := 0) (hi := 48) rfl (by decide) (covSA hpre)) rfl hm0
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hcf1, hrsp1, hrbp1, hf1⟩ := push_cf hpre hm1
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hrdi1 : st1.data.regs.get64 .rdi = clOf m := hm1.regs .rdi _ hdi1
  have hrsi1 : st1.data.regs.get64 .rsi = m.regs.get64 .rsi := hm1.regs .rsi _ hsi1
  have hrdx1 : st1.data.regs.get64 .rdx = m.regs.get64 .rdx := hm1.regs .rdx _ hdx1
  have hmG := mapG0 hpre hk1
  have hC := fxC hpre
  have kC := hs.kC
  unfold Apart at kC
  have c0 := hC.2
  unfold NoWrap at c0
  let EP := Env.ofMachine st1.data [(G m, 2816), (clOf m, 40)] (fun _ => 0) 0
  have a1 : Apart (G m) 2816 (clOf m) 40 := by unfold Apart; omega
  have hwfP : EP.WF := Env.wf_of ⟨hmG, ⟨hC.1.of_kept hk1, hC.2⟩, trivial⟩ (by simp [EP, a1])
  have hcl1 : ∀ o, o + 8 ≤ 40 → (Sym.load 1 o 8).eval EP = cw m o := fun o ho => by
    have e : (clOf m + BitVec.ofNat 64 o).toNat = (clOf m).toNat + o := toNat_add_ofNat _ _ (by omega)
    refine (load_eq (r := 1) rfl (hC.1.of_kept hk1) ho).trans (keepW hf1 (by rw [e]; omega) fun p hp => ?_)
    rw [inRange_iff (by rw [BitVec.add_zero]; omega), BitVec.add_zero] at hp
    rw [e]
    omega
  have hmP : Match EP SP st1.data := by
    have h0 : Match EP (init [2816, 40] [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)]) st1.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp1.trans (eval_ptr rfl 32).symm, hrdi1.trans (ptr0 rfl).symm, trivial⟩
        trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2816) rfl]; omega)
  ok_split wP_0 with s0sp s0kp s0ww s0rg
  ok_split wP_1 with s1sp s115 s1si s1kp s148 s172 s196 s1104 s1128 s1136 s1ww s1rg
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval EP = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb, show (Sym.reg .rsi).eval EP = _ from hrsi1, show (Sym.reg .rdx).eval EP = _ from hrdx1]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  -- What the prologue's walk keeps: the saves and the return address, the frame's writes inside the stack.
  have keep : ∀ (S : SState) (st' : MachineState) (lim : List (Nat × Nat × Nat)), Match EP S st'.data →
      writesWithin S lim = true → lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 2816)) = true →
      CallFrame m (LiftModel.SA m) (svWs m) st'.data ∧ SameOutside m.dmem st'.data.dmem (InRange (T m) 2912) := by
    intro S st' lim hm' hw hl
    have hf := hm'.sameOutside_within hwfP hw
    have hX : ∀ q : BitVec 64, (∃ p ∈ lim, ∃ b sz, EP.regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < b.toNat + p.2.2) → (G m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat + 2816 := by
      intro q ⟨p, hp, b, sz, hb, h1, h2⟩
      have hq := List.all_eq_true.mp hl p hp
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
      rw [show EP.regions = [(G m, 2816), (clOf m, 40)] from rfl, hq.1] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      omega
    refine ⟨hcf1.keep hf (fun p hp j hj h => svWs_G hpre p hp j hj (hX _ h)) hm'.df (hm'.kept hwfP),
      (hf1.trans hf).mono fun q hq => ?_⟩
    rw [inRange_iff (by omega)]
    rcases hq with hq | hq
    · rw [inRange_iff (by rw [BitVec.add_zero]; omega), BitVec.add_zero] at hq
      omega
    · have := hX q hq
      omega
  refine walk_thenW hp wP hwfP (by walk_ret)
    (allWithin_box wP wP_w (r := 0) (lo := 0) (hi := 2816) rfl (by decide) (covG hpre)) hpc1 hmP
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- No blocks.
    have hes := (hcond _ hc.1).mp rfl
    obtain ⟨hcf, hfr⟩ := keep _ st' _ hm' s0ww (by decide)
    exact ⟨hpc', (hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32),
      (kp_reg hm' s0kp .rbp (by simp)).trans hrbp1, hcf, hfr.mono fun q hq => .inr hq,
      fun h' h1 h2 => absurd h2 (by omega)⟩
  · -- The first block's head.
    have hlt : sOf m < eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    obtain ⟨hcf, hfr⟩ := keep _ st' _ hm' s1ww (by decide)
    have hw : ∀ o, o + 8 ≤ 2816 → fwd m st'.data.dmem o = (loadSym wP.S1.mem 0 o 8).eval EP :=
      fun o ho => hm'.word hwfP (r := 0) (sz := 2816) (by rw [s1rg]; rfl) rfl ho
    refine ⟨hpc', (hm'.regs .rsi _ s1si).trans (hrsi1.trans (toN _)), (hm'.regs .r15 _ s115).trans (eval_ptr rfl 736),
      ⟨Nat.le_refl _, hlt, hfr.mono fun q hq => .inr hq, fun h' h1 h2 => absurd h2 (by omega)⟩,
      ⟨(hm'.regs .rsp _ s1sp).trans (eval_ptr rfl 32), (kp_reg hm' s1kp .rbp (by simp)).trans hrbp1, hcf,
        ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
    · exact (hw 48 (by decide)).trans (by rw [s148]; exact hcl1 0 (by decide))
    · exact (hw 72 (by decide)).trans (by rw [s172]; exact hcl1 24 (by decide))
    · exact (hw 96 (by decide)).trans (by rw [s196]; exact hcl1 32 (by decide))
    · exact (hw 104 (by decide)).trans (by rw [s1104]; exact hrdx1)
    · exact (hw 128 (by decide)).trans (by rw [s1128]; exact hcl1 8 (by decide))
    · exact (hw 136 (by decide)).trans (by rw [s1136]; exact hcl1 16 (by decide))


/-! ## `memset` -/

/-- **`out` zeroed**: from the block's head, `h` saved at 40, `memset(out, 0, 1024)`. -/
theorem memsetStepW {k : Nat} (hp : Placed code k)
  (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    {m : MachineData} (hpre : Pre m) {h : Nat} (st : MachineState) (hH : AtH k m h st) :
    Eventually (wstep (Wt m)) (AtZ k m h) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hH.base
  have hk := hB.cf.kept
  have hT := fxK hpre
  let E := Env.ofMachine st.data [(G m, 2816)] (fun _ => 0) (Host.addrOf (k + 30)).toBitVec
  have hwf : E.WF := envG hpre hk _ _
  have hm : Match E SM st.data := matchSM hpre hB.rsp _ _
  ok_split wM_ok with hdx hsi hdi hsp h40 hww
  ok_split wM_kp with hret hkp hrg
  refine walk_thenW hp wM hwf (by walk_ret)
    (allWithin_box wM wM_w (r := 0) (lo := 0) (hi := 2816) rfl (by decide) (covG hpre)) hH.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (LW m) := walk_lw hm1 hwf hww rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hcf1 : CallFrame m (LiftModel.SA m) (svWs m) st1.data :=
    hB.cf.keep hf1 (fun p hp j hj h => svWs_out hpre p hp j hj h) hm1.df hk1
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)
  have hdst : Memset.dst st1.data = G m + BitVec.ofNat 64 736 := (hm1.regs .rdi _ hdi).trans hH.r15
  have hlen : Memset.len st1.data = 1024 := by
    show (st1.data.regs.get64 .rdx).toNat = 1024
    rw [hm1.regs .rdx _ hdx]
    rfl
  have hbyte : Memset.byte st1.data = 0 := by
    unfold Memset.byte
    rw [show reg st1.data .rsi = BitVec.ofNat 64 0 from hm1.regs .rsi _ hsi]
    decide
  have hz : (Memset.zone st1.data).toNat = (G m).toNat - 16 := by
    unfold Memset.zone
    rw [hsp1, BitVec.toNat_sub, g_add hpre (by decide), BitVec.toNat_ofNat]
    omega
  have hkm := hk.trans hk1
  have hP : Memset.Pre st1.data := by
    obtain ⟨hmO, hnO⟩ := mapG hpre hkm (o := 736) (n := 1024) (by decide)
    have e736 := g_add hpre (o := 736) (by decide)
    have hzk := part_ok (b := Memset.zone st1.data) (n := 48) hT.1 hT.2 hkm (by omega) (by omega)
    refine ⟨?_, ?_, hzk.1, hzk.2, ?_, ?_, hcf1.df.trans hpre.df⟩
    · rw [hdst, hlen]; exact hmO
    · rw [hdst, hlen]; exact hnO
    · rw [hdst, hlen]; unfold Apart; rw [e736, hz]; omega
    · rw [hsp1, g_add hpre (by decide)]; omega
  refine CallFrame.stepW hcf1 hpc1 hms hP (fun p h => .inr (lw_T hpre (ms_lw hpre hdst hlen hsp1 h)))
    (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩)
    (fun p hp j hj h => svWs_out hpre p hp j hj (ms_lw hpre hdst hlen hsp1 h)) fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  obtain ⟨hz2, -, hf2, hsv2⟩ := hq
  have hX2 : ∀ p, (InRange (Memset.dst st1.data) (Memset.len st1.data) p ∨ InRange (Memset.zone st1.data) 40 p) →
      LW m p := fun p h => ms_lw hpre hdst hlen hsp1 h
  rw [hdst, hlen, hbyte] at hz2
  have hmO := (mapG hpre (hkm.trans hsv2.2.1) (o := 736) (n := 1024) (by decide)).1
  refine .done _ ⟨hpc2, ?_, fun x hx w hw => ?_, blk_keep hpre (blk_keep hpre hH.blk hf1 fun p h => lw_T hpre h) hf2
    fun p h => lw_T hpre (hX2 p h), ⟨rsp_back hsp1 hsp2, ?_, hcf2,
      cst_keep hpre (cst_keep hpre hB.cst hf1 fun p h => h) hf2 hX2⟩⟩
  · have e40 := g_add hpre (o := 40) (by decide)
    have e736 := g_add hpre (o := 736) (by decide)
    unfold fwd
    rw [keepW hf2 (by rw [e40]; omega) fun p hp => by
      rcases hp with hp | hp
      · rw [hdst, hlen, inRange_iff (by rw [e736]; omega), e736] at hp
        rw [e40]
        omega
      · rw [inRange_iff (by rw [hz]; omega), hz] at hp
        rw [e40]
        omega]
    rw [hm1.word hwf (r := 0) (sz := 2816) (by rw [hrg]; rfl) rfl (o := 40) (by decide), h40]
    exact hH.rsi
  · unfold fwd
    rw [show 736 + 16 * x + 8 * w = 736 + (16 * x + 8 * w) by omega, ← offA]
    exact word_zero_of hz2 hmO (by omega)
  · exact (hcs2 .rbp rfl).trans ((kp_reg hm1 hkp .rbp (by simp)).trans hB.rbp)

/-! ## The patternsW' start -/

/-- **Past `memset`**: no patterns (to the rings), or the first pattern's head. -/
theorem zStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h : Nat} (st : MachineState)
    (hZ : AtZ k m h st) : Eventually (wstep (Wt m)) (fun st' => AtP k m h 0 st' ∨ AtR0 k m h st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hZ.base
  have hk := hB.cf.kept
  obtain ⟨hwf, hm, hld⟩ := envA hpre hZ.blk hB 0
  let E := Env.ofMachine st.data [(G m, 2816), (termsP m, 72)] (fun _ => 0) 0
  have hP := fxP hpre
  have h40 : E.load 1 40 8 = BitVec.ofNat 64 (patsN m) := (hld 40 (by decide)).trans (toN _)
  have hpn : patsN m < 2 ^ 64 := (tw m 40).isLt
  have hcond : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 40 8) (.load 1 40 8)) (.lit 0)).eval E = b →
      (b = true ↔ patsN m = 0) := by
    intro b hb
    simp only [SBool.eval, Sym.eval, h40, eqz hpn] at hb
    rw [← hb, decide_eq_true_iff]
  ok_split wA_0 with s0sp s0kp s0mem s0rg
  ok_split wA_1 with s1sp s1bx s1kp s156 s1ww s1rg
  refine walk_thenW hp wA hwf (by walk_ret)
    (allWithin_box wA wA_w (r := 0) (lo := 0) (hi := 2816) rfl (by decide) (covG hpre)) hZ.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- No patterns.
    have h0 := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s0mem
    refine ⟨hpc', (fwd_dmem hd 40).trans hZ.w40, fun x hx w hw => ?_, blk_dmem hZ.blk hd,
      base_dmem hB hd ((hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32)) (kp_reg hm' s0kp .rbp (by simp)) hm'.df⟩
    rw [ringAcc_zero, h0, patAcc_zero, fwd_dmem hd]
    exact hZ.out x hx w hw
  · -- The first pattern.
    have h0 : patsN m ≠ 0 := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff] at this
      exact this
    have hf := walk_lw hm' hwf s1ww rfl (by decide)
    refine ⟨hpc', by omega, ?_, ⟨?_, ?_⟩, fun x hx w hw => ?_, blk_keep hpre hZ.blk hf fun p h => lw_T hpre h,
      base_keep hpre hB hf (fun p h => h) ((hm'.regs .rsp _ s1sp).trans (eval_ptr rfl 32))
        (kp_reg hm' s1kp .rbp (by simp)) hm'.df (hm'.kept hwf)⟩
    · rw [hm'.regs .rbx _ s1bx, hld 32 (by decide)]
      unfold patA patsP
      rw [Nat.mul_zero, BitVec.add_zero]
    · rw [walk_avoid hm' hwf s1ww rfl (lo := 40) (hi := 48) (by decide) (Nat.le_refl _) (by decide) (by decide)]
      exact hZ.w40
    · unfold fwd
      rw [hm'.word hwf (r := 0) (sz := 2816) (by rw [s1rg]; rfl) rfl (o := 56) (by decide), s156]
      exact patEnd_eval (hld 32 (by decide)) h40
    · rw [walk_out hm' hwf s1ww rfl (by decide) hZ.out x hx w hw, patAcc_zero]

end

end

end X86.Pilot.LiftSteps1

namespace X86.Pilot.LiftSteps1b

open X86.Sym X86.Model X86.Code.F.New_call_31 X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1

@[expose] public section

section
variable [XHost]

/-- **A pattern's head**: no claims (`g = 0`, to the test), or the claim loop's start. -/
theorem pStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h p : Nat} (st : MachineState)
    (hP : AtP k m h p st) : Eventually (wstep (Wt m)) (fun st' => AtC k m h p 0 st' ∨ AtG k m h p st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hP.base
  have hb := hP.blk
  have hk := hB.cf.kept
  have hlt := hP.lt
  obtain ⟨hwf, hm⟩ := envQ hpre hlt hB hP.rbx 0
  let E := Env.ofMachine st.data [(G m, 2816), (termsP m, 72), (patA m p, 1048)] (fun _ => 0) 0
  have hpat : ∀ o, o + 8 ≤ 1048 → (Sym.load 2 o 8).eval E = ptW m p o :=
    fun o ho => ldPat hpre (Nat.le_of_lt hb.lt) hb.frame hk hlt rfl ho
  have hterm : ∀ o, o + 8 ≤ 72 → (Sym.load 1 o 8).eval E = tw m o :=
    fun o ho => loadIn hpre (Nat.le_of_lt hb.lt) hb.frame hk (r := 1) rfl (fxR hpre).1 (fxR hpre).2 (sep hpre).kR.symm
      (sep hpre).oR.symm ho
  have h16 : E.load 2 16 8 = BitVec.ofNat 64 (pcN m p) := (hpat 16 (by decide)).trans (toN _)
  have hcn : pcN m p < 2 ^ 64 := (ptW m p 16).isLt
  have hcond : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 2 16 8) (.load 2 16 8)) (.lit 0)).eval E = b →
      (b = true ↔ pcN m p = 0) := by
    intro b hb'
    simp only [SBool.eval, Sym.eval, h16, eqz hcn] at hb'
    rw [← hb', decide_eq_true_iff]
  ok_split wQ_0 with s0sp s0si s08 s010 s0kp s0mem s0rg
  ok_split wQ_1 with s1sp s1si s1di s18 s110 s112 s114 s115 s1kp s164 s1192 s1ww s1rg
  have h40 : (Sym.load 0 40 8).eval E = BitVec.ofNat 64 h :=
    (ldG rfl (mapG0 hpre hk).1 (by decide)).trans hP.pw.w40
  refine walk_thenW hp wQ hwf (by walk_ret)
    (allWithin_box wQ wQ_w (r := 0) (lo := 0) (hi := 2816) rfl (by decide) (covG hpre)) hP.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- No claims.
    have h0 := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s0mem
    have hg : gP m p h = 0 := by unfold gP; rw [h0]; rfl
    refine ⟨hpc', hlt, (kp_reg hm' s0kp .rbx (by simp)).trans hP.rbx, ?_, ?_,
      ⟨(fwd_dmem hd 40).trans hP.pw.w40, (fwd_dmem hd 56).trans hP.pw.w56⟩, outw_dmem hd hP.out, blk_dmem hb hd,
      base_dmem hB hd ((hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32)) (kp_reg hm' s0kp .rbp (by simp)) hm'.df⟩
    · rw [hm'.regs .r8 _ s08]; unfold gHi; rw [hg]; rfl
    · rw [hm'.regs .r10 _ s010]; unfold gLo; rw [hg]; rfl
  · -- The claim loop.
    have h0 : pcN m p ≠ 0 := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff] at this
      exact this
    have hf := walk_lw hm' hwf s1ww rfl (by decide)
    have hw : ∀ o, o + 8 ≤ 2816 → fwd m st'.data.dmem o = (loadSym wQ.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 2816) (by rw [s1rg]; rfl) rfl ho
    have c64 : fwd m st'.data.dmem 64 = patA m p := (hw 64 (by decide)).trans (by rw [s164]; exact hP.rbx)
    have c192 : fwd m st'.data.dmem 192 = pcP m p :=
      (hw 192 (by decide)).trans (by rw [s1192]; exact hpat 8 (by decide))
    refine ⟨hpc', hlt, by omega, (kp_reg hm' s1kp .rbx (by simp)).trans hP.rbx, (hm'.regs .rdi _ s1di).trans
      (hpat 8 (by decide)), (hm'.regs .rsi _ s1si).trans h40, hm'.regs .r14 _ s114, ?_, ?_,
      ⟨c64, c192, (hm'.regs .r12 _ s112).trans (hpat 16 (by decide)),
        (hm'.regs .r15 _ s115).trans (hterm 16 (by decide))⟩,
      ⟨(walk_avoid hm' hwf s1ww rfl (lo := 40) (hi := 64) (by decide) (Nat.le_refl _) (by decide) (by decide)).trans
        hP.pw.w40, (walk_avoid hm' hwf s1ww rfl (lo := 40) (hi := 64) (by decide) (by decide) (by decide)
        (by decide)).trans hP.pw.w56⟩,
      walk_out hm' hwf s1ww rfl (by decide) hP.out, blk_keep hpre hb hf fun p h => lw_T hpre h,
      base_keep hpre hB hf (fun p h => h) ((hm'.regs .rsp _ s1sp).trans (eval_ptr rfl 32))
        (kp_reg hm' s1kp .rbp (by simp)) hm'.df (hm'.kept hwf)⟩
    · rw [hm'.regs .r8 _ s18, gAcc_zero]; rfl
    · rw [hm'.regs .r10 _ s110, gAcc_zero]; rfl


/-! ## Back from `field::mul` -/

/-- **Back from a claim's `field::mul`**: the product added to `g`; the next claim, or the `g` test. -/
theorem fStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h p r : Nat} (st : MachineState)
    (hF : AtF k m h p r st) :
    Eventually (wstep (Wt m)) (fun st' => AtC k m h p (r + 1) st' ∨ AtG k m h p st') st := by
  have hB := hF.base
  have hb := hF.blk
  have hk := hB.cf.kept
  let E := Env.ofMachine st.data [(G m, 2816)] (fun _ => 0) 0
  have hwf : E.WF := envG hpre hk _ _
  have hm : Match E SM st.data := matchSM hpre hB.rsp _ _
  have hmG := (mapG0 hpre hk).1
  ok_split wF_0 with s0sp s0bx s0si s0di s08 s010 s014 s0kp s0mem s0rg
  have hld : ∀ o, o + 8 ≤ 2816 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => ldG rfl hmG ho
  have v8 : ∀ st' : MachineState, Match E wF.S0 st'.data →
      st'.data.regs.get64 .r8 = (gAcc m p h (r + 1)).extractLsb' 64 64 := fun st' hm' => by
    rw [hm'.regs .r8 _ s08, gAcc_hold hF.hold]
    show BinOp.apply .xor .W64 (st.data.regs.get64 .r13) (st.data.regs.get64 .rdx) = _
    rw [xorW, hF.r13, hF.rdx]
  have v10 : ∀ st' : MachineState, Match E wF.S0 st'.data →
      st'.data.regs.get64 .r10 = (gAcc m p h (r + 1)).extractLsb' 0 64 := fun st' hm' => by
    rw [hm'.regs .r10 _ s010, gAcc_hold hF.hold]
    show BinOp.apply .xor .W64 (st.data.regs.get64 .rbx) (st.data.regs.get64 .rax) = _
    rw [xorW, hF.rbx, hF.rax]
  have vbx : ∀ st' : MachineState, Match E wF.S0 st'.data → st'.data.regs.get64 .rbx = patA m p :=
    fun st' hm' => (hm'.regs .rbx _ s0bx).trans ((hld 64 (by decide)).trans hF.cw.w64)
  have hcond := cond_next (E := E) hF.cw.r12 hF.r14 hF.rl
  refine walk_thenW hp wF hwf (by walk_ret)
    (allWithin_box wF wF_w (r := 0) (lo := 0) (hi := 2816) rfl (by decide) (covG hpre)) hF.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · -- The next claim.
    have hn := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s0mem
    refine ⟨hpc', hF.lt, hn, vbx st' hm', (hm'.regs .rdi _ s0di).trans ((hld 192 (by decide)).trans hF.cw.w192),
      (hm'.regs .rsi _ s0si).trans ((hld 40 (by decide)).trans hF.pw.w40), ?_, v8 st' hm', v10 st' hm',
      ⟨(fwd_dmem hd 64).trans hF.cw.w64, (fwd_dmem hd 192).trans hF.cw.w192,
        (kp_reg hm' s0kp .r12 (by simp)).trans hF.cw.r12, (kp_reg hm' s0kp .r15 (by simp)).trans hF.cw.r15⟩,
      ⟨(fwd_dmem hd 40).trans hF.pw.w40, (fwd_dmem hd 56).trans hF.pw.w56⟩, outw_dmem hd hF.out, blk_dmem hb hd,
      base_dmem hB hd ((hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32)) (kp_reg hm' s0kp .rbp (by simp)) hm'.df⟩
    rw [hm'.regs .r14 _ s014]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
    rw [hF.r14, ofNat_succ]
  · -- The `g` test.
    have hn : r + 1 = pcN m p := by
      have h1 := hcond _ hc.1
      have := hF.rl
      simp only [Bool.false_eq_true, false_iff, Nat.not_lt] at h1
      omega
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s0mem
    have hg : gP m p h = gAcc m p h (r + 1) := by unfold gP; rw [hn]
    refine ⟨hpc', hF.lt, vbx st' hm', by unfold gHi; rw [hg]; exact v8 st' hm',
      by unfold gLo; rw [hg]; exact v10 st' hm',
      ⟨(fwd_dmem hd 40).trans hF.pw.w40, (fwd_dmem hd 56).trans hF.pw.w56⟩, outw_dmem hd hF.out, blk_dmem hb hd,
      base_dmem hB hd ((hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32)) (kp_reg hm' s0kp .rbp (by simp)) hm'.df⟩

/-! ## The `g` test -/

/-- **The `g` test**: `g = 0`, the next pattern or the rings; else the splat of `g` and the vector loop. -/
theorem gtStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h p : Nat} (st : MachineState)
    (hG : AtG k m h p st) :
    Eventually (wstep (Wt m)) (fun st' => AtV k m h p 0 st' ∨ AtP k m h (p + 1) st' ∨ AtR0 k m h st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hG.base
  have hb := hG.blk
  have hk := hB.cf.kept
  have hlt := hG.lt
  let E := Env.ofMachine st.data [(G m, 2816), (patA m p, 1048)] (fun _ => 0) 0
  have hwf : E.WF := wfP hpre hlt hk 0
  have hmG := (mapG0 hpre hk).1
  have hm : Match E SG st.data := by
    have h0 : Match E (init [2816, 1048] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2816) rfl]; omega)
    rw [Env.base_eq (b := patA m p) (n := 1048) rfl, ofInt0]
    exact hG.rbx
  have h56 : E.load 0 56 8 = patsP m + BitVec.ofNat 64 (1048 * patsN m) := (ldG rfl hmG (by decide)).trans hG.pw.w56
  have hcg := cond_g (E := E) hG.r10 hG.r8
  have hcp := cond_pat hpre (E := E) hlt hG.rbx h56
  ok_split wG_0 with s0sp s0bx s012 s013 s015 s0kp s0mem s0rg
  ok_split wG_1 with s1sp s114 s112 s113 s115 s1kp s1224 s1232 s1240 s1248 s1ww s1rg
  refine walk_thenW hp wG hwf (by walk_ret)
    (allWithin_box wG wG_w (r := 0) (lo := 0) (hi := 2816) rfl (by decide) (covG hpre)) hG.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- `g = 0`, the next pattern.
    have hg := (hcg _ hc.2.1).mp rfl
    have hn := (hcp _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s0mem
    refine ⟨hpc', hn, ?_, ⟨(fwd_dmem hd 40).trans hG.pw.w40, (fwd_dmem hd 56).trans hG.pw.w56⟩,
      fun x hx w hw => ?_, blk_dmem hb hd,
      base_dmem hB hd ((hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32)) (kp_reg hm' s0kp .rbp (by simp)) hm'.df⟩
    · rw [hm'.regs .rbx _ s0bx]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 1048) (st.data.regs.get64 .rbx) = _
      rw [hG.rbx, pat_add]
    · rw [patAcc_g0 hg, fwd_dmem hd]
      exact hG.out x hx w hw
  · -- `g = 0`, the rings.
    have hg := (hcg _ hc.2.1).mp rfl
    have hn : p + 1 = patsN m := by
      have := (hcp _ hc.1)
      simp only [Bool.false_eq_true, false_iff, Nat.not_lt] at this
      omega
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s0mem
    refine ⟨hpc', (fwd_dmem hd 40).trans hG.pw.w40, fun x hx w hw => ?_, blk_dmem hb hd,
      base_dmem hB hd ((hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32)) (kp_reg hm' s0kp .rbp (by simp)) hm'.df⟩
    rw [ringAcc_zero, ← hn, patAcc_g0 hg, fwd_dmem hd]
    exact hG.out x hx w hw
  · -- The vector loop.
    have hg : gP m p h ≠ 0 := by
      have := hcg _ hc.1
      simp only [Bool.false_eq_true, false_iff] at this
      exact this
    have hf := walk_lw hm' hwf s1ww rfl (by decide)
    have hw : ∀ o, o + 8 ≤ 2816 → fwd m st'.data.dmem o = (loadSym wG.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 2816) (by rw [s1rg]; rfl) rfl ho
    have hsp : ∀ j < 4, loadSym wG.S1.mem 0 (224 + 8 * j) 8 = spW j := by
      intro j hj
      obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      · exact s1224
      · exact s1232
      · exact s1240
      · exact s1248
    refine ⟨hpc', hlt, by decide, hg, ⟨(kp_reg hm' s1kp .rbx (by simp)).trans hG.rbx, hm'.regs .r14 _ s114,
      (hm'.regs .r12 _ s112).trans (eval_ptr rfl 608), (hm'.regs .r13 _ s113).trans (eval_ptr rfl 1760),
      (hm'.regs .r15 _ s115).trans (eval_ptr rfl 480), fun j hj => ?_⟩,
      ⟨(walk_avoid hm' hwf s1ww rfl (lo := 40) (hi := 64) (by decide) (Nat.le_refl _) (by decide)
        (by decide)).trans hG.pw.w40, (walk_avoid hm' hwf s1ww rfl (lo := 40) (hi := 64) (by decide) (by decide)
        (by decide) (by decide)).trans hG.pw.w56⟩,
      fun x hx w hw' => ?_, blk_keep hpre hb hf fun p h => lw_T hpre h,
      base_keep hpre hB hf (fun p h => h) ((hm'.regs .rsp _ s1sp).trans (eval_ptr rfl 32))
        (kp_reg hm' s1kp .rbp (by simp)) hm'.df (hm'.kept hwf)⟩
    · rw [hw _ (by omega), hsp j hj, spW_eval E hj]
      by_cases hj2 : j % 2 = 0
      · simp only [hj2, ↓reduceIte]
        exact hG.r10
      · simp only [hj2, ↓reduceIte]
        exact hG.r8
    · rw [walk_out hm' hwf s1ww rfl (by decide) hG.out x hx w hw']
      unfold outV8
      simp only [show ¬x < 8 * 0 by omega, ↓reduceIte]

end

end

end X86.Pilot.LiftSteps1b

namespace X86.Pilot.LiftSteps1c

open X86.Sym X86.Model X86.Code.F.New_call_31 X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b

@[expose] public section

section
variable [XHost]

/-- **Claim `r` of pattern `p`**: its range missing `h`, the next claim or the `g` test; holding it, `field::mul` of
`a[c]` and `gamma_c[h]`. -/
theorem cStepW {k : Nat} (hp : Placed code k) (hfm : SpecW (Labels.label mulL) FieldMul.Pre FieldMul.Wt FieldMul.Post)
    {m : MachineData} (hpre : Pre m) {h p r : Nat} (st : MachineState) (hC : AtC k m h p r st) :
    Eventually (wstep (Wt m)) (fun st' => AtC k m h p (r + 1) st' ∨ AtG k m h p st' ∨ AtF k m h p r st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hC.base
  have hb := hC.blk
  have hk := hB.cf.kept
  have hs := sep hpre
  have hlt := hC.lt
  have hrl := hC.rl
  have hhe := hb.lt
  have hhE : h ≤ eOf m := Nat.le_of_lt hhe
  have hc := hpre.cIx p hlt r hrl
  have hgN := hpre.gam _ hc
  have hcA := hpre.cA
  let E := Env.ofMachine st.data [(G m, 2816), (termsP m, 72), (pcP m p + BitVec.ofNat 64 (8 * r), 8),
      (claimsP m + BitVec.ofNat 64 (40 * cIdx m p r), 40), (aP m + BitVec.ofNat 64 (16 * cIdx m p r), 16),
      (gamP m (cIdx m p r) + BitVec.ofNat 64 (16 * h), 16)] (fun _ => 0) (Host.addrOf (k + 81)).toBitVec
  have hwf : E.WF := wfC hpre hlt hrl hhe hk _
  have hmG := (mapG0 hpre hk).1
  have pcT : Apart (pcP m p) (8 * pcN m p) (T m) 2920 := vSep hpre (pcMem hlt) (by simp [fixedObjs])
  have pcO : Apart (pcP m p) (8 * pcN m p) (outV m (sOf m)) (1024 * (eOf m - sOf m)) :=
    vSep hpre (pcMem hlt) (by simp [fixedObjs])
  have gT : Apart (gamP m (cIdx m p r)) (16 * gamN m (cIdx m p r)) (T m) 2920 :=
    vSep hpre (gamMem hc) (by simp [fixedObjs])
  have gO : Apart (gamP m (cIdx m p r)) (16 * gamN m (cIdx m p r)) (outV m (sOf m)) (1024 * (eOf m - sOf m)) :=
    vSep hpre (gamMem hc) (by simp [fixedObjs])
  have hL0 : ∀ o, o + 8 ≤ 2816 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => ldG rfl hmG ho
  have hL1 : ∀ o, o + 8 ≤ 72 → (Sym.load 1 o 8).eval E = tw m o := fun o ho =>
    loadIn hpre hhE hb.frame hk (r := 1) rfl (fxR hpre).1 (fxR hpre).2 hs.kR.symm hs.oR.symm ho
  have hL2 : (Sym.load 2 0 8).eval E = BitVec.ofNat 64 (cIdx m p r) := by
    rw [ldPart hpre hhE hb.frame hk (r := 2) rfl (vPc hpre hlt).1 (vPc hpre hlt).2 pcT pcO (by omega) (by decide),
      Nat.add_zero]
    exact toN _
  have hL3 : ∀ o, o + 8 ≤ 40 → (Sym.load 3 o 8).eval E = clW m (cIdx m p r) o := fun o ho =>
    ldPart hpre hhE hb.frame hk (r := 3) rfl (fxL hpre).1 (fxL hpre).2 hs.kL.symm hs.oL.symm (by omega) ho
  have hL4 : ∀ o, o + 8 ≤ 16 → (Sym.load 4 o 8).eval E =
      word m.dmem (aP m + BitVec.ofNat 64 (16 * cIdx m p r + o)) := fun o ho =>
    ldPart hpre hhE hb.frame hk (r := 4) rfl (fxA hpre).1 (fxA hpre).2 hs.kA.symm hs.oA.symm (by omega) ho
  have hL5 : ∀ o, o + 8 ≤ 16 → (Sym.load 5 o 8).eval E =
      word m.dmem (gamP m (cIdx m p r) + BitVec.ofNat 64 (16 * h + o)) := fun o ho =>
    ldPart hpre hhE hb.frame hk (r := 5) rfl (vGam hpre hc).1 (vGam hpre hc).2 gT gO (by omega) ho
  have hm : Match E SC st.data := by
    have h0 : Match E (init [2816, 72, 8, 40, 16, 16] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial
        trivial trivial
    refine (((((h0.withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_).withAlign (r := 0) (k := 5)
      (by rw [Env.base_eq (b := G m) (n := 2816) rfl]; omega)
    · rw [hL0 48 (by decide), hB.cst.c48, Env.base_eq (b := termsP m) (n := 72) rfl, ofInt0]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BinOp.apply .mul .W64 (st.data.regs.get64 .r14)
        (BitVec.ofNat 64 8)) = _
      rw [hC.rdi, hC.r14, mulN, Env.base_eq (b := pcP m p + BitVec.ofNat 64 (8 * r)) (n := 8) rfl, ofInt0,
        Nat.mul_comm r 8]
      simp only [BinOp.apply, low_W64, ext_W64]
    · show BinOp.apply .add .W64 ((Sym.load 1 8 8).eval E) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        ((Sym.load 2 0 8).eval E) (BinOp.apply .mul .W64 ((Sym.load 2 0 8).eval E) (BitVec.ofNat 64 4)))
        (BitVec.ofNat 64 8)) = _
      rw [hL1 8 (by decide), hL2, mulN, addN, mulN,
        Env.base_eq (b := claimsP m + BitVec.ofNat 64 (40 * cIdx m p r)) (n := 40) rfl, ofInt0,
        show (cIdx m p r + cIdx m p r * 4) * 8 = 40 * cIdx m p r by omega]
      simp only [BinOp.apply, low_W64, ext_W64] <;> rfl
    · show BinOp.apply .add .W64 ((Sym.load 0 128 8).eval E) (BinOp.apply .shl .W64 ((Sym.load 2 0 8).eval E)
        (BitVec.ofNat 64 4)) = _
      rw [hL0 128 (by decide), hB.cst.c128, hL2, shl4N,
        Env.base_eq (b := aP m + BitVec.ofNat 64 (16 * cIdx m p r)) (n := 16) rfl, ofInt0]
      simp only [BinOp.apply, low_W64, ext_W64]
    · show BinOp.apply .add .W64 ((Sym.load 3 8 8).eval E) (BinOp.apply .shl .W64 ((Sym.load 0 40 8).eval E)
        (BitVec.ofNat 64 4)) = _
      rw [hL3 8 (by decide), hL0 40 (by decide), hC.pw.w40, shl4N,
        Env.base_eq (b := gamP m (cIdx m p r) + BitVec.ofNat 64 (16 * h)) (n := 16) rfl, ofInt0]
      simp only [BinOp.apply, low_W64, ext_W64] <;> rfl
  -- The conditions.
  have hh64 : h < 2 ^ 64 := by have := hpre.eB; omega
  have hc64 : cIdx m p r < 2 ^ 64 := (word m.dmem (pcP m p + BitVec.ofNat 64 (8 * r))).isLt
  have hsi : E.regs .rsi = BitVec.ofNat 64 h := hC.rsi
  have e15 : E.regs .r15 = BitVec.ofNat 64 (claimsN m) := hC.cw.r15.trans (toN _)
  have e136 : E.load 0 136 8 = BitVec.ofNat 64 (aN m) := (hL0 136 (by decide)).trans (hB.cst.c136.trans (toN _))
  have e24 : E.load 3 24 8 = BitVec.ofNat 64 (rLo m (cIdx m p r)) := (hL3 24 (by decide)).trans (toN _)
  have e32 : E.load 3 32 8 = BitVec.ofNat 64 (rHi m (cIdx m p r)) := (hL3 32 (by decide)).trans (toN _)
  have e16 : E.load 3 16 8 = BitVec.ofNat 64 (gamN m (cIdx m p r)) := (hL3 16 (by decide)).trans (toN _)
  have e20 : E.load 2 0 8 = BitVec.ofNat 64 (cIdx m p r) := hL2
  have l15 : claimsN m < 2 ^ 64 := (tw m 16).isLt
  have l136 : aN m < 2 ^ 64 := (cw m 16).isLt
  have l24 : rLo m (cIdx m p r) < 2 ^ 64 := (clW m (cIdx m p r) 24).isLt
  have l32 : rHi m (cIdx m p r) < 2 ^ 64 := (clW m (cIdx m p r) 32).isLt
  have l16 : gamN m (cIdx m p r) < 2 ^ 64 := (clW m (cIdx m p r) 16).isLt
  have cI : (SBool.not (SBool.cmp .ult .W64 (.load 2 0 8) (.reg .r15))).eval E = false := by
    simp only [SBool.eval, Sym.eval, e20, e15, ultN hc64 l15]
    simp [hc]
  have cA : (SBool.not (SBool.cmp .ult .W64 (.load 2 0 8) (.load 0 136 8))).eval E = false := by
    simp only [SBool.eval, Sym.eval, e20, e136, ultN hc64 l136]
    simp [show cIdx m p r < aN m by omega]
  have cG : (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.load 3 16 8))).eval E = false := by
    simp only [SBool.eval, Sym.eval, hsi, e16, ultN hh64 l16]
    simp [show h < gamN m (cIdx m p r) by omega]
  have cLo : (SBool.and (SBool.not (SBool.cmp .ult .W64 (.load 3 24 8) (.reg .rsi)))
      (SBool.not (SBool.cmp .eq .W64 (.load 3 24 8) (.reg .rsi)))).eval E = decide (h < rLo m (cIdx m p r)) := by
    simp only [SBool.eval, Sym.eval, e24, hsi, ultN l24 hh64, eqN l24 hh64]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  have cHi : (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.load 3 32 8))).eval E =
      !decide (h < rHi m (cIdx m p r)) := by
    simp only [SBool.eval, Sym.eval, hsi, e32, ultN hh64 l32]
  have hcond := cond_next (E := E) hC.cw.r12 hC.r14 hrl
  ok_split wC_1 with s1sp s114 s1kp s1mem s1rg
  ok_split wC_4 with s4sp s4di s4si s4dx s4cx s4bx s413 s4kp s4ret s4ww s4rg
  have r14n : ∀ st' : MachineState, Match E wC.S1 st'.data → st'.data.regs.get64 .r14 = BitVec.ofNat 64 (r + 1) :=
    fun st' hm' => by
      rw [hm'.regs .r14 _ s114]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
      rw [hC.r14, ofNat_succ]
  have next : ∀ st' : MachineState, Match E wC.S1 st'.data → st'.pc = Host.addrOf (k + 52) →
      ¬(rLo m (cIdx m p r) ≤ h ∧ h < rHi m (cIdx m p r)) → r + 1 < pcN m p → AtC k m h p (r + 1) st' := by
    intro st' hm' hpc' hmiss hn
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s1mem
    have hg : gAcc m p h (r + 1) = gAcc m p h r := by rw [gAcc_succ, gStep_out _ hmiss]
    refine ⟨hpc', hlt, hn, (kp_reg hm' s1kp .rbx (by simp)).trans hC.rbx, (kp_reg hm' s1kp .rdi (by simp)).trans hC.rdi,
      (kp_reg hm' s1kp .rsi (by simp)).trans hC.rsi, r14n st' hm', ?_, ?_,
      ⟨(fwd_dmem hd 64).trans hC.cw.w64, (fwd_dmem hd 192).trans hC.cw.w192,
        (kp_reg hm' s1kp .r12 (by simp)).trans hC.cw.r12, (kp_reg hm' s1kp .r15 (by simp)).trans hC.cw.r15⟩,
      ⟨(fwd_dmem hd 40).trans hC.pw.w40, (fwd_dmem hd 56).trans hC.pw.w56⟩, outw_dmem hd hC.out, blk_dmem hb hd,
      base_dmem hB hd ((hm'.regs .rsp _ s1sp).trans (eval_ptr rfl 32)) (kp_reg hm' s1kp .rbp (by simp)) hm'.df⟩
    · rw [hg]; exact (kp_reg hm' s1kp .r8 (by simp)).trans hC.r8
    · rw [hg]; exact (kp_reg hm' s1kp .r10 (by simp)).trans hC.r10
  have tog : ∀ st' : MachineState, Match E wC.S1 st'.data → st'.pc = Host.addrOf (k + 96) →
      ¬(rLo m (cIdx m p r) ≤ h ∧ h < rHi m (cIdx m p r)) → r + 1 = pcN m p → AtG k m h p st' := by
    intro st' hm' hpc' hmiss hn
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s1mem
    have hg : gP m p h = gAcc m p h r := by unfold gP; rw [← hn, gAcc_succ, gStep_out _ hmiss]
    refine ⟨hpc', hlt, (kp_reg hm' s1kp .rbx (by simp)).trans hC.rbx, ?_, ?_,
      ⟨(fwd_dmem hd 40).trans hC.pw.w40, (fwd_dmem hd 56).trans hC.pw.w56⟩, outw_dmem hd hC.out, blk_dmem hb hd,
      base_dmem hB hd ((hm'.regs .rsp _ s1sp).trans (eval_ptr rfl 32)) (kp_reg hm' s1kp .rbp (by simp)) hm'.df⟩
    · unfold gHi; rw [hg]; exact (kp_reg hm' s1kp .r8 (by simp)).trans hC.r8
    · unfold gLo; rw [hg]; exact (kp_reg hm' s1kp .r10 (by simp)).trans hC.r10
  have notn : ∀ b, (SBool.not (SBool.cmp .eq .W64 (.reg .r12) (.bin .add .W64 (.reg .r14) (.lit 1)))).eval E = b →
      b = false → r + 1 = pcN m p := fun b hb hf => by
    have := hcond b hb
    rw [hf] at this
    simp only [Bool.false_eq_true, false_iff, Nat.not_lt] at this
    omega
  refine walk_thenW hp wC hwf (by walk_ret)
    (allWithin_box wC wC_w (r := 0) (lo := 0) (hi := 2816) rfl (by decide) (covG hpre)) hC.pc hm
      ⟨fun st' ⟨_, hc', _⟩ => absurd (cI.symm.trans hc'.1) (by decide),
    fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl (next st' hm' hpc' ?_ ((hcond _ hc'.1).mp rfl))),
    fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inr (.inl (tog st' hm' hpc' ?_ (notn _ hc'.1 rfl)))),
    fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl (next st' hm' hpc' ?_ ((hcond _ hc'.1).mp rfl))),
    fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inr (.inl (tog st' hm' hpc' ?_ (notn _ hc'.1 rfl)))),
    fun st' ⟨_, hc', _⟩ => absurd (cA.symm.trans hc'.1) (by decide),
    fun st' ⟨_, hc', _⟩ => absurd (cG.symm.trans hc'.1) (by decide),
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · have := cLo.symm.trans hc'.2.1
    simp only [decide_eq_true_eq] at this
    omega
  · have := cLo.symm.trans hc'.2.1
    simp only [decide_eq_true_eq] at this
    omega
  · have := cHi.symm.trans hc'.2.1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
    omega
  · have := cHi.symm.trans hc'.2.1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
    omega
  -- The call of `field::mul`.
  have hhold : rLo m (cIdx m p r) ≤ h ∧ h < rHi m (cIdx m p r) := by
    have h1 := cHi.symm.trans hc1.2.2.1
    have h2 := cLo.symm.trans hc1.2.2.2.1
    simp only [Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2
    omega
  have hf1 : SameOutside st.data.dmem st1.data.dmem (LW m) := walk_lw hm1 hwf s4ww rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hcf1 : CallFrame m (LiftModel.SA m) (svWs m) st1.data :=
    hB.cf.keep hf1 (fun p hp j hj h => svWs_out hpre p hp j hj h) hm1.df hk1
  have hb1 := blk_keep hpre hb hf1 fun p h => lw_T hpre h
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ s4sp).trans (eval_ptr rfl 24)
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
    hq.2.2.2⟩) (fun _ _ _ _ h => h) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ (.inr (.inr ?_))
  obtain ⟨hax, hdx2, hd2, hsv2⟩ := hq
  have hprod : FieldMul.prod st1.data = mulF128 (tbl m) (aV m (cIdx m p r)) (gamV m (cIdx m p r) h) := by
    unfold FieldMul.prod FieldMul.a FieldMul.b
    rw [tbl_keep hpre hhE hb1.frame]
    simp only [reg]
    rw [hm1.regs .rsi _ s4si, hm1.regs .rdi _ s4di, hm1.regs .rcx _ s4cx, hm1.regs .rdx _ s4dx, hL4 8 (by decide),
      hL4 0 (by decide), Nat.add_zero, hL5 8 (by decide), hL5 0 (by decide), Nat.add_zero]
    rfl
  have av : ∀ o, 64 ≤ o → o + 8 ≤ 2816 → fwd m st2.data.dmem o = fwd m st.data.dmem o := fun o h1 h2 =>
    (fwd_dmem hd2 o).trans (walk_avoid hm1 hwf s4ww rfl (lo := 32) (hi := 2816) (by decide) (by omega) h2 (by decide))
  refine ⟨hpc2, hlt, hrl, hhold, hax.trans (by rw [hprod]), hdx2.trans (by rw [hprod]),
    (hcs2 .r14 rfl).trans ((kp_reg hm1 s4kp .r14 (by simp)).trans hC.r14),
    (hcs2 .r13 rfl).trans ((hm1.regs .r13 _ s413).trans hC.r8),
    (hcs2 .rbx rfl).trans ((hm1.regs .rbx _ s4bx).trans hC.r10),
    ⟨(av 64 (by decide) (by decide)).trans hC.cw.w64, (av 192 (by decide) (by decide)).trans hC.cw.w192,
      (hcs2 .r12 rfl).trans ((kp_reg hm1 s4kp .r12 (by simp)).trans hC.cw.r12),
      (hcs2 .r15 rfl).trans ((kp_reg hm1 s4kp .r15 (by simp)).trans hC.cw.r15)⟩,
    ⟨(fwd_dmem hd2 40).trans ((walk_avoid hm1 hwf s4ww rfl (lo := 32) (hi := 2816) (by decide) (by decide)
      (by decide) (by decide)).trans hC.pw.w40), (fwd_dmem hd2 56).trans ((walk_avoid hm1 hwf s4ww rfl (lo := 32)
      (hi := 2816) (by decide) (by decide) (by decide) (by decide)).trans hC.pw.w56)⟩,
    outw_dmem hd2 (walk_out hm1 hwf s4ww rfl (by decide) hC.out), blk_dmem hb1 hd2,
    ⟨rsp_back hsp1 hsp2, (hcs2 .rbp rfl).trans ((kp_reg hm1 s4kp .rbp (by simp)).trans hB.rbp), hcf2,
      cst_dmem hd2 (cst_keep hpre hB.cst hf1 fun p h => h)⟩⟩

end

end

end X86.Pilot.LiftSteps1c
