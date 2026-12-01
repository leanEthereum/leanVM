module

public import X86.Pilot.ExpandCase
public import X86.Cfg.SpecWExpandModel
public import X86.Cfg.SpecWRows
public import X86.Cfg.SpecWLeaf

/-!
# The expansion's pool task, every step's writes confined: the exit, the calls, the head, the case
-/

namespace X86.Pilot.ExpandTask

open X86.Sym X86.Code.F.New_call_50580ca7 X86.Pilot.ExpandWalks X86.Pilot.ExpandModel X86.Pilot.ExpandInv

@[expose] public section

section
variable [XHostV]

/-- **The exit**: the pops and the return. -/
theorem exitStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hX : EX k m st) : Eventually (X86.wstep (Wt m)) (Ret m) st := by
  obtain ⟨hmS, hnS⟩ := sa_part hpre
  have hmS' : Mapped st.data.dmem (SA m) 56 := hmS.of_kept hX.fix.kept
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmS', hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SX st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.fix.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  ok_split wX_ok with hsp hbx h12 h13 h14 h15 hbp hmem
  refine walk_thenW hp wX hwf (by walk_ret)
    (allWithin_cov wX wX_nil nofun) hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hok : popsOk wX.S0 0 [(.rbx, 0), (.r12, 8), (.r13, 16), (.r14, 24), (.r15, 32), (.rbp, 40)] = true := by
    simp [popsOk, popOf, hbx, h12, h13, h14, h15, hbp]
  refine ⟨exit_ret (r := 0) rfl hmS' (by decide) hX.fix.ret hpc',
    exit_rsp hm' rfl hsp (by rw [← sa_add m, BitVec.add_assoc]; rfl), ?_, ?_, ?_⟩
  · rw [hd]
    exact hX.done
  · rw [hd]
    exact hX.frame
  · refine ⟨exit_saved hm' rfl hmS' hok (fun p hp => ?_) (fun q hq hn => ?_), hd ▸ hX.fix.kept, hm'.df.trans hX.fix.df⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, by simpa using hX.fix.sv 0 (by decide)⟩
      · exact ⟨by decide, hX.fix.sv 1 (by decide)⟩
      · exact ⟨by decide, hX.fix.sv 2 (by decide)⟩
      · exact ⟨by decide, hX.fix.sv 3 (by decide)⟩
      · exact ⟨by decide, hX.fix.sv 4 (by decide)⟩
      · exact ⟨by decide, hX.fix.sv 5 (by decide)⟩
    · exfalso
      have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hn (by simp)

end

end

end X86.Pilot.ExpandTask

namespace X86.Pilot.ExpandCalls2

open X86.Sym X86.Pilot.ExpandWalks X86.Pilot.ExpandModel X86.Pilot.ExpandInv X86.Pilot.ExpandGeo
open X86.Pilot.ReduceMap (red64)

@[expose] public section

section
variable [XHostV]

/-- **`reduce` of the accumulators after every term**: item `v`'s words at 416. -/
theorem redStepW {k : Nat} (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post)
  {m : MachineData}
    (hpre : Pre m) {v : Nat} {env : Env} {st1 : MachineState} (hpc1 : Stop.Ok env k st1 (.call redL 208))
    (g1 : sOf m ≤ v) (g2 : v < eOf m) (hB : BaseC m v st1) (hev : cOf m v % 2 = 0)
    (h96 : fwd m st1.data.dmem 96 = BitVec.ofNat 64 v) (h12 : st1.data.regs.get64 .r12 = m.regs.get64 .rdx)
    (hsp : rspOf st1.data = FB m + BitVec.ofNat 64 88) (hsi : st1.data.regs.get64 .rsi = FB m + BitVec.ofNat 64 160)
    (hdi : st1.data.regs.get64 .rdi = FB m + BitVec.ofNat 64 416)
    (hacc : ∀ j < 32, fwd m st1.data.dmem (160 + 8 * j) =
      accW m (linOf m (cOf m v)) (bOf m v) (linOf m (cOf m v)).2 j) :
    Eventually (X86.wstep (Wt m)) (AtR k m v) st1 := by
  refine call_leafW hpc1 hred (redPre hpre (Nat.le_of_lt g2) hB.fix.kept hB.frame hsi hdi hsp)
    (fun p h => fbWin hpre (o := 416) (n := 128) (by decide) p (by rw [← hdi]; exact h))
    fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hout, hf, hsv⟩ := hQ
  have hX : ∀ p, InRange (AccReduce.outOf st1.data) 128 p → CW m p := fun p hp => by
    unfold AccReduce.outOf at hp
    rw [hdi] at hp
    have := inF hpre (o := 416) (n := 128) (by decide) hp
    unfold CW; omega
  refine ⟨hpc2, g1, g2, ?_, fun w hw => ?_, (hsv.1 .r12 rfl).trans h12,
    (basec_call hpre (Nat.le_of_lt g2) hB hf (fun p hp => cw_lw (hX p hp)) hsv).base
      (hsp2.trans (by rw [hsp, BitVec.add_assoc]; rfl))⟩
  · exact (keepF hpre hf (by decide) fun p hp => by have := hX p hp; unfold CW at this; omega).trans h96
  · have h0 := hout (w / 2) (by omega) (w % 2) (by omega)
    unfold AccReduce.outOf at h0
    rw [hdi, fb_off, show 416 + (16 * (w / 2) + 8 * (w % 2)) = 416 + 8 * w by omega] at h0
    unfold fwd
    rw [h0, expandW_even hev]
    have hw : ∀ h < 2, AccReduce.accW st1.data (w / 2) (w % 2) h =
        dotW m (linOf m (cOf m v)) (bOf m v) (w / 2) (w % 2) h := fun h hh => by
      rw [dotW_eq _ _ _ _ _ _ (by omega) hh, ← hacc _ (by omega)]
      unfold AccReduce.accW AccReduce.accOf fwd
      rw [hsi, fb_off]
      congr 3
      omega
    rw [hw 0 (by decide), hw 1 (by decide)]

/-! ## `mul_base_unreduced` -/

/-- **`mul_base_unreduced` of term `t`**: the broadcast weight times the block's words, at 160. -/
theorem mbuStepW {k : Nat} (hmbu : SpecW (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS)
  {m : MachineData}
    (hpre : Pre m) {v t : Nat} {env : Env} {st1 : MachineState} (hpc1 : Stop.Ok env k st1 (.call mbuL 109))
    (g1 : sOf m ≤ v) (g2 : v < eOf m) (hB : BaseC m v st1) (htw : TW m v t st1) (hsp : Spill m v t st1.data.dmem)
    (hrsp : rspOf st1.data = FB m + BitVec.ofNat 64 88) (hsi : st1.data.regs.get64 .rsi = FB m + BitVec.ofNat 64 416)
    (hdi : st1.data.regs.get64 .rdi = FB m + BitVec.ofNat 64 160)
    (hfa : ∀ e < 8, MulBaseUnreduced.factor st1.data e = ld m (termCol m (linOf m (cOf m v)) t) (bOf m v) e) :
    Eventually (X86.wstep (Wt m)) (AtM2 k m v t) st1 := by
  refine call_leafW hpc1 hmbu (mbuPre hpre hB.fix.kept hsi hdi hrsp)
    (fun p h => fbWin hpre (o := 160) (n := 256) (by decide) p (by rw [← hdi]; exact h)) fun st2 hpc2 hsp2 hQ => .done _
      ?_
  obtain ⟨hout, hf, hsv⟩ := hQ
  have hY : ∀ p, InRange (reg st1.data .rdi) 256 p → (FB m).toNat + 160 ≤ p.toNat ∧ p.toNat < (FB m).toNat + 416 :=
    fun p hp => by
      simp only [reg] at hp
      rw [hdi] at hp
      have := inF hpre (o := 160) (n := 256) (by decide) hp
      omega
  have hX : ∀ p, InRange (reg st1.data .rdi) 256 p → CW m p := fun p hp => by
    have := hY p hp
    unfold CW; omega
  refine ⟨hpc2, g1, g2, tw_call hpre htw hf hX hsv, fun w hw => ?_,
    spill_keep hpre hsp hf fun p hp => by have := hY p hp; omega,
    (basec_call hpre (Nat.le_of_lt g2) hB hf (fun p hp => cw_lw (hX p hp)) hsv).base
      (hsp2.trans (by rw [hrsp, BitVec.add_assoc]; rfl))⟩
  have h0 := word_of_li (hout w hw)
  simp only [reg] at h0
  rw [hdi, fb_off] at h0
  unfold fwd
  rw [h0, termOut_eq]
  unfold MulBaseUnreduced.outWord
  simp only [reg]
  rw [hsi, fb_off, hfa _ (by omega)]
  have hb := hsp.bc (2 * (2 * (w / 8) + w / 2 % 2) + w / 4 % 2) (by omega)
  unfold fwd at hb
  rw [hb, show (2 * (2 * (w / 8) + w / 2 % 2) + w / 4 % 2) % 2 = w / 4 % 2 by omega]

/-! ## `partial::<F64>` -/

end

end

end X86.Pilot.ExpandCalls2

namespace X86.Pilot.ExpandHead

open X86.Sym X86.Code.F.New_call_50580ca7 X86.Pilot.ExpandWalks X86.Pilot.ExpandModel X86.Pilot.ExpandInv
  X86.Pilot.ExpandGeo

@[expose] public section

section
variable [XHostV]

/-- **The entry**: the pushes, the frame, the closure's copies; the first item's head, or no items. -/
theorem entryW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (X86.wstep (Wt m)) (fun st => OH k m (sOf m) st ∨ EX k m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hsa, ht, hfb, g3, g4, g5⟩ := geo hpre
  obtain ⟨hmS, hnS⟩ := ExpandTask.sa_part hpre
  let E0 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match E0 SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (ExpandTask.sa_add m)).symm, trivial⟩ trivial trivial
      trivial
  ok_split wE_ok with hbp1 hdi1 hsi1 hdx1 hs0 hs1 hs2 hs3 hs4 hs5 hww1 hrg1
  refine walk_thenW hp wE hwf0 (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 48) wE wE_w rfl (by decide) (covSA hpre)) rfl hm0
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hF1, hf1⟩ := fix1 hpre hm1
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hrsp1 := rsp1 hm1
  have hrdi1 : st1.data.regs.get64 .rdi = clOf m := hm1.regs .rdi _ hdi1
  have hrsi1 : st1.data.regs.get64 .rsi = m.regs.get64 .rsi := hm1.regs .rsi _ hsi1
  have hrdx1 : st1.data.regs.get64 .rdx = m.regs.get64 .rdx := hm1.regs .rdx _ hdx1
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk1
  have tC := (sep hpre).tC
  unfold Apart at tC
  have c0 := hpre.cNw
  unfold NoWrap at c0
  let EP := Env.ofMachine st1.data [(FB m, 896), (clOf m, 48)] (fun _ => 0) 0
  have a1 : Apart (FB m) 896 (clOf m) 48 := by unfold Apart; omega
  have hwfP : EP.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hpre.cMap.of_kept hk1, hpre.cNw⟩, trivial⟩ (by simp [EP, a1])
  have hcl1 : ∀ o, o + 8 ≤ 48 →
      word st1.data.dmem (clOf m + BitVec.ofNat 64 o) = word m.dmem (clOf m + BitVec.ofNat 64 o) :=
    fun o ho => keepW hf1 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
      rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hl1 : ∀ o, o + 8 ≤ 48 → (Sym.load 1 o 8).eval EP = word m.dmem (clOf m + BitVec.ofNat 64 o) :=
    fun o ho => (load_eq (r := 1) rfl (hpre.cMap.of_kept hk1) ho).trans (hcl1 o ho)
  have hmP : Match EP SP st1.data := by
    have h0 : Match EP (init [896, 48] [(.rsp, .ptr 0 96), (.rdi, .ptr 1 0)]) st1.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp1.trans (eval_ptr rfl 96).symm, hrdi1.trans (ptr0 rfl).symm, trivial⟩
        trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := FB m) (n := 896) rfl]; omega)
  ok_split wP_ok with r_bx r_12 r_15 r_si r_sp m144 m120 m112 m104 m128 m136 wwm rgm s0sp s0mem s0rg
  ok_split wP_rbp with s0bp s1bp
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval EP = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb, show (Sym.reg .rsi).eval EP = _ from hrsi1, show (Sym.reg .rdx).eval EP = _ from hrdx1]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  have hTn : NoWrap (T m) 976 := by unfold NoWrap; omega
  refine walk_thenW hp wP hwfP (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 896) wP wP_w rfl (by decide) (covF hpre)) hpc1 hmP
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- No items.
    have hes := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = st1.data.dmem := Match.dmem_eq hm' hwfP s0mem
    refine ⟨hpc', (hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 96), fix_of_dmem hF1 hd (hm'.regs .rbp _ s0bp) hm'.df,
      ?_, fun v' h1 h2 => absurd h2 (by omega)⟩
    rw [hd]
    exact hf1.mono fun p hp => .inr ((inRange_iff hTn).mpr (by omega))
  · -- The first item's head.
    have hlt : sOf m < eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hf := frW hm' hwfP wwm (r := 0) (b := FB m) (sz := 896) rfl (by decide)
    have hX : ∀ p : BitVec 64, (∃ q ∈ [((0 : Nat), (104 : Nat), (152 : Nat))], (FB m).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (FB m).toNat + q.2.2) → (FB m).toNat + 104 ≤ p.toNat ∧ p.toNat < (FB m).toNat + 152 :=
      fun p hp => inLim (by decide) hp
    have hw : ∀ o, o + 8 ≤ 896 → word st'.data.dmem (FB m + BitVec.ofNat 64 o) = (loadSym wP.S1.mem 0 o 8).eval EP :=
      fun o ho => hm'.word hwfP (r := 0) (sz := 896) (by rw [rgm]; rfl) rfl ho
    refine ⟨hpc', Nat.le_refl _, hlt, (hm'.regs .rsi _ r_si).trans (hrsi1.trans (toN _)),
      (hm'.regs .r12 _ r_12).trans hrdx1, (hm'.regs .r15 _ r_15).trans (hl1 40 (by decide)),
      ⟨(hm'.regs .rsp _ r_sp).trans (eval_ptr rfl 96), (hm'.regs .rbx _ r_bx).trans (hl1 8 (by decide)),
        fix_keepS hpre hF1 hf (fun p hp => by have := hX p hp; omega) (hm'.regs .rbp _ s1bp) hm'.df (hm'.kept hwfP),
        ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, (hf1.trans hf).mono fun p hp => .inr ?_, fun v' h1 h2 => absurd h2 (by omega)⟩⟩
    · exact (hw 104 (by decide)).trans (by rw [m104]; exact hl1 32 (by decide))
    · exact (hw 112 (by decide)).trans (by rw [m112]; exact hl1 24 (by decide))
    · exact (hw 120 (by decide)).trans (by rw [m120]; exact hl1 16 (by decide))
    · exact (hw 128 (by decide)).trans (by rw [m128]; exact hrdx1)
    · exact (hw 136 (by decide)).trans (by rw [m136]; exact hl1 40 (by decide))
    · exact (hw 144 (by decide)).trans (by rw [m144]; exact hl1 0 (by decide))
    · rw [inRange_iff hTn]
      rcases hp with hp | hp
      · omega
      · have := hX p hp; omega

/-! ## The item head -/

/-- **The item head**: `v` saved, `v / width` and `v % width` by `DIV` (the width nonzero by `Pre.wNZ`). -/
theorem headStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {v : Nat} (st : MachineState)
    (hH : OH k m v st) : Eventually (X86.wstep (Wt m)) (AtD k m v) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hH.base
  have hk := hB.fix.kept
  have hge := hH.ge
  have hlt := hH.lt
  have he : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have hS := sep hpre
  have tW := hS.tW
  unfold Apart at tW
  have w0 := hpre.wNw
  unfold NoWrap at w0
  let E := Env.ofMachine st.data [(FB m, 896), (widthP m, 8)] (fun _ => 0) 0
  have a1 : Apart (FB m) 896 (widthP m) 8 := by unfold Apart; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hpre.wMap.of_kept hk, hpre.wNw⟩, trivial⟩ (by simp [E, a1])
  have hld : ∀ o, o + 8 ≤ 896 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o :=
    fun o ho => load_eq (r := 0) rfl hmF ho
  have hm : Match E SH st.data := by
    have h0 : Match E (init [896, 8] [(.rsp, .ptr 0 96)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 96).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := FB m) (n := 896) rfl]; omega
    · rw [hld 144 (by decide), hB.cst.c144, Env.base_eq (b := widthP m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
  have hwd : (Sym.load 1 0 8).eval E = word m.dmem (widthP m) := by
    have := loadIn hpre (Nat.le_of_lt hlt) hB.frame hk (R := [(FB m, 896), (widthP m, 8)]) (vars := fun _ => 0)
      (ret := 0) (r := 1) (o := 0) rfl hpre.wMap hpre.wNw (Apart.symm hS.tW) (Apart.symm hS.oW) (by decide)
    rwa [BitVec.add_zero] at this
  have hwn : (word m.dmem (widthP m)).toNat = widthOf m := rfl
  ok_split wH_ok with h_ax h_cx h_dx h_sp h_96 h_ww h_rg
  refine walk_thenW hp wH hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 896) wH wH_w rfl (by decide) (covF hpre)) hH.pc hm
      ⟨fun st' ⟨_, hc, _⟩ => absurd hc.1 ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · intro h
    have h' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 1 0 8).eval E) ((Sym.load 1 0 8).eval E))
        (BitVec.ofNat 64 0) = true := h
    rw [hwd, toN (word m.dmem (widthP m)), hwn, eqz (by have := (word m.dmem (widthP m)).isLt; omega)] at h'
    exact hpre.wNZ (of_decide_eq_true h')
  simp only [Stop.Ok] at hpc1
  subst hpc1
  have hcx1 : d1.regs.get64 .rcx = word m.dmem (widthP m) := (hm1.regs .rcx _ h_cx).trans hwd
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wH_ds
  have hdp : (divD .W64 .rcx :: b3.drop 4).IsInfixAt Host.prog (k + 33) :=
    List.IsInfixAt.trans (List.IsInfixAt.trans (show (divD .W64 .rcx :: b3.drop 4).IsInfixAt b3 3 from ⟨[], rfl⟩)
      b3_in_code (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
  refine Eventually.bindW (div_okW rfl hdp hwf hm1 hS' ?_ ?_
    (written_box (r := 0) (lo := 0) (hi := 896) h_ww rfl (by decide) (covF hpre))) fun ⟨d2, pc2⟩ ⟨hm2, hpc2⟩ => .done _
      ?_
  · rw [hm1.getR h_dx]; rfl
  · rw [get_low, hcx1, low_W64, hwn]; exact hpre.wNZ
  have hd := wH_d
  rw [hS'] at hd
  simp only [Option.map_some, Option.some.injEq] at hd
  ok_split hd with d_ax d_dx d_kp d_sp d_96 d_ww d_rg
  have hsi : (Sym.reg .rsi).eval E = BitVec.ofNat 64 v := hH.rsi
  have hvl : v < 2 ^ 64 := by omega
  have hf := frW (st' := ⟨d2, pc2⟩) hm2 hwf d_ww (r := 0) (b := FB m) (sz := 896) rfl (by decide)
  refine ⟨hpc2, hge, hlt, ?_, ?_, ?_, ?_, ?_, base_keep hpre (Nat.le_of_lt hlt) hB hf (fun p hp => lwLim (by decide) hp)
    ((hm2.regs .rsp _ d_sp).trans (eval_ptr rfl 96)) (keeps_reg hm2 d_kp (by simp))
    (keeps_reg hm2 d_kp (by simp)) hm2.df (hm2.kept hwf)⟩
  · rw [hm2.regs .rax _ d_ax]
    show BinOp.apply .udiv .W64 ((Sym.reg .rsi).eval E) ((Sym.load 1 0 8).eval E) = _
    rw [hsi, hwd, udivN hvl, hwn]
    rfl
  · rw [hm2.regs .rdx _ d_dx]
    show BinOp.apply .umod .W64 ((Sym.reg .rsi).eval E) ((Sym.load 1 0 8).eval E) = _
    rw [hsi, hwd, umodN hvl, hwn]
    rfl
  · exact (keeps_reg hm2 d_kp (by simp)).trans hH.r12
  · exact (keeps_reg hm2 d_kp (by simp)).trans hH.r15
  · exact (hm2.word hwf (r := 0) (sz := 896) (by rw [d_rg]; rfl) rfl (o := 96) (by decide)).trans
      (by rw [d_96]; exact hsi)

end

end

end X86.Pilot.ExpandHead

namespace X86.Pilot.ExpandCase

open X86.Sym X86.Code.F.New_call_50580ca7 X86.Pilot.ExpandWalks X86.Pilot.ExpandModel X86.Pilot.ExpandInv
  X86.Pilot.ExpandGeo X86.Pilot.ExpandHead
open X86.Pilot.ReduceMap (red64)

@[expose] public section

section
variable [XHostV]

/-- **The column's case**: odd to the odd path; even to its `Lin`'s header (`lin` at 0, else the group's). -/
theorem dStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {v : Nat} (st : MachineState)
    (hA : AtD k m v st) : Eventually (X86.wstep (Wt m)) (fun st' => AtJ2 k m v st' ∨ AtOdd k m v st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hA.base
  have hk := hB.fix.kept
  have hge := hA.ge
  have hlt := hA.lt
  obtain ⟨hcl, hbl, hvl⟩ := cb_lt hpre hlt
  have hI := hpre.items v hge hlt
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have hS := sep hpre
  have tF := hS.tF
  unfold Apart at tF
  have f0 := hpre.fNw
  unfold NoWrap at f0
  let E := Env.ofMachine st.data [(FB m, 896), (formP m, 48)] (fun _ => 0) 0
  have a1 : Apart (FB m) 896 (formP m) 48 := by unfold Apart; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hpre.fMap.of_kept hk, hpre.fNw⟩, trivial⟩ (by simp [E, a1])
  have hm : Match E SD st.data := by
    have h0 : Match E (init [896, 48] [(.rsp, .ptr 0 96)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 96).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := FB m) (n := 896) rfl]; omega
    · rw [show (Sym.load 0 104 8).eval E = fwd m st.data.dmem 104 from load_eq (r := 0) rfl hmF (by decide),
        hB.cst.c104, Env.base_eq (b := formP m) (n := 48) rfl]
      exact (BitVec.add_zero _).symm
  have hfw : ∀ o, o + 8 ≤ 48 → (Sym.load 1 o 8).eval E = word m.dmem (formP m + BitVec.ofNat 64 o) :=
    fun o ho => loadIn hpre (Nat.le_of_lt hlt) hB.frame hk rfl hpre.fMap hpre.fNw (Apart.symm hS.tF)
      (Apart.symm hS.oF) ho
  have hrdx : (Sym.reg .rdx).eval E = BitVec.ofNat 64 (cOf m v) := hA.rdx
  ok_split andL (andL wD_ok) with a13 asp akp amem
  ok_split andR (andL wD_ok) with b_ax b13 bsp bkp bmem
  ok_split andR wD_ok with c_ax c13 csp ckp cmem
  have hgn : grN m < 2 ^ 64 := (fw m 40).isLt
  refine walk_thenW hp wD hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 896) wD wD_w rfl (by decide) (covF hpre)) hA.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨_, hc, _⟩ => absurd hc.1 ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- Odd.
    have ho := oddCond hcl hrdx hc.1
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf amem
    refine ⟨hpc', hge, hlt, by
        rcases Nat.mod_two_eq_zero_or_one (cOf m v) with h | h
        · simp [h] at ho
        · exact h, (keeps_reg hm' akp (by simp)).trans hA.rdx, (hm'.regs .r13 _ a13).trans hA.rax,
      (keeps_reg hm' akp (by simp)).trans hA.r12, (keeps_reg hm' akp (by simp)).trans hA.r15,
      by unfold fwd; rw [hd]; exact hA.w96,
      base_of_dmem hB hd ((hm'.regs .rsp _ asp).trans ((eval_ptr rfl 96).trans hB.rsp.symm))
        (keeps_reg hm' akp (by simp)) (keeps_reg hm' akp (by simp)) hm'.df⟩
  · -- `lin`.
    have hev := oddCond hcl hrdx hc.2.1
    have h0 := zCond hcl hrdx hc.1
    have hc0 : cOf m v = 0 := of_decide_eq_true h0.symm
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf bmem
    refine ⟨hpc', hge, hlt, by rw [hc0], ?_, (hm'.regs .r13 _ b13).trans hA.rax,
      (keeps_reg hm' bkp (by simp)).trans hA.r12, by unfold fwd; rw [hd]; exact hA.w96,
      base_of_dmem hB hd ((hm'.regs .rsp _ bsp).trans ((eval_ptr rfl 96).trans hB.rsp.symm))
        (keeps_reg hm' bkp (by simp)) (keeps_reg hm' bkp (by simp)) hm'.df⟩
    rw [hm'.regs .rax _ b_ax, show (Sym.load 0 104 8).eval E = fwd m st.data.dmem 104 from
      load_eq (r := 0) rfl hmF (by decide), hB.cst.c104, hc0]
    rfl
  · -- The group's index past the groups: refuted.
    intro h
    have hev := oddCond hcl hrdx hc.2.2.1
    have h0 := zCond hcl hrdx hc.2.1
    have hne : cOf m v ≠ 0 := fun h' => by simp [h'] at h0
    have heven : cOf m v % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one (cOf m v) with h' | h'
      · exact h'
      · simp [h'] at hev
    have hg := (hI.even heven).1 hne
    have h' : (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 ((Sym.reg .rdx).eval E)
        (BitVec.ofNat 64 1)) (BitVec.ofNat 64 1)) ((Sym.load 1 40 8).eval E)) = true := h
    have hc2 : 1 ≤ cOf m v / 2 := by omega
    rw [hrdx, hfw 40 (by decide), shr1 hcl, subW _ (by rw [lt64 (n := cOf m v / 2) (by omega)]; omega),
      lt64 (n := cOf m v / 2) (by omega), toN (word m.dmem (formP m + BitVec.ofNat 64 40)),
      ultN (a := cOf m v / 2 - 1) (by omega) (by exact (fw m 40).isLt)] at h'
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h'
    exact h' hg
  · -- A group's `Lin`.
    have hev := oddCond hcl hrdx hc.2.2.1
    have h0 := zCond hcl hrdx hc.2.1
    have hne : cOf m v ≠ 0 := fun h' => by simp [h'] at h0
    have heven : cOf m v % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one (cOf m v) with h' | h'
      · exact h'
      · simp [h'] at hev
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf cmem
    refine ⟨hpc', hge, hlt, heven, ?_, (hm'.regs .r13 _ c13).trans hA.rax,
      (keeps_reg hm' ckp (by simp)).trans hA.r12, by unfold fwd; rw [hd]; exact hA.w96,
      base_of_dmem hB hd ((hm'.regs .rsp _ csp).trans ((eval_ptr rfl 96).trans hB.rsp.symm))
        (keeps_reg hm' ckp (by simp)) (keeps_reg hm' ckp (by simp)) hm'.df⟩
    rw [hm'.regs .rax _ c_ax]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .add .W64 (BinOp.apply .shl .W64
      (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 ((Sym.reg .rdx).eval E) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 5)) ((Sym.load 1 32 8).eval E)) = _
    have hc2 : 1 ≤ cOf m v / 2 := by omega
    rw [hrdx, hfw 32 (by decide), shr1 hcl, subW _ (by rw [lt64 (n := cOf m v / 2) (by omega)]; omega),
      lt64 (n := cOf m v / 2) (by omega), shl5, lt64 (n := cOf m v / 2 - 1) (by omega)]
    unfold linHdr
    simp only [hne, ↓reduceIte]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.ofNat_add]
    unfold grP fw
    ac_rfl

end

end

end X86.Pilot.ExpandCase
