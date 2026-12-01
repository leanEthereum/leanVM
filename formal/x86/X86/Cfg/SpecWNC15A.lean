module

public import X86.Cfg.SpecWNC15Kit

/-!
# `combine_rows`' fold block task, every step's writes confined: the entry and a block's head

The pilot's `entry`, `hstep`, `astep`, `bstep` over `wstepX Alloc.Reg (Wt m)`: the walks write the frame's words
(`covG`), `from_elem` its window (`feWin`), `block` nothing.
-/

@[expose] public section

namespace X86.Pilot.NC15Steps3

open X86.Sym X86.Cfg X86.Code.F.New_call_28e09140 X86.Pilot.NC15Walks X86.Pilot.NC15Model X86.Pilot.NC15Steps1
open X86.Pilot.NC15Steps2 X86.Alloc X86.AllocModel

section
variable [AllocModel] [XHostV]

/-- **The prologue**: the pushes, the closure's words; the first block's head, or the return of an empty range. -/
theorem entryW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st => H25 k m (sOf m) st ∨ Ret m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmG, hnG⟩ := mapG hpre (Kept.refl m.dmem)
  have hmC := hpre.cl.map
  have aGC := ro_apartG hpre hpre.cl
  let E := Env.ofMachine m [(G m, 240), (clOf m, 40)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmC, hpre.cl.nw⟩, trivial⟩ (List.pairwise_pair.mpr aGC)
  have hm : Match E S0 m := by
    have h0 : Match E (init [240, 40] [(.rsp, .ptr 0 232)]) m :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 232).trans (g_add m)).symm, trivial⟩ trivial trivial
        trivial
    refine (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 240) rfl]; omega)).withAlias ?_
    rw [Env.base_eq (b := clOf m) (n := 40) rfl]
    simp
    rfl
  have hl1 : ∀ o, o + 8 ≤ 40 → (Sym.load 1 o 8).eval E = cw m o := fun o ho => load_eq (r := 1) rfl hmC ho
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  have hfrT : ∀ (S : SState) (st' : MachineState), Match E S st'.data →
      writesWithin S [(0, 16, 64), (0, 184, 232)] = true →
      SameOutside m.dmem st'.data.dmem (FrL m [(16, 64), (184, 232)]) := fun S st' hm' hww =>
    frL_walk (m := m) hm' hwf hww rfl rfl
  refine walk_thenWX hp w0 hwf (by walk_ret)
    (allWithin_box w0 w0_w (r := 0) (lo := 8) (hi := 232) rfl (by decide) (covG hpre)) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩
        => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · ok_split w0_0 with hsp0 hcs0 hww0 hrg0
    have hes := (hcond _ hc.1).mp rfl
    have hf := (hfrT _ st' hm' (by
      simp only [writesWithin, List.all_eq_true] at hww0 ⊢
      intro w hw
      have := hww0 w hw
      simp only [List.any_cons, List.any_nil, Bool.or_false] at this ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this ⊢
      omega)).mono fun q hq => frL_T hpre (by decide) hq
    refine ⟨exit_ret (r := 0) rfl hmG (o := 232) (by decide) (by rw [g_add]) hpc',
      exit_rsp hm' rfl hsp0 (k := 240) ?_, done_le hes, hf.mono fun q hq => .inr (.inr (.inl hq)),
      fun q _ => live_T hpre hf (fun _ h => h) q, fun r hr => (hm'.calleeSaved hcs0 r hr), hm'.kept hwf, hm'.df⟩
    rw [← g_add m, BitVec.add_assoc]
    rfl
  · ok_split w0_1 with hrg1 hpt1 hmi1 hpu1 hww1 hrr1
    have hlt : sOf m < eOf m := by
      have := (hcond _ hc.1)
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hf := hfrT _ st' hm' hww1
    have hk : Kept m.dmem st'.data.dmem := hm'.kept hwf
    have hw : ∀ o, o + 8 ≤ 240 →
        word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w0.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 240) (by rw [hrr1]; rfl) rfl ho
    have hpu : ∀ p ∈ pushL, word st'.data.dmem (G m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1 := fun p hp => by
      have hb : ∀ p ∈ pushL, p.2 + 8 ≤ 240 := by decide
      rw [hw p.2 (hb p hp), beq_iff_eq.mp (List.all_eq_true.mp hpu1 p hp)]
      rfl
    have hcf : CallFrame m (G m) (ws m) st'.data := by
      refine ⟨fun p hp => ?_, hm'.df, hk⟩
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hw 16 (by decide), mem_of hmi1 (s := .load 1 24 8) (by simp)]; exact hl1 24 (by decide)
      · rw [hw 24 (by decide), mem_of hmi1 (s := .load 1 32 8) (by simp)]; exact hl1 32 (by decide)
      · rw [hw 32 (by decide), mem_of hmi1 (s := .load 1 16 8) (by simp)]; exact hl1 16 (by decide)
      · rw [hw 40 (by decide), mem_of hmi1 (s := .load 1 8 8) (by simp)]; exact hl1 8 (by decide)
      · rw [hw 48 (by decide), mem_of hmi1 (s := .load 1 0 8) (by simp)]
        exact hl1 0 (by decide)
      · rw [hw 56 (by decide), mem_of hmi1 (s := .reg .rdx) (by simp)]; rfl
      · exact hpu (.rbx, 184) (by simp [pushL])
      · exact hpu (.r12, 192) (by simp [pushL])
      · exact hpu (.r13, 200) (by simp [pushL])
      · exact hpu (.r14, 208) (by simp [pushL])
      · exact hpu (.r15, 216) (by simp [pushL])
      · exact hpu (.rbp, 224) (by simp [pushL])
      · show word st'.data.dmem (G m + BitVec.ofNat 64 232) = word m.dmem (rspOf m)
        rw [← g_add m]
        exact word_keepL g4 hf (by decide) (by decide)
    refine ⟨hpc', Nat.le_refl _, hlt, ⟨hcf, done_le (Nat.le_refl _),
      hf.mono fun q hq => .inr (.inr (.inl (frL_T hpre (by decide) hq))),
      fun q _ => live_T hpre hf (fun _ h => frL_T hpre (by decide) h) q⟩, rg_of hm' rfl hpt1, ?_⟩
    rw [hm'.regs .rbx _ (regs_of hrg1 (s := .reg .rsi) (by simp))]
    exact toN _

end

end X86.Pilot.NC15Steps3

namespace X86.Pilot.NC15Steps4

open X86.Sym X86.Cfg X86.Code.F.New_call_28e09140 X86.Pilot.NC15Walks X86.Pilot.NC15Model X86.Pilot.NC15Steps1
open X86.Pilot.NC15Steps2 X86.Pilot.NC15Steps3 X86.Alloc X86.AllocModel X86.Pilot.RustAllocKit

section
variable [AllocModel] [XHostV]

/-- **A block's head**: `from_elem(width)`, the vector at 88 a fresh block of zeroed slots. -/
theorem hstepW {k : Nat} (hp : Placed code k) (hfe : SpecWX Alloc.Reg (Labels.label feL) FromElemZ.Pre FromElemZ.Wt
    FromElemZ.Post)
    {m : MachineData} (hpre : Pre m) {b : Nat} (st : MachineState) (hH : H25 k m b st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => ∃ p, A31 k m b p st') st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hb : b ≤ eOf m := Nat.le_of_lt hH.lt
  have hB := hH.bs
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hm0 := ro_map hB hpre.c0
  have hma := ro_map hB hpre.a0
  have a1 := ro_apartG hpre hpre.c0
  have a2 := ro_apartG hpre hpre.a0
  have a3 := hpre.c0a
  let E := Env.ofMachine st.data [(G m, 240), (cw m 0, 8), (wAP m, 8)] (fun _ => 0)
    (Host.addrOf (k + 31)).toBitVec
  have hwf : E.WF :=
    Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hm0, hpre.c0.nw⟩, ⟨hma, hpre.a0.nw⟩, trivial⟩ (by simp [E, a1, a2, a3])
  have hm : Match E S25 st.data := by
    have h0 : Match E (init [240, 8, 8] [(.r13, .ptr 0 160), (.r14, .ptr 0 112), (.r15, .ptr 0 128), (.rsp, .ptr 0
        16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rg.r13.trans (eval_ptr rfl 160).symm,
        hH.rg.r14.trans (eval_ptr rfl 112).symm, hH.rg.r15.trans (eval_ptr rfl 128).symm,
        hH.rg.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 240) rfl]; omega)).withAlias
      ?_).withAlias ?_
    · rw [Env.base_eq (b := cw m 0) (n := 8) rfl, show (Sym.load 0 48 8).eval E = E.load 0 48 8 from rfl,
        load_eq (r := 0) rfl hmG (by decide), hB.cf.word_at (o := 48) (v := cw m 0) (by simp [ws])]
      simp
    · rw [Env.base_eq (b := wAP m) (n := 8) rfl, show (Sym.load 1 0 8).eval E = E.load 1 0 8 from rfl,
        load_eq (r := 1) rfl hm0 (by decide), BitVec.add_zero, ro_wd0 hpre hb hB hpre.c0 (by decide)]
      simp
      rfl
  ok_split w25_0 with hkp hpt hrg hww hrr
  refine walk_thenWX hp w25 hwf (by walk_ret)
    (allWithin_box w25 w25_w (r := 0) (lo := 8) (hi := 232) rfl (by decide) (covG hpre)) hH.pc hm ⟨fun st1 ⟨hm1, _,
        hpc1⟩ => ?_, trivial⟩
  have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hB1 := bs_keepF hpre hB hf1 (by decide) (by decide) hH.ge hH.lt hm1.df hk1
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 :=
    (hm1.regs .rsp _ (regs_of hrg (s := .ptr 0 8) (by simp))).trans (eval_ptr rfl 8)
  have hdi1 : st1.data.regs.get64 .rdi = G m + BitVec.ofNat 64 88 :=
    (hm1.regs .rdi _ (regs_of hrg (s := .ptr 0 88) (by simp))).trans (eval_ptr rfl 88)
  have hsi1 : st1.data.regs.get64 .rsi = wAW m := by
    rw [hm1.regs .rsi _ (regs_of hrg (s := .load 2 0 8) (by simp)), show (Sym.load 2 0 8).eval E = E.load 2 0 8 from
      rfl, load_eq (r := 2) rfl hma (by decide), BitVec.add_zero, ro_wd0 hpre hb hB hpre.a0 (by decide)]
    rfl
  have hsi1' : reg st1.data .rsi = wAW m := hsi1
  have hdi1' : reg st1.data .rdi = G m + BitVec.ofNat 64 88 := hdi1
  have hkm1 : Kept m.dmem st1.data.dmem := hB1.cf.kept
  have hwr : WR 48 st1.data = T m := by
    unfold WR
    rw [hsp1]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by rw [gk hpre (by decide)]; omega), gk hpre (by decide)]
    omega
  have k0 := hpre.kNw
  have kG := hpre.kG
  unfold NoWrap at k0
  have hP : FromElemZ.Pre st1.data := by
    refine ⟨⟨by rw [hsp1, gk hpre (by decide)]; omega, ?_, ?_, ?_, hB1.cf.df.trans hpre.df⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hwr]; exact (hpre.kMap.mono (by omega)).of_kept hkm1
    · rw [hwr]; exact hpre.kNw.mono (by omega)
    · rw [hwr]; exact kG.mono (by omega) (Nat.le_refl _)
    · unfold FromElemZ.nOf; rw [hsi1']; exact hpre.n32
    · unfold FromElemZ.outOf; rw [hdi1']; exact (hmG.shift (by decide)).of_kept hk1
    · unfold FromElemZ.outOf; rw [hdi1']; exact hnG.shift (by decide) (by decide)
    · unfold FromElemZ.outOf; rw [hdi1', hwr]
      unfold Apart
      rw [gk hpre (by decide)]
      simp only [← Nat.add_assoc]
      omega
    · unfold FromElemZ.outOf; rw [hdi1']
      have := hpre.kG
      unfold Apart at this ⊢
      simp only [← Nat.add_assoc] at this
      rw [gk hpre (by decide)]
      omega
  have hn : FromElemZ.nOf st1.data = wA m := by unfold FromElemZ.nOf; rw [hsi1']; rfl
  have hout : FromElemZ.outOf st1.data = G m + BitVec.ofNat 64 88 := hdi1'
  have h13 : st1.data.regs.get64 .r13 = G m + BitVec.ofNat 64 160 :=
    (hm1.regs .r13 _ (regs_of hpt (s := .ptr 0 160) (by simp [ptrs]))).trans (eval_ptr rfl 160)
  have h14 : st1.data.regs.get64 .r14 = G m + BitVec.ofNat 64 112 :=
    (hm1.regs .r14 _ (regs_of hpt (s := .ptr 0 112) (by simp [ptrs]))).trans (eval_ptr rfl 112)
  have h15 : st1.data.regs.get64 .r15 = G m + BitVec.ofNat 64 128 :=
    (hm1.regs .r15 _ (regs_of hpt (s := .ptr 0 128) (by simp [ptrs]))).trans (eval_ptr rfl 128)
  have hbx1 : st1.data.regs.get64 .rbx = BitVec.ofNat 64 b :=
    (hm1.regs .rbx _ (kp_of hkp (by simp))).trans hH.rbx
  refine CallFrame.stepWX hB1.cf hpc1 hfe hP
    (fun q hq => feWin hpre hkm1 hout hwr hq) (X := XF m st1.data.dmem) (fun d' hq => ⟨hq.2.2.2.2.1.mono fun q h => ?_,
    hq.2.2.2.2.2⟩) (ws_notXF hpre hkm1) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · rcases h with h | h | h | h
    · exact .inl (by rwa [hout] at h)
    · rcases Nat.eq_zero_or_pos (FromElemZ.nOf st1.data) with h0 | h0
      · rw [h0] at h; unfold InRange at h; omega
      · exact .inr (.inl (none_of_fresh (hq.2.2.2.1 (by omega)).2.2.1 h))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (by rwa [hwr] at h)))
  obtain ⟨hcap, hlen, hz, hnz, hfr, hsv⟩ := hq
  rw [hout, hsi1'] at hcap
  rw [hout, add_off, hsi1'] at hlen
  rw [hn] at hz hnz
  have hfX : SameOutside st1.data.dmem st2.data.dmem (XF m st1.data.dmem) := hfr.mono fun q h => by
    rcases h with h | h | h | h
    · exact .inl (by rwa [hout] at h)
    · rcases Nat.eq_zero_or_pos (FromElemZ.nOf st1.data) with h0 | h0
      · rw [h0] at h; unfold InRange at h; omega
      · rw [hn] at h0
        exact .inr (.inl (none_of_fresh (hnz (by omega)).2.2.1 (by rwa [hn] at h)))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (by rwa [hwr] at h)))
  have hbk : FromElemZ.blk st1.data st2.data = word st2.data.dmem (G m + BitVec.ofNat 64 96) := by
    unfold FromElemZ.blk; rw [hout, add_off]
  rw [hbk] at hz hnz
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
  have hkm2 : Kept m.dmem st2.data.dmem := hkm1.trans hk2
  have hWX : ∀ q, XF m st1.data.dmem q → WOk m st1.data.dmem b q := fun q h => by
    rcases xf_T hpre h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  refine ⟨word st2.data.dmem (G m + BitVec.ofNat 64 96), hpc2, hH.ge, hH.lt, ⟨hcf2, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine done_keep hpre hH.ge hH.lt hkm1 hB1.done hfX hWX hk2 fun b' h1 h2 hw => ?_
    obtain ⟨hp0, -, hF, -, hadd⟩ := hnz hw
    refine hadd.2 _ fun he => ?_
    have hBk := (hB1.done.slot b' h1 h2).blk hw
    have h0 := hBk.map 0 (by omega)
    rw [he, hF.2.1 0 (by omega)] at h0
    exact absurd h0 (by decide)
  · refine xt_keep hkm1 hB1.frame hfX fun q h => ?_
    rcases xf_T hpre h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  · exact fun q hq => (live_fe hkm1 hz hnz q hq).trans (hB1.lv q hq)
  · exact ⟨rsp_back hsp1 hsp2, (hcs2 .r13 rfl).trans h13, (hcs2 .r14 rfl).trans h14, (hcs2 .r15 rfl).trans h15⟩
  · exact (hcs2 .rbx rfl).trans hbx1
  · refine ⟨hcap, rfl, hlen, fun h => (hz h).1, fun hw => ?_,
      fun b' h1 h2 hw => ?_⟩
    · obtain ⟨hp0, hal, hF, -, hadd⟩ := hnz hw
      refine ⟨hp0, by simpa [hsi1'] using hal, hF.1, hF.2.2.1, hF.2.2.2, fun i hi => ?_, hadd.1⟩
      rcases hm : m.dmem.get? (word st2.data.dmem (G m + BitVec.ofNat 64 96) + BitVec.ofNat 64 i) with _ | x
      · rfl
      · have := hkm1 _ (by rw [hm]; rfl)
        rw [hF.2.1 i hi] at this
        exact absurd this (by decide)
    · obtain ⟨-, -, hF, -, -⟩ := hnz hw
      have hBk := (hB1.done.slot b' h1 h2).blk hw
      rw [show slotP m st2.data.dmem b' = slotP m st1.data.dmem b' from
        out_keep hpre hkm1 h1 h2 hH.lt hfX hWX (o := 8) (by decide)]
      exact (fresh_ap hF (by omega) hBk.map (by omega) hBk.nw).symm
  · intro t ht j hj
    rcases Nat.eq_zero_or_pos (wA m) with h0 | h0
    · omega
    · obtain ⟨-, -, -, hs, -⟩ := hnz (by omega)
      rw [hs t ht j hj]
      rfl

end

end X86.Pilot.NC15Steps4

namespace X86.Pilot.NC15Steps5

open X86.Sym X86.Cfg X86.Code.F.New_call_28e09140 X86.Pilot.NC15Walks X86.Pilot.NC15Model X86.Pilot.NC15Steps1
open X86.Pilot.NC15Steps2 X86.Pilot.NC15Steps3 X86.Pilot.NC15Steps4 X86.Alloc X86.AllocModel

section
variable [AllocModel] [XHostV]

/-- **Back from `from_elem`**: `block(b, n, blocks)`. -/
theorem astepW {k : Nat} (hp : Placed code k) (hbl : SpecWX Alloc.Reg (Labels.label blockL) Block.Pre Block.Wt
    Block.Post)
    {m : MachineData} (hpre : Pre m) {b : Nat} {p : BitVec 64} (st : MachineState) (hA : A31 k m b p st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (A38 k m b p) st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hb : b ≤ eOf m := Nat.le_of_lt hA.lt
  have hB := hA.bs
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hmN := ro_map hB hpre.nC
  have hmK := ro_map hB hpre.bC
  have a1 := ro_apartG hpre hpre.nC
  have a2 := ro_apartG hpre hpre.bC
  have a3 := hpre.nb
  let E := Env.ofMachine st.data [(G m, 240), (cw m 8, 8), (cw m 16, 8)] (fun _ => 0)
    (Host.addrOf (k + 38)).toBitVec
  have hwf : E.WF :=
    Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmN, hpre.nC.nw⟩, ⟨hmK, hpre.bC.nw⟩, trivial⟩ (by simp [E, a1, a2, a3])
  have hm : Match E S31 st.data := by
    have h0 : Match E (init [240, 8, 8] [(.r13, .ptr 0 160), (.r14, .ptr 0 112), (.r15, .ptr 0 128), (.rsp, .ptr 0
        16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hA.rg.r13.trans (eval_ptr rfl 160).symm,
        hA.rg.r14.trans (eval_ptr rfl 112).symm, hA.rg.r15.trans (eval_ptr rfl 128).symm,
        hA.rg.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 240) rfl]; omega)).withAlias
      ?_).withAlias ?_
    · rw [Env.base_eq (b := cw m 8) (n := 8) rfl, show (Sym.load 0 40 8).eval E = E.load 0 40 8 from rfl,
        load_eq (r := 0) rfl hmG (by decide), hB.cf.word_at (o := 40) (v := cw m 8) (by simp [ws])]
      simp
    · rw [Env.base_eq (b := cw m 16) (n := 8) rfl, show (Sym.load 0 32 8).eval E = E.load 0 32 8 from rfl,
        load_eq (r := 0) rfl hmG (by decide), hB.cf.word_at (o := 32) (v := cw m 16) (by simp [ws])]
      simp
  ok_split w31_0 with hkp hpt hrg hmi hww hrr
  refine walk_thenWX hp w31 hwf (by walk_ret)
    (allWithin_box w31 w31_w (r := 0) (lo := 8) (hi := 232) rfl (by decide) (covG hpre)) hA.pc hm ⟨fun st1 ⟨hm1, _,
        hpc1⟩ => ?_, trivial⟩
  have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hB1 := bs_keepF hpre hB hf1 (by decide) (by decide) hA.ge hA.lt hm1.df hk1
  have hacc1 := acc_keepF hpre hA.lt hB.cf.kept hA.acc hf1 (by decide) (by decide) hk1
  have hv1 := vals_keepF hpre hA.acc.blk hA.vals hf1 (by decide)
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 :=
    (hm1.regs .rsp _ (regs_of hrg (s := .ptr 0 8) (by simp))).trans (eval_ptr rfl 8)
  have hbx1 : st1.data.regs.get64 .rbx = BitVec.ofNat 64 b := (hm1.regs .rbx _ (kp_of hkp (by simp))).trans hA.rbx
  have h13 : st1.data.regs.get64 .r13 = G m + BitVec.ofNat 64 160 :=
    (hm1.regs .r13 _ (regs_of hpt (s := .ptr 0 160) (by simp [ptrs]))).trans (eval_ptr rfl 160)
  have h14 : st1.data.regs.get64 .r14 = G m + BitVec.ofNat 64 112 :=
    (hm1.regs .r14 _ (regs_of hpt (s := .ptr 0 112) (by simp [ptrs]))).trans (eval_ptr rfl 112)
  have h15 : st1.data.regs.get64 .r15 = G m + BitVec.ofNat 64 128 :=
    (hm1.regs .r15 _ (regs_of hpt (s := .ptr 0 128) (by simp [ptrs]))).trans (eval_ptr rfl 128)
  have hsi : st1.data.regs.get64 .rsi = nW m := by
    rw [hm1.regs .rsi _ (regs_of hrg (s := .load 1 0 8) (by simp)), show (Sym.load 1 0 8).eval E = E.load 1 0 8 from
      rfl, load_eq (r := 1) rfl hmN (by decide), BitVec.add_zero, ro_wd0 hpre hb hB hpre.nC (by decide)]
    rfl
  have hdx : st1.data.regs.get64 .rdx = bkW m := by
    rw [hm1.regs .rdx _ (regs_of hrg (s := .load 2 0 8) (by simp)), show (Sym.load 2 0 8).eval E = E.load 2 0 8 from
      rfl, load_eq (r := 2) rfl hmK (by decide), BitVec.add_zero, ro_wd0 hpre hb hB hpre.bC (by decide)]
    rfl
  have hdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 b := (hm1.regs .rdi _ (regs_of hrg (s := .reg .rbx)
    (by simp))).trans hA.rbx
  have h64 : word st1.data.dmem (G m + BitVec.ofNat 64 64) = BitVec.ofNat 64 b := by
    rw [hm1.word hwf (r := 0) (o := 64) (sz := 240) (by rw [hrr]; rfl) rfl (by decide),
      mem_of hmi (s := .reg .rbx) (by simp)]
    exact hA.rbx
  have hP : Block.Pre st1.data := by
    refine ⟨by rw [hdx]; exact hpre.bk, ?_, ?_⟩
    · rw [hsp1]; exact (hmG.shift (by decide)).of_kept hk1
    · rw [hsp1]; exact hnG.shift (by decide) (by decide)
  refine CallFrame.stepWX hB1.cf hpc1 hbl hP
    (fun _ h => h.elim) (X := fun _ => False) (fun d' hq => ⟨fun q _ => by rw [hq.2.2.1],
    hq.2.2.2⟩) (fun _ _ _ _ h => h) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hdx2, hd2, hsv2⟩ := hq
  have hrg2 : Rg m st2.data := ⟨rsp_back hsp1 hsp2, (hcs2 .r13 rfl).trans h13, (hcs2 .r14 rfl).trans h14,
    (hcs2 .r15 rfl).trans h15⟩
  refine ⟨hpc2, bk_eqd hA.ge hA.lt hB1 hacc1 h64 hcf2 hd2 hrg2, ?_, ?_, hd2 ▸ hv1⟩
  · rw [hax, hsi, hdi, hdx]; rfl
  · rw [hdx2, hsi, hdi, hdx]; rfl

end

end X86.Pilot.NC15Steps5

namespace X86.Pilot.NC15Steps6

open X86.Sym X86.Cfg X86.Code.F.New_call_28e09140 X86.Pilot.NC15Walks X86.Pilot.NC15Model X86.Pilot.NC15Steps1
open X86.Pilot.NC15Steps2 X86.Pilot.NC15Steps3 X86.Pilot.NC15Steps5 X86.Alloc X86.AllocModel

section
variable [AllocModel] [XHostV]

/-- **Back from `block`**: the first row's head, or the store of an empty block. -/
theorem bstepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b : Nat} {p : BitVec 64}
    (st : MachineState) (hA : A38 k m b p st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => I48 k m b (loT m b) p st' ∨ O107 k m b p st') st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hBk := hA.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hBk.lt
  have hB := hBk.bs
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hmF := (ro_map hB hpre.fC).mono (show 16 ≤ 40 by decide)
  have a1 := (ro_apartG hpre hpre.fC).mono (Nat.le_refl 240) (show 16 ≤ 40 by decide)
  let E := Env.ofMachine st.data [(G m, 240), (fc m, 16)] (fun _ => 0) 0
  have hnF : NoWrap (fc m) 16 := hpre.fC.nw.mono (show 16 ≤ 40 by decide)
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmF, hnF⟩, trivial⟩ (List.pairwise_pair.mpr a1)
  have hm : Match E S38 st.data := by
    have h0 : Match E (init [240, 16] [(.r13, .ptr 0 160), (.r14, .ptr 0 112), (.r15, .ptr 0 128), (.rsp, .ptr 0
        16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hBk.rg.r13.trans (eval_ptr rfl 160).symm,
        hBk.rg.r14.trans (eval_ptr rfl 112).symm, hBk.rg.r15.trans (eval_ptr rfl 128).symm,
        hBk.rg.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 240) rfl]; omega)).withAlias ?_
    rw [Env.base_eq (b := fc m) (n := 16) rfl, show (Sym.load 0 16 8).eval E = E.load 0 16 8 from rfl,
      load_eq (r := 0) rfl hmG (by decide), hB.cf.word_at (o := 16) (v := fc m) (by simp [ws])]
    simp
  have hld : ∀ o, o + 8 ≤ 240 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have hcond : ∀ c : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rax) (.reg .rdx))).eval E = c →
      (c = true ↔ hiT m b ≤ loT m b) := by
    intro c hc
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hc
    rw [← hc, show (Sym.reg .rax).eval E = _ from hA.rax, show (Sym.reg .rdx).eval E = _ from hA.rdx]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  refine walk_thenWX hp w38 hwf (by walk_ret)
    (allWithin_box w38 w38_w (r := 0) (lo := 8) (hi := 232) rfl (by decide) (covG hpre)) hA.pc hm ⟨fun st1 ⟨hm1, hc1,
        hpc1⟩ => .done _ (.inr ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_), trivial⟩
  · ok_split w38_0 with hkp hpt hmi hww hrr
    have hle := (hcond _ hc1.1).mp rfl
    have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    refine ⟨hpc1, bk_keepF hpre hBk hf1 (by decide) (by decide) (by decide) (by decide) hm1.df hk1
      (rg_of hm1 rfl hpt), ?_⟩
    have hv := vals_keepF hpre hBk.acc.blk hA.vals hf1 (by decide)
    rwa [show hiT m b - loT m b = 0 by omega]
  · ok_split w38_1 with hkp hpt hrg hmi hww hrr
    have hlt : loT m b < hiT m b := by
      have := hcond _ hc1.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hlw : loT m b ≤ wlen m := by
      have := (hpre.inb b hBk.ge hBk.lt hlt).1
      omega
    have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hw : ∀ o, o + 8 ≤ 240 →
        word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w38.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 240) (by rw [hrr]; rfl) rfl ho
    have hL : E.load 1 8 8 = fw m 8 := by
      rw [load_eq (r := 1) rfl hmF (by decide), ro_wd hpre hb hB hpre.fC (o := 8) (by decide)]
      rfl
    have hrax : st1.data.regs.get64 .rax = loW m b := (hm1.regs .rax _ (kp_of hkp (by simp))).trans hA.rax
    refine ⟨hpc1, ⟨bk_keepF hpre hBk hf1 (by decide) (by decide) (by decide) (by decide) hm1.df hk1
      (rg_of hm1 rfl hpt), hlt, ?_, ?_, ?_, ?_⟩, Nat.le_refl _, hlt, hrax.trans (toN _), ?_⟩
    · rw [hw 72 (by decide), mem_of hmi (s := mxS) (by simp)]
      exact mx_eval hA.rax hL hlw
    · rw [hw 80 (by decide), mem_of hmi (s := .reg .rdx) (by simp)]
      exact hA.rdx
    · rw [hm1.regs .rsi _ (regs_of hrg (s := .load 0 96 8) (by simp))]
      exact (hld 96 (by decide)).trans hBk.acc.ptr
    · rw [hm1.regs .rdi _ (regs_of hrg (s := .load 0 104 8) (by simp))]
      exact (hld 104 (by decide)).trans hBk.acc.len
    · have hv := vals_keepF hpre hBk.acc.blk hA.vals hf1 (by decide)
      rwa [Nat.sub_self]

end

end X86.Pilot.NC15Steps6

end
