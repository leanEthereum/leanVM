module

public import X86.Pilot.BSNz217

/-!
# `deferred::bytecode_sums`: the accumulator

The walk `w104` (the width 1024 read through the init closure's `&width` at the frame's 96), `from_elem(B + 16, 1024)`
by its contract (`FromElemZ`): the accumulator's `Vec` at 16, a fresh block of 1024 zero slots (`nz104`).
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks X86.Pilot.RustAllocKit

@[expose] public section

variable [XHost] [AllocModel]

/-- After `from_elem`: `A110`. -/
theorem fe_post {k D : Nat} {m : MachineData} (hpre : Pre D m) {w bb : BitVec 64} {sp : Nat → BitVec 64}
    {st st1 st2 : MachineState} (h : A104 k D m w bb sp st) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 8) 8))
    (hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8) (hdi1 : FromElemZ.outOf st1.data = B m + BitVec.ofNat 64 16)
    (hsi1 : reg st1.data .rsi = BitVec.ofNat 64 1024) (hn1 : FromElemZ.nOf st1.data = 1024)
    (hwr : (WR 48 st1.data).toNat = (rspOf m).toNat - 224 - (stack + 80))
    (hq : FromElemZ.Post st1.data st2.data) (hpc2 : st2.pc = Host.addrOf (k + 110))
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64) (hcf2 : CallFrame m (B m) (ws m) st2.data)
    (hbp : st2.data.regs.get64 .rbp = bb) (h12 : st2.data.regs.get64 .r12 = B m + BitVec.ofNat 64 16)
    (h13 : st2.data.regs.get64 .r13 = bb + BitVec.ofNat 64 (24 * nB m))
    (hbx : st2.data.regs.get64 .rbx = B m + BitVec.ofNat 64 96) :
    A110 k D m w bb sp (FromElemZ.blk st1.data st2.data) st2 := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hk := h.nf.cf.kept
  have hkm : Kept m.dmem st1.data.dmem := hk.trans hk1
  have hk0 : stack + 1248 ≤ Kw D + 224 := by unfold Kw; omega
  have hz := hpre.nz h.nz
  have hnw : 0 < 16 * nW m := by have := hz.ps0; unfold nW; omega_only [this]
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  unfold Apart at hBg
  have e8 := fa0 hpre (o := 8) (by decide)
  have e16 := fa0 hpre (o := 16) (by decide)
  have hf1B : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 232) := hf1.mono fun q hq => by
    rw [inRange_iff (by rw [e8]; omega_only [h0, h1, hk0]), e8] at hq
    rw [inRange_iff (by omega_only [hB, h0, h1, hk0]), hB]
    omega_only [hq]
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_frame hpre hf1B
  have hc72 : word st.data.dmem (B m + BitVec.ofNat 64 72) = w := h.clo _ (.head _)
  obtain ⟨hw0, hw16, -, hnz, hso, hsv⟩ := hq
  obtain ⟨hne, hal16, hF, hzero, hA⟩ := hnz (by rw [hn1]; decide)
  rw [hn1] at hF hzero hA
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
  have haq : ∀ q n, NBlk m q n st.data.dmem → 0 < n → Apart (FromElemZ.blk st1.data st2.data) 32768 q n :=
    fun q n hq hn => fresh_apart hF (by decide) (hq.fresh.2.2.1.of_kept hk1) hn hq.fresh.1
  have haB : Apart (FromElemZ.blk st1.data st2.data) 32768 (B m) 240 :=
    fresh_apart hF (by decide) (hBm.of_kept hkm) (by decide) hBn
  have han := hF.1
  unfold NoWrap at han
  unfold Apart at haB
  -- A word outside what the walk and `from_elem` wrote.
  have hw2 : ∀ x : BitVec 64, x.toNat + 8 ≤ 2 ^ 64 →
      (x.toNat + 8 ≤ (B m).toNat + 8 ∨ (B m).toNat + 40 ≤ x.toNat) →
      (x.toNat + 8 ≤ (FromElemZ.blk st1.data st2.data).toNat ∨
        (FromElemZ.blk st1.data st2.data).toNat + 32768 ≤ x.toNat) →
      (x.toNat + 8 ≤ base.toNat ∨ base.toNat + size ≤ x.toNat) →
      (x.toNat + 8 ≤ (rspOf m).toNat - 224 - (stack + 80) ∨ (rspOf m).toNat - 224 ≤ x.toNat) →
      word st2.data.dmem x = word st.data.dmem x := fun x hx h1' h2' h3' h4' => by
    refine (keepW hso hx fun q hq => ?_).trans (keepW hf1 hx fun q hq => ?_)
    · rcases hq with hq | hq | hq | hq
      · rw [hdi1, inRange_iff (by rw [e16]; omega_only [h0, h1, hk0]), e16] at hq; rw [hB] at h1'
        omega_only [hq, h1', h0, hk0]
      · rw [hn1, inRange_iff han] at hq; omega_only [hq, h2']
      · rw [inRange_iff b0] at hq; omega_only [hq, h3']
      · rw [inRange_iff (by rw [hwr]; omega_only [h0, h1, hk0]), hwr] at hq; omega_only [hq, h4', h0, hk0]
    · rw [inRange_iff (by rw [e8]; omega_only [h0, h1, hk0]), e8] at hq; rw [hB] at h1'
      omega_only [hq, h1', h0, hk0]
  have hwq : ∀ q n, NBlk m q n st.data.dmem → 0 < n → ∀ i, i + 8 ≤ n →
      word st2.data.dmem (q + BitVec.ofNat 64 i) = word st.data.dmem (q + BitVec.ofNat 64 i) := fun q n hq hn i hi => by
    have hqn := hq.fresh.1
    have hqg := hq.fresh.2.2.2
    have hqw := hq.apW hpre hn
    have hqB := fresh_apart hq.fresh hn hBm (by decide) hBn
    have hqa := haq q n hq hn
    unfold NoWrap at hqn
    unfold Apart at hqg hqw hqB hqa
    have ea : (q + BitVec.ofNat 64 i).toNat = q.toNat + i := toNat_add_ofNat _ _ (by omega_only [hqn, hi])
    exact hw2 _ (by omega_only [ea, hqn, hi]) (by rw [ea]; omega_only [hqB, hi]) (by rw [ea]; omega_only [hqa, hi])
      (by rw [ea]; omega_only [hqg, hi]) (by rw [ea]; omega_only [hqw, hW, h0, hk0, hi])
  have hfw : ∀ o, 40 ≤ o → o + 8 ≤ 240 →
      word st2.data.dmem (B m + BitVec.ofNat 64 o) = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho1 ho2 => by
    have e1 := fa0 hpre (o := o) (by omega_only [ho2])
    refine hw2 _ (by omega_only [e1, h0, h1, ho2, hk0]) (by rw [e1, hB]; omega_only [ho1, h0, hk0]) ?_ ?_ ?_
    · rw [e1, ← hB]; omega_only [haB, ho2]
    · rw [e1]; rw [hB] at hBg; omega_only [hBg, h0, hk0, ho2]
    · rw [e1]; omega_only [h0, hk0, ho1]
  have hlv : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q hq => by
    refine (hA.2 q fun he => ?_).trans (hl1 q)
    have := hF.2.1 0 (by decide)
    rw [BitVec.add_zero, ← he] at this
    rw [this] at hq
    exact absurd hq (by decide)
  have hblk : ∀ q n, NBlk m q n st.data.dmem → 0 < n → NBlk m q n st2.data.dmem := fun q n hq hn =>
    ⟨hq.ne, ⟨hq.fresh.1, hq.fresh.2.1, hq.fresh.2.2.1.of_kept (hk1.trans hk2), hq.fresh.2.2.2⟩,
      (hlv q (by have := hq.fresh.2.2.1.of_kept hk1 0 hn; rwa [BitVec.add_zero] at this)).trans hq.lv⟩
  have hsl := h.sl
  have hbk := h.bk
  have hbn : 0 < 24 * nB m := by have := hz.ps0; unfold nB nW; omega_only [this]
  refine ⟨hpc2, ⟨rsp_back hsp1 hsp2, hcf2, ?_, fun q hq => (hlv q (hkm q hq)).trans (h.nf.lv q hq),
    (hfw 80 (by decide) (by decide)).trans h.nf.out⟩, h.nz,
    ⟨⟨(hfw 152 (by decide) (by decide)).trans h.wts.hd.1, (hfw 160 (by decide) (by decide)).trans h.wts.hd.2.1,
      (hfw 168 (by decide) (by decide)).trans h.wts.hd.2.2⟩, hblk _ _ h.wts.bk hnw, fun i hi j hj =>
      (hwq _ _ h.wts.bk hnw _ (by omega_only [hi, hj])).trans (h.wts.val i hi j hj)⟩,
    hblk _ _ hbk hbn, h.ap, ⟨?_, ?_, ?_⟩,
    ⟨fun b h1' h2' => (hwq _ _ hbk hbn _ (by omega_only [h2'])).trans (hsl.cap b h1' h2'),
      fun b h1' h2' => (hwq _ _ hbk hbn _ (by omega_only [h2'])).trans (hsl.ptr b h1' h2'),
      fun b h1' h2' => (hwq _ _ hbk hbn _ (by omega_only [h2'])).trans (hsl.len b h1' h2'),
      fun b h1' h2' => hblk _ _ (hsl.bk b h1' h2') (by decide),
      fun b h1' h2' t ht j hj => (hwq _ _ (hsl.bk b h1' h2') (by decide) _ (by omega_only [ht, hj])).trans
        (hsl.val b h1' h2' t ht j hj), hsl.ap, hsl.apW, hsl.apB⟩,
    ⟨NBlk.of_fresh hkm hF hne hA.1, haq _ _ h.wts.bk hnw, haq _ _ hbk hbn,
      fun b _ h2' => haq _ _ (hsl.bk b (Nat.zero_le _) h2') (by decide), hal16⟩,
    fun t ht j hj => hzero t ht j hj, (hfw 72 (by decide) (by decide)).trans hc72, hbp, h12, h13, hbx⟩
  · refine ((h.nf.fr.trans hf1B).trans hso).mono fun q hq => ?_
    rcases hq with ((hq | hq | hq) | hq) | hq | hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr hq)
    · exact .inl (frame_in hpre hq)
    · refine .inl (frame_in hpre ?_)
      rw [hdi1, inRange_iff (by rw [e16]; omega_only [h0, h1, hk0]), e16] at hq
      rw [inRange_iff (by omega_only [hB, h0, h1, hk0]), hB]
      omega_only [hq, h0, hk0]
    · exact .inr (.inr (born_of hkm (fresh_in hF (by rw [hn1] at hq; exact hq))))
    · exact .inr (.inl hq)
    · refine .inl ?_
      rw [inRange_iff (by rw [hwr]; omega_only [h0, h1, hk0]), hwr] at hq
      rw [inRange_iff (by omega_only [hW, h0, h1, hk0]), hW]
      omega_only [hq, h0, hk0]
  · rw [hdi1] at hw0; rw [hw0]; exact hsi1
  · show word _ (B m + BitVec.ofNat 64 (16 + 8)) = word _ (FromElemZ.outOf st1.data + BitVec.ofNat 64 8)
    rw [hdi1, addr2 _ rfl]
  · rw [hdi1, addr2 _ rfl] at hw16; rw [hw16]; exact hsi1

/-- **`from_elem(1024)`, the accumulator**: to `A110`. -/
theorem nz104 {k D : Nat} : Nz104 k D := fun ⟨hp, hc⟩ m hpre w bb sp st h => by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := B_al hpre
  have hk := h.nf.cf.kept
  have hk0 : stack + 1248 ≤ Kw D + 224 := by unfold Kw; omega
  let E := Env.ofMachine st.data [(B m, 240)] (fun _ => 0) (Host.addrOf (k + 110)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := h.nf.rsp
  have hl : ∀ o, o + 8 ≤ 240 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq rfl (hBm.of_kept hk) ho
  have hc96 : word st.data.dmem (B m + BitVec.ofNat 64 96) = B m + BitVec.ofNat 64 176 :=
    h.clo _ (.tail _ (.tail _ (.head _)))
  have hc176 : word st.data.dmem (B m + BitVec.ofNat 64 176) = BitVec.ofNat 64 1024 :=
    h.clo _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
  have hm : Match E S104 st.data := by
    match_with using [S104] [hrsp, h.rbx] [hal]
    all_goals (rw [Env.base_eq (b := B m) (n := 240) rfl, show (Sym.load 0 96 8).eval E = E.load 0 96 8 from rfl,
      hl 96 (by decide), hc96, show BitVec.ofInt 64 176 = BitVec.ofNat 64 176 from rfl])
  ok_split w104_ok with c0kp c0ax c0bx c0si c0di c0sp c0r12 c0r13 c0ra c0ww c0rg
  walk_open hp w104 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hkm : Kept m.dmem st1.data.dmem := hk.trans hk1
  have hBn' := hBn
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 8) 8) :=
    hm1.sameOutside_range hwf c0ww (r := 0) (sz := 240) (lo := 8) (hi := 16) rfl (hBn'.mono (by decide)) (by decide)
  have e8 := fa0 hpre (o := 8) (by decide)
  have e16 := fa0 hpre (o := 16) (by decide)
  have hcf1 : CallFrame m (B m) (ws m) st1.data :=
    X86.Cfg.CallFrame.walk1 h.nf.cf hm1 hwf c0ww (r := 0) (sz := 240) rfl (ws_av8 m) rfl
  have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := (reg_of hm1 c0sp).trans (eval_ptr rfl 8)
  have hdi1 : FromElemZ.outOf st1.data = B m + BitVec.ofNat 64 16 := (reg_of hm1 c0di).trans (eval_ptr rfl 16)
  have hsi1 : reg st1.data .rsi = BitVec.ofNat 64 1024 := (reg_of hm1 c0si).trans ((hl 176 (by decide)).trans hc176)
  have hn1 : FromElemZ.nOf st1.data = 1024 := by unfold FromElemZ.nOf; rw [hsi1]; rfl
  have hs1 : (rspOf st1.data).toNat = (rspOf m).toNat - 224 := by rw [hsp1, e8]; omega_only [h0, hk0]
  have hwr : (WR 48 st1.data).toNat = (rspOf m).toNat - 224 - (stack + 80) := by
    unfold WR; rw [toNat_below (by omega_only [hs1, h0, hk0]), hs1]
  have hP : FromElemZ.Pre st1.data := by
    obtain ⟨wm, wnw⟩ := part_ok hpre.wMap hpre.wNw hkm (b := WR 48 st1.data) (n := stack + 40 + 48)
      (by rw [hwr, hW]; omega_only [h0, hk0]) (by rw [hwr, hW]; omega_only [h0, hk0])
    obtain ⟨om, onw⟩ := part_ok hBm hBn hkm (b := B m + BitVec.ofNat 64 16) (n := 24) (by rw [e16, hB]; omega_only [])
      (by rw [e16, hB]; omega_only [])
    refine ⟨⟨by omega_only [hs1, h0, hk0], wm, wnw, ?_, hcf1.df.trans hpre.df⟩, by rw [hn1]; decide,
      by rw [hdi1]; exact om, by rw [hdi1]; exact onw, ?_, ?_⟩
    · have g := hpre.wG; unfold Apart at g ⊢; rw [hwr]; omega_only [g, hW, h0, hk0]
    · rw [hdi1]; unfold Apart; rw [e16, hwr]; omega_only [h0, hk0]
    · rw [hdi1]; unfold Apart at hBg ⊢; rw [e16]; rw [hB] at hBg; omega_only [hBg, h0, hk0]
  refine CallFrame.step (X := fun q => InRange (B m + BitVec.ofNat 64 16) 24 q ∨ st1.data.dmem.get? q = none ∨
      InRange base size q ∨ InRange (WR 48 st1.data) (stack + 80) q) hcf1 hpc1 hc.fe hP ?_ ?_
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ⟨FromElemZ.blk st1.data st2.data, ?_⟩
  · intro d' hq
    obtain ⟨-, -, -, hnz, hso, hsv⟩ := hq
    obtain ⟨-, -, hF, -, -⟩ := hnz (by rw [hn1]; decide)
    refine ⟨hso.mono fun q hq => ?_, hsv⟩
    rcases hq with hq | hq | hq | hq
    · rw [hdi1] at hq; exact .inl hq
    · exact .inr (.inl (fresh_in hF hq))
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr hq))
  · intro p hp' j hj hx
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp'
    obtain ⟨hl1', hl2⟩ : 184 ≤ p.1 ∧ p.1 ≤ 232 := by
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rcases hx with hx | hx
    · rw [inRange_iff (by rw [e16]; omega_only [h0, h1, hk0]), e16, fa hpre (by omega_only [hl2, hj])] at hx
      omega_only [hx, hl1', h0, hk0]
    · exact word_miss2 hpre hkm (by omega_only [hl2, hj]) (n := stack + 80) (lo := WR 48 st1.data)
        (by rw [hwr, hB]; omega_only [h0, hk0, hl1']) hx
  exact fe_post hpre h hk1 hf1 hsp1 hdi1 hsi1 hn1 hwr hq hpc2 hsp2 hcf2
    (by rw [hcs2 _ rfl, reg_all hm1 c0kp (by simp)]; exact h.rbp)
    (by rw [hcs2 _ rfl, reg_of hm1 c0r12]; exact eval_ptr rfl 16)
    (by
      rw [hcs2 _ rfl, reg_of hm1 c0r13]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (st.data.regs.get64 .r13) = _
      rw [h.rbp, h.r13]
      simp only [BinOp.apply, low_W64, ext_W64])
    (by rw [hcs2 _ rfl, reg_of hm1 c0bx]; exact eval_ptr rfl 96)

end

end X86.Pilot.BS
