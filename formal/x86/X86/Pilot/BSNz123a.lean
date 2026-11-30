module

public import X86.Pilot.BSNz137
public import X86.Pilot.VecLanes128

/-!
# `deferred::bytecode_sums`: a slot's XOR, and `free` of a block's slots

`xorLane`: a lane of the XMM XOR of two `lanes4` pairs. `after123`: the blocks loop's cut through a store of the
accumulator's slot `t` (32 bytes of its block). `P133`: at 133 after a block's last slot, its walk `w133` and
`free(sp b)` by `free_cut`, to `A137` (`l133`).
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks

@[expose] public section

/-- Lane `k` of the XMM XOR of two `lanes4` pairs. -/
theorem xorLane [Labels] (E : Env) (x0 x1 y0 y1 : Sym) {k : Nat} (hk : k < 2) :
    (Sym.vlane (.un .low .W128 (.bin .xor .W128 (.lanes4 x0 x1 (.lit 0) (.lit 0))
      (.lanes4 y0 y1 (.lit 0) (.lit 0)))) k).eval E =
      ([x0, x1].getD k (.lit 0)).eval E ^^^ ([y0, y1].getD k (.lit 0)).eval E := by
  show ((VSym.un .low .W128 _).eval E).extractLsb' (64 * k) 64 = _
  rw [show (VSym.un .low .W128 (.bin .xor .W128 (.lanes4 x0 x1 (.lit 0) (.lit 0))
      (.lanes4 y0 y1 (.lit 0) (.lit 0)))).eval E = VUn.apply .low .W128 ((VSym.bin .xor .W128
        (.lanes4 x0 x1 (.lit 0) (.lit 0)) (.lanes4 y0 y1 (.lit 0) (.lit 0))).eval E) from rfl]
  simp only [VUn.apply, lane_vext]
  rw [lane_vlow _ _ _ (VecLanes.w128 hk), VecLanes.xor128 E _ _ hk, VecLanes.lanes4_lane (env := E) _ _ _ _ (by omega),
    VecLanes.lanes4_lane (env := E) _ _ _ _ (by omega)]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl

variable [XHost] [AllocModel]

/-- **The store of slot `t`**: what the blocks loop keeps, the frame's words and the accumulator's other slots. -/
theorem after123 {D : Nat} {m : MachineData} (hpre : Pre D m) {w bb a : BitVec 64} {sp : Nat → BitVec 64} {b t : Nat}
    {d d1 : MachineData} (hxf : XFix D m w bb a d) (ht : t < 1024) (hsl : Slots m w bb sp d.dmem b)
    (hacc : AccB m w bb sp a d.dmem b)
    (hf : SameOutside d.dmem d1.dmem (InRange (a + BitVec.ofNat 64 (32 * t)) 32)) (hk : Kept d.dmem d1.dmem)
    (hsp : rspOf d1 = B m + BitVec.ofNat 64 16) (hcf : CallFrame m (B m) (ws m) d1)
    (hbp : d1.regs.get64 .rbp = bb) (h12 : d1.regs.get64 .r12 = BitVec.ofNat 64 1024)
    (h13 : d1.regs.get64 .r13 = bb + BitVec.ofNat 64 (24 * nB m)) (h15 : d1.regs.get64 .r15 = a)
    (hbx : d1.regs.get64 .rbx = B m + BitVec.ofNat 64 96) :
    XFix D m w bb a d1 ∧ Slots m w bb sp d1.dmem b ∧ AccB m w bb sp a d1.dmem b ∧
      ∀ s, s < 1024 → s ≠ t → ∀ j < 4, word d1.dmem (a + BitVec.ofNat 64 (32 * s + 8 * j)) =
        word d.dmem (a + BitVec.ofNat 64 (32 * s + 8 * j)) := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hk0 : 232 ≤ Kw D + 224 := by unfold Kw; omega
  have hz := hpre.nz hxf.nz
  have hnw : 0 < 16 * nW m := by have := hz.ps0; unfold nW; omega_only [this]
  have hbn : 0 < 24 * nB m := by have := hz.ps0; unfold nB nW; omega_only [this]
  have hb := hacc.bk
  have han := hb.fresh.1
  have aB := fresh_apart hb.fresh (by decide) hBm (by decide) hBn
  unfold NoWrap at han
  unfold Apart at aB
  have e := toNat_add_ofNat a (32 * t) (by omega_only [han, ht])
  have hfa : SameOutside d.dmem d1.dmem (InRange a 32768) := hf.mono fun q hq => by
    rw [inRange_iff (by rw [e]; omega_only [han, ht]), e] at hq
    rw [inRange_iff han]
    omega_only [hq, ht]
  have hl : ∀ q, live d1.dmem q = live d.dmem q := live_eq hfa fun i hi hx => by
    have g := hb.fresh.2.2.2
    have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at b0
    unfold Apart at g
    rw [inRange_iff han, toNat_add_ofNat _ _ (by omega_only [b0, hi])] at hx
    omega_only [hx, g, hi]
  have hwq : ∀ q n, NBlk m q n d.dmem → Apart q n a 32768 → ∀ i, i + 8 ≤ n →
      word d1.dmem (q + BitVec.ofNat 64 i) = word d.dmem (q + BitVec.ofNat 64 i) := fun q n hq hqa i hi => by
    have hqn := hq.fresh.1
    unfold NoWrap at hqn
    unfold Apart at hqa
    have ea : (q + BitVec.ofNat 64 i).toNat = q.toNat + i := toNat_add_ofNat _ _ (by omega_only [hqn, hi])
    refine keepW hfa (by omega_only [ea, hqn, hi]) fun x hx => ?_
    rw [inRange_iff han] at hx
    rw [ea]
    omega_only [hx, hqa, hi]
  have hfw : ∀ o, o + 8 ≤ 240 → word d1.dmem (B m + BitVec.ofNat 64 o) = word d.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => by
      have e1 := fa0 hpre (o := o) (by omega_only [ho])
      refine keepW hfa (by omega_only [e1, h0, h1, ho, hk0]) fun x hx => ?_
      rw [inRange_iff han] at hx
      rw [e1]
      rw [hB] at aB
      omega_only [hx, aB, ho, h0, hk0]
  have hnf : NFix D m d1 := ⟨hsp, hcf, (hxf.nf.fr.trans hfa).mono fun _ hq =>
      hq.elim id fun h' => .inr (.inr (fresh_in hb.fresh h')), fun q hq => (hl q).trans (hxf.nf.lv q hq),
    (hfw 80 (by decide)).trans hxf.nf.out⟩
  have hbk := hxf.bk
  refine ⟨⟨hnf, hxf.nz, ⟨⟨(hfw 152 (by decide)).trans hxf.wts.hd.1, (hfw 160 (by decide)).trans hxf.wts.hd.2.1,
      (hfw 168 (by decide)).trans hxf.wts.hd.2.2⟩, hxf.wts.bk.keep hk (hl _), fun i hi j hj =>
      (hwq _ _ hxf.wts.bk hacc.apW.symm _ (by omega_only [hi, hj])).trans (hxf.wts.val i hi j hj)⟩,
    hbk.keep hk (hl _), hxf.ap, ⟨(hfw 16 (by decide)).trans hxf.hd.1, (hfw 24 (by decide)).trans hxf.hd.2.1,
      (hfw 32 (by decide)).trans hxf.hd.2.2⟩, (hfw 72 (by decide)).trans hxf.w72, hbp, h12, h13, h15, hbx⟩,
    ⟨fun b' h1' h2' => (hwq _ _ hbk hacc.apB.symm _ (by omega_only [h2'])).trans (hsl.cap b' h1' h2'),
      fun b' h1' h2' => (hwq _ _ hbk hacc.apB.symm _ (by omega_only [h2'])).trans (hsl.ptr b' h1' h2'),
      fun b' h1' h2' => (hwq _ _ hbk hacc.apB.symm _ (by omega_only [h2'])).trans (hsl.len b' h1' h2'),
      fun b' h1' h2' => (hsl.bk b' h1' h2').keep hk (hl _),
      fun b' h1' h2' s hs j hj => (hwq _ _ (hsl.bk b' h1' h2') (hacc.apS b' h1' h2').symm _
        (by omega_only [hs, hj])).trans (hsl.val b' h1' h2' s hs j hj), hsl.ap, hsl.apW, hsl.apB⟩,
    ⟨hb.keep hk (hl _), hacc.apW, hacc.apB, hacc.apS, hacc.al⟩, fun s hs hst j hj => ?_⟩
  have ea : (a + BitVec.ofNat 64 (32 * s + 8 * j)).toNat = a.toNat + (32 * s + 8 * j) :=
    toNat_add_ofNat _ _ (by omega_only [han, hs, hj])
  refine keepW hf (by omega_only [ea, han, hs, hj]) fun x hx => ?_
  rw [inRange_iff (by rw [e]; omega_only [han, ht]), e] at hx
  rw [ea]
  rcases Nat.lt_or_gt_of_ne hst with h' | h' <;> omega_only [hx, h', hj]

/-- At 133 after a block's last slot: its slots' capacity in RAX, their block in RDI. -/
structure P133 (k D : Nat) (m : MachineData) (w bb : BitVec 64) (sp : Nat → BitVec 64) (a : BitVec 64) (b : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 133)
  xf : XFix D m w bb a st.data
  lt : b < nB m
  sl : Slots m w bb sp st.data.dmem b
  acc : AccB m w bb sp a st.data.dmem b
  av : AccV a st.data.dmem (accP m (b + 1))
  r14 : st.data.regs.get64 .r14 = bb + BitVec.ofNat 64 (24 * b)
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 1024
  rdi : st.data.regs.get64 .rdi = sp b

/-- **`free(sp b)`**: from 133 to `A137`. -/
theorem l133 {k D : Nat} (hh : Hyp k D) {m : MachineData} (hpre : Pre D m) {w bb a : BitVec 64}
    {sp : Nat → BitVec 64} {b : Nat} {st : MachineState} (h : P133 k D m w bb sp a b st) :
    Eventually stepX (A137 k D m w bb sp a b) st := by
  obtain ⟨hp, hc⟩ := hh
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := B_al hpre
  have hk := h.xf.nf.cf.kept
  have hz := hpre.nz h.xf.nz
  have hnw : 0 < nW m := by have := hz.ps0; unfold nW; omega_only [this]
  have hbn : 0 < 24 * nB m := by have := hz.ps0; unfold nB nW; omega_only [this]
  have hlt := h.lt
  let E := Env.ofMachine st.data [(B m, 240)] (fun _ => 0) (Host.addrOf (k + 137)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := h.xf.nf.rsp
  have hm : Match E S133 st.data := by match_with using [S133] [hrsp, h.xf.rbx] [hal]
  ok_split w133_ok with a0kp a0bx a0sp a0mem a0rg c1kp c1bx c1sp c1ra c1ww c1rg
  walk_open hp w133 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have hc' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax))
      (BitVec.ofNat 64 0) = true := hc1.1
    rw [andZ, h.rax, eqN] at hc'
    exact absurd hc' (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hBn' := hBn
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 8) 8) :=
    hm1.sameOutside_range hwf c1ww (r := 0) (sz := 240) (lo := 8) (hi := 16) rfl (hBn'.mono (by decide)) (by decide)
  have hcf1 : CallFrame m (B m) (ws m) st1.data :=
    X86.Cfg.CallFrame.walk1 h.xf.nf.cf hm1 hwf c1ww (r := 0) (sz := 240) rfl (ws_av8 m) rfl
  have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := (reg_of hm1 c1sp).trans (eval_ptr rfl 8)
  have hdi1 : reg st1.data .rdi = sp b := (reg_all hm1 c1kp (by simp)).trans h.rdi
  have hsb := h.sl.bk b (Nat.le_refl _) hlt
  refine free_cut hpre hc.fr h.xf.nf hk1 hf1 hcf1 hpc1 hsp1 hdi1 hsb (by decide)
    fun st2 hpc2 hcs2 fa => .done _ ?_
  have hsl := h.sl
  have hbk := h.xf.bk
  have hBs : Apart bb (24 * nB m) (sp b) 32768 := (hsl.apB b (Nat.le_refl _) hlt).symm
  refine ⟨hpc2, ⟨fa.nf, h.xf.nz, h.xf.wts.free fa hnw (hsl.apW b (Nat.le_refl _) hlt).symm,
    fa.blk bb _ hbk hbn hBs, h.xf.ap, h.xf.hd.fw fa.fw (by decide) (by decide),
    (fa.fw 72 (by decide) (by decide)).trans h.xf.w72, ?_, ?_, ?_, ?_, ?_⟩, hlt,
    ⟨fun b' h1' h2' => (fa.bw bb _ hbk hbn hBs _ (by omega_only [h2'])).trans (hsl.cap b' (by omega) h2'),
      fun b' h1' h2' => (fa.bw bb _ hbk hbn hBs _ (by omega_only [h2'])).trans (hsl.ptr b' (by omega) h2'),
      fun b' h1' h2' => (fa.bw bb _ hbk hbn hBs _ (by omega_only [h2'])).trans (hsl.len b' (by omega) h2'),
      fun b' h1' h2' => fa.blk _ _ (hsl.bk b' (by omega) h2') (by decide) (hsl.ap b b' (Nat.le_refl _) h1' h2').symm,
      fun b' h1' h2' s hs j hj => (fa.bw _ _ (hsl.bk b' (by omega) h2') (by decide)
        (hsl.ap b b' (Nat.le_refl _) h1' h2').symm _ (by omega_only [hs, hj])).trans
        (hsl.val b' (by omega) h2' s hs j hj),
      fun b1 b2 h1' h2' h3' => hsl.ap b1 b2 (by omega) h2' h3', fun b' h1' h2' => hsl.apW b' (by omega) h2',
      fun b' h1' h2' => hsl.apB b' (by omega) h2'⟩,
    ⟨fa.blk a _ h.acc.bk (by decide) (h.acc.apS b (Nat.le_refl _) hlt), h.acc.apW, h.acc.apB,
      fun b' h1' h2' => h.acc.apS b' (by omega) h2', h.acc.al⟩,
    h.av.free fa h.acc.bk (h.acc.apS b (Nat.le_refl _) hlt), ?_⟩
  · rw [hcs2 _ rfl, reg_all hm1 c1kp (by simp)]; exact h.xf.rbp
  · rw [hcs2 _ rfl, reg_all hm1 c1kp (by simp)]; exact h.xf.r12
  · rw [hcs2 _ rfl, reg_all hm1 c1kp (by simp)]; exact h.xf.r13
  · rw [hcs2 _ rfl, reg_all hm1 c1kp (by simp)]; exact h.xf.r15
  · rw [hcs2 _ rfl, reg_of hm1 c1bx]; exact eval_ptr rfl 96
  · rw [hcs2 _ rfl, reg_all hm1 c1kp (by simp)]; exact h.r14

end

end X86.Pilot.BS
