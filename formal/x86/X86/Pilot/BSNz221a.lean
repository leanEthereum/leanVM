module

public import X86.Pilot.BSNz217

/-!
# `deferred::bytecode_sums`: an element's store, and `free` of the accumulator

`after221`: the cuts past the blocks through a store of element `t` (16 bytes of the result's block). `P229`: at 229
after the last element, its walk `w229` and `free(a)` by `free_cut`, to `A235` (`l229`).
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks

@[expose] public section

variable [XHost] [AllocModel]

/-- **The store of element `t`**: what the cuts past the blocks keep, the elements `< t + 1`, the frame. -/
theorem after221 {D : Nat} {m : MachineData} (hpre : Pre D m) {w a r : BitVec 64} {t : Nat} {d d1 : MachineData}
    (hrf : RFix D m w a d) (hrb : RBlk m w a r d.dmem) (hres : ResV m r d.dmem t) (ht : t < 1024)
    (hf : SameOutside d.dmem d1.dmem (InRange (r + BitVec.ofNat 64 (16 * t)) 16)) (hk : Kept d.dmem d1.dmem)
    (hsp : rspOf d1 = B m + BitVec.ofNat 64 16) (hcf : CallFrame m (B m) (ws m) d1)
    (h0w : word d1.dmem (r + BitVec.ofNat 64 (16 * t)) = sumW m t 0)
    (h1w : word d1.dmem (r + BitVec.ofNat 64 (16 * t + 8)) = sumW m t 1) :
    RFix D m w a d1 ∧ RBlk m w a r d1.dmem ∧ ResV m r d1.dmem (t + 1) ∧
      ∀ o, o + 8 ≤ 240 → word d1.dmem (B m + BitVec.ofNat 64 o) = word d.dmem (B m + BitVec.ofNat 64 o) := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hk0 : 232 ≤ Kw D + 224 := by unfold Kw; omega
  have hz := hpre.nz hrf.nz
  have hnw : 0 < 16 * nW m := by have := hz.ps0; unfold nW; omega_only [this]
  have hb := hrb.bk
  have hrn := hb.fresh.1
  have rB := fresh_apart hb.fresh (by decide) hBm (by decide) hBn
  unfold NoWrap at hrn
  unfold Apart at rB
  have e := toNat_add_ofNat r (16 * t) (by omega_only [hrn, ht])
  have hfr : SameOutside d.dmem d1.dmem (InRange r 16384) := hf.mono fun q hq => by
    rw [inRange_iff (by rw [e]; omega_only [hrn, ht]), e] at hq
    rw [inRange_iff hrn]
    omega_only [hq, ht]
  have hl : ∀ q, live d1.dmem q = live d.dmem q := live_eq hfr fun i hi hx => by
    have g := hb.fresh.2.2.2
    have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at b0
    unfold Apart at g
    rw [inRange_iff hrn, toNat_add_ofNat _ _ (by omega_only [b0, hi])] at hx
    omega_only [hx, g, hi]
  have hwq : ∀ q n, NBlk m q n d.dmem → Apart q n r 16384 → ∀ i, i + 8 ≤ n →
      word d1.dmem (q + BitVec.ofNat 64 i) = word d.dmem (q + BitVec.ofNat 64 i) := fun q n hq hqr i hi => by
    have hqn := hq.fresh.1
    unfold NoWrap at hqn
    unfold Apart at hqr
    have ea : (q + BitVec.ofNat 64 i).toNat = q.toNat + i := toNat_add_ofNat _ _ (by omega_only [hqn, hi])
    refine keepW hfr (by omega_only [ea, hqn, hi]) fun x hx => ?_
    rw [inRange_iff hrn] at hx
    rw [ea]
    omega_only [hx, hqr, hi]
  have hfw : ∀ o, o + 8 ≤ 240 → word d1.dmem (B m + BitVec.ofNat 64 o) = word d.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => by
      have e1 := fa0 hpre (o := o) (by omega_only [ho])
      refine keepW hfr (by omega_only [e1, h0, h1, ho, hk0]) fun x hx => ?_
      rw [inRange_iff hrn] at hx
      rw [e1]
      rw [hB] at rB
      omega_only [hx, rB, ho, h0, hk0]
  have hnf : NFix D m d1 := ⟨hsp, hcf, (hrf.nf.fr.trans hfr).mono fun _ hq =>
      hq.elim id fun h' => .inr (.inr (fresh_in hb.fresh h')), fun q hq => (hl q).trans (hrf.nf.lv q hq),
    (hfw 80 (by decide)).trans hrf.nf.out⟩
  refine ⟨⟨hnf, hrf.nz, ⟨⟨(hfw 152 (by decide)).trans hrf.wts.hd.1, (hfw 160 (by decide)).trans hrf.wts.hd.2.1,
      (hfw 168 (by decide)).trans hrf.wts.hd.2.2⟩, hrf.wts.bk.keep hk (hl _), fun i hi j hj =>
      (hwq _ _ hrf.wts.bk hrb.apW.symm _ (by omega_only [hi, hj])).trans (hrf.wts.val i hi j hj)⟩,
    hrf.bk.keep hk (hl _), hrf.apW, fun s hs j hj =>
      (hwq _ _ hrf.bk hrb.apA.symm _ (by omega_only [hs, hj])).trans (hrf.av s hs j hj),
    (hfw 72 (by decide)).trans hrf.w72⟩, ⟨hb.keep hk (hl _), hrb.apW, hrb.apA⟩, fun s hs j hj => ?_, hfw⟩
  rcases Nat.lt_or_ge s t with hst | hst
  · have ea : (r + BitVec.ofNat 64 (16 * s + 8 * j)).toNat = r.toNat + (16 * s + 8 * j) :=
      toNat_add_ofNat _ _ (by omega_only [hrn, hst, ht, hj])
    rw [keepW hf (by omega_only [ea, hrn, hst, ht, hj]) fun x hx => by
      rw [inRange_iff (by rw [e]; omega_only [hrn, ht]), e] at hx
      rw [ea]
      omega_only [hx, hst, hj]]
    exact hres s hst j hj
  · have hs' : s = t := by omega_only [hs, hst]
    subst hs'
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact h0w
    · exact h1w

/-- At 229 after the last element: the accumulator's capacity in RBX. -/
structure P229 (k D : Nat) (m : MachineData) (w a r : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 229)
  rf : RFix D m w a st.data
  rb : RBlk m w a r st.data.dmem
  res : ResV m r st.data.dmem 1024
  c16 : word st.data.dmem (B m + BitVec.ofNat 64 16) = BitVec.ofNat 64 1024
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 1024
  r14 : st.data.regs.get64 .r14 = r
  r15 : st.data.regs.get64 .r15 = a
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1024

/-- **`free(a)`**: from 229 to `A235`. -/
theorem l229 {k D : Nat} (hh : Hyp k D) {m : MachineData} (hpre : Pre D m) {w a r : BitVec 64} {st : MachineState}
    (h : P229 k D m w a r st) : Eventually stepX (A235 k D m w r) st := by
  obtain ⟨hp, hc⟩ := hh
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := B_al hpre
  have hk := h.rf.nf.cf.kept
  have hz := hpre.nz h.rf.nz
  have hnw : 0 < nW m := by have := hz.ps0; unfold nW; omega_only [this]
  let E := Env.ofMachine st.data [(B m, 240)] (fun _ => 0) (Host.addrOf (k + 235)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := h.rf.nf.rsp
  have hm : Match E S229 st.data := by match_with using [S229] [hrsp] [hal]
  have hl80 : E.load 0 80 8 = outOf m := (load_eq rfl (hBm.of_kept hk) (by decide)).trans h.rf.nf.out
  ok_split w229_ok with a0kp a0bx a0sp a0mem a0rg c1kp c1bx c1di c1sp c1ra c1ww c1rg
  walk_open hp w229 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have hc' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rbx) (st.data.regs.get64 .rbx))
      (BitVec.ofNat 64 0) = true := hc1.1
    rw [andZ, h.rbx, eqN] at hc'
    exact absurd hc' (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hBn' := hBn
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 8) 8) :=
    hm1.sameOutside_range hwf c1ww (r := 0) (sz := 240) (lo := 8) (hi := 16) rfl (hBn'.mono (by decide)) (by decide)
  have hcf1 : CallFrame m (B m) (ws m) st1.data :=
    X86.Cfg.CallFrame.walk1 h.rf.nf.cf hm1 hwf c1ww (r := 0) (sz := 240) rfl (ws_av8 m) rfl
  have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := (reg_of hm1 c1sp).trans (eval_ptr rfl 8)
  have hdi1 : reg st1.data .rdi = a := (reg_of hm1 c1di).trans h.r15
  refine free_cut hpre hc.fr h.rf.nf hk1 hf1 hcf1 hpc1 hsp1 hdi1 h.rf.bk (by decide)
    fun st2 hpc2 hcs2 fa => .done _ ?_
  have hrb := h.rb
  refine ⟨hpc2, fa.nf, h.rf.nz, h.rf.wts.free fa hnw h.rf.apW.symm, fa.blk r _ hrb.bk (by decide) hrb.apA, hrb.apW,
    fun t ht j hj => (fa.bw r _ hrb.bk (by decide) hrb.apA _ (by omega_only [ht, hj])).trans (h.res t ht j hj),
    (fa.fw 16 (by decide) (by decide)).trans h.c16, (fa.fw 72 (by decide) (by decide)).trans h.rf.w72, ?_, ?_, ?_⟩
  · rw [hcs2 _ rfl, reg_of hm1 c1bx]; exact hl80
  · rw [hcs2 _ rfl, reg_all hm1 c1kp (by simp)]; exact h.r14
  · rw [hcs2 _ rfl, reg_all hm1 c1kp (by simp)]; exact h.rbp

end

end X86.Pilot.BS
