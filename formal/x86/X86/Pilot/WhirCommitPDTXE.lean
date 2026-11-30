module

public import X86.Pilot.WhirCommitPDTXE3
public import X86.Pilot.WhirCommitPDTXWalks
public import X86.Pilot.WhirCommitPDTJ
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `commit_words`: `transform`'s dispatch

`xE` (`XEOk`): from `E490`, `x490` stores the closure `[self, &num_ntts, &split, done, vtable, pairs, 1, n, n]` at
`G + 336` and calls `dispatch(2^split, New_call_27, &closure)` (`ADispatchSpec D`, the family `NC27Fam.fam bR`, its
entry facts `atX`), to `D507`: the codeword `cwM` (`xr_cw`), the leaves `nodeW 0` (`xr_lv`).
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDTWalks
open X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc X86.Pilot.NC27Fam
open X86.End (stackWin)

@[expose] public section

section
variable [XHost] [AllocModel]

omit [XHost] in
/-- A block of this run through `dispatch`'s return: data memory kept, its registry entry kept. -/
theorem Blk.keepD {d0 : DataMem} {d d' : MachineData} {a : BitVec 64} {n : Nat} (h : Blk d0 d.dmem a n) (hn : 0 < n)
    (hk : Kept d.dmem d'.dmem) (hr : DispatchAlloc.RegKept d d') : Blk d0 d'.dmem a n := by
  have h0 := h.map 0 hn
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  exact ⟨h.ne, h.nw, h.map.of_kept hk, h.rg, h.fresh, (hr a h0).trans h.lv⟩

/-- **`transform`'s dispatch.** -/
theorem xE {SX k D : Nat} (hp : Placed code k) (hd : DispatchAllocRg.ADispatchSpecRg D)
    (h27 : ∀ R, Spec (Labels.label t27L) (NC27.Pre R) (NC27.PostKRg R))
    (hz : (Labels.label t27L).toBitVec.toNat < 2 ^ 32) (hbf : BflyOk SX) (hvt : VtOk SX)
    (htr : ∀ d p n, live d p = some n → p.toNat + n < 2 ^ 64) (hSX : 296 ≤ SX) (hD : D + stack + 18200 ≤ SX)
    (hl : ∀ m, Pre SX m → 0 < (argsOf m).lir) : XEOk SX k := by
  intro m hpre p q st hE
  have g := geo hpre (by omega)
  have cn := cwN hpre
  have xn := xnE hpre
  have hb := hE.xb
  have hk := hb.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hE.rsp.trans (G_B0 m)
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) (Host.addrOf (k + 507)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E V0 st.data := by match_with using [V0] [hrsp] [hz0]
  ok_split w490_ok with cs0 k0 ax0 dx0 si0 sp0 ret0 m416 m408 m400 m392 m384 m376 m368 m360 m352 ww0 rg0
  wc_open hp x490 hwf hE.pc hm [] as st1 hm1 hc1 hpc1
  obtain ⟨hb1, hf1⟩ := XB.walk hpre (by omega) hb hm1 hwf ww0 rfl rfl rfl (by decide) (by decide)
  have hk1 := hb1.fx.cf.kept
  have hs1 : rspOf st1.data = B0 m + BitVec.ofNat 64 8 := (reg_of hm1 sp0).trans (eval_ptr (sz := 1168) rfl 8)
  have e8 : (B0 m + BitVec.ofNat 64 8).toNat = (B0 m).toNat + 8 := frame_nat hBn (by decide)
  have hW : ∀ o, o + 8 ≤ 1168 → word st1.data.dmem (B0 m + BitVec.ofNat 64 o) =
      (loadSym x490.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1168) (by rw [rg0]; rfl) rfl ho
  have fW : ∀ o, o + 24 ≤ 1168 → fw m st1.data.dmem o = (loadSym x490.S0.mem 0 (o + 16) 8).eval E :=
    fun o ho => by
    rw [fwB]; exact hW _ (by omega)
  have hkr : ∀ r, r ∈ [Reg64.rcx, .rdi, .r8, .r9, .r10, .r11] → st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr => reg_all hm1 k0 hr
  have hcs1 : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr => reg_cs hm1 cs0 hr
  -- what the walk keeps
  have fK1 : ∀ o, o ∈ tq0W ++ [8] → fw m st1.data.dmem o = fw m st.data.dmem o := fun o ho =>
    tq_fw hpre (by omega) (l := tq0W ++ [8]) (by decide) hf1
      (fun x hx => (notTQ_lim hpre (by omega) hb.mf (l := tq0W ++ [8]) (by decide) hx).2) (.inl ho)
  have qN := hb.qb.nw
  have hel1 : ElAt (argsOf m) p (fw m st1.data.dmem 176) q (argsOf m).nbk st1.data.dmem := by
    have hqk : ∀ o, o + 8 ≤ 32 * (argsOf m).nbk →
        word st1.data.dmem (q + BitVec.ofNat 64 o) = word st.data.dmem (q + BitVec.ofNat 64 o) := fun o ho =>
      hf1.word fun j hj hx => lim_notBlk hpre (by omega) hb.qb (by omega) (l := []) rfl hx
        (by rw [add_add]; exact inRange_self qN (by omega))
    rw [fK1 176 (by simp [tq0W])]
    intro e he
    obtain ⟨a1, a2, a3, a4⟩ := hE.el e he
    have := Nat.mul_le_mul_left 32 (Nat.succ_le_of_lt he)
    exact ⟨(hqk _ (by omega)).trans a1, (hqk _ (by omega)).trans a2, (hqk _ (by omega)).trans a3,
      (hqk _ (by omega)).trans a4⟩
  have hdt : dataOf st1.data = G m + BitVec.ofNat 64 336 := by
    unfold dataOf; rw [reg, reg_of hm1 dx0]; exact (eval_ptr (sz := 1168) rfl 352).trans (G_off m 336).symm
  have hnbl : (argsOf m).nbk < 2 ^ 64 := by
    have : 2 ^ (argsOf m).split ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by have := xn.sd; have := xn.ld; omega)
    unfold Args.nbk; omega
  have hn : nOf st1.data = (argsOf m).nbk := by
    unfold nOf; rw [reg, hkr .rdi (by simp), hE.rdi, tnl hnbl]
  obtain ⟨hA, hac⟩ := atX hpre hSX hb1 hel1 (hbf m hpre) (hvt m hpre) htr (hl m hpre) hdt
    (by rw [fW 336 (by omega), m352]; exact (eval_ptr (sz := 1168) rfl 128).trans (G_off m 112).symm)
    (by rw [fW 344 (by omega), m360]; exact (eval_ptr (sz := 1168) rfl 320).trans (G_off m 304).symm)
    (by rw [fW 352 (by omega), m368]; exact (eval_ptr (sz := 1168) rfl 224).trans (G_off m 208).symm)
    (by rw [fW 360 (by omega), m376]; exact (eval_ptr (sz := 1168) rfl 304).trans (G_off m 288).symm)
    (by rw [fW 368 (by omega), m384]; rfl) (by rw [fW 376 (by omega), m392]; exact hE.rbx)
    (by rw [fW 384 (by omega), m400]; rfl) (by rw [fW 392 (by omega), m408]; exact hE.rdi) hn
  have hcall : callOf st1.data = Labels.label t27L := by
    unfold callOf
    rw [reg, reg_of hm1 si0]
    have e : (Sym.un .trunc .W32 (.label t27L)).eval E = (Labels.label t27L).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      show (UnOp.apply .trunc .W32 (Labels.label t27L).toBitVec).toNat = _
      simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
      omega
    rw [e]
    rfl
  -- the window
  have hSf : (fam (argsOf m).bR).S ≤ stack + 18176 := by
    show NC27.wsz _ + 128 ≤ _
    unfold NC27.wsz Args.bR
    have := xn.ld
    omega
  generalize hSv : (fam (argsOf m).bR).S = Sv at hSf
  have hwin : (stackWin (D + Sv) st1.data).toNat = (B0 m).toNat + 8 - (D + Sv) := by
    unfold stackWin; rw [hs1, toNat_below (by rw [e8]; omega_only [g.hB, g.sp, hD, hSf]), e8]
  have hst : StackOk st1.data (D + Sv) := by
    refine ⟨by rw [hs1, e8]; omega_only [g.hB, g.sp, hD, hSf], by rw [hs1, e8]; omega_only [g.hB, g.w0, g.hW, g.sp],
      ?_⟩
    exact (part_ok hpre.wMap hpre.wNw hk1 (b := stackWin (D + Sv) st1.data) (n := D + Sv + 8)
      (by omega_only [hwin, g.hB, g.hW, g.sp, hD, hSf]) (by omega_only [hwin, g.hB, g.hW, g.sp, hD, hSf])).1
  have winN : ∀ x, InRange (stackWin (D + Sv) st1.data) (D + Sv + 8) x →
      (B0 m).toNat + 8 - (D + Sv) ≤ x.toNat ∧ x.toNat < (B0 m).toNat + 16 := fun x hx => by
    rw [inRange_iff (by omega_only [hwin, g.hB, g.w0, g.hW, g.sp, hD, hSf]), hwin] at hx
    omega_only [hx, g.hB, g.sp, hD, hSf]
  have outBlk : ∀ (a : BitVec 64) (N : Nat), Blk m.dmem st1.data.dmem a N → 0 < N →
      ∀ x : BitVec 64, a.toNat ≤ x.toNat → x.toNat < a.toNat + N → (B0 m).toNat + 8 - (D + Sv) ≤ x.toNat →
        x.toNat < (B0 m).toNat + 16 → False := fun a N hbk hN x h1 h2 h3 h4 => by
    have hob := blk_out hpre hbk hN
    omega_only [hob, h1, h2, h3, h4, g.hB, g.hW, g.sp, hD, hSf]
  have frX : ∀ o n, o + n ≤ 1152 → 0 < n → ∀ x, InRange (G m + BitVec.ofNat 64 o) n x →
      (B0 m).toNat + 16 + o ≤ x.toNat := fun o n h hn0 x hx => by
    rw [G_off] at hx
    have e := frame_nat hBn (o := o + 16) (by omega)
    rw [inRange_iff (by rw [e]; omega), e] at hx
    omega
  have apW : ∀ {a : BitVec 64} {N : Nat}, Apart a N (W SX m) (SX + 1152) → NoWrap a N → ∀ x, InRange a N x →
      (B0 m).toNat + 8 - (D + Sv) ≤ x.toNat → x.toNat < (B0 m).toNat + 16 → False := fun hap hnw x hx h1 h2 => by
    unfold Apart at hap
    unfold NoWrap at hnw
    rw [inRange_iff hnw] at hx
    omega_only [hap, hx, h1, h2, g.hB, g.hW, g.sp, hD, hSf]
  have hcb1 := hb1.cb
  have hmf1 := hb1.mf
  have hpb : ∀ x, InRange p (32768 * (argsOf m).items) x → p.toNat ≤ x.toNat ∧
      x.toNat < p.toNat + 32768 * (argsOf m).items := fun x hx => TJF.in_nat hcb1.db.nw hx
  have hlbN : ∀ x, InRange (fw m st1.data.dmem 176) (32 * 2 ^ (argsOf m).ld) x →
      (fw m st1.data.dmem 176).toNat ≤ x.toNat ∧
        x.toNat < (fw m st1.data.dmem 176).toNat + 32 * 2 ^ (argsOf m).ld :=
    fun x hx => TJF.in_nat hmf1.lb.nw hx
  have hpos := Nat.two_pow_pos (argsOf m).ld
  have hc0 := cn.c0
  have hit := cn.it
  have outX : ∀ x, (fam (argsOf m).bR).out st1.data 0 (nOf st1.data) x →
      (B0 m).toNat + 8 - (D + Sv) ≤ x.toNat → x.toNat < (B0 m).toNat + 16 → False := fun x hx h1 h2 => by
    rcases TXF.blk_in hA hx with h | h
    · exact outBlk _ _ hcb1.db (by omega) x h.1 h.2 h1 h2
    · exact outBlk _ _ hmf1.lb (by omega) x h.1 h.2 h1 h2
  have tbW := hpre.tW
  have hts := hpre.tabs
  have hbf1 := hbf m hpre
  have hvt1 := hvt m hpre
  have hBm1 := (frame_ok hpre (by omega) hk1).1
  have htk := TXF.tasksRg hA (by rw [hcall]; exact h27 _)
  have hPre : APre D (fam (argsOf m).bR) st1.data := by
    rw [← hSv] at hst
    refine TXF.preA hA hst (by rw [hs1, e8]; omega_only [hz0]) (hb1.fx.cf.df.trans hpre.df) (fun x hx hro => ?_)
      ?_ htk.toA
    · rw [hSv] at hx
      have hx' := winN x hx
      rcases hro with (h | h | h | h | h | ⟨j, hj, h⟩ | h | h | h | h | h) | h
      · rw [hdt] at h; have := frX 336 64 (by omega) (by decide) x h; omega
      · rw [hac.nnA] at h; have := frX 304 8 (by omega) (by decide) x h; omega
      · rw [hac.spA] at h; have := frX 208 8 (by omega) (by decide) x h; omega
      · rw [hac.bk, hac.tot] at h
        have := TJF.in_nat qN h
        exact outBlk _ _ hb1.qb (by unfold Args.nbk; have := Nat.two_pow_pos (argsOf m).split; omega) x this.1
          this.2 hx'.1 hx'.2
      · rw [hac.self] at h; have := frX 112 32 (by omega) (by decide) x h; omega
      · rw [hac.self, hac.spl] at h
        have hL : (argsOf m).split + j < (argsOf m).ld := by unfold Args.bR at hj; omega
        obtain ⟨h0, r1, r2⟩ := rowX_in hpre hb1.toTQ0 (by have := xn.sl; have := hl m hpre; omega) hL
        have hrw := (rowX_of hpre hb1.toTQ0 (L := (argsOf m).split + j) (by have := xn.sl; have := hl m hpre; omega)
          hL).1
        have := TJF.in_nat hrw.nw h
        exact outBlk _ _ (hmf1.rbk h0) (by omega) x (by omega) (by omega) hx'.1 hx'.2
      · exact apW hbf1.w hbf1.nw x h hx'.1 hx'.2
      · rw [hac.clo] at h; have := frX 288 8 (by omega) (by decide) x h; omega
      · rw [hac.vt] at h; exact apW hvt1.w hvt1.nw x h hx'.1 hx'.2
      · rw [hac.hs] at h; have := frX 864 216 (by omega) (by decide) x h; omega
      · rcases h with h | h | h | h
        · exact apW tbW.rc hts.rcNw x h hx'.1 hx'.2
        · exact apW tbW.m0 hts.m0Nw x h hx'.1 hx'.2
        · exact apW tbW.m1 hts.m1Nw x h hx'.1 hx'.2
        · exact apW tbW.e hts.eNw x h hx'.1 hx'.2
      · exact outX x h hx'.1 hx'.2
    · unfold Apart
      rw [hSv]
      show (stackWin (D + Sv) st1.data).toNat + (D + Sv + 8) ≤ base.toNat ∨
        base.toNat + size ≤ (stackWin (D + Sv) st1.data).toNat
      rw [hwin]
      omega_only [g.wG, g.hB, g.hW, g.sp, hD, hSf]
  refine DispatchAllocRg.adispatchRg_step hd (fam (argsOf m).bR) hb1.fx.cf hpc1 ⟨hPre, htk⟩
    (fun w hw j hj hx => ?_) (fun w hw j hj => ?_) fun st' hpc' hsp' hq hrgD hcf' hcs => .done _ ?_
  · have hol : 1080 ≤ w.1 ∧ w.1 + 8 ≤ 1136 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have e := frame_word_nat hBn (o := w.1) (by omega) hj
    rcases hx with hx | hx | hx
    · rcases TXF.blk_in hA hx with h | h
      · have hob := blk_out hpre hcb1.db (by omega)
        rw [e] at h
        omega_only [h, hob, hit, g.hB, g.hW, g.sp, hol, hSX, hj]
      · have hob := blk_out hpre hmf1.lb (by omega)
        rw [e] at h
        omega_only [h, hob, g.hB, g.hW, g.sp, hol, hSX, hj]
    · change InRange (stackWin (D + (fam (argsOf m).bR).S) st1.data) (D + (fam (argsOf m).bR).S) _ at hx
      rw [hSv] at hx
      rw [inRange_iff (by omega_only [hwin, g.hB, g.w0, g.hW, g.sp, hD, hSf]), hwin, e] at hx
      omega_only [hx, hol, g.hB, g.sp, hD, hSf]
    · rw [inRange_iff (by have := g.b0; omega), e] at hx
      omega_only [hx, hol, g.wG, g.hB, g.hW, g.sp, hSX, hj]
  · have hol : w.1 + 8 ≤ 1136 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have := hBm1 (w.1 + 16 + j) (by omega)
    rw [G_off, add_add]; exact this
  obtain ⟨hjn, hf', hrk', hsv'⟩ := hq
  have hkd : Kept st1.data.dmem st'.data.dmem := hsv'.2.1
  have notAX : ∀ x, (B0 m).toNat + 16 ≤ x.toNat → x.toNat < (B0 m).toNat + 1168 →
      ¬AX D (fam (argsOf m).bR) st1.data x := fun x h1 h2 hx => by
    rcases hx with hx | hx | hx | hx
    · rcases TXF.blk_in hA hx with h | h
      · have hob := blk_out hpre hcb1.db (by omega)
        omega_only [h, hob, hit, g.hB, g.hW, g.sp, h1, h2, hSX]
      · have hob := blk_out hpre hmf1.lb (by omega)
        omega_only [h, hob, g.hB, g.hW, g.sp, h1, h2, hSX]
    · change InRange (stackWin (D + (fam (argsOf m).bR).S) st1.data) (D + (fam (argsOf m).bR).S) _ at hx
      rw [hSv] at hx
      rw [inRange_iff (by omega_only [hwin, g.hB, g.w0, g.hW, g.sp, hD, hSf]), hwin] at hx
      omega_only [hx, h1, g.hB, g.sp, hD, hSf]
    · rw [inRange_iff (by have := g.b0; omega)] at hx
      omega_only [hx, h1, h2, g.wG, g.hB, g.hW, g.sp, hSX]
    · have := hBm1 (x.toNat - (B0 m).toNat) (by omega)
      rw [show B0 m + BitVec.ofNat 64 (x.toNat - (B0 m).toNat) = x by
        apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega, hx] at this
      exact absurd this (by decide)
  have fK : ∀ o, o + 8 ≤ 1152 → fw m st'.data.dmem o = fw m st1.data.dmem o := fun o ho =>
    hf'.word fun j hj => notAX _ (by rw [frame_word_nat hBn ho hj]; omega) (by rw [frame_word_nat hBn ho hj]; omega)
  have hro' : ∀ x, (fam (argsOf m).bR).ro st1.data x → st'.data.dmem.get? x = st1.data.dmem.get? x := fun x hx =>
    hf' x fun hax => by
      rcases hax with h | h | h | h
      · exact TXF.ro_notO hA h hx
      · exact hPre.apart x (InRange.mono h (by omega)) (.inl hx)
      · exact TXF.ro_notG hA h hx
      · have := TXF.ro_map hA hx
        rw [h] at this
        exact absurd this (by decide)
  have hres := TXF.res hA hjn hro'
  have hcw' : CwP m p st'.data.dmem (argsOf m).cwM := xr_cw hpre hb1.toXQ hac fun t ht i hi =>
    (hres t (by rw [hac.n]; exact ht)).1 i (by rw [hac.bN]; exact hi)
  have hdb' := Blk.keepD hcb1.db (by omega) hkd hrk'
  have hlb' := Blk.keepD hmf1.lb (by omega) hkd hrk'
  have hst' : StAt m st'.data.dmem 864 (argsOf m).hst := fun l hl => by
    rw [fK _ (by omega)]; exact hmf1.hs l hl
  have hlv' := xr_lv hpre hac hcw' hdb'.map hst' (by rw [fK 1064 (by omega)]; exact hmf1.rb)
    (by rw [fK 1072 (by omega)]; exact hmf1.im) fun t ht i hi j hj => (hres t (by rw [hac.n]; exact ht)).2 i hi j hj
  have hXf : ∀ x, AX D (fam (argsOf m).bR) st1.data x → Xf SX m x := fun x hx => by
    rcases hx with hx | hx | hx | hx
    · refine .inr (.inr ?_)
      rcases TXF.blk_in hA hx with h | h
      · obtain ⟨i, hi, rfl⟩ := inRange_rep (show InRange p (32768 * (argsOf m).items) x by
          rw [inRange_iff hcb1.db.nw]; exact h)
        exact hcb1.db.fresh i hi
      · obtain ⟨i, hi, rfl⟩ := inRange_rep (show InRange (fw m st1.data.dmem 176) (32 * 2 ^ (argsOf m).ld) x by
          rw [inRange_iff hmf1.lb.nw]; exact h)
        exact hmf1.lb.fresh i hi
    · refine .inl ?_
      change InRange (stackWin (D + (fam (argsOf m).bR).S) st1.data) (D + (fam (argsOf m).bR).S) _ at hx
      rw [hSv] at hx
      rw [inRange_iff (by omega_only [hwin, g.hB, g.w0, g.hW, g.sp, hD, hSf]), hwin] at hx
      rw [inW hpre (by omega)]
      omega_only [hx, g.hB, g.hW, g.sp, hD, hSf]
    · exact .inr (.inl hx)
    · refine .inr (.inr ?_)
      cases hm0 : m.dmem.get? x with
      | none => rfl
      | some v =>
        have := hk1 x (by rw [hm0]; rfl)
        rw [hx] at this
        exact absurd this (by decide)
  have e112 := fK 112 (by omega)
  have e120 := fK 120 (by omega)
  have e176 := fK 176 (by omega)
  refine ⟨hpc', ⟨⟨⟨hcf', (hb1.fx.fr.trans hf').mono fun x hx => hx.elim id (hXf x),
    fun x hx => (hrk' x (hk1 x hx)).trans (hb1.fx.lv x hx), by rw [fK 192 (by omega)]; exact hb1.fx.w192,
    by rw [fK 280 (by omega)]; exact hb1.fx.w280, hrgD ∘ hb1.fx.rg⟩, by rw [e176]; exact hlb',
    by rw [fK 184 (by omega)]; exact hmf1.ln,
    by rw [fK 272 (by omega)]; exact hmf1.lw, hdb', by rw [e176]; exact hcb1.aL, hcw', by rw [e176]; exact hlv',
    by rw [fK 40 (by omega)]; exact hb1.w40, by rw [fK 96 (by omega)]; exact hb1.w96⟩,
    fun h0 => by rw [e112] at h0 ⊢; rw [e120]; exact Blk.keepD (hmf1.rbk h0) (by omega) hkd hrk',
    fun h0 => by rw [e112] at h0 ⊢; rw [e120]; exact (hcb1.aR h0).symm,
    fun h0 => by rw [e112] at h0 ⊢; rw [e120, e176]; exact hmf1.ap h0⟩, ?_, ?_,
    Blk.keepD hb1.qb (by unfold Args.nbk; have := Nat.two_pow_pos (argsOf m).split; omega) hkd hrk', hb1.qp,
    by rw [e176]; exact hb1.qL, fun h0 => by rw [e112] at h0 ⊢; rw [e120]; exact hb1.qR h0, ?_, ?_, ?_⟩
  · rw [hsp', hs1, G_B0, BitVec.add_assoc]; rfl
  · rw [fK 8 (by omega), fK1 8 (by simp)]; exact hE.w8
  · rw [hcs .rbx rfl, hcs1 .rbx rfl]; exact hE.rbx
  · rw [hcs .rbp rfl, hcs1 .rbp rfl]; exact hE.rbp
  · rw [hcs .r13 rfl, hcs1 .r13 rfl, hE.r13, e176, fK1 176 (by simp [tq0W])]

end

end

end X86.Pilot.WhirCommit
