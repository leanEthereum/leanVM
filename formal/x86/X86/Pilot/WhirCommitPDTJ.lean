module

public import X86.Pilot.WhirCommitPDTJCw
public import X86.Pilot.WhirCommitPDTK
public import X86.Pilot.WhirCommitPDTA2
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `commit_words`: `top_layers`' dispatch

`tJ` (`TopJ`): from `X392`, `z392` stores the closure `[self, &layer, &n_runs, runs, 2^g, len, n]` at `G + 336` and
calls `dispatch(len / 2^g, New_call_26, &closure)` (`ADispatchSpec D`, the family `NC26Fam.fam`, its entry facts
`at392`), to `D413`: the codeword `cwT` (`cw_join`).
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDTWalks
open X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc X86.Pilot.NC26Fam
open X86.End (stackWin)

@[expose] public section

theorem shl_tab : ∀ g < 8, BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 g) = BitVec.ofNat 64 (2 ^ g) := by
  decide +kernel

/-- The task count as the binary computes it: `(2^g + len - 1) >> g`. -/
theorem ntS_eval [Labels] (E : Env) {g x : Nat} (hg : E.load 0 184 8 = BitVec.ofNat 64 g) (hg7 : g ≤ 7)
    (hx : E.regs .r14 = BitVec.ofNat 64 x) (hx60 : x < 2 ^ 60) (hd : x % 2 ^ g = 0) :
    (Sym.bin .shr .W64 (.bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.load 0 184 8)) (.reg .r14))
      (.lit 1)) (.load 0 184 8)).eval E = BitVec.ofNat 64 (x / 2 ^ g) := by
  have hp : 2 ^ g ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hg7
  have hp0 := Nat.two_pow_pos g
  simp only [Sym.eval, hg, hx, shl_tab g (by omega)]
  have e : BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ g)) (BitVec.ofNat 64 x))
      (BitVec.ofNat 64 1) = BitVec.ofNat 64 (x + 2 ^ g - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  show BinOp.apply .shr .W64 (BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ g))
    (BitVec.ofNat 64 x)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 g) = _
  rw [e, shr_ofNat (by omega) (by omega), ceil_pow, hd]
  rfl

section
variable [XHost] [AllocModel]

/-- **`top_layers`' dispatch.** -/
theorem tJ {SX k D : Nat} (hp : Placed code k) (hd : DispatchAllocRg.ADispatchSpecRg D)
    (h26 : Spec (Labels.label t26L) NC26.Pre NC26.PostRg) (hz : (Labels.label t26L).toBitVec.toNat < 2 ^ 32)
    (hbf : BflyOk SX) (hSX : 296 ≤ SX) (hD : D + stack + 280 ≤ SX) {m : MachineData} (hpre : Pre SX m)
    (hl : 0 < (argsOf m).lir) {p q : BitVec 64} {st : MachineState} (hX : X392 SX k m p q st) :
    Eventually stepX (D413 SX k m p q) st := by
  have g := geo hpre (by omega)
  have cn := cwN hpre
  have hb := hX.tb
  have tn := tnum hpre hb.sl
  have hk := hb.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hX.rsp.trans (G_B0 m)
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) (Host.addrOf (k + 413)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E U0 st.data := by match_with using [U0] [hrsp] [hz0]
  ok_split z392_ok with k0 ax0 cx0 dx0 si0 di0 sp0 r140 ret0 m400 m392 m384 m376 m368 m360 m352 ww0 rg0
  wc_open hp z392 hwf hX.pc hm [] as st1 hm1 hc1 hpc1
  obtain ⟨hb1, hf1⟩ := TB.walk hpre (by omega) hb hm1 hwf ww0 rfl rfl rfl (by decide)
  have hk1 := hb1.fx.cf.kept
  have hs1 : rspOf st1.data = B0 m + BitVec.ofNat 64 8 := (reg_of hm1 sp0).trans (eval_ptr (sz := 1168) rfl 8)
  have e8 : (B0 m + BitVec.ofNat 64 8).toNat = (B0 m).toNat + 8 := frame_nat hBn (by decide)
  have hW : ∀ o, o + 8 ≤ 1168 → word st1.data.dmem (B0 m + BitVec.ofNat 64 o) =
      (loadSym z392.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1168) (by rw [rg0]; rfl) rfl ho
  have fW : ∀ o, o + 24 ≤ 1168 → fw m st1.data.dmem o = (loadSym z392.S0.mem 0 (o + 16) 8).eval E := fun o ho => by
    rw [fwB]; exact hW _ (by omega)
  have tl : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ tT m → o + 8 ≤ 1168 → E.load 0 o 8 = v :=
    fun h ho => tbl_load rfl hBm hb.tt h ho
  have hg : E.load 0 184 8 = BitVec.ofNat 64 (argsOf m).tg := tl (by simp [tT, tT0]) (by omega)
  have hr14 : E.regs .r14 = BitVec.ofNat 64 (argsOf m).rc := hX.r14
  have hr8 : E.regs .r8 = q := hX.r8
  have hrc60 : (argsOf m).rc < 2 ^ 60 := by have := tn.rcl; have := cn.cb; omega
  have hdv : (argsOf m).rc % 2 ^ (argsOf m).tg = 0 := by
    rw [tn.rc, Nat.mul_right_comm]; exact Nat.mul_mod_left _ _
  have hp7 : 2 ^ (argsOf m).tg ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) tn.g7
  have hdt : dataOf st1.data = G m + BitVec.ofNat 64 336 := by
    unfold dataOf; rw [reg, reg_of hm1 dx0]; exact (eval_ptr (sz := 1168) rfl 352).trans (G_off m 336).symm
  have hn : nOf st1.data = (argsOf m).rc / 2 ^ (argsOf m).tg := by
    unfold nOf; rw [reg, reg_of hm1 di0, ntS_eval E hg tn.g7 hr14 hrc60 hdv,
      tnl (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
  obtain ⟨hA, hac⟩ := at392 hpre hSX hb1 (hX.runs.keep (Nat.le_refl _) hb.qb.nw hf1 fun x hx =>
    lim_notBlk hpre (by omega) hb.qb (by have := hb.rc0; omega) (l := []) rfl hx) (hbf m hpre) hl hdt
    (by rw [fW 336 (by omega), m352]; exact (eval_ptr (sz := 1168) rfl 128).trans (G_off m 112).symm)
    (by rw [fW 344 (by omega), m360]; exact (eval_ptr (sz := 1168) rfl 328).trans (G_off m 312).symm)
    (by rw [fW 352 (by omega), m368]; exact (eval_ptr (sz := 1168) rfl 336).trans (G_off m 320).symm)
    (by rw [fW 360 (by omega), m376]; exact hr8)
    (by
      rw [fW 368 (by omega), m384]
      simp only [Sym.eval, hg, shl_tab _ (show (argsOf m).tg < 8 by have := tn.g7; omega)])
    (by rw [fW 376 (by omega), m392]; exact hr14) hn
  have hcall : callOf st1.data = Labels.label t26L := by
    unfold callOf
    rw [reg, reg_of hm1 si0]
    have e : (Sym.un .trunc .W32 (.label t26L)).eval E = (Labels.label t26L).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      show (UnOp.apply .trunc .W32 (Labels.label t26L).toBitVec).toNat = _
      simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
      omega
    rw [e]
    rfl
  have hwin : (stackWin (D + (stack + 272)) st1.data).toNat = (B0 m).toNat + 8 - (D + (stack + 272)) := by
    unfold stackWin; rw [hs1, toNat_below (by rw [e8]; omega_only [g.hB, g.sp, hD]), e8]
  have hst : StackOk st1.data (D + (stack + 272)) := by
    refine ⟨by rw [hs1, e8]; omega_only [g.hB, g.sp, hD], by rw [hs1, e8]; omega_only [g.hB, g.w0, g.hW, g.sp], ?_⟩
    exact (part_ok hpre.wMap hpre.wNw hk1 (b := stackWin (D + (stack + 272)) st1.data) (n := D + (stack + 272) + 8)
      (by omega_only [hwin, g.hB, g.hW, g.sp, hD]) (by omega_only [hwin, g.hB, g.hW, g.sp, hD])).1
  have winN : ∀ x, InRange (stackWin (D + (stack + 272)) st1.data) (D + (stack + 272) + 8) x →
      (B0 m).toNat + 8 - (D + (stack + 272)) ≤ x.toNat ∧ x.toNat < (B0 m).toNat + 16 := fun x hx => by
    rw [inRange_iff (by omega_only [hwin, g.hB, g.w0, g.hW, g.sp, hD]), hwin] at hx
    omega_only [hx, g.hB, g.sp, hD]
  have outBlk : ∀ (a : BitVec 64) (N : Nat), Blk m.dmem st1.data.dmem a N → 0 < N →
      ∀ x, InRange a N x → (B0 m).toNat + 8 - (D + (stack + 272)) ≤ x.toNat → x.toNat < (B0 m).toNat + 16 → False :=
    fun a N hbk hN x hx h1 h2 => by
      have hob := blk_out hpre hbk hN
      have hnw := hbk.nw
      unfold NoWrap at hnw
      rw [inRange_iff hnw] at hx
      omega_only [hob, hx, h1, h2, g.hB, g.hW, g.sp, hD]
  have frX : ∀ o n, o + n ≤ 1152 → 0 < n → ∀ x, InRange (G m + BitVec.ofNat 64 o) n x →
      (B0 m).toNat + 16 + o ≤ x.toNat :=
    fun o n h hn0 x hx => by
      rw [G_off] at hx
      have e := frame_nat hBn (o := o + 16) (by omega)
      rw [inRange_iff (by rw [e]; omega), e] at hx
      omega
  have hit := cn.it
  have hc0 := cn.c0
  have pin : ∀ x, p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 8 * (argsOf m).cwLen →
      InRange p (32768 * (argsOf m).items) x := fun x hx => by
    have hpn := hb1.cb.db.nw
    unfold NoWrap at hpn
    rw [inRange_iff hpn]; omega
  have hbf1 := hbf m hpre
  have htk := TJF.tasksRg hA (by rw [hcall]; exact h26)
  have hPre : APre D fam st1.data := by
    refine TJF.preA hA hst (by rw [hs1, e8]; omega_only [hz0]) (hb1.fx.cf.df.trans hpre.df) (fun x hx hro => ?_)
      ?_ htk.toA
    · have hx' := winN x hx
      rcases hro with (h | h | h | h | h | ⟨i, hi, h⟩ | h) | h
      · rw [hdt] at h; have := frX 336 48 (by omega) (by decide) x h; omega
      · rw [hac.la] at h; have := frX 312 8 (by omega) (by decide) x h; omega
      · rw [hac.na] at h; have := frX 320 8 (by omega) (by decide) x h; omega
      · rw [hac.rs, hac.tot] at h
        exact outBlk _ _ hb1.qb (by have := hb1.rc0; omega) x h hx'.1 hx'.2
      · rw [hac.self] at h; have := frX 112 32 (by omega) (by decide) x h; omega
      · rw [hac.gA] at hi
        rw [hac.self, hac.lay] at h
        have hsp := tn.sp
        unfold Args.tg at hi
        obtain ⟨h0, r1, r2⟩ := row_in hpre hb1 (L := (argsOf m).lir + i) (by omega) (by omega)
        have hrb := hb1.mf.rbk h0
        have hnw := hrb.nw
        unfold NoWrap at hnw
        refine outBlk _ _ hrb (by omega) x ?_ hx'.1 hx'.2
        have := TJF.in_nat (by unfold NoWrap; omega) h
        rw [inRange_iff hnw]; omega
      · have hw := hbf1.w
        have hn := hbf1.nw
        unfold Apart at hw
        unfold NoWrap at hn
        rw [inRange_iff hn] at h
        omega_only [hw, h, hx', g.hB, g.hW, g.sp, hD]
      · exact outBlk _ _ hb1.cb.db (by omega) x (pin x (TJF.out_in hA h)) hx'.1 hx'.2
    · unfold Apart
      show (stackWin (D + (stack + 272)) st1.data).toNat + (D + (stack + 272) + 8) ≤ base.toNat ∨
        base.toNat + size ≤ (stackWin (D + (stack + 272)) st1.data).toNat
      rw [hwin]
      omega_only [g.wG, g.hB, g.hW, g.sp, hD]
  have hBm1 := (frame_ok hpre (by omega) hk1).1
  refine DispatchAllocRg.adispatchRg_step hd fam hb1.fx.cf hpc1 ⟨hPre, htk⟩ (fun w hw j hj hx => ?_)
    (fun w hw j hj => ?_) fun st' hpc' hsp' hq hrgD hcf' hcs => .done _ ?_
  · have hol : 1080 ≤ w.1 ∧ w.1 + 8 ≤ 1136 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have e := frame_word_nat hBn (o := w.1) (by omega) hj
    rcases hx with hx | hx | hx
    · have h1 := TJF.out_in hA hx
      have hob := blk_out hpre hb1.cb.db (by omega)
      rw [e] at h1
      omega_only [h1, hob, hit, g.hB, g.hW, g.sp, hol, hSX, hj]
    · change InRange (stackWin (D + (stack + 272)) st1.data) (D + (stack + 272)) _ at hx
      rw [inRange_iff (by omega_only [hwin, g.hB, g.w0, g.hW, g.sp, hD]), hwin, e] at hx
      omega_only [hx, hol, g.hB, g.sp, hD]
    · rw [inRange_iff (by have := g.b0; omega), e] at hx
      omega_only [hx, hol, g.wG, g.hB, g.hW, g.sp, hSX, hj]
  · have hol : w.1 + 8 ≤ 1136 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have := hBm1 (w.1 + 16 + j) (by omega)
    rw [G_off, add_add]; exact this
  obtain ⟨hjn, hf', hrk', hsv'⟩ := hq
  have hXd : ∀ x, AX D fam st1.data x → Xf SX m x ∧ NotTQ m st1.data.dmem x := fun x hx => by
    rcases hx with hx | hx | hx | hx
    · exact notTQ_blk hpre (by omega) hb1.mf (by decide) hb1.cb.db hb1.cb.aL hb1.cb.aR (pin x (TJF.out_in hA hx))
    · refine notTQ_lo hpre (by omega) hk1 hb1.mf (by decide) (.inr (.inr ?_))
      change InRange (stackWin (D + (stack + 272)) st1.data) (D + (stack + 272)) x at hx
      rw [inRange_iff (by omega_only [hwin, g.hB, g.w0, g.hW, g.sp, hD]), hwin] at hx
      exact ⟨by omega_only [hx, g.hB, g.hW, g.sp, hD], by omega_only [hx, g.hB, g.hG, g.sp, hD]⟩
    · exact notTQ_lo hpre (by omega) hk1 hb1.mf (by decide) (.inr (.inl hx))
    · exact notTQ_lo hpre (by omega) hk1 hb1.mf (by decide) (.inl hx)
  have hb2 := hb1.keep hpre (by omega) hcf' hf' hsv'.2.1 (fun x hx => hrk' x hx) hXd hrgD
  have hcw1 : CwP m p st1.data.dmem (argsOf m).cw0 := hX.cw.keep hpre hb.cb.db.nw hf1 fun x hx =>
    lim_notBlk hpre (by omega) hb.cb.db (by omega) (l := []) rfl hx
  have hkr : ∀ r, r ∈ [Reg64.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] →
      st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k0 hr
  have hfw : fw m st'.data.dmem 176 = fw m st.data.dmem 176 :=
    (tq_fw hpre (by omega) (l := tqW) (by decide) hf' (fun x hx => (hXd x hx).2) (o := 176)
      (.inl (by simp [tqW, tq0W]))).trans
      (tq_fw hpre (by omega) (l := tqW) (by decide) hf1 (fun x hx => (notTQ_lim hpre (by omega) hb.mf (by decide) hx).2)
        (.inl (by simp [tqW, tq0W])))
  refine ⟨hpc', hb2, ?_, cw_join hpre hb1 hcw1 hac (TJF.res hA hjn), ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hsp', hs1, G_B0, BitVec.add_assoc]; rfl
  · rw [hcs .r15 rfl, hkr .r15 (by simp)]; exact hX.rk.r15
  · rw [hcs .r12 rfl, hkr .r12 (by simp)]; exact hX.rk.r12
  · rw [hcs .rbp rfl, hkr .rbp (by simp)]; exact hX.rk.rbp
  · rw [hcs .rbx rfl, hkr .rbx (by simp)]; exact hX.rbx
  · rw [hcs .r14 rfl, reg_of hm1 r140]; exact hr8
  · rw [hcs .r13 rfl, hkr .r13 (by simp), hX.r13, hfw]

/-- **`TopJ`**: `tJ`. -/
theorem topJ {SX k D : Nat} (hp : Placed code k) (hd : DispatchAllocRg.ADispatchSpecRg D)
    (h26 : Spec (Labels.label t26L) NC26.Pre NC26.PostRg) (hz : (Labels.label t26L).toBitVec.toNat < 2 ^ 32)
    (hbf : BflyOk SX) (hSX : 296 ≤ SX) (hD : D + stack + 280 ≤ SX)
    (hl : ∀ m, Pre SX m → 0 < (argsOf m).lir) : TopJ SX k :=
  fun m _ _ hpre _ hX => tJ hp hd h26 hz hbf hSX hD hpre (hl m hpre) hX

end

end

end X86.Pilot.WhirCommit
