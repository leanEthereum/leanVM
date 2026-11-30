module

public import X86.Pilot.WhirCommitPDA
public import X86.Pilot.WhirCommitPDFam
public import X86.Pilot.WhirCommitPBB
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: the codeword written

`pdDisp`: from `P256`, `w256` passes the null test, stores `written`'s closure `[&captures, block]` at `G + 16` and
calls `dispatch(items, New_call_30, &closure)` (`DispatchSpec D`, the family `WFam.fam`, its window below `G - 8`),
to `A272`: word `w` of the block is `cw0 w`.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitWalks
open X86.Pilot.DispatchKit
open X86.End (stackWin)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- The family's parameters at `encode`'s dispatch. -/
def wPrm (m : MachineData) (op : BitVec 64) : WFam.Prm where
  g := G m
  mp := msgP m
  op := op
  rw := (argsOf m).rw
  mr := (argsOf m).mr
  lm := (argsOf m).lm

/-- A block fresh against the entry and apart from the codeword's block misses `HiW`. -/
theorem hi_blk {SX : Nat} {m : MachineData} (hpre : Pre SX m) (h16 : 16 ≤ SX) {d : DataMem} {p b : BitVec 64}
    {n k : Nat} (hpn : NoWrap p n) (hb : Blk m.dmem d b k) (hk : 0 < k) (hap : Apart p n b k) :
    ∀ i < k, ¬HiW SX m p n (b + BitVec.ofNat 64 i) := by
  intro i hi hx
  have g := geo hpre h16
  have ho := blk_out hpre hb hk
  have hnw := hb.nw
  unfold NoWrap at hnw
  unfold Apart at hap
  have e : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := toNat_add_ofNat _ _ (by omega)
  rcases hx with hx | hx
  · rw [inRange_iff hpn, e] at hx
    omega
  · rw [e] at hx
    omega_only [hx, ho, hi, g.hG, g.hW, g.sp]

/-- **The codeword written**: `w256` and `dispatch` of `written`'s task. -/
theorem pdDisp {SX k D : Nat} (hp : Placed code k) (hd : DispatchSpec D)
    (h30 : Spec (Labels.label t30L) WrittenTask.Pre WrittenTask.Post)
    (hz : (Labels.label t30L).toBitVec.toNat < 2 ^ 32) (hSX : 296 ≤ SX) (hD : D + 65680 ≤ SX) {m : MachineData}
    (hpre : Pre SX m) {st : MachineState} (hP : P256 SX k m st) : Eventually stepX (A272 SX k m) st := by
  have g := geo hpre (by omega)
  have hk := hP.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hP.rsp.trans (G_B0 m)
  have cn := cwN hpre
  have an := argN hpre
  have hi0 := cn.it
  have hib := cn.ib
  have hc0 := cn.c0
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) (Host.addrOf (k + 272)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E S256 st.data := by match_with using [S256] [hrsp] [hz0]
  ok_split w256_ok with k0 rax0 rdx0 rsi0 rdi0 rsp0 r120 r150 ret0 m40 m32 ww0 rg0 k1 rsp1 r121 r151 mem1 rg1
  wc_open hp w256 hwf hP.pc hm [] as st1 hm1 hc1 hpc1
  · -- the call
    obtain ⟨hfx1, hf1⟩ := Fx.walk hpre (by omega) hP.fx hm1 hwf ww0 rfl rfl rfl rfl rfl
    have hk1 := hfx1.cf.kept
    have hks : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    obtain ⟨hmf1, hlv1⟩ := mframeKeep hpre (by omega) hP.mf hf1 hks rfl
    obtain ⟨hBm1, -⟩ := frame_ok hpre (by omega) hk1
    have hW : ∀ o, o + 8 ≤ 1168 → word st1.data.dmem (B0 m + BitVec.ofNat 64 o) =
        (loadSym w256.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1168) (by rw [rg0]; rfl) rfl ho
    have kw1 : ∀ o, o + 8 ≤ 1152 → (o + 24 ≤ 32 ∨ 48 ≤ o + 16) → 8 ≤ o →
        fw m st1.data.dmem o = fw m st.data.dmem o := fun o h1 h2 h3 =>
      fw_lim hBn hf1 h1 (by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq]; omega)
    have hs1 : rspOf st1.data = B0 m + BitVec.ofNat 64 8 := (reg_of hm1 rsp0).trans (eval_ptr (sz := 1168) rfl 8)
    have e8 : (B0 m + BitVec.ofNat 64 8).toNat = (B0 m).toNat + 8 := frame_nat hBn (by decide)
    -- the codeword's block at the call
    have hdb : Blk m.dmem st1.data.dmem (st.data.regs.get64 .rax) (32768 * (argsOf m).items) :=
      ⟨hP.db.ne, hP.db.nw, hP.db.map.of_kept hks, hP.db.rg, hP.db.fresh, (hlv1 _).trans hP.db.lv⟩
    have hpos : 0 < 32768 * (argsOf m).items := by omega
    have hnw := hdb.nw
    unfold NoWrap at hnw
    have hout := blk_out hpre hdb hpos
    -- the dispatch entry
    have hn1 : nOf st1.data = (argsOf m).items := by
      unfold nOf; rw [reg, reg_of hm1 rdi0]
      show (st.data.regs.get64 .rbp).toNat = _
      rw [hP.rbp, tnl (by omega)]
    have hcall : callOf st1.data = Labels.label t30L := by
      unfold callOf
      rw [reg, reg_of hm1 rsi0]
      have e : (Sym.un .trunc .W32 (.label t30L)).eval E = (Labels.label t30L).toBitVec := by
        apply BitVec.eq_of_toNat_eq
        show (UnOp.apply .trunc .W32 (Labels.label t30L).toBitVec).toNat = _
        simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
        omega
      rw [e]
      rfl
    have gfr : Mapped st1.data.dmem (G m) 1152 ∧ NoWrap (G m) 1152 := by
      rw [G_B0]; exact frame_part hBm1 hBn (Kept.refl _) (by omega) (by omega)
    have gN : (G m).toNat = (B0 m).toNat + 16 := by rw [G_B0, frame_nat hBn (by omega)]
    have mnw := hpre.mNw
    have mw := hpre.mW
    unfold NoWrap at mnw
    unfold Apart at mw
    have hml8 : 8 * mlOf m = (wPrm m (st.data.regs.get64 .rax)).ml8 := by
      show 8 * (argsOf m).ml = 8 * ((argsOf m).rw * (argsOf m).mr); rw [cn.ml]
    have hcp := hP.cp
    have fwC : ∀ o, o + 8 ≤ 1152 → (o + 24 ≤ 32 ∨ 48 ≤ o + 16) → 8 ≤ o →
        word st1.data.dmem ((wPrm m (st.data.regs.get64 .rax)).at o) = fw m st.data.dmem o :=
      fun o h1 h2 h3 => kw1 o h1 h2 h3
    have hlmb : st1.data.dmem.get? (G m + BitVec.ofNat 64 7) = m.dmem.get? (rspOf m + BitVec.ofNat 64 16) := by
      refine (hf1 _ fun ⟨p, hp', h1, h2⟩ => ?_).trans hcp.lmb
      rw [G_off, frame_nat hBn (by omega)] at h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl <;> (dsimp only at h1 h2; omega)
    obtain ⟨-, hlmS, hlmM⟩ := lmByte hpre hSX hfx1.fr
    obtain ⟨b7, hb7⟩ := Option.isSome_iff_exists.mp hlmM
    have hA : WFam.At (wPrm m (st.data.regs.get64 .rax)) st1.data := by
      refine ⟨?_, gfr.1, gfr.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        an.rw0, ⟨_, cn.mr⟩, ?_⟩
      · unfold dataOf; rw [reg]
        exact (reg_of hm1 rdx0).trans ((eval_ptr (sz := 1168) rfl 32).trans (G_off m 16).symm)
      · rw [← hml8]; exact hpre.mMap.of_kept hk1
      · rw [← hml8]; exact hpre.mNw
      · show Apart (msgP m) (wPrm m (st.data.regs.get64 .rax)).ml8 (G m) 1152
        rw [← hml8]; unfold Apart; rw [gN]; omega_only [mw, mnw, g.hB, g.hW, g.sp, hSX]
      · rw [hn1]; exact hdb.map
      · rw [hn1]; exact hdb.nw
      · show Apart (st.data.regs.get64 .rax) _ (G m) 1152
        rw [hn1]; unfold Apart; rw [gN]; omega_only [hout, g.hB, g.hW, g.sp, hSX]
      · show Apart (st.data.regs.get64 .rax) _ (msgP m) (wPrm m (st.data.regs.get64 .rax)).ml8
        rw [hn1, ← hml8]
        have := fresh_apart hpre.mMap hpre.mNw hdb.fresh (by
          have := an.rw0; rw [show mlOf m = (argsOf m).ml from rfl, cn.ml, cn.mr]
          exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.two_pow_pos _))) hpos
        unfold Apart; omega
      · show word st1.data.dmem (G m + BitVec.ofNat 64 16) = G m + BitVec.ofNat 64 336
        rw [G_off, hW 32 (by omega), m32]; exact (eval_ptr (sz := 1168) rfl 352).trans (G_off m 336).symm
      · show word st1.data.dmem (G m + BitVec.ofNat 64 24) = (st.data.regs.get64 .rax)
        rw [G_off, hW 40 (by omega), m40]; rfl
      · rw [fwC 200 (by omega) (by omega) (by omega)]; exact hcp.w200
      · rw [fwC 296 (by omega) (by omega) (by omega)]; exact hcp.w296
      · rw [fwC 328 (by omega) (by omega) (by omega)]; exact hcp.w328
      · rw [fwC 336 (by omega) (by omega) (by omega)]; exact hcp.w336
      · rw [fwC 344 (by omega) (by omega) (by omega)]; exact hcp.w344
      · rw [fwC 352 (by omega) (by omega) (by omega)]; exact hcp.w352
      · rw [fwC 360 (by omega) (by omega) (by omega)]; exact hcp.w360.trans (by rw [cn.ml]; rfl)
      · rw [fwC 368 (by omega) (by omega) (by omega)]; exact hcp.w368
      · rw [fwC 376 (by omega) (by omega) (by omega)]; exact hcp.w376
      · rw [fwC 840 (by omega) (by omega) (by omega)]; exact hcp.w840
      · rw [fwC 848 (by omega) (by omega) (by omega)]; exact hcp.w848
      · rw [fwC 856 (by omega) (by omega) (by omega)]; exact hcp.w856
      · show wordN st1.data.dmem (G m + BitVec.ofNat 64 7) 1 = 0 ↔ (argsOf m).lm = false
        rw [wordN1_zero (hlmb.trans hb7)]
        show b7 = 0 ↔ ((m.dmem.get? (rspOf m + BitVec.ofNat 64 16)).getD 0 != 0) = false
        rw [hb7]
        simp
      · rw [hn1]
        show 4096 * (argsOf m).items + (argsOf m).rw < 2 ^ 64
        have := cn.cl
        have h3 : (argsOf m).rw ≤ (argsOf m).rw * 2 ^ (argsOf m).ld := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
        have := cn.cb
        omega
    -- `dispatch`'s precondition
    have hwin : (stackWin (D + 65672) st1.data).toNat = (B0 m).toNat + 8 - (D + 65672) := by
      unfold stackWin; rw [hs1, toNat_below (by rw [e8]; omega_only [g.hB, g.sp, hD]), e8]
    have hst : StackOk st1.data (D + 65672) := by
      refine ⟨by rw [hs1, e8]; omega_only [g.hB, g.sp, hD], by rw [hs1, e8]; omega_only [g.hB, g.w0, g.hW, g.sp], ?_⟩
      exact (part_ok hpre.wMap hpre.wNw hk1 (b := stackWin (D + 65672) st1.data) (n := D + 65672 + 8)
        (by omega_only [hwin, g.hB, g.hW, g.sp, hD]) (by omega_only [hwin, g.hB, g.hW, g.sp, hD])).1
    have winN : ∀ q, InRange (stackWin (D + 65672) st1.data) (D + 65672 + 8) q →
        (B0 m).toNat + 8 - (D + 65672) ≤ q.toNat ∧ q.toNat < (B0 m).toNat + 16 := fun q hq => by
      rw [inRange_iff (by omega_only [hwin, g.hB, g.w0, g.hW, g.sp, hD]), hwin] at hq
      omega_only [hq, g.hB, g.sp, hD]
    have hPre : DispatchKit.Pre D (WFam.fam (wPrm m (st.data.regs.get64 .rax))) st1.data := by
      refine WFam.preF hA hst ?_ (hfx1.cf.df.trans hpre.df) (fun q hq hx => ?_) (WFam.tasks h30 hcall hA)
      · rw [hs1, e8]; omega_only [hz0]
      · have hq' := winN q hq
        rcases hx with (hx | hx) | ⟨-, hx⟩
        · change InRange (G m) 1152 q at hx
          rw [inRange_iff gfr.2, gN] at hx
          omega_only [hx, hq']
        · change InRange (msgP m) (wPrm m (st.data.regs.get64 .rax)).ml8 q at hx
          rw [← hml8, inRange_iff mnw] at hx
          omega_only [hx, hq', mw, g.hB, g.hW, g.sp, hD, hSX]
        · have := WFam.outR_in hA (s := 0) (by rw [hn1]; omega) (Nat.le_refl _) hx
          have h' : (st.data.regs.get64 .rax).toNat + 32768 * 0 ≤ q.toNat ∧
              q.toNat < (st.data.regs.get64 .rax).toNat + 32768 * (argsOf m).items := by
            rw [hn1] at this; exact this
          omega_only [h', hq', hout, g.hB, g.hW, g.sp, hD, hSX]
    have hXd : ∀ q, ((WFam.fam (wPrm m (st.data.regs.get64 .rax))).out st1.data 0 (nOf st1.data) q ∨
        Win D (WFam.fam (wPrm m (st.data.regs.get64 .rax))) st1.data q) →
          HiW SX m (st.data.regs.get64 .rax) (32768 * (argsOf m).items) q := fun q hx => by
      rcases hx with ⟨-, hx⟩ | hx
      · have := WFam.outR_in hA (s := 0) (by rw [hn1]; omega) (Nat.le_refl _) hx
        have h' : (st.data.regs.get64 .rax).toNat + 32768 * 0 ≤ q.toNat ∧
            q.toNat < (st.data.regs.get64 .rax).toNat + 32768 * (argsOf m).items := by
          rw [hn1] at this; exact this
        left
        rw [inRange_iff hnw]
        show (st.data.regs.get64 .rax).toNat ≤ q.toNat ∧
          q.toNat < (st.data.regs.get64 .rax).toNat + 32768 * (argsOf m).items
        omega
      · change InRange (stackWin (D + 65672) st1.data) (D + 65672) q at hx
        rw [inRange_iff (by omega_only [hwin, g.hB, g.w0, g.hW, g.sp, hD]), hwin] at hx
        exact .inr ⟨by omega_only [hx, g.hB, g.hW, g.sp, hD], by omega_only [hx, g.hB, g.hG, g.sp, hSX, hD]⟩
    refine dispatch_step hd (WFam.fam (wPrm m (st.data.regs.get64 .rax))) hfx1.cf hpc1 hPre (fun w hw j hj hx => ?_)
      fun st' hpc' hsp' hq hcf' hcs => .done _ ?_
    · have ho : w.1 + 8 ≤ 1152 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact hi_fw hpre (by omega) hdb ho j hj (hXd _ hx)
    obtain ⟨hj, hf', hsv'⟩ := hq
    obtain ⟨hfx', kw2, hlv2⟩ := hiKeep hpre (by omega) hfx1 hcf' hdb hf' hXd hsv'.2.1
    have h15 : st'.data.regs.get64 .r15 = st.data.regs.get64 .rax := by rw [hcs .r15 rfl, reg_of hm1 r150]; rfl
    have hkr : ∀ r, r ∈ [Reg64.rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] →
        st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k0 hr
    have hmf' : MFix m st'.data.dmem :=
      hmf1.keep hf' hsv'.2.1 (fun q _ => hlv2 q)
        (fun o ho j hj hx => hi_fw hpre (by omega) hdb (by unfold mfO at ho; omega) j hj (hXd _ hx))
        (fun i hi hx => hi_blk hpre (by omega) hdb.nw hmf1.lb (by have := Nat.two_pow_pos (argsOf m).ld; omega)
          (by rw [kw1 176 (by omega) (by omega) (by omega)]; exact hP.aL) i hi (hXd _ hx))
        fun h0 i hi hx => hi_blk hpre (by omega) hdb.nw (hmf1.rbk h0) (by omega)
          (by rw [kw1 120 (by omega) (by omega) (by omega)]
              rw [kw1 112 (by omega) (by omega) (by omega)] at h0 ⊢
              exact hP.aR h0) i hi (hXd _ hx)
    refine ⟨hpc', hfx', hmf', ?_, ?_, ?_, ?_, ?_, fun w hw => ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsp', hs1, G_B0, BitVec.add_assoc]; rfl
    · rw [kw2 200 (by omega), kw1 200 (by omega) (by omega) (by omega)]; exact hcp.w200
    · rw [h15]; exact ⟨hdb.ne, hdb.nw, hdb.map.of_kept hsv'.2.1, hdb.rg, hdb.fresh, (hlv2 _).trans hdb.lv⟩
    · rw [h15, kw2 176 (by omega), kw1 176 (by omega) (by omega) (by omega)]; exact hP.aL
    · rw [h15, kw2 112 (by omega), kw1 112 (by omega) (by omega) (by omega), kw2 120 (by omega),
        kw1 120 (by omega) (by omega) (by omega)]
      exact hP.aR
    · rw [h15]
      have hlt : w / 4096 < nOf st1.data := by rw [hn1]; omega
      have := WFam.items hA hj (w / 4096) hlt (w % 4096) (Nat.mod_lt _ (by decide))
      rw [show 32768 * (w / 4096) + 8 * (w % 4096) = 8 * w by omega,
        show 4096 * (w / 4096) + w % 4096 = w by omega] at this
      have hidx : WFam.idxN (argsOf m).rw (argsOf m).mr (argsOf m).lm w < mlOf m := by
        have := WFam.idxN_lt (mr := (argsOf m).mr) (argsOf m).lm w an.rw0 (by rw [cn.mr]; exact Nat.two_pow_pos _)
        rw [show mlOf m = (argsOf m).ml from rfl, cn.ml]; exact this
      exact this.trans ((msgKeep hpre hfx1 hidx).trans rfl)
    · rw [hcs .rbx rfl, hkr .rbx (by simp)]; exact hP.rbx
    · rw [hcs .rbp rfl, hkr .rbp (by simp)]; exact hP.rbp
    · rw [hcs .r12 rfl, reg_of hm1 r120]; exact hP.rbp
    · rw [hcs .r14 rfl, hkr .r14 (by simp)]; exact hP.r14
  · -- the null test: refuted
    exfalso
    have h : (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0))).eval E = false := hc1.1
    have h' : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval E = true := by
      rcases hb : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval E with _ | _
      · have hb' := hb
        simp only [SBool.eval] at h hb'
        rw [hb'] at h
        exact absurd h (by decide)
      · rfl
    exact hP.db.ne ((FromElemUsize.zero_test (E := E) .rax true h').mp rfl)

end

end

end X86.Pilot.WhirCommit
