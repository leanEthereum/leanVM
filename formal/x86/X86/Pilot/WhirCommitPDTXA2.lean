module

public import X86.Pilot.WhirCommitPDTXA
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `commit_words`: the blocks' `Vec`

`xB` (`XBOk`): from `Y435`, `x435`: `log_d - split` stored at `G + 56`, the size tests refuted (`32 nbk` far below
`isize::MAX`), the zero-size paths refuted, `__rust_alloc(32 nbk, 8)` (`xq_alloc`), to `C456`. `xC` (`XCOk`): from
`C456`, `x456`: the null block and the zero count refuted, the capacity at `G + 8`, to `H474 0`.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDTWalks

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The blocks' `Vec`**: `x435` and `__rust_alloc(32 nbk, 8)`. -/
theorem xB {SX k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post)) (hSX : 296 ≤ SX)
    (hS : stack + 304 ≤ SX) : XBOk SX k := by
  intro m hpre p st hY
  have g := geo hpre (by omega)
  have hq := hY.xq.toTQ0
  have hk := hq.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hY.rsp.trans (G_B0 m)
  have cn := cwN hpre
  have xn := xnum hpre
  have hnb1 := xn.nb1
  have hnbl := xn.nbl
  have hcw := xn.cw57
  have hld := xn.ld
  have hsp := xn.sp
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) (Host.addrOf (k + 456)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E V0 st.data := by match_with using [V0] [hrsp] [hz0]
  have raxE : E.regs .rax = BitVec.ofNat 64 (argsOf m).nbk := hY.rax
  have rcxE : E.regs .rcx = BitVec.ofNat 64 (2 ^ (argsOf m).ld) := hY.rcx
  have rdiE : E.regs .rdi = BitVec.ofNat 64 (argsOf m).bR := hY.rdi
  have rsiE : E.regs .rsi = BitVec.ofNat 64 9223372036854775800 := hY.rsi
  have hs : BinOp.apply .shr .W64 (BitVec.ofNat 64 (2 ^ (argsOf m).ld)) (BitVec.ofNat 64 (argsOf m).bR) =
      BitVec.ofNat 64 (argsOf m).nbk := by
    rw [shr_ofNat (Nat.pow_lt_pow_right (by decide) (by omega)) (by unfold Args.bR; omega)]
    unfold Args.nbk
    rw [Nat.pow_div (by unfold Args.bR; omega) (by decide)]
    congr 2; unfold Args.bR; omega
  have hult : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (argsOf m).nbk) (BitVec.ofNat 64 (argsOf m).nbk) = false := by
    simp only [CmpOp.apply, low_W64, BitVec.ult, Nat.lt_irrefl, decide_false]
  have hsh : BinOp.apply .shl .W64 (BitVec.ofNat 64 (argsOf m).nbk) (BitVec.ofNat 64 5) =
      BitVec.ofNat 64 (32 * (argsOf m).nbk) := by
    rw [shl_eval _ _ (by rw [tnl (by decide)]; decide) (by rw [tnl (by decide)]; omega), tnl (by decide),
      Nat.mul_comm]
  ok_split w435_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13
    k3 rsi3 rdi3 rsp3 r123 r153 ret3 m72 ww3 rg3 d1 d2 d3 d4 d5 d6 d7
  wc_open hp x435 hwf hY.pc hm [] as st1 hm1 hc1 hpc1
  · -- no block: refuted
    exfalso
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, raxE, rcxE, rdiE, hs, hult, Bool.false_eq_true, ↓reduceIte] at h
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    have := congrArg BitVec.toNat h
    rw [tnl (by omega), tnl (by decide)] at this
    omega
  · -- the zero-size path: refuted
    exfalso
    have h := hc1.2.1
    simp only [SBool.eval, Sym.eval, raxE, rcxE, rdiE, hs, hult, Bool.false_eq_true, ↓reduceIte, hsh] at h
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    have := congrArg BitVec.toNat h
    rw [tnl (by omega), tnl (by decide)] at this
    omega
  · -- the call
    obtain ⟨hq1, hf1⟩ := TQ0.walk hpre (by omega) hq hm1 hwf ww3 rfl rfl rfl rfl
    have hW1 : ∀ o, o + 8 ≤ 1168 → word st1.data.dmem (B0 m + BitVec.ofNat 64 o) =
        (loadSym x435.S2.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1168) (by rw [rg3]; rfl) rfl ho
    have kw : ∀ o, o + 8 ≤ 1152 → (o + 24 ≤ 72 ∨ 80 ≤ o + 16) →
        fw m st1.data.dmem o = fw m st.data.dmem o :=
      fun o h1 h2 => fw_lim hBn hf1 h1 (by
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq]; omega)
    have hbk := blkKeep hpre (by omega) hf1 (by decide) hq.cb.db (by have := cn.c0; have := cn.it; omega)
    have hkp : ∀ r, r ∈ [Reg64.rbx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] →
        st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k3 hr
    have hmin : (Sym.ite (.cmp .ult .W64 (.reg .rax) (.bin .shr .W64 (.reg .rcx) (.reg .rdi))) (.reg .rax)
        (.bin .shr .W64 (.reg .rcx) (.reg .rdi))).eval E = BitVec.ofNat 64 (argsOf m).nbk := by
      simp only [SBool.eval, Sym.eval, raxE, rcxE, rdiE, hs, hult, Bool.false_eq_true, ↓reduceIte]
    have hsz : (st1.data.regs.get64 .rdi).toNat = 32 * (argsOf m).nbk := by
      rw [reg_of hm1 rdi3]
      show (BinOp.apply .shl .W64 (Sym.eval E (.ite (.cmp .ult .W64 (.reg .rax) (.bin .shr .W64 (.reg .rcx)
        (.reg .rdi))) (.reg .rax) (.bin .shr .W64 (.reg .rcx) (.reg .rdi)))) (BitVec.ofNat 64 5)).toNat = _
      rw [hmin, hsh, tnl (by omega)]
    have h15 : st1.data.regs.get64 .r15 = BitVec.ofNat 64 (argsOf m).nbk := (reg_of hm1 r153).trans hmin
    have h12 : st1.data.regs.get64 .r12 = BitVec.ofNat 64 (argsOf m).slab := (reg_of hm1 r123).trans hY.r8
    have w56 : fw m st1.data.dmem 56 = BitVec.ofNat 64 (argsOf m).bR := by
      rw [show fw m st1.data.dmem 56 = word st1.data.dmem (B0 m + BitVec.ofNat 64 72) from fwB m _ 56,
        hW1 72 (by omega), m72]
      exact rdiE
    refine xq_alloc hpre hSX hS hra hq1 hpc1 ((reg_of hm1 rsp3).trans (eval_ptr (sz := 1168) rfl 8))
      (reg_of hm1 rsi3) hsz (by omega) fun st' hpc' hsp' hq' hblk hap hf' _ hlv hcs _ =>
        .done _ ⟨st'.data.regs.get64 .rax, ?_⟩
    have hk1 := hq1.fx.cf.kept
    have fA : ∀ o, o ∈ [40, 56, 96, 176, 112, 120, 208, 304] → fw m st'.data.dmem o = fw m st1.data.dmem o :=
      fun o ho => tq_fw hpre (by omega) (l := [40, 56, 96, 176, 112, 120, 208, 304]) (by decide) hf'
        (fun x hx => (notTQ_lo hpre (by omega) hk1 hq1.mf (by decide) hx).2) (.inl ho)
    have e176 := fA 176 (by simp)
    have e112 := fA 112 (by simp)
    have e120 := fA 120 (by simp)
    have hcb := hq1.cb
    refine ⟨hpc', ⟨⟨hq', ?_, ?_, ?_, ?_, fun w hw => ?_⟩, ?_, hblk, ?_, ?_, fun h0 => ?_⟩, hsp', rfl,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [fA 304 (by simp), kw 304 (by omega) (by omega)]; exact hY.xq.n304
    · rw [fA 208 (by simp), kw 208 (by omega) (by omega)]; exact hY.xq.n208
    · rw [fA 40 (by simp), kw 40 (by omega) (by omega)]; exact hY.xq.w40
    · rw [fA 96 (by simp), kw 96 (by omega) (by omega)]; exact hY.xq.w96
    · have hwl : 8 * w + 8 ≤ 32768 * (argsOf m).items := by have := cn.it; omega
      rw [← hY.xq.cw w hw]
      refine (hf'.word fun i hi hx => lo_blk hpre (by omega) hcb.db (by omega) (8 * w + i) (by omega)
        (by rwa [← add_ofNat_add] at hx)).trans ?_
      exact word_congr fun i hi => by rw [← add_ofNat_add]; exact hbk (8 * w + i) (by omega)
    · rw [fA 56 (by simp)]; exact w56
    · exact hap _ _ hcb.db.map hcb.db.nw (by have := cn.c0; have := cn.it; omega)
    · rw [e176]; exact hap _ _ hq1.mf.lb.map hq1.mf.lb.nw (by have := Nat.two_pow_pos (argsOf m).ld; omega)
    · rw [e112] at h0
      rw [e120, e112]
      exact hap _ _ (hq1.mf.rbk h0).map (hq1.mf.rbk h0).nw (by omega)
    · rw [hcs .r15 rfl]; exact h15
    · rw [hcs .r12 rfl]; exact h12
    · rw [hcs .r14 rfl, hkp .r14 (by simp)]; exact hY.r14
    · rw [hcs .rbp rfl, hkp .rbp (by simp)]; exact hY.rbp
    · rw [hcs .r13 rfl, hkp .r13 (by simp), e176, kw 176 (by omega) (by omega)]; exact hY.r13
  · -- the size test: refuted
    exfalso
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, raxE, rcxE, rdiE, rsiE, hs, hult, Bool.false_eq_true, ↓reduceIte, hsh] at h
    rw [AllocZeroed.orflags] at h
    have hu : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (32 * (argsOf m).nbk))
        (BitVec.ofNat 64 9223372036854775800) = true := by
      simp only [CmpOp.apply, low_W64, BitVec.ult, tnl (show 32 * (argsOf m).nbk < 2 ^ 64 by omega),
        tnl (show 9223372036854775800 < 2 ^ 64 by decide), decide_eq_true_eq]
      omega
    have hv : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 (argsOf m).nbk) (BitVec.ofNat 64 59))
        (BitVec.ofNat 64 0) = true := by
      rw [shr_ofNat (by omega) (by decide), Nat.div_eq_of_lt (by omega)]
      simp [CmpOp.apply]
    simp [hu, hv] at h

/-- **The fill loop's entry**: `x456`, the capacity at `G + 8`. -/
theorem xC {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) : XCOk SX k := by
  intro m hpre p q st hC
  have g := geo hpre (by omega)
  have hb := hC.xb
  have hq := hb.toTQ0
  have hk := hq.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hC.rsp.trans (G_B0 m)
  have cn := cwN hpre
  have xn := xnum hpre
  have hnb1 := xn.nb1
  have hnbl := xn.nbl
  have hcw := xn.cw57
  have hslc := xn.slc
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E V0 st.data := by match_with using [V0] [hrsp] [hz0]
  have raxE : E.regs .rax = q := hC.rax
  have r15E : E.regs .r15 = BitVec.ofNat 64 (argsOf m).nbk := hC.r15
  have r12E : E.regs .r12 = BitVec.ofNat 64 (argsOf m).slab := hC.r12
  ok_split w456_ok with a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 b7 b8 k2 rax2 rbx2 rcx2 rdx2 rdi2 rsp2 r82 r122 m24
    ww2 rg2
  wc_open hp x456 hwf hC.pc hm [] as st1 hm1 hc1 hpc1
  · -- a null block: refuted
    exfalso
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, raxE] at h
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self] at h
    exact hb.qb.ne (by simpa using h)
  · -- no block: refuted
    exfalso
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, r15E] at h
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    have := congrArg BitVec.toNat h
    rw [tnl (by omega), tnl (by decide)] at this
    omega
  · -- the loop's entry
    obtain ⟨hq1, hf1⟩ := TQ0.walk hpre (by omega) hq hm1 hwf ww2 rfl rfl rfl rfl
    have hW1 : ∀ o, o + 8 ≤ 1168 → word st1.data.dmem (B0 m + BitVec.ofNat 64 o) =
        (loadSym x456.S2.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1168) (by rw [rg2]; rfl) rfl ho
    have kw : ∀ o, o + 8 ≤ 1152 → (o + 24 ≤ 24 ∨ 32 ≤ o + 16) →
        fw m st1.data.dmem o = fw m st.data.dmem o :=
      fun o h1 h2 => fw_lim hBn hf1 h1 (by
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]; omega)
    have hbk := blkKeep hpre (by omega) hf1 (by decide) hq.cb.db (by have := cn.c0; have := cn.it; omega)
    have hkp : ∀ r, r ∈ [Reg64.rsi, .rbp, .r9, .r10, .r11, .r13, .r14, .r15] →
        st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k2 hr
    have e176 := kw 176 (by omega) (by omega)
    have e112 := kw 112 (by omega) (by omega)
    have e120 := kw 120 (by omega) (by omega)
    have hlv := live_lim hpre (by omega) (l := tq0W) rfl hf1
    have hkept := hm1.kept hwf
    have hqb : Blk m.dmem st1.data.dmem q (32 * (argsOf m).nbk) :=
      hb.qb.keepR (Rf := fun _ => False) (fun x _ h => hkept x h) (fun x _ _ => hlv x) (fun _ _ h => h) (by omega)
    have l56 : E.load 0 56 8 = p :=
      (load_eq rfl hBm (by omega)).trans ((fwB m _ 40).symm.trans hb.w40)
    have l72 : E.load 0 72 8 = BitVec.ofNat 64 (argsOf m).bR :=
      (load_eq rfl hBm (by omega)).trans ((fwB m _ 56).symm.trans hb.w56)
    refine .done _ ⟨hpc1, ⟨⟨hq1, ?_, ?_, ?_, ?_, fun w hw => ?_⟩, ?_, hqb, hb.qp, ?_, fun h0 => ?_⟩, ?_,
      fun e he => absurd he (Nat.not_lt_zero _), by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [kw 304 (by omega) (by omega)]; exact hb.n304
    · rw [kw 208 (by omega) (by omega)]; exact hb.n208
    · rw [kw 40 (by omega) (by omega)]; exact hb.w40
    · rw [kw 96 (by omega) (by omega)]; exact hb.w96
    · rw [← hb.cw w hw]
      exact word_congr fun i hi => by
        rw [← add_ofNat_add]
        have := cn.it
        exact hbk (8 * w + i) (by omega)
    · rw [kw 56 (by omega) (by omega)]; exact hb.w56
    · rw [e176]; exact hb.qL
    · rw [e112] at h0; rw [e112, e120]; exact hb.qR h0
    · rw [show fw m st1.data.dmem 8 = word st1.data.dmem (B0 m + BitVec.ofNat 64 24) from fwB m _ 8,
        hW1 24 (by omega), m24]
      exact r15E
    · exact (reg_of hm1 rsp2).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)
    · rw [reg_of hm1 rax2]
      show BinOp.apply .add .W64 (E.regs .rax) (BitVec.ofNat 64 24) = _
      rw [raxE]; simp only [BinOp.apply, low_W64, ext_W64]
    · rw [reg_of hm1 rdi2]; rfl
    · rw [reg_of hm1 rdx2, Nat.mul_zero, Nat.mul_zero]
      exact l56.trans (BitVec.add_zero p).symm
    · rw [reg_of hm1 rcx2]
      show BinOp.apply .mul .W64 (E.regs .r12) (BitVec.ofNat 64 8) = _
      rw [r12E]; simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_mul, Nat.mul_comm]
    · rw [reg_of hm1 r82]; exact r12E
    · rw [reg_of hm1 r122]; exact l72
    · rw [hkp .r13 (by simp), e176]; exact hC.r13
    · rw [hkp .r14 (by simp)]; exact hC.r14
    · rw [hkp .r15 (by simp)]; exact hC.r15
    · rw [reg_of hm1 rbx2]; exact raxE
    · rw [hkp .rbp (by simp)]; exact hC.rbp

end

end

end X86.Pilot.WhirCommit
