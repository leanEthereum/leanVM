module

public import X86.Pilot.WhirCommitPDTA1
public import X86.Pilot.WhirCommitPDTKit3
public import X86.Cfg.Tac2Kit
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `commit_words`: the runs' block

`tA2`: from `W352`, `z352`: `n_runs` stored at `G + 72`, the size tests (refuted: `16 len / slab n_runs <= len`),
the zero-size path (refuted), `__rust_alloc(16 rc, 8)` (`tq_alloc`), to `V368`. `topA`: `TopA` from `tA1`, `tA2`.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDTWalks

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The runs' block**: `z352` and `__rust_alloc(16 rc, 8)`. -/
theorem tA2 {SX k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post)) (hSX : 296 ≤ SX)
    (hS : stack + 304 ≤ SX) {m : MachineData} (hpre : Pre SX m) {p : BitVec 64} {st : MachineState}
    (hW : W352 SX k m p st) : Eventually stepX (fun st' => ∃ q, V368 SX k m p q st') st := by
  have g := geo hpre (by omega)
  have hq := hW.tq
  have hk := hq.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hW.rsp.trans (G_B0 m)
  have cn := cwN hpre
  have tn := tnum hpre hW.sl
  obtain ⟨hsl57, hbl57, hcw57⟩ := slab_lt hpre hW.sl
  have hrcl := tn.rcl
  have hrc0 : 0 < (argsOf m).rc := by
    rw [tn.rc]; exact Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) tn.nr1
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) (Host.addrOf (k + 368)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E U0 st.data := by match_with using [U0] [hrsp] [hz0]
  have hmul : BinOp.apply .mul .W64 (E.regs .rax) (E.regs .rsi) = BitVec.ofNat 64 (argsOf m).rc := by
    rw [show E.regs .rax = _ from hW.rax, show E.regs .rsi = _ from hW.rsi, tn.rc]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_mul]
  have hsh : BinOp.apply .shl .W64 (BitVec.ofNat 64 (argsOf m).rc) (BitVec.ofNat 64 4) =
      BitVec.ofNat 64 (16 * (argsOf m).rc) := by
    rw [shl_eval _ _ (by decide) (by rw [tnl (by decide)]; omega), tnl (by decide), Nat.mul_comm]
  have r14E : E.regs .r14 = BitVec.ofNat 64 9223372036854775800 := hW.r14
  ok_split z352_ok with a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 c1 c2 c3 c4 c5 c6 c7 c8 c9
    c10 c11 c12 c13 c14 k3 rbx3 rsi3 rdi3 rsp3 ret3 m88 ww3 rg3
  wc_open hp z352 hwf hW.pc hm [] as st1 hm1 hc1 hpc1
  · -- the size test: refuted
    exfalso
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, hmul, hsh, r14E] at h
    rw [AllocZeroed.orflags] at h
    have hu : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (16 * (argsOf m).rc))
        (BitVec.ofNat 64 9223372036854775800) = true := by
      simp only [CmpOp.apply, low_W64, BitVec.ult, tnl (show 16 * (argsOf m).rc < 2 ^ 64 by omega),
        tnl (show 9223372036854775800 < 2 ^ 64 by decide), decide_eq_true_eq]
      omega
    have hv : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 (argsOf m).rc) (BitVec.ofNat 64 60))
        (BitVec.ofNat 64 0) = true := by
      rw [shr_ofNat (by omega) (by decide), Nat.div_eq_of_lt (by omega)]
      simp [CmpOp.apply]
    simp [hu, hv] at h
  · -- the zero-size path: refuted
    exfalso
    have h := hc1.2.1
    simp only [SBool.eval, Sym.eval, hmul, hsh] at h
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    have := congrArg BitVec.toNat h
    rw [tnl (by omega), tnl (by decide)] at this
    omega
  · -- the zero-size path: refuted
    exfalso
    have h := hc1.2.1
    simp only [SBool.eval, Sym.eval, hmul, hsh] at h
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    have := congrArg BitVec.toNat h
    rw [tnl (by omega), tnl (by decide)] at this
    omega
  · -- the call
    obtain ⟨hq1, hf1⟩ := TQ0.walk hpre (by omega) hq hm1 hwf ww3 rfl rfl rfl rfl
    have hW1 : ∀ o, o + 8 ≤ 1168 → word st1.data.dmem (B0 m + BitVec.ofNat 64 o) =
        (loadSym z352.S3.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1168) (by rw [rg3]; rfl) rfl ho
    have t0 : WordsAt st1.data.dmem (B0 m) (tT0 m) := Cfg.WordsAt.walk1 (r := 0) hW.t0 hm1 hwf ww3 rfl rfl rfl
    have htt : WordsAt st1.data.dmem (B0 m) (tT m) := Cfg.WordsAt.append t0 fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      show word st1.data.dmem (B0 m + BitVec.ofNat 64 88) = _
      rw [hW1 88 (by omega), m88]; exact hW.rsi
    have kw : ∀ o, o + 8 ≤ 1152 → (o + 24 ≤ 88 ∨ 96 ≤ o + 16) → 8 ≤ o → fw m st1.data.dmem o = fw m st.data.dmem o :=
      fun o h1 h2 h3 => fw_lim hBn hf1 h1 (by
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq]; omega)
    have hbk := blkKeep hpre (by omega) hf1 (by decide) hq.cb.db (by have := cn.c0; have := cn.it; omega)
    have hkp : ∀ r, r ∈ [Reg64.rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] →
        st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k3 hr
    have hsz : (st1.data.regs.get64 .rdi).toNat = 16 * (argsOf m).rc := by
      rw [reg_of hm1 rdi3]
      show (BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (E.regs .rax) (E.regs .rsi)) (BitVec.ofNat 64 4)).toNat = _
      rw [hmul, hsh, tnl (by omega)]
    refine tq_alloc hpre hSX hS hra ⟨hq1, htt, hW.sl⟩ hpc1 ((reg_of hm1 rsp3).trans (eval_ptr (sz := 1168) rfl 8))
      (reg_of hm1 rsi3) hsz (by omega) fun st' hpc' hsp' hq' hblk hap hf' _ hlv hcs _ =>
        .done _ ⟨st'.data.regs.get64 .rax, ?_⟩
    have hk1 := hq1.fx.cf.kept
    have e176 : fw m st'.data.dmem 176 = fw m st1.data.dmem 176 :=
      tq_fw hpre (by omega) (l := tq0W) (by decide) hf'
        (fun x hx => (notTQ_lo hpre (by omega) hk1 hq1.mf (by decide) hx).2)
        (.inl (by simp [tq0W]))
    have e112 : fw m st'.data.dmem 112 = fw m st1.data.dmem 112 :=
      tq_fw hpre (by omega) (l := tq0W) (by decide) hf'
        (fun x hx => (notTQ_lo hpre (by omega) hk1 hq1.mf (by decide) hx).2)
        (.inl (by simp [tq0W]))
    have e120 : fw m st'.data.dmem 120 = fw m st1.data.dmem 120 :=
      tq_fw hpre (by omega) (l := tq0W) (by decide) hf'
        (fun x hx => (notTQ_lo hpre (by omega) hk1 hq1.mf (by decide) hx).2)
        (.inl (by simp [tq0W]))
    have hcb := hq1.cb
    refine ⟨hpc', ⟨hq', hrc0, hblk, hap _ _ hcb.db.map hcb.db.nw (by have := cn.c0; have := cn.it; omega), ?_,
      fun h0 => ?_⟩, hsp', fun w hw => ?_, ⟨?_, ?_, ?_⟩, rfl, ?_, ?_⟩
    · rw [e176]; exact hap _ _ hq1.mf.lb.map hq1.mf.lb.nw (by have := Nat.two_pow_pos (argsOf m).ld; omega)
    · rw [e112] at h0
      rw [e120, e112]
      exact hap _ _ (hq1.mf.rbk h0).map (hq1.mf.rbk h0).nw (by omega)
    · have hwl : 8 * w + 8 ≤ 32768 * (argsOf m).items := by have := cn.it; omega
      rw [← hW.cw w hw]
      refine (hf'.word fun i hi hx => lo_blk hpre (by omega) hcb.db (by omega) (8 * w + i) (by omega)
        (by rwa [← add_ofNat_add] at hx)).trans ?_
      exact word_congr fun i hi => by rw [← add_ofNat_add]; exact hbk (8 * w + i) (by omega)
    · rw [hcs .r15 rfl, hkp .r15 (by simp)]; exact hW.rk.r15
    · rw [hcs .r12 rfl, hkp .r12 (by simp)]; exact hW.rk.r12
    · rw [hcs .rbp rfl, hkp .rbp (by simp)]; exact hW.rk.rbp
    · rw [hcs .rbx rfl, reg_of hm1 rbx3]; exact hmul
    · rw [hcs .r13 rfl, hkp .r13 (by simp), e176, kw 176 (by omega) (by omega) (by omega)]; exact hW.r13

/-- **`TopA`**: `tA1`, `tA2`. -/
theorem topA {SX k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post)) (hSX : 296 ≤ SX)
    (hS : stack + 304 ≤ SX) : TopA SX k :=
  fun _ hpre _ hT => (tA1 hp hSX hpre hT).bind fun _ h => tA2 hp hra hSX hS hpre h

end

end

end X86.Pilot.WhirCommit
