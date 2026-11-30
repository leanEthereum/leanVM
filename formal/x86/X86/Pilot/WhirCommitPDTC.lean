module

public import X86.Pilot.WhirCommitPDTKit6
public import X86.Pilot.WhirCommitPDTB2
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `commit_words`: a block's slabs

`tlC`: from `B626 b`, `z626` (`2^g` past `isize::MAX / 24` refuted, the zero-size paths refuted) and
`__rust_alloc(24 2^g, 8)` (`tq_alloc`), to `S636 b sb`.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDTWalks

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **A block's slabs**: `z626` and `__rust_alloc(24 2^g, 8)`. -/
theorem tlC {SX k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post)) (hSX : 296 ≤ SX)
    (hS : stack + 304 ≤ SX) {m : MachineData} (hpre : Pre SX m) {p q : BitVec 64} {b : Nat} {st : MachineState}
    (hB : B626 SX k m p q b st) : Eventually stepX (fun st' => ∃ sb, S636 SX k m p q b sb st') st := by
  have g := geo hpre (by omega)
  have hl := hB.lb
  have hb := hl.tb
  have hk := hb.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hl.rsp.trans (G_B0 m)
  have tn := tnum hpre hb.sl
  have hg7 := tn.g7
  have hpg : 2 ^ (argsOf m).tg ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hg7
  have hpg0 := Nat.two_pow_pos (argsOf m).tg
  have hlen := tn.lenB hl.lt tn.nr1 (Nat.zero_le _)
  rw [Nat.add_zero, Nat.add_zero] at hlen
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) (Host.addrOf (k + 636)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E U0 st.data := by match_with using [U0] [hrsp] [hz0]
  have raxE : E.regs .rax = BitVec.ofNat 64 (2 ^ (argsOf m).tg) := hB.rax
  have rcxE : E.regs .rcx = BitVec.ofNat 64 384307168202282325 := hB.rcx
  have l272 : E.load 0 272 8 = BitVec.ofNat 64 (24 * 2 ^ (argsOf m).tg) :=
    tbl_load rfl hBm hl.tl (by simp [tL]) (by omega)
  have l280 : E.load 0 280 8 = BitVec.ofNat 64 (argsOf m).run := tbl_load rfl hBm hb.tt (by simp [tT, tT0]) (by omega)
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 272 8) (.load 0 272 8)) (.lit 0)).eval E = false := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.load 0 272 8) (E.load 0 272 8)) (BitVec.ofNat 64 0) = false
    rw [l272]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_eq_false_iff_ne, ne_eq]
    intro h
    have := congrArg BitVec.toNat h
    rw [tnl (by omega), tnl (by decide)] at this
    omega
  ok_split z626_ok with x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
    x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54
    x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 k5 rbx5 rsi5 rdi5 rsp5 r135 ret5 ww5 rg5
  wc_open hp z626 hwf hB.pc hm [] as st1 hm1 hc1 hpc1
  · -- `2^g > isize::MAX / 24`: refuted
    exfalso
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, raxE, rcxE] at h
    have hu : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (2 ^ (argsOf m).tg)) (BitVec.ofNat 64 384307168202282325) =
        true := by
      simp only [CmpOp.apply, low_W64, BitVec.ult, tnl (show 2 ^ (argsOf m).tg < 2 ^ 64 by omega),
        tnl (show 384307168202282325 < 2 ^ 64 by decide), decide_eq_true_eq]
      omega
    simp [hu] at h
  · -- the zero-size path: refuted
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 272 8) (.load 0 272 8)) (.lit 0)).eval E = true := hc1.2.1
    rw [hz] at h; exact absurd h (by decide)
  · -- the zero-size path: refuted
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 272 8) (.load 0 272 8)) (.lit 0)).eval E = true := hc1.2.2.2.1
    rw [hz] at h; exact absurd h (by decide)
  · -- the zero-size path: refuted
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 272 8) (.load 0 272 8)) (.lit 0)).eval E = true := hc1.2.2.2.1
    rw [hz] at h; exact absurd h (by decide)
  · -- the zero-size path: refuted
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 272 8) (.load 0 272 8)) (.lit 0)).eval E = true := hc1.2.2.1
    rw [hz] at h; exact absurd h (by decide)
  · -- the call
    obtain ⟨hb1, -⟩ := TB.walk hpre (by omega) hb hm1 hwf ww5 rfl rfl rfl (by decide)
    have hsz : (st1.data.regs.get64 .rdi).toNat = 24 * 2 ^ (argsOf m).tg := by
      rw [reg_of hm1 rdi5]; show (E.load 0 272 8).toNat = _; rw [l272, tnl (by omega)]
    have hkp : ∀ r, r ∈ [Reg64.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] →
        st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k5 hr
    refine tq_alloc hpre hSX hS hra hb1.toTQ hpc1 ((reg_of hm1 rsp5).trans (eval_ptr (sz := 1168) rfl 8))
      (reg_of hm1 rsi5) hsz (by omega) fun st' hpc' hsp' hq' hblk hap hf' hk' hlv hcs hrgA =>
        .done _ ⟨st'.data.regs.get64 .rax, ?_⟩
    have hlb := hl.walk_lo hpre (by omega) hm1 hwf ww5 rfl rfl (by decide) hb1 hq'.fx.cf hf' hk' hlv hsp' hlen
      hrgA
    have hk1 := hb1.fx.cf.kept
    have e : ∀ o, o ∈ tq0W → fw m st'.data.dmem o = fw m st1.data.dmem o := fun o ho =>
      tq_fw hpre (by omega) (l := tq0W) (by decide) hf'
        (fun x hx => (notTQ_lo hpre (by omega) hk1 hb1.mf (by decide) hx).2) (.inl ho)
    have hc0 : 0 < 32768 * (argsOf m).items := by have := (cwN hpre).c0; have := (cwN hpre).it; omega
    refine ⟨hpc', hlb, ⟨?_, ?_, ?_⟩, ⟨hblk, hap _ _ hb1.cb.db.map hb1.cb.db.nw hc0,
      hap _ _ hb1.qb.map hb1.qb.nw (by have := hb1.rc0; omega), ?_, fun h0 => ?_⟩, rfl, ?_, ?_, ?_⟩
    · rw [hcs .r15 rfl, hkp .r15 (by simp)]; exact hB.rk.r15
    · rw [hcs .r12 rfl, hkp .r12 (by simp)]; exact hB.rk.r12
    · rw [hcs .rbp rfl, hkp .rbp (by simp)]; exact hB.rk.rbp
    · rw [e 176 (by simp [tq0W])]
      exact hap _ _ hb1.mf.lb.map hb1.mf.lb.nw (by have := Nat.two_pow_pos (argsOf m).ld; omega)
    · rw [e 112 (by simp [tq0W])] at h0
      rw [e 120 (by simp [tq0W]), e 112 (by simp [tq0W])]
      exact hap _ _ (hb1.mf.rbk h0).map (hb1.mf.rbk h0).nw (by omega)
    · rw [hcs .rbx rfl, reg_of hm1 rbx5]; exact hB.r8
    · rw [hcs .r13 rfl, reg_of hm1 r135]; exact l280
    · rw [hcs .r14 rfl, hkp .r14 (by simp)]; exact hB.r14

/-- **`TopC`**: `tlC`. -/
theorem topC {SX k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post)) (hSX : 296 ≤ SX)
    (hS : stack + 304 ≤ SX) : TopC SX k :=
  fun _ _ _ _ hpre _ hB => tlC hp hra hSX hS hpre hB

end

end

end X86.Pilot.WhirCommit
