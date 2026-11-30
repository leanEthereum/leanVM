module

public import X86.Pilot.WhirCommitPDSA
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: `transform`'s asserts

`pdS2`: from `H282`, `x282`: the asserts (`2^log_domain` rows, `start <= log_d <= dim`,
`data.len() == n_lanes << log_d`) refuted, then a codeword below `CHUNK` to the blocks (`L421`, `split = start`, the
codeword `cw0 = cwT`), else the search for `split` from `start` (`H308`).
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDSWalks

@[expose] public section

/-- `tzcnt(2 ^ j) = j`. -/
theorem tz2 : ∀ j < 64, UnOp.apply .tzcnt .W64 (BitVec.ofNat 64 (2 ^ j)) = BitVec.ofNat 64 j := by decide +kernel

/-- `(a - b) & 63` at 32 bits. -/
theorem sub32_63 {a b : Nat} (h : b ≤ a) (ha : a < 64) :
    BinOp.apply .and .W32 (BinOp.apply .sub .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) (BitVec.ofNat 64 63) =
      BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Width.bits]
  rw [show (63 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have e1 : a % 2 ^ 64 % 2 ^ 32 = a := by omega
  have e2 : b % 2 ^ 64 % 2 ^ 32 = b := by omega
  rw [e1, e2]
  omega

section
variable [XHost] [AllocModel]

/-- **`transform`'s asserts and `CHUNK` test**: `x282`. -/
theorem pdS2 {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) {m : MachineData} (hpre : Pre SX m)
    {st : MachineState} (hH : H282 SX k m st) :
    Eventually stepX (fun st' => L421 SX k m st' ∨ H308 SX k m (argsOf m).lir st') st := by
  have g := geo hpre (by omega)
  have hq := hH.qf
  have hk := hq.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hq.rsp.trans (G_B0 m)
  have cn := cwN hpre
  have an := argN hpre
  have hcb := cn.cb
  have hld := cn.ld
  have hll := hpre.lirl
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E U0 st.data := by match_with using [U0] [hrsp] [hz0]
  have hrwl : (argsOf m).rw ≤ (argsOf m).cwLen := by
    rw [cn.cl]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have raxE : E.regs .rax = BitVec.ofNat 64 (2 ^ (argsOf m).ld) := hH.rax
  have rcxE : E.regs .rcx = BitVec.ofNat 64 (argsOf m).rw := hH.rcx
  have rbpE : E.regs .rbp = BitVec.ofNat 64 (argsOf m).cwLen := hH.rbp
  have tzE : UnOp.apply .tzcnt .W64 (E.regs .rax) = BitVec.ofNat 64 (argsOf m).ld := by
    rw [raxE, tz2 _ (by omega)]
  have lirE : E.load 0 1152 8 = BitVec.ofNat 64 (argsOf m).lir :=
    (load_eq rfl hBm (by omega)).trans (lirWord hpre hSX hq.fx)
  have l24 : E.load 0 24 8 = BitVec.ofNat 64 (argsOf m).ld := ld_load hpre (by omega) hq.fx
  have l80 : E.load 0 80 8 = BitVec.ofNat 64 (argsOf m).ld := by
    rw [load_eq rfl hBm (by omega), show (80 : Nat) = 64 + 16 from rfl, ← fwB]; exact hq.mf.ld
  have l192 : E.load 0 192 8 = fw m st.data.dmem 176 := by
    rw [load_eq rfl hBm (by omega), show (192 : Nat) = 176 + 16 from rfl, ← fwB]
  have tl : (BitVec.ofNat 64 (argsOf m).ld).toNat = (argsOf m).ld := tnl (by omega)
  have tr : (BitVec.ofNat 64 (argsOf m).lir).toNat = (argsOf m).lir := tnl (by omega)
  have hshl : BinOp.apply .shl .W64 (BitVec.ofNat 64 (argsOf m).rw) (BitVec.ofNat 64 (argsOf m).ld) =
      BitVec.ofNat 64 (argsOf m).cwLen := by
    rw [shl_eval _ _ (by rw [tl]; omega) (by rw [tl, ← cn.cl]; omega), tl, ← cn.cl]
  ok_split x282_ok with k4 rax4 rdx4 rsi4 rdi4 rsp4 r134 ww4 rg4 k5 rdi5 r85 rsp5 r135 m224 ww5 rg5
  wc_open hp x282 hwf hH.pc hm [] as st1 hm1 hc1 hpc1
  · exfalso
    have h : (SBool.not (.cmp .eq .W32 (.un .popcnt .W64 (.reg .rax)) (.lit 1))).eval E = true := hc1.1
    simp only [SBool.eval, Sym.eval, raxE] at h
    rw [pop2W _ (by omega)] at h
    exact absurd h (by decide)
  · exfalso
    have h : (SBool.cmp .ult .W64 (.un .tzcnt .W64 (.reg .rax)) (.load 0 1152 8)).eval E = true := hc1.1
    simp only [SBool.eval, Sym.eval, tzE, lirE, CmpOp.apply, low_W64, BitVec.ult, tl, tr, decide_eq_true_eq] at h
    omega
  · exfalso
    have h : (SBool.and (.not (.cmp .ult .W64 (.un .tzcnt .W64 (.reg .rax)) (.load 0 24 8)))
      (.not (.cmp .eq .W64 (.un .tzcnt .W64 (.reg .rax)) (.load 0 24 8)))).eval E = true := hc1.1
    simp only [SBool.eval, Sym.eval, tzE, l24, CmpOp.apply, low_W64, beq_self_eq_true, Bool.not_true,
      Bool.and_false] at h
    exact absurd h (by decide)
  · exfalso
    have h : (SBool.not (.cmp .eq .W64 (.reg .rbp) (.bin .shl .W64 (.reg .rcx) (.load 0 80 8)))).eval E = true :=
      hc1.1
    simp only [SBool.eval, Sym.eval, rbpE, rcxE, l80, hshl, CmpOp.apply, low_W64, beq_self_eq_true,
      Bool.not_true] at h
    exact absurd h (by decide)
  · -- the search for `split`
    refine .done _ (.inr ?_)
    have hbig : 16384 ≤ (argsOf m).cwLen := by
      have h : (SBool.not (.cmp .ult .W64 (.reg .rbp) (.lit 16384))).eval E = true := hc1.1
      simp only [SBool.eval, Sym.eval, rbpE, CmpOp.apply, low_W64, BitVec.ult, tnl (show (argsOf m).cwLen < 2 ^ 64
        by omega), tnl (show 16384 < 2 ^ 64 by decide), Bool.not_eq_true', decide_eq_false_iff_not] at h
      omega
    obtain ⟨hfx1, hf1⟩ := Fx.walk hpre (by omega) hq.fx hm1 hwf ww4 rfl rfl rfl rfl rfl
    have hks : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    obtain ⟨hmf1, hlv1⟩ := mframeKeep hpre (by omega) hq.mf hf1 hks rfl
    have kw : ∀ o, fw m st1.data.dmem o = fw m st.data.dmem o := fun o =>
      fw_keep hf1 fun _ _ ⟨_, hp', _⟩ => by simp at hp'
    have hkp : ∀ r, r ∈ [Reg64.rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] →
        st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k4 hr
    have r15 : st1.data.regs.get64 .r15 = st.data.regs.get64 .r15 := hkp .r15 (by simp)
    refine ⟨hpc1, ⟨hfx1, hmf1, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun w hw => ?_, hbig, Nat.le_refl _, hll, .inl rfl, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · exact (reg_of hm1 rsp4).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)
    · rw [kw]; exact hq.nl
    · rw [r15]
      refine ⟨⟨hq.cb.db.ne, hq.cb.db.nw, hq.cb.db.map.of_kept hks, hq.cb.db.rg, hq.cb.db.fresh,
        (hlv1 _).trans hq.cb.db.lv⟩, ?_, fun h0 => ?_⟩
      · rw [kw]; exact hq.cb.aL
      · rw [kw] at h0; rw [kw, kw]; exact hq.cb.aR h0
    · rw [hkp .r12 (by simp)]; exact hq.r12
    · rw [hkp .r14 (by simp)]; exact hq.r14
    · rw [kw]; exact hH.n304
    · rw [r15, ← hH.cw w hw]
      exact word_congr fun i _ => hf1 _ fun ⟨_, hp', _⟩ => by simp at hp'
    · rw [reg_of hm1 rax4]; exact lirE
    · rw [reg_of hm1 rdi4]; exact tzE
    · rw [reg_of hm1 rsi4]; exact lirE
    · rw [hkp .rcx (by simp)]; exact hH.rcx
    · rw [hkp .rbp (by simp)]; exact hH.rbp
    · rw [reg_of hm1 r134, kw]; exact l192
  · -- below `CHUNK`: to the blocks
    refine .done _ (.inl ?_)
    have hsm : (argsOf m).cwLen < 16384 := by
      have h : (SBool.not (.cmp .ult .W64 (.reg .rbp) (.lit 16384))).eval E = false := hc1.1
      simp only [SBool.eval, Sym.eval, rbpE, CmpOp.apply, low_W64, BitVec.ult, tnl (show (argsOf m).cwLen < 2 ^ 64
        by omega), tnl (show 16384 < 2 ^ 64 by decide), Bool.not_eq_false', decide_eq_true_eq] at h
      exact h
    have hsp : (argsOf m).split = (argsOf m).lir := by unfold Args.split; simp [hsm]
    obtain ⟨hfx1, hf1⟩ := Fx.walk hpre (by omega) hq.fx hm1 hwf ww5 rfl rfl rfl rfl rfl
    have hks : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    obtain ⟨hmf1, hlv1⟩ := mframeKeep hpre (by omega) hq.mf hf1 hks rfl
    have kw : ∀ o, o + 8 ≤ 1152 → (o + 24 ≤ 224 ∨ 232 ≤ o + 16) → fw m st1.data.dmem o = fw m st.data.dmem o :=
      fun o h1 h2 => fw_lim hBn hf1 h1 (by
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]; omega)
    have hkp : ∀ r, r ∈ [Reg64.rbx, .rcx, .rbp, .r9, .r10, .r11, .r12, .r14, .r15] →
        st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k5 hr
    have r15 : st1.data.regs.get64 .r15 = st.data.regs.get64 .r15 := hkp .r15 (by simp)
    have hbk := blkKeep hpre (by omega) hf1 rfl hq.cb.db (by have := cn.c0; have := cn.it; omega)
    have hldS : ldS.eval E = BitVec.ofNat 64 ((argsOf m).ld - (argsOf m).lir) := by
      show BinOp.apply .and .W32 (BinOp.apply .sub .W32 (UnOp.apply .tzcnt .W64 (E.regs .rax)) (E.load 0 1152 8))
        (BitVec.ofNat 64 63) = _
      rw [tzE, lirE, sub32_63 hll (by omega)]
    have hpw : (argsOf m).rw * 2 ^ ((argsOf m).ld - (argsOf m).lir) ≤ (argsOf m).cwLen := by
      rw [cn.cl]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    refine ⟨hpc1, QF.q2 ⟨hfx1, hmf1, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, fun w hw => ?_, ?_, ?_, ?_, ?_⟩
    · exact (reg_of hm1 rsp5).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)
    · rw [kw 200 (by omega) (by omega)]; exact hq.nl
    · rw [r15]
      refine ⟨⟨hq.cb.db.ne, hq.cb.db.nw, hq.cb.db.map.of_kept hks, hq.cb.db.rg, hq.cb.db.fresh,
        (hlv1 _).trans hq.cb.db.lv⟩, ?_, fun h0 => ?_⟩
      · rw [kw 176 (by omega) (by omega)]; exact hq.cb.aL
      · rw [kw 112 (by omega) (by omega)] at h0
        rw [kw 120 (by omega) (by omega), kw 112 (by omega) (by omega)]; exact hq.cb.aR h0
    · rw [hkp .r12 (by simp)]; exact hq.r12
    · rw [hkp .r14 (by simp)]; exact hq.r14
    · rw [kw 304 (by omega) (by omega)]; exact hH.n304
    · rw [fwB, hm1.word hwf (r := 0) (sz := 1168) (by rw [rg5]; rfl) rfl (by omega), m224, hsp]; exact lirE
    · rw [r15, cwT_of hsp, ← hH.cw w hw]
      exact word_congr fun i hi => by
        rw [← add_ofNat_add]
        have := cn.it
        exact hbk (8 * w + i) (by omega)
    · rw [reg_of hm1 rdi5, hldS, hsp]
    · rw [reg_of hm1 r85, hsp]
      show BinOp.apply .shl .W64 (E.regs .rcx) (ldS.eval E) = _
      rw [rcxE, hldS, shl_eval _ _ (by rw [tnl (by omega)]; omega) (by rw [tnl (by omega)]; omega), tnl (by omega)]
    · rw [hkp .rbp (by simp)]; exact hH.rbp
    · rw [reg_of hm1 r135, kw 176 (by omega) (by omega)]; exact l192

end

end

end X86.Pilot.WhirCommit
