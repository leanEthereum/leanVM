module

public import X86.Pilot.WhirCommitPDSDefs
public import X86.Pilot.WhirCommitPDSWalks
public import X86.Pilot.WhirCommitPDA
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: `transform`'s division

`pdS1`: from `A272`, `x272` (the codeword's length `min(items << 12, len) = len`, `n_lanes` at `G + 304`, its zero
test refuted), then the division `len / n_lanes` (`2^log_domain`), to `H282`. `cwKeep`: the codeword's words through
a write in the frame.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDSWalks

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **A block of this run through a write in the frame**: its bytes kept. -/
theorem blkKeep {SX : Nat} {m : MachineData} (hpre : Pre SX m) (h16 : 16 ≤ SX) {d d' : DataMem}
    {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d'
      (fun q => ∃ p ∈ lim, (B0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + p.2.2))
    (hl : lim.all (fun p => decide (p.2.2 ≤ 1168)) = true) {p : BitVec 64} {n : Nat} (hb : Blk m.dmem d p n)
    (hn : 0 < n) : ∀ i < n, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) := by
  intro i hi
  refine hf _ fun ⟨q, hq, h1, h2⟩ => ?_
  have g := geo hpre h16
  have ho := blk_out hpre hb hn
  have hnw := hb.nw
  unfold NoWrap at hnw
  have := List.all_eq_true.mp hl q hq
  simp only [decide_eq_true_eq] at this
  rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
  omega_only [h1, h2, ho, hi, this, g.hB, g.hW, g.sp, h16]

omit [XHost] [AllocModel] in
/-- The codeword's length as `x272` computes it: `min(items << 12, len)`. -/
theorem minS_eval [Labels] (E : Env) {c it : Nat} (hx : E.regs .rbx = BitVec.ofNat 64 c)
    (hp : E.regs .rbp = BitVec.ofNat 64 it) (h1 : c ≤ 4096 * it) (h2 : 4096 * it < 2 ^ 64) :
    minS.eval E = BitVec.ofNat 64 c := by
  have hs : BinOp.apply .shl .W64 (BitVec.ofNat 64 it) (BitVec.ofNat 64 12) = BitVec.ofNat 64 (4096 * it) := by
    rw [shl_eval _ _ (by decide) (by rw [tnl (by decide)]; omega), tnl (by decide), Nat.mul_comm]
  show (if CmpOp.apply .ult .W64 (E.regs .rbx) (BinOp.apply .shl .W64 (E.regs .rbp) (BitVec.ofNat 64 12)) = true
    then E.regs .rbx else BinOp.apply .shl .W64 (E.regs .rbp) (BitVec.ofNat 64 12)) = _
  rw [hx, hp, hs]
  by_cases hc : c < 4096 * it
  · have : CmpOp.apply .ult .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 (4096 * it)) = true := by
      simp only [CmpOp.apply, low_W64, BitVec.ult, tnl (show c < 2 ^ 64 by omega), tnl h2, decide_eq_true_eq]
      exact hc
    rw [this]; rfl
  · have : CmpOp.apply .ult .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 (4096 * it)) = false := by
      simp only [CmpOp.apply, low_W64, BitVec.ult, tnl (show c < 2 ^ 64 by omega), tnl h2, decide_eq_false_iff_not]
      exact hc
    rw [this, show 4096 * it = c by omega]; rfl

/-- **`transform`'s division**: `x272` and `len / n_lanes`. -/
theorem pdS1 {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) {m : MachineData} (hpre : Pre SX m)
    {st : MachineState} (hA : A272 SX k m st) : Eventually stepX (H282 SX k m) st := by
  have g := geo hpre (by omega)
  have hk := hA.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hA.rsp.trans (G_B0 m)
  have cn := cwN hpre
  have an := argN hpre
  have hi0 := cn.it
  have hib := cn.ib
  have hcb := cn.cb
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E U0 st.data := by match_with using [U0] [hrsp] [hz0]
  have hrwl : (argsOf m).rw ≤ (argsOf m).cwLen := by
    rw [cn.cl]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have h216 : E.load 0 216 8 = BitVec.ofNat 64 (argsOf m).rw := by
    rw [load_eq rfl hBm (by omega), show (216 : Nat) = 200 + 16 from rfl, ← fwB]; exact hA.nl
  ok_split x272_ok with k1 rax1 rcx1 rdx1 rbp1 rsp1 m320 ww1 rg1
  wc_open hp x272 hwf hA.pc hm [] as st1 hm1 hc1 hpc1
  · -- `n_lanes == 0`: refuted
    exfalso
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 216 8) (.load 0 216 8)) (.lit 0)).eval E = true := hc1.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self, h216,
      beq_iff_eq] at h
    have := congrArg BitVec.toNat h
    rw [tnl (show (argsOf m).rw < 2 ^ 64 by omega), tnl (by decide)] at this
    have := an.rw0
    omega
  · -- the division
    obtain ⟨d1, p1⟩ := st1
    have hp1 : p1 = Host.addrOf (k + 281) := hpc1
    subst hp1
    have hdp : (divD .W64 .rcx :: b34.drop 3).IsInfixAt Host.prog (k + 281) :=
      List.IsInfixAt.trans (List.IsInfixAt.trans (show (divD .W64 .rcx :: b34.drop 3).IsInfixAt b34 2 from
        ⟨[], by rfl⟩) b34_in_code (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
    have hm1' : Match E x272.S1 d1 := hm1
    have hdx : (d1.regs.get (.low .rdx .W64)).toNat = 0 := by
      rw [get_low, low_W64, reg_of hm1' rdx1]; rfl
    have hcx : (d1.regs.get (.low .rcx .W64)).toNat ≠ 0 := by
      rw [get_low, low_W64, reg_of hm1' rcx1]
      show (E.load 0 216 8).toNat ≠ 0
      rw [h216, tnl (show (argsOf m).rw < 2 ^ 64 by omega)]
      exact Nat.pos_iff_ne_zero.mp an.rw0
    refine Eventually.bind (div_ok rfl hdp hwf hm1' sd281_eq hdx hcx) fun ⟨d2, p2⟩ ⟨hm2, hpc2⟩ => .done _ ?_
    ok_split sd281_ok with sax scx sbp ssp skp sm320 sww srg
    obtain ⟨hfx2, hf2⟩ := Fx.walk hpre (by omega) hA.fx hm2 hwf sww rfl rfl rfl rfl rfl
    have hk2 : Kept st.data.dmem d2.dmem := hm2.kept hwf
    obtain ⟨hmf2, hlv2⟩ := mframeKeep hpre (by omega) hA.mf hf2 hk2 rfl
    have kw : ∀ o, o + 8 ≤ 1152 → (o + 24 ≤ 320 ∨ 328 ≤ o + 16) → fw m d2.dmem o = fw m st.data.dmem o :=
      fun o h1 h2 => fw_lim hBn hf2 h1 (by
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]; omega)
    have hkp : ∀ r, r ∈ [Reg64.rbx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] →
        d2.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm2 skp hr
    have hmin : minS.eval E = BitVec.ofNat 64 (argsOf m).cwLen :=
      minS_eval E hA.rbx hA.rbp hi0.1 (by omega)
    have r15 : d2.regs.get64 .r15 = st.data.regs.get64 .r15 := hkp .r15 (by simp)
    have hbk := blkKeep hpre (by omega) hf2 rfl hA.db (by have := cn.c0; omega)
    refine ⟨hpc2, ⟨hfx2, hmf2, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun w hw => ?_, ?_, ?_, ?_⟩
    · exact (reg_of hm2 ssp).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)
    · rw [kw 200 (by omega) (by omega)]; exact hA.nl
    · show CwB m d2.dmem (d2.regs.get64 .r15)
      rw [r15]
      refine ⟨⟨hA.db.ne, hA.db.nw, hA.db.map.of_kept hk2, hA.db.rg, hA.db.fresh, (hlv2 _).trans hA.db.lv⟩,
        ?_, fun h0 => ?_⟩
      · rw [kw 176 (by omega) (by omega)]; exact hA.aL
      · rw [kw 112 (by omega) (by omega)] at h0
        rw [kw 120 (by omega) (by omega), kw 112 (by omega) (by omega)]; exact hA.aR h0
    · rw [hkp .r12 (by simp)]; exact hA.r12
    · rw [hkp .r14 (by simp)]; exact hA.r14
    · rw [fwB, hm2.word hwf (r := 0) (sz := 1168) (by rw [srg]; rfl) rfl (by omega), sm320]; exact h216
    · rw [r15, ← hA.cw w hw]
      exact word_congr fun i hi => by
        rw [← add_ofNat_add]
        have : 8 * w + 8 ≤ 32768 * (argsOf m).items := by omega
        exact hbk (8 * w + i) (by omega)
    · rw [reg_of hm2 sax]
      show BinOp.apply .udiv .W64 (minS.eval E) (E.load 0 216 8) = _
      rw [hmin, h216]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_udiv]
      have h2 : 2 ^ (argsOf m).ld < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by have := cn.ld; omega)
      rw [tnl (show (argsOf m).cwLen < 2 ^ 64 by omega), tnl (show (argsOf m).rw < 2 ^ 64 by omega), tnl h2, cn.cl,
        Nat.mul_div_cancel_left _ an.rw0]
    · rw [reg_of hm2 scx]; exact h216
    · rw [reg_of hm2 sbp]; exact hmin

end

end

end X86.Pilot.WhirCommit
