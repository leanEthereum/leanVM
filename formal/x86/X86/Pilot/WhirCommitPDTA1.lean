module

public import X86.Pilot.WhirCommitPDTA
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `commit_words`: `top_layers`' constants stored

`W352`: past the division `len / slab`, the constants stored but `n_runs` at `G + 72` (`tT0`), RAX the slabs'
count. `tA1`: `T328` to `W352` (`z328`: the slab's zero test refuted; the division).
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDTWalks

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **Past `len / slab`**: the constants but `n_runs` at `G + 72`, RAX `len / slab`. -/
structure W352 (SX k : Nat) (m : MachineData) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 352)
  tq : TQ0 SX m p st.data
  t0 : WordsAt st.data.dmem (B0 m) (tT0 m)
  rsp : rspOf st.data = G m
  cw : CwP m p st.data.dmem (argsOf m).cw0
  rk : RK m p st.data
  sl : (argsOf m).lir < (argsOf m).split
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (2 ^ (argsOf m).lir * 2 ^ (argsOf m).tg)
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (argsOf m).nr
  r8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 (argsOf m).slab
  r13 : st.data.regs.get64 .r13 = fw m st.data.dmem 176
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 9223372036854775800

/-- The codeword's sizes past `split`, as numbers. -/
theorem slab_lt {SX : Nat} {m : MachineData} (hpre : Pre SX m) (hs : (argsOf m).lir < (argsOf m).split) :
    (argsOf m).slab < 2 ^ 57 ∧ (argsOf m).blk < 2 ^ 57 ∧ (argsOf m).cwLen < 2 ^ 57 := by
  have cn := cwN hpre
  have tn := tnum hpre hs
  have h1 := tn.blk
  have h2 := tn.cl
  have h3 : (argsOf m).slab ≤ (argsOf m).slab * 2 ^ (argsOf m).tg := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have h4 : (argsOf m).blk ≤ (argsOf m).blk * 2 ^ (argsOf m).lir := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have := cn.cb
  omega

/-- **`top_layers`' constants**: `z328` and `len / slab`. -/
theorem tA1 {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) {m : MachineData} (hpre : Pre SX m)
    {st : MachineState} (hT : T328 SX k m st) : Eventually stepX (W352 SX k m (st.data.regs.get64 .r15)) st := by
  have g := geo hpre (by omega)
  have hq := hT.qf
  have hk := hq.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hq.rsp.trans (G_B0 m)
  have cn := cwN hpre
  have tn := tnum hpre hT.sl
  obtain ⟨hsl57, hbl57, hcw57⟩ := slab_lt hpre hT.sl
  have hsl0 := tn.sl0
  have hg7 := tn.g7
  have hsp := tn.sp
  have hld := cn.ld
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E U0 st.data := by match_with using [U0] [hrsp] [hz0]
  have r8E : E.regs .r8 = BitVec.ofNat 64 (argsOf m).slab := hT.r8
  have htg : tgS.eval E = BitVec.ofNat 64 (argsOf m).tg := by
    show BinOp.apply .and .W32 (BinOp.apply .sub .W32 (E.regs .rdx) (E.regs .rsi)) (BitVec.ofNat 64 63) = _
    rw [show E.regs .rdx = _ from hT.rdx, show E.regs .rsi = _ from hT.rsi,
      sub32_63 (by have := hT.sl; omega) (by omega)]
    rfl
  have hrun : runS.eval E = BitVec.ofNat 64 (argsOf m).run := by
    rw [runS_eq, htg, runF_tab _ (by omega), tn.run]
  have hnr : nrS.eval E = BitVec.ofNat 64 (argsOf m).nr := by
    rw [nrS_eval E htg hg7 r8E (by omega), ← tn.run]
    rfl
  ok_split z328_ok with cs1 k1 rax1 rdx1 rsi1 rsp1 m64 m184 m72 m280 m336 ww1 rg1
  wc_open hp z328 hwf hT.pc hm [] as st1 hm1 hc1 hpc1
  · -- `slab == 0`: refuted
    exfalso
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r8) (.reg .r8)) (.lit 0)).eval E = true := hc1.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self, r8E,
      beq_iff_eq] at h
    have := congrArg BitVec.toNat h
    rw [tnl (by omega), tnl (by decide)] at this
    omega
  · -- the division
    obtain ⟨d1, p1⟩ := st1
    have hp1 : p1 = Host.addrOf (k + 351) := hpc1
    subst hp1
    have hdp : (divD .W64 .r8 :: b47.drop 4).IsInfixAt Host.prog (k + 351) :=
      List.IsInfixAt.trans (List.IsInfixAt.trans (show (divD .W64 .r8 :: b47.drop 4).IsInfixAt b47 3 from
        ⟨[], by rfl⟩) b47_in_code (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
    have hm1' : Match E z328.S1 d1 := hm1
    have hdx : (d1.regs.get (.low .rdx .W64)).toNat = 0 := by
      rw [get_low, low_W64, reg_of hm1' rdx1]; rfl
    have hr8 : (d1.regs.get (.low .r8 .W64)).toNat ≠ 0 := by
      rw [get_low, low_W64, reg_all hm1' k1 (by simp), r8E, tnl (by omega)]
      omega
    refine Eventually.bind (div_ok rfl hdp hwf hm1' sd351_eq hdx hr8) fun ⟨d2, p2⟩ ⟨hm2, hpc2⟩ => .done _ ?_
    ok_split sd351_ok with scs skp sax ssi ssp sm64 sm184 sm72 sm280 sm336 sww srg
    obtain ⟨hq2, hf2⟩ := TQ0.walk hpre (by omega) ⟨hq.fx.fx2, hq.mf.m2, hq.nl, hq.cb⟩ hm2 hwf sww rfl rfl rfl rfl
    have kw : ∀ o, o + 8 ≤ 1152 → (o + 24 ≤ 64 ∨ 80 ≤ o + 16) → (o + 24 ≤ 184 ∨ 192 ≤ o + 16) →
        (o + 24 ≤ 280 ∨ 288 ≤ o + 16) → (o + 24 ≤ 336 ∨ 344 ≤ o + 16) → fw m d2.dmem o = fw m st.data.dmem o :=
      fun o h1 h2 h3 h4 h5 => fw_lim hBn hf2 h1 (by
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq]; omega)
    have hW : ∀ o, o + 8 ≤ 1168 → word d2.dmem (B0 m + BitVec.ofNat 64 o) =
        (loadSym SD351.mem 0 o 8).eval E := fun o ho => hm2.word hwf (r := 0) (sz := 1168) (by rw [srg]; rfl) rfl ho
    have hbk := blkKeep hpre (by omega) hf2 (by decide) hq.cb.db (by have := cn.c0; have := cn.it; omega)
    have hcs : ∀ r, calleeSaved r = true → d2.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_cs hm2 scs hr
    refine ⟨hpc2, hq2, ?_, ?_, fun w hw => ?_, ⟨?_, ?_, ?_⟩, hT.sl, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      simp only [tT0, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show word d2.dmem (B0 m + BitVec.ofNat 64 72) = _
        rw [hW 72 (by omega), sm72]; exact hT.rdi
      · show word d2.dmem (B0 m + BitVec.ofNat 64 184) = _
        rw [hW 184 (by omega), sm184]; exact htg
      · show word d2.dmem (B0 m + BitVec.ofNat 64 280) = _
        rw [hW 280 (by omega), sm280]; exact hrun
      · show word d2.dmem (B0 m + BitVec.ofNat 64 336) = _
        rw [hW 336 (by omega), sm336]; exact hnr
      · show word d2.dmem (B0 m + BitVec.ofNat 64 64) = _
        rw [hW 64 (by omega), sm64]; exact r8E
      · show word d2.dmem (B0 m + BitVec.ofNat 64 (208 + 16)) = _
        rw [← fwB, kw 208 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hT.n208
      · show word d2.dmem (B0 m + BitVec.ofNat 64 (304 + 16)) = _
        rw [← fwB, kw 304 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hT.n304
      · show word d2.dmem (B0 m + BitVec.ofNat 64 (312 + 16)) = _
        rw [← fwB, kw 312 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hT.n312
      · show word d2.dmem (B0 m + BitVec.ofNat 64 (200 + 16)) = _
        rw [← fwB, kw 200 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hq.nl
    · exact (reg_of hm2 ssp).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)
    · rw [← hT.cw w hw]
      exact word_congr fun i hi => by
        rw [← add_ofNat_add]
        have := cn.it
        exact hbk (8 * w + i) (by omega)
    · exact hcs .r15 rfl
    · rw [hcs .r12 rfl]; exact hq.r12
    · rw [hcs .rbp rfl]; exact hT.rbp
    · rw [reg_of hm2 sax]
      show BinOp.apply .udiv .W64 (E.regs .rbp) (E.regs .r8) = _
      rw [show E.regs .rbp = _ from hT.rbp, r8E, ← tn.cs]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_udiv]
      rw [tnl (show (argsOf m).cwLen < 2 ^ 64 by omega), tnl (show (argsOf m).slab < 2 ^ 64 by omega),
        tnl (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (show (argsOf m).cwLen < 2 ^ 64 by omega))]
    · rw [reg_of hm2 ssi]; exact hnr
    · rw [reg_all hm2 skp (by simp)]; exact r8E
    · rw [hcs .r13 rfl, kw 176 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hT.r13
    · rw [hcs .r14 rfl]; exact hq.r14

end

end

end X86.Pilot.WhirCommit
