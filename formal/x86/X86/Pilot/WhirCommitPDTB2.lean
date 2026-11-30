module

public import X86.Pilot.WhirCommitPDTB
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `commit_words`: the block loop's entry

`tB2`: from `I386`, `z386` (the words left `len`, a block at most `len`: the empty loop refuted), the division
`(slab << g) / slab`, `z611` (the block loop's frame words), to `B626 0`. `topB`: `TopB` from `tB1`, `tB2`.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDTWalks

@[expose] public section

/-- `a <= b` as the walks test it. -/
theorem ule_or {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) ||
      CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = decide (a ≤ b) := by
  have h1 : CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
    simp only [CmpOp.apply, low_W64, BitVec.ult, tnl ha, tnl hb]
  have h2 : CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
    simp only [CmpOp.apply, low_W64]
    by_cases h : a = b
    · subst h; simp
    · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => h (by
        have := congrArg BitVec.toNat e; rwa [tnl ha, tnl hb] at this)
      simp [this, h]
  rw [h1, h2]
  by_cases h : a < b
  · simp [h, Nat.le_of_lt h]
  · by_cases h' : a = b
    · simp [h']
    · simp [h, h']; omega

section
variable [XHost] [AllocModel]

/-- **The block loop's entry**: `z386`, `(slab << g) / slab` and `z611`. -/
theorem tB2 {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) {m : MachineData} (hpre : Pre SX m)
    {p q : BitVec 64} {st : MachineState} (hI : I386 SX k m p q st) : Eventually stepX (B626 SX k m p q 0) st := by
  have g := geo hpre (by omega)
  have hb := hI.tb
  have hk := hb.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hI.rsp.trans (G_B0 m)
  have cn := cwN hpre
  have tn := tnum hpre hb.sl
  obtain ⟨hsl57, hbl57, hcw57⟩ := slab_lt hpre hb.sl
  have hcl := tn.cl
  have hbk' := tn.blk
  have hsl0 := tn.sl0
  have hg7 := tn.g7
  have hb0 : 0 < (argsOf m).blk := by rw [← tn.blk]; exact Nat.mul_pos tn.sl0 (Nat.two_pow_pos _)
  have hbl : (argsOf m).blk ≤ (argsOf m).cwLen := by rw [← hcl]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hpg : 2 ^ (argsOf m).tg ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hg7
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E U0 st.data := by match_with using [U0] [hrsp] [hz0]
  have rsiE : E.regs .rsi = BitVec.ofNat 64 (argsOf m).blk := hI.rsi
  have hsub : BinOp.apply .sub .W64 (E.regs .rbp) (E.regs .rdx) = BitVec.ofNat 64 (argsOf m).cwLen := by
    rw [show E.regs .rbp = _ from hI.rk.rbp, show E.regs .rdx = _ from hI.rdx]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.sub_zero _
  have l64 : E.load 0 64 8 = BitVec.ofNat 64 (argsOf m).slab := tbl_load rfl hBm hb.tt (by simp [tT, tT0]) (by omega)
  ok_split z386_ok with k0 rax0 rcx0 rdx0 rsp0 r140 m1760 ww0 rg0 b1 b2 b3 b4 b5 b6 b7
  wc_open hp z386 hwf hI.pc hm [] as st1 hm1 hc1 hpc1
  · -- the division
    obtain ⟨d1, p1⟩ := st1
    have hp1 : p1 = Host.addrOf (k + 610) := hpc1
    subst hp1
    have hdp : (divD .W64 .rcx :: b88.drop 5).IsInfixAt Host.prog (k + 610) :=
      List.IsInfixAt.trans (List.IsInfixAt.trans (show (divD .W64 .rcx :: b88.drop 5).IsInfixAt b88 4 from
        ⟨[], by rfl⟩) b88_in_code (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
    have hm1' : Match E z386.S0 d1 := hm1
    have hdx : (d1.regs.get (.low .rdx .W64)).toNat = 0 := by
      rw [get_low, low_W64, reg_of hm1' rdx0]; rfl
    have hcx : (d1.regs.get (.low .rcx .W64)).toNat ≠ 0 := by
      rw [get_low, low_W64, reg_of hm1' rcx0]
      show (E.load 0 64 8).toNat ≠ 0
      rw [l64, tnl (by omega)]
      omega
    refine Eventually.bind (div_ok rfl hdp hwf hm1' sd610_eq hdx hcx) fun ⟨d2, p2⟩ ⟨hm2, hpc2⟩ => ?_
    ok_split sd610_ok with skp sax sdx scx ssp sr14 sm176 sww srg
    obtain ⟨hb2, hf2⟩ := TB.walk hpre (by omega) hb hm2 hwf sww rfl rfl rfl rfl
    have hW2 : ∀ o, o + 8 ≤ 1168 → word d2.dmem (B0 m + BitVec.ofNat 64 o) =
        (loadSym SD610.mem 0 o 8).eval E := fun o ho => hm2.word hwf (r := 0) (sz := 1168) (by rw [srg]; rfl) rfl ho
    have hbk2 := blkKeep hpre (by omega) hf2 (by decide) hb.cb.db (by have := cn.c0; have := cn.it; omega)
    have hkp2 : ∀ r, r ∈ [Reg64.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] →
        d2.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm2 skp hr
    have hdiv : BinOp.apply .udiv .W64 (BitVec.ofNat 64 (argsOf m).blk) (BitVec.ofNat 64 (argsOf m).slab) =
        BitVec.ofNat 64 (2 ^ (argsOf m).tg) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_udiv]
      rw [tnl (show (argsOf m).blk < 2 ^ 64 by omega), tnl (show (argsOf m).slab < 2 ^ 64 by omega), ← hbk',
        Nat.mul_div_cancel_left _ hsl0, tnl (by omega)]
    have rax2 : d2.regs.get64 .rax = BitVec.ofNat 64 (2 ^ (argsOf m).tg) := by
      rw [reg_of hm2 sax]
      show BinOp.apply .udiv .W64 (E.regs .rsi) (E.load 0 64 8) = _
      rw [rsiE, l64, hdiv]
    have rdx2 : d2.regs.get64 .rdx = BitVec.ofNat 64 0 := by
      rw [reg_of hm2 sdx]
      show BinOp.apply .umod .W64 (E.regs .rsi) (E.load 0 64 8) = _
      rw [rsiE, l64]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_umod]
      rw [tnl (show (argsOf m).blk < 2 ^ 64 by omega), tnl (show (argsOf m).slab < 2 ^ 64 by omega), ← hbk',
        Nat.mul_mod_right]
      rfl
    have rcx2 : d2.regs.get64 .rcx = BitVec.ofNat 64 (argsOf m).slab := by rw [reg_of hm2 scx]; exact l64
    have hd2 : WordsAt d2.dmem (B0 m) [(32, BitVec.ofNat 64 (argsOf m).rc), (40, q), (48, 0),
        (176, BitVec.ofNat 64 (argsOf m).cwLen)] := by
      refine Cfg.WordsAt.append (Cfg.WordsAt.walk1 (r := 0) hI.hd hm2 hwf sww rfl rfl rfl) fun e he => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      show word d2.dmem (B0 m + BitVec.ofNat 64 176) = _
      rw [hW2 176 (by omega), sm176]; exact hsub
    have hrsp2 : rspOf d2 = B0 m + BitVec.ofNat 64 16 := (reg_of hm2 ssp).trans (eval_ptr (sz := 1168) rfl 16)
    -- `z611`
    obtain ⟨hBm2, -⟩ := frame_ok hpre (by omega) hb2.fx.cf.kept
    let E2 := Env.ofMachine d2 [(B0 m, 1168)] (fun _ => 0) 0
    have hwf2 : E2.WF := by env_with [⟨hBm2, hBn⟩] [hBn']
    have hm3 : Match E2 U0 d2 := by match_with using [U0] [hrsp2] [hz0]
    have hpc2' : (⟨d2, p2⟩ : MachineState).pc = Host.addrOf (k + 611) := hpc2
    ok_split z611_ok with k3 rcx3 rdx3 rdi3 rsp3 r143 m168 m96 m232 m248 m256 m272 m264 ww3 rg3
    wc_open hp z611 hwf2 hpc2' hm3 [] as st3 hm4 hc3 hpc3
    obtain ⟨hb3, hf3⟩ := TB.walk hpre (by omega) hb2 hm4 hwf2 ww3 rfl rfl rfl rfl
    have hW3 : ∀ o, o + 8 ≤ 1168 → word st3.data.dmem (B0 m + BitVec.ofNat 64 o) =
        (loadSym z611.S0.mem 0 o 8).eval E2 := fun o ho =>
      hm4.word hwf2 (r := 0) (sz := 1168) (by rw [rg3]; rfl) rfl ho
    have hbk3 := blkKeep hpre (by omega) hf3 (by decide) hb2.cb.db (by have := cn.c0; have := cn.it; omega)
    have hkp3 : ∀ r, r ∈ [Reg64.rax, .rbx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] →
        st3.data.regs.get64 r = d2.regs.get64 r := fun r hr => reg_all hm4 k3 hr
    have hd3 := Cfg.WordsAt.walk1 (r := 0) hd2 hm4 hwf2 ww3 rfl rfl rfl
    have raxE2 : E2.regs .rax = BitVec.ofNat 64 (2 ^ (argsOf m).tg) := rax2
    have rsiE2 : E2.regs .rsi = BitVec.ofNat 64 (argsOf m).blk := by
      show d2.regs.get64 .rsi = _; rw [hkp2 .rsi (by simp)]; exact hI.rsi
    have rcxE2 : E2.regs .rcx = BitVec.ofNat 64 (argsOf m).slab := rcx2
    have rdxE2 : E2.regs .rdx = BitVec.ofNat 64 0 := rdx2
    have r15E2 : E2.regs .r15 = p := by show d2.regs.get64 .r15 = _; rw [hkp2 .r15 (by simp)]; exact hI.rk.r15
    have mul8 : ∀ (x : Nat), x < 2 ^ 60 → BinOp.apply .mul .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 8) =
        BitVec.ofNat 64 (8 * x) := fun x _ => by
      simp only [BinOp.apply, low_W64, ext_W64]; rw [← BitVec.ofNat_mul, Nat.mul_comm]
    refine .done _ ⟨hpc3, ⟨hb3, ?_, fun w hw => ?_, by rw [tn.nb]; exact Nat.two_pow_pos _, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
      ?_, ?_, ?_, ?_⟩
    · exact (reg_of hm4 rsp3).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)
    · rw [← hI.cw w hw]
      refine (word_congr (d := d2.dmem) fun i hi => ?_).trans (word_congr fun i hi => ?_)
      · rw [← add_ofNat_add]; have := cn.it; exact hbk3 (8 * w + i) (by omega)
      · rw [← add_ofNat_add]; have := cn.it; exact hbk2 (8 * w + i) (by omega)
    · intro e he
      simp only [tL, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hd3 (32, BitVec.ofNat 64 (argsOf m).rc) (by simp)
      · exact hd3 (40, q) (by simp)
      · show word st3.data.dmem (B0 m + BitVec.ofNat 64 168) = _
        rw [hW3 168 (by omega), m168]; exact raxE2
      · show word st3.data.dmem (B0 m + BitVec.ofNat 64 264) = _
        rw [hW3 264 (by omega), m264]
        show BinOp.apply .sub .W64 (E2.regs .rsi) (E2.regs .rdx) = _
        rw [rsiE2, rdxE2]; simp only [BinOp.apply, low_W64, ext_W64]; exact BitVec.sub_zero _
      · show word st3.data.dmem (B0 m + BitVec.ofNat 64 272) = _
        rw [hW3 272 (by omega), m272]
        show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (E2.regs .rax) (BitVec.ofNat 64 8))
          (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (E2.regs .rax) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
        rw [raxE2]
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
        congr 1; omega
      · show word st3.data.dmem (B0 m + BitVec.ofNat 64 256) = _
        rw [hW3 256 (by omega), m256]; exact rsiE2
      · show word st3.data.dmem (B0 m + BitVec.ofNat 64 248) = _
        rw [hW3 248 (by omega), m248]
        show BinOp.apply .mul .W64 (E2.regs .rsi) (BitVec.ofNat 64 8) = _
        rw [rsiE2, mul8 _ (by omega)]
      · show word st3.data.dmem (B0 m + BitVec.ofNat 64 232) = _
        rw [hW3 232 (by omega), m232]
        show BinOp.apply .mul .W64 (E2.regs .rcx) (BitVec.ofNat 64 8) = _
        rw [rcxE2, mul8 _ (by omega)]
      · show word st3.data.dmem (B0 m + BitVec.ofNat 64 96) = _
        rw [hW3 96 (by omega), m96, Nat.mul_zero, Nat.mul_zero]
        exact r15E2.trans (BitVec.add_zero p).symm
      · show word st3.data.dmem (B0 m + BitVec.ofNat 64 176) = BitVec.ofNat 64 ((argsOf m).cwLen - (argsOf m).blk * 0)
        rw [Nat.mul_zero, Nat.sub_zero]; exact hd3 (176, BitVec.ofNat 64 (argsOf m).cwLen) (by simp)
    · rw [fwB, Nat.zero_mul, Nat.zero_mul]; exact hd3 (48, 0) (by simp)
    · intro e he; rw [Nat.zero_mul, Nat.zero_mul] at he; omega
    · rw [hkp3 .r15 (by simp), hkp2 .r15 (by simp)]; exact hI.rk.r15
    · rw [hkp3 .r12 (by simp), hkp2 .r12 (by simp)]; exact hI.rk.r12
    · rw [hkp3 .rbp (by simp), hkp2 .rbp (by simp)]; exact hI.rk.rbp
    · rw [hkp3 .rax (by simp)]; exact rax2
    · rw [reg_of hm4 rcx3]; rfl
    · rw [hkp3 .r8 (by simp), hkp2 .r8 (by simp)]; exact hI.r8
    · rw [reg_of hm4 r143, Nat.zero_mul, Nat.zero_mul]; rfl
  · -- no block: refuted
    exfalso
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, hsub, rsiE] at h
    rw [ule_or (by omega) (by omega)] at h
    simp only [decide_eq_false_iff_not] at h
    exact h hbl

/-- **`TopB`**: `tB1`, `tB2`. -/
theorem topB {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) : TopB SX k :=
  fun _ _ _ hpre _ hV => (tB1 hp hSX hpre hV).bind fun _ h => tB2 hp hSX hpre h

end

end

end X86.Pilot.WhirCommit
