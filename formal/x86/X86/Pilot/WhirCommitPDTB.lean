module

public import X86.Pilot.WhirCommitPDTA2
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `commit_words`: the runs' header and the blocks' division

`I386`: past `len / (slab << g)`, the runs' header (capacity, pointer, length 0) at `G + 16`. `tB1`: `V368` to
`I386` (`z368`: the null block and the zero block size refuted; the division).
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDTWalks

@[expose] public section

section
variable [XHost] [AllocModel]

omit [XHost] [AllocModel] in
/-- A frame table's word, as a walk's load. -/
theorem tbl_load [Labels] {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (hr : R[0]? = some (B0 m, 1168)) (hBm : Mapped d.dmem (B0 m) 1168) {tbl : List (Nat × BitVec 64)}
    (htt : WordsAt d.dmem (B0 m) tbl) {o : Nat} {v : BitVec 64} (h : (o, v) ∈ tbl) (ho : o + 8 ≤ 1168) :
    (Env.ofMachine d R vars ret).load 0 o 8 = v :=
  (load_eq hr hBm ho).trans (htt _ h)

/-- `slab << g` as a number: the block's words. -/
theorem bs_eval {SX : Nat} {m : MachineData} (hpre : Pre SX m) (hs : (argsOf m).lir < (argsOf m).split) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 (argsOf m).slab) (BitVec.ofNat 64 (argsOf m).tg) =
      BitVec.ofNat 64 (argsOf m).blk := by
  have tn := tnum hpre hs
  obtain ⟨-, hb, -⟩ := slab_lt hpre hs
  have := tn.g7
  rw [shl_eval _ _ (by rw [tnl (by omega)]; omega) (by rw [tnl (by omega), tn.blk]; omega), tnl (by omega), tn.blk]

/-- **Past `len / (slab << g)`**: the runs' header at `G + 16`, RAX the blocks, RSI a block's words. -/
structure I386 (SX k : Nat) (m : MachineData) (p q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 386)
  tb : TB SX m p q st.data
  rsp : rspOf st.data = G m
  cw : CwP m p st.data.dmem (argsOf m).cw0
  rk : RK m p st.data
  hd : WordsAt st.data.dmem (B0 m) [(32, BitVec.ofNat 64 (argsOf m).rc), (40, q), (48, 0)]
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (2 ^ (argsOf m).lir)
  rdx : st.data.regs.get64 .rdx = 0
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (argsOf m).blk
  r8 : st.data.regs.get64 .r8 = q

/-- **The runs' header and the blocks' division**: `z368` and `len / (slab << g)`. -/
theorem tB1 {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) {m : MachineData} (hpre : Pre SX m)
    {p q : BitVec 64} {st : MachineState} (hV : V368 SX k m p q st) : Eventually stepX (I386 SX k m p q) st := by
  have g := geo hpre (by omega)
  have hb := hV.tb
  have hk := hb.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hV.rsp.trans (G_B0 m)
  have cn := cwN hpre
  have tn := tnum hpre hb.sl
  obtain ⟨hsl57, hbl57, hcw57⟩ := slab_lt hpre hb.sl
  have hcl := tn.cl
  have hb0 : 0 < (argsOf m).blk := by rw [← tn.blk]; exact Nat.mul_pos tn.sl0 (Nat.two_pow_pos _)
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E U0 st.data := by match_with using [U0] [hrsp] [hz0]
  have l64 : E.load 0 64 8 = BitVec.ofNat 64 (argsOf m).slab := tbl_load rfl hBm hb.tt (by simp [tT, tT0]) (by omega)
  have l184 : E.load 0 184 8 = BitVec.ofNat 64 (argsOf m).tg := tbl_load rfl hBm hb.tt (by simp [tT, tT0]) (by omega)
  have hbs : (Sym.bin .shl .W64 (.load 0 64 8) (.load 0 184 8)).eval E = BitVec.ofNat 64 (argsOf m).blk := by
    show BinOp.apply .shl .W64 (E.load 0 64 8) (E.load 0 184 8) = _
    rw [l64, l184, bs_eval hpre hb.sl]
  have raxE : E.regs .rax = q := hV.rax
  ok_split z368_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 cs1 k1 rax1 rdx1 rsi1 rsp1 r81 m48 m40 m32 ww1 rg1 c1 c2 c3
    c4 c5 c6
  wc_open hp z368 hwf hV.pc hm [] as st1 hm1 hc1 hpc1
  · -- a block of no words: refuted
    exfalso
    have h := hc1.1
    simp only [SBool.eval, Sym.eval] at h
    rw [show BinOp.apply .shl .W64 (E.load 0 64 8) (E.load 0 184 8) = _ from hbs] at h
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    have := congrArg BitVec.toNat h
    rw [tnl (by omega), tnl (by decide)] at this
    omega
  · -- the division
    obtain ⟨d1, p1⟩ := st1
    have hp1 : p1 = Host.addrOf (k + 385) := hpc1
    subst hp1
    have hdp : (divD .W64 .rsi :: b54.drop 3).IsInfixAt Host.prog (k + 385) :=
      List.IsInfixAt.trans (List.IsInfixAt.trans (show (divD .W64 .rsi :: b54.drop 3).IsInfixAt b54 2 from
        ⟨[], by rfl⟩) b54_in_code (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
    have hm1' : Match E z368.S1 d1 := hm1
    have hdx : (d1.regs.get (.low .rdx .W64)).toNat = 0 := by
      rw [get_low, low_W64, reg_of hm1' rdx1]; rfl
    have hsi : (d1.regs.get (.low .rsi .W64)).toNat ≠ 0 := by
      rw [get_low, low_W64, reg_of hm1' rsi1, hbs, tnl (by omega)]
      omega
    refine Eventually.bind (div_ok rfl hdp hwf hm1' sd385_eq hdx hsi) fun ⟨d2, p2⟩ ⟨hm2, hpc2⟩ => .done _ ?_
    ok_split sd385_ok with scs skp sax sdx ssi ssp sr8 sm48 sm40 sm32 sww srg
    obtain ⟨hb2, hf2⟩ := TB.walk hpre (by omega) hb hm2 hwf sww rfl rfl rfl rfl
    have hW : ∀ o, o + 8 ≤ 1168 → word d2.dmem (B0 m + BitVec.ofNat 64 o) =
        (loadSym SD385.mem 0 o 8).eval E := fun o ho => hm2.word hwf (r := 0) (sz := 1168) (by rw [srg]; rfl) rfl ho
    have hbk := blkKeep hpre (by omega) hf2 (by decide) hb.cb.db (by have := cn.c0; have := cn.it; omega)
    have hcs : ∀ r, calleeSaved r = true → d2.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_cs hm2 scs hr
    have hdiv : BinOp.apply .udiv .W64 (BitVec.ofNat 64 (argsOf m).cwLen) (BitVec.ofNat 64 (argsOf m).blk) =
        BitVec.ofNat 64 (2 ^ (argsOf m).lir) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_udiv]
      have h2 : 2 ^ (argsOf m).lir ≤ (argsOf m).cwLen := by
        rw [← hcl]; exact Nat.le_mul_of_pos_left _ hb0
      rw [tnl (show (argsOf m).cwLen < 2 ^ 64 by omega), tnl (show (argsOf m).blk < 2 ^ 64 by omega), ← hcl,
        Nat.mul_div_cancel_left _ hb0, tnl (by omega)]
    have hmod : BinOp.apply .umod .W64 (BitVec.ofNat 64 (argsOf m).cwLen) (BitVec.ofNat 64 (argsOf m).blk) = 0 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_umod]
      rw [tnl (show (argsOf m).cwLen < 2 ^ 64 by omega), tnl (show (argsOf m).blk < 2 ^ 64 by omega), ← hcl,
        Nat.mul_mod_right]
      rfl
    have rbpE : E.regs .rbp = BitVec.ofNat 64 (argsOf m).cwLen := hV.rk.rbp
    refine ⟨hpc2, hb2, ?_, fun w hw => ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · exact (reg_of hm2 ssp).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)
    · rw [← hV.cw w hw]
      exact word_congr fun i hi => by
        rw [← add_ofNat_add]
        have := cn.it
        exact hbk (8 * w + i) (by omega)
    · rw [hcs .r15 rfl]; exact hV.rk.r15
    · rw [hcs .r12 rfl]; exact hV.rk.r12
    · rw [hcs .rbp rfl]; exact hV.rk.rbp
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · show word d2.dmem (B0 m + BitVec.ofNat 64 32) = _
        rw [hW 32 (by omega), sm32]; exact hV.rbx
      · show word d2.dmem (B0 m + BitVec.ofNat 64 40) = _
        rw [hW 40 (by omega), sm40]; exact raxE
      · show word d2.dmem (B0 m + BitVec.ofNat 64 48) = _
        rw [hW 48 (by omega), sm48]; rfl
    · rw [reg_of hm2 sax]
      show BinOp.apply .udiv .W64 (E.regs .rbp) (BinOp.apply .shl .W64 (E.load 0 64 8) (E.load 0 184 8)) = _
      rw [show BinOp.apply .shl .W64 (E.load 0 64 8) (E.load 0 184 8) = _ from hbs, rbpE, hdiv]
    · rw [reg_of hm2 sdx]
      show BinOp.apply .umod .W64 (E.regs .rbp) (BinOp.apply .shl .W64 (E.load 0 64 8) (E.load 0 184 8)) = _
      rw [show BinOp.apply .shl .W64 (E.load 0 64 8) (E.load 0 184 8) = _ from hbs, rbpE, hmod]
    · rw [reg_of hm2 ssi]; exact hbs
    · rw [reg_of hm2 sr8]; exact raxE
  · -- a null block: refuted
    exfalso
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, raxE] at h
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self] at h
    exact hb.qb.ne (by simpa using h)

end

end

end X86.Pilot.WhirCommit
