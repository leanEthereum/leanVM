module

public import X86.Pilot.WhirCommitPDMTDefs
public import X86.Pilot.FromElemB32
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `commit_words`: a turn's `from_elem`

`tA`: from the loop's head with `n ≤ log_domain` levels, `y538`'s leaf 1 (the last level has two nodes or more; the
exit refuted) zeroes the element at `G + 336` and calls `from_elem(&mut G[112], &G[336], len / 2)`
(`FromElemB32`), to `F549`: the parents' fresh block of `2^(log_domain - n)` slots at `G + 112`.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDMWalks
open X86.Pilot.RustAllocKit (WR)

@[expose] public section

/-- `vec::from_elem::<[u8; 32]>`. -/
def fbL : Label := X86.Code.F.Vec_from_elem_global.sym

theorem pow_pred {ld n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ ld) : 2 ^ (ld - (n - 1)) = 2 * 2 ^ (ld - n) := by
  rw [show ld - (n - 1) = ld - n + 1 by omega, Nat.pow_succ, Nat.mul_comm]

section
variable [AllocModel]

/-- `from_elem`'s postcondition with its block ending below `2^64`. -/
def FEPostT (m m' : MachineData) : Prop :=
  FromElemB32.Post m m' ∧ (FromElemB32.nOf m ≠ 0 → (FromElemB32.blk m m').toNat + 32 * FromElemB32.nOf m < 2 ^ 64)

end

section
variable [XHost] [AllocModel]

/-- **A turn's `from_elem`.** -/
theorem tA {SX k : Nat} (hp : Placed code k) (hfe : Spec (Labels.label fbL) FromElemB32.Pre FEPostT)
    (hSX : 296 ≤ SX) (hS : stack + 304 ≤ SX) {m : MachineData} (hpre : Pre SX m) {n : Nat} {st : MachineState}
    (hM : M538 SX k m n st) (hn : n ≤ (argsOf m).ld) : Eventually stepX (F549 SX k m n) st := by
  have g := geo hpre (by omega)
  have hfx := hM.fx
  have hk := hfx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hM.rsp.trans (G_B0 m)
  have cn := cwN hpre
  have hld := cn.ld
  have hcb8 := cn.cb
  have hcl := cn.cl
  have hn1 := hM.n1
  have hlb := hM.lb
  have hcap := hM.cap
  have hcb := hM.cb
  have lnw := hlb.nw
  unfold NoWrap at lnw
  have hlo := blk_out hpre hlb (by omega)
  have hfo := fresh_apart hpre.oMap hpre.oNw hlb.fresh (by decide) (by omega)
  have hpw : 2 ^ ((argsOf m).ld - (n - 1)) = 2 * 2 ^ ((argsOf m).ld - n) := pow_pred hn1 hn
  have hhl : 2 ^ ((argsOf m).ld - n) ≤ 2 ^ (argsOf m).ld := Nat.pow_le_pow_right (by decide) (by omega)
  have hrw1 : 1 ≤ (argsOf m).rw * 2 ^ (argsOf m).ld → 2 ^ (argsOf m).ld ≤ (argsOf m).rw * 2 ^ (argsOf m).ld :=
    fun _ => Nat.le_mul_of_pos_left _ hpre.rw0
  have hh57 : 2 ^ ((argsOf m).ld - n) < 2 ^ 57 := by
    have := hrw1 (by have := Nat.two_pow_pos (argsOf m).ld; have := hpre.rw0; exact Nat.mul_pos this (by omega))
    omega
  have e1 : (fw m st.data.dmem 24 + BitVec.ofNat 64 (24 * (n - 1) + 16)).toNat =
      (fw m st.data.dmem 24).toNat + (24 * (n - 1) + 16) := toNat_add_ofNat _ _ (by omega)
  have map1 := frame_part hlb.map hlb.nw (Kept.refl _) (o := 24 * (n - 1) + 16) (n := 8) (by omega) (by omega)
  have oMap : Mapped st.data.dmem (outOf m) 64 := hpre.oMap.of_kept hk
  have oNw := hpre.oNw
  have oNw' := oNw
  unfold NoWrap at oNw'
  let E := Env.ofMachine st.data [(B0 m, 1168), (fw m st.data.dmem 24 + BitVec.ofNat 64 (24 * (n - 1) + 16), 8),
    (outOf m, 64)] (fun _ => 0) (Host.addrOf (k + 549)).toBitVec
  have hwf : E.WF := by
    env_with [⟨hBm, hBn⟩, map1, ⟨oMap, oNw⟩] [hBn', e1, lnw, hlo, hfo, oNw', hcap, hn1, hSX, g.hB, g.hW, g.sp, g.w0,
      g.oW]
  have hr12 : st.data.regs.get64 .r12 = B0 m + BitVec.ofNat 64 128 := by rw [hM.r12, G_off]
  have hr13 : st.data.regs.get64 .r13 = B0 m + BitVec.ofNat 64 352 := by rw [hM.r13, G_off]
  have hout : E.load 0 296 8 = outOf m := by
    rw [load_eq rfl hBm (by omega), show (296 : Nat) = 280 + 16 from rfl, ← fwB]; exact hfx.w280
  have hm : Match E Y538 st.data := by
    match_with using [Y538] [hr12, hr13, hrsp] [hz0]
    · show st.data.regs.get64 .rax = E.base 1 + BitVec.ofInt 64 8
      rw [hM.rax, Env.base_eq (r := 1) rfl, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
      congr 2 <;> omega
  have hl1 : E.load 1 0 8 = BitVec.ofNat 64 (2 * 2 ^ ((argsOf m).ld - n)) := by
    rw [load_eq (r := 1) rfl map1.1 (by omega), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← hpw]
    exact (hM.lv (n - 1) (by omega)).len
  ok_split y538_ok1 with b1 bp1 r141 r151 dx1 si1 di1 sp1 r121 r131 ret1 ww1 rg1
  wc_open hp y538 hwf hM.pc hm [] as st1 hm1 hc1 hpc1
  · -- the exit: refuted, the last level has two nodes or more
    exfalso
    have h : (SBool.cmp .ult .W64 (.load 1 0 8) (.lit 2)).eval E = true := hc1.1
    simp only [SBool.eval, Sym.eval, hl1, CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq] at h
    rw [tnl (by omega), tnl (by decide)] at h
    have := Nat.two_pow_pos ((argsOf m).ld - n)
    omega
  · -- the call
    have hLv := hM.lvAt
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl rfl
    have hcf1 := cf_walk0 hfx.cf hm1 hwf ww1 rfl rfl rfl
    have hlv1 := lim_live hpre (by omega) (lim := [(0, 8, 16), (0, 352, 384)]) rfl hf1
    have hX1 := fun q hq => lim_notLv hpre (by omega) hLv (lim := [(0, 8, 16), (0, 352, 384)]) rfl (q := q) hq
    have hL1 : LvAt SX m n st1.data := hLv.keep hpre (by omega) hcf1 hf1 hk1 (fun q _ => hlv1 q) hX1
      (rgOf hlv1 hk1)
    have fK1 := fwK hBn hf1 fun q hq => (hX1 q hq).2.fws
    obtain ⟨hBm1, -⟩ := frame_ok hpre (by omega) hcf1.kept
    have hs1 : rspOf st1.data = B0 m + BitVec.ofNat 64 8 := (reg_of hm1 sp1).trans (eval_ptr (sz := 1168) rfl 8)
    have e8 : (B0 m + BitVec.ofNat 64 8).toNat = (B0 m).toNat + 8 := frame_nat hBn (by decide)
    have hdi : FromElemB32.outOf st1.data = B0 m + BitVec.ofNat 64 128 :=
      (reg_of hm1 di1).trans (eval_ptr (sz := 1168) rfl 128)
    have hsi : FromElemB32.srcOf st1.data = B0 m + BitVec.ofNat 64 352 :=
      (reg_of hm1 si1).trans (eval_ptr (sz := 1168) rfl 352)
    have hdx : reg st1.data .rdx = BitVec.ofNat 64 (2 ^ ((argsOf m).ld - n)) := by
      rw [reg, reg_of hm1 dx1]
      show BinOp.apply .shr .W64 (E.load 1 0 8) (BitVec.ofNat 64 1) = _
      rw [hl1]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 1) = 1 from rfl]
      rw [show (BitVec.ofNat 64 (2 * 2 ^ ((argsOf m).ld - n))).ushiftRight 1 =
        BitVec.ofNat 64 (2 * 2 ^ ((argsOf m).ld - n)) >>> 1 from rfl, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, tnl (by omega), tnl (by omega)]
      omega
    have hnOf : FromElemB32.nOf st1.data = 2 ^ ((argsOf m).ld - n) := by
      unfold FromElemB32.nOf; rw [hdx, tnl (by omega)]
    have hwa : (WR 64 st1.data).toNat = (B0 m).toNat + 8 - (stack + 96) := by
      unfold WR; rw [hs1, toNat_below (by rw [e8]; omega_only [g.hB, g.sp, hS]), e8]
    obtain ⟨wM, wN⟩ := part_ok hpre.wMap hpre.wNw hcf1.kept (b := WR 64 st1.data) (n := stack + 40 + 64)
      (by omega_only [hwa, g.hB, g.hW, g.sp, hS]) (by omega_only [hwa, g.hB, g.hW, g.sp, hS])
    have f128 := frame_part hBm1 hBn (Kept.refl _) (o := 128) (n := 24) (by omega) (by omega)
    have f352 := frame_part hBm1 hBn (Kept.refl _) (o := 352) (n := 32) (by omega) (by omega)
    have e128 : (B0 m + BitVec.ofNat 64 128).toNat = (B0 m).toNat + 128 := frame_nat hBn (by decide)
    have e352 : (B0 m + BitVec.ofNat 64 352).toNat = (B0 m).toNat + 352 := frame_nat hBn (by decide)
    have hP : FromElemB32.Pre st1.data := by
      refine ⟨⟨by rw [hs1, e8]; omega_only [g.hB, g.sp, hS], wM, wN, ?_, hcf1.df.trans hpre.df⟩, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_⟩
      · unfold Apart; rw [hwa]; omega_only [g.wG, g.hW, g.hB, g.sp, g.w0, hS]
      · rw [hnOf]; omega
      · rw [hdi]; exact f128.1
      · rw [hdi]; exact f128.2
      · rw [hdi]; unfold Apart; rw [hwa, e128]; omega_only [g.hB, g.sp, hS]
      · rw [hdi]; unfold Apart; rw [e128]; omega_only [g.wG, g.hW, g.hB, g.sp, g.w0, hS]
      · rw [hsi]; exact f352.1
      · rw [hsi]; exact f352.2
      · rw [hsi]; unfold Apart; rw [hwa, e352]; omega_only [g.hB, g.sp, hS]
      · rw [hsi]; unfold Apart; rw [e352]; omega_only [g.wG, g.hW, g.hB, g.sp, g.w0, hS]
      · rw [hdi, hsi]; unfold Apart; rw [e128, e352]; omega
    -- what the call writes
    let X : BitVec 64 → Prop := fun q => InRange (B0 m + BitVec.ofNat 64 128) 24 q ∨
      st1.data.dmem.get? q = none ∨ InRange base size q ∨ InRange (WR 64 st1.data) (stack + 96) q
    have hQ : ∀ d', FEPostT st1.data d' → SameOutside st1.data.dmem d'.dmem X ∧ Saved st1.data d' := by
      intro d' hq
      obtain ⟨⟨-, -, -, hnz, hfr, hsv⟩, -⟩ := hq
      obtain ⟨-, hF, -, -⟩ := hnz (by rw [hnOf]; exact Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))
      refine ⟨hfr.mono fun q hq => ?_, hsv⟩
      rcases hq with hq | hq | hq | hq
      · rw [hdi] at hq; exact .inl hq
      · right; left
        have hn0 := hF.1
        unfold NoWrap at hn0
        rw [inRange_iff hn0] at hq
        have e : FromElemB32.blk st1.data d' + BitVec.ofNat 64 (q.toNat - (FromElemB32.blk st1.data d').toNat) = q := by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_add_ofNat _ _ (by omega)]
          omega
        rw [← e]
        exact hF.2.1 _ (by omega)
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr hq))
    have hXw : ∀ q, X q → Xf SX m q ∧ NotLv SX m n st1.data.dmem q := by
      intro q hq
      rcases hq with hq | hq | hq | hq
      · rw [inRange_iff f128.2, e128] at hq
        refine notLv_win hpre (by omega) hL1 (by omega_only [hq, g.hB, g.hW, g.sp, hSX]) (by omega) fun o ho hx => ?_
        simp only [lvW, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · exact notLv_fresh hpre (by omega) hL1 hq
      · exact notLv_base hpre (by omega) hL1 hq
      · rw [inRange_iff (by omega_only [hwa, g.hB, g.sp, hS, g.w0, g.hW]), hwa] at hq
        refine notLv_win hpre (by omega) hL1 (by omega_only [hq, g.hB, g.hW, g.sp, hS])
          (by omega_only [hq, g.hB, g.sp, hS]) fun o ho hx => ?_
        simp only [lvW, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega_only [hq, hx, g.hB, g.sp, hS]
    refine CallFrame.step hcf1 hpc1 hfe hP (X := X) hQ (fun w hw j hj hx => ?_)
      fun st' hpc' hsp' hq hcf' hcs => .done _ ?_
    · have ho : 1080 ≤ w.1 ∧ w.1 ≤ 1128 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have ea := frame_word_nat hBn (o := w.1) (by omega) hj
      rcases hx with hx | hx | hx | hx
      · rw [inRange_iff f128.2, e128, ea] at hx; omega
      · have := hBm1 (16 + w.1 + j) (by omega)
        rw [G_off, ← add_ofNat_add, show w.1 + 16 + j = 16 + w.1 + j by omega] at hx
        rw [hx] at this
        exact absurd this (by decide)
      · rw [inRange_iff g.b0, ea] at hx; omega_only [hx, ho, hj, g.hB, g.hW, g.sp, g.w0, g.wG, hSX]
      · rw [inRange_iff (by omega_only [hwa, g.hB, g.sp, hS, g.w0, g.hW]), hwa, ea] at hx
        omega_only [hx, ho, hj, g.hB, g.sp, hS]
    obtain ⟨hf', hsv⟩ := hQ _ hq
    obtain ⟨⟨hw0, hw16, -, hnz, -, -⟩, htop⟩ := hq
    have htop' := htop (by rw [hnOf]; exact Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))
    obtain ⟨hne, hF, -, hadd⟩ := hnz (by rw [hnOf]; exact Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))
    rw [hnOf] at hF hadd
    have hpos : 0 < 32 * 2 ^ ((argsOf m).ld - n) := by have := Nat.two_pow_pos ((argsOf m).ld - n); omega
    have hlv' : ∀ q, (st1.data.dmem.get? q).isSome → live st'.data.dmem q = live st1.data.dmem q :=
      fun q hq => hadd.2 q fun e => by
        rw [e, ← BitVec.add_zero (FromElemB32.blk st1.data st'.data), hF.2.1 0 hpos] at hq
        exact absurd hq (by decide)
    have hL2 : LvAt SX m n st'.data := hL1.keep hpre (by omega) hcf' hf' hsv.2.1 hlv' hXw
      fun r => Reg0Alloc.regInv_adds r hsv.2.1 (by omega) hF hadd
    have fK2 := fwK hBn hf' fun q hq => (hXw q hq).2.fws
    have hfw : ∀ o ∈ lvW, fw m st'.data.dmem o = fw m st.data.dmem o := fun o ho => (fK2 o ho).trans (fK1 o ho)
    have hblk : FromElemB32.blk st1.data st'.data = fw m st'.data.dmem 120 := by
      unfold FromElemB32.blk; rw [hdi, BitVec.add_assoc, ← BitVec.ofNat_add, ← G_off]; rfl
    rw [hnOf] at htop'
    rw [hblk] at hne hF hadd htop'
    have hfr : ∀ i < 32 * 2 ^ ((argsOf m).ld - n), m.dmem.get? (fw m st'.data.dmem 120 + BitVec.ofNat 64 i) = none :=
      fun i hi => by
        cases e : m.dmem.get? (fw m st'.data.dmem 120 + BitVec.ofNat 64 i) with
        | none => rfl
        | some v =>
          have := hcf1.kept _ (by rw [e]; rfl)
          rw [hF.2.1 i hi] at this
          exact absurd this (by decide)
    have hPK := lvPK hL1 hf' fun q hq => (hXw q hq).2
    have h24 : fw m st'.data.dmem 24 = fw m st1.data.dmem 24 := fK2 24 (by simp [lvW])
    have h16 : fw m st'.data.dmem 16 = fw m st1.data.dmem 16 := fK2 16 (by simp [lvW])
    have h40 : fw m st'.data.dmem 40 = fw m st1.data.dmem 40 := fK2 40 (by simp [lvW])
    refine ⟨hpc', ⟨hL2, hn, ?_, ?_, ⟨hne, hF.1, hF.2.2.1, hF.2.2.2, hfr, hadd.1⟩, ?_, fun t ht => ?_, ?_, htop'⟩, ?_⟩
    · show word st'.data.dmem (G m + BitVec.ofNat 64 112) = _
      rw [show G m + BitVec.ofNat 64 112 = FromElemB32.outOf st1.data by rw [hdi, G_off], hw0, hdx]
    · show word st'.data.dmem (G m + BitVec.ofNat 64 128) = _
      rw [show G m + BitVec.ofNat 64 128 = FromElemB32.outOf st1.data + BitVec.ofNat 64 16 by
        rw [hdi, G_off, BitVec.add_assoc, ← BitVec.ofNat_add], hw16, hdx]
    · rw [h24, h16]
      exact Or.symm (fresh_apart hL1.lb.map hL1.lb.nw hF.2.1 (by have := hL1.cap; have := hL1.n1; omega) hpos)
    · rw [h24, hPK t ht]
      have hb := (hL1.lv t ht).blk
      exact Or.symm (fresh_apart hb.map hb.nw hF.2.1 (by have := Nat.two_pow_pos ((argsOf m).ld - t); omega) hpos)
    · rw [h40]
      exact Or.symm (fresh_apart hL1.cB.map hL1.cB.nw hF.2.1 (by have := cn.c0; unfold Args.cwCap; omega) hpos)
    · have hkr : ∀ r, r ∈ [Reg64.rbx, .rbp, .r14, .r15] → st1.data.regs.get64 r = st.data.regs.get64 r :=
        fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact reg_of hm1 b1
          · exact reg_of hm1 bp1
          · exact reg_of hm1 r141
          · exact reg_of hm1 r151
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsp', hs1, G_B0, BitVec.add_assoc]; rfl
      · rw [hcs .rbx rfl, hkr .rbx (by simp), hM.rbx, hfw 24 (by simp [lvW])]
      · rw [hcs .r14 rfl, hkr .r14 (by simp), hM.r14]
      · rw [hcs .rbp rfl, hkr .rbp (by simp), hM.rbp]
      · rw [hcs .r12 rfl, reg_of hm1 r121]; exact (eval_ptr (sz := 1168) rfl 128).trans (G_off m 112).symm
      · rw [hcs .r13 rfl, reg_of hm1 r131]; exact (eval_ptr (sz := 1168) rfl 352).trans (G_off m 336).symm
      · rw [hcs .r15 rfl, hkr .r15 (by simp), hM.r15, hfw 24 (by simp [lvW])]

end

end

end X86.Pilot.WhirCommit
