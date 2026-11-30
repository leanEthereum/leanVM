module

public import X86.Pilot.WhirCommitPCFrame
public import X86.Pilot.WhirCommitA0
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: the end of a step of `standard`'s outer loop

`pcClose`: from `.LWhir_commit_words_12` (`A187 i`), `v187` counts the step: the next head (`T120 (i + 1)`), or after
the last step `encode`'s division (`D206`, the transform moved to `G + 112`, `n_lanes`, `lane_major`, the
message's length and `n_lanes` in RAX, RSI).
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPCWalks

@[expose] public section


/-- A frame word kept by a walk writing only region-0 ranges off it. -/
theorem fw_lim {m : MachineData} {d d' : DataMem} (hBn : NoWrap (B0 m) 1168) {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d'
      (fun q => ∃ p ∈ lim, (B0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + p.2.2))
    {o : Nat} (ho : o + 8 ≤ 1152)
    (hav : lim.all (fun p => decide (p.2.2 ≤ o + 16) || decide (o + 24 ≤ p.2.1)) = true) :
    fw m d' o = fw m d o :=
  fw_keep hf fun j hj ⟨p, hp, h1, h2⟩ => by
    rw [frame_word_nat hBn ho hj] at h1 h2
    have := List.all_eq_true.mp hav p hp
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    omega

theorem sub1_eval [Labels] (E : Env) (r : Reg64) :
    (Sym.bin .sub .W64 (.reg r) (.lit 1)).eval E = E.regs r - BitVec.ofNat 64 1 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem add8_eval [Labels] (E : Env) (r : Reg64) :
    (Sym.bin .add .W64 (.lit 8) (.reg r)).eval E = BitVec.ofNat 64 8 + E.regs r := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem sub_sub1 (a : BitVec 64) (n : Nat) :
    a - BitVec.ofNat 64 n - BitVec.ofNat 64 1 = a - BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := a.isLt
  omega

theorem ofNat_sub1 {n : Nat} (h1 : 1 ≤ n) (_h : n < 2 ^ 64) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 1 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem byte_trunc (y : BitVec 64) : byteOf (UnOp.apply .trunc .W8 y) 0 = byteOf y 0 := by
  simp only [UnOp.apply, ext, low, byteOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat', BitVec.toNat_setWidth, Width.bits]
  omega

/-- The byte `lane_major`'s copy takes. -/
theorem byte_lm [Labels] (E : Env) (x : BitVec 64) :
    byteOf (UnOp.apply .trunc .W8 (BinOp.apply .merge .W8 x (UnOp.apply .trunc .W8 ((Sym.load 0 1160 1).eval E)))) 0
      = (E.mem0.get? (E.base 0 + BitVec.ofNat 64 1160)).getD 0 := by
  have e1 := byte_trunc
  rw [e1, BinOp.apply, byteOf_merge_lo _ _ _ (by decide), e1]
  have hl : E.load 0 1160 1 = BitVec.ofNat 64 ((E.mem0.get? (E.base 0 + BitVec.ofNat 64 1160)).getD 0).toNat := by
    show BitVec.ofInt 64 (Int.ofBytes [(E.mem0.get? (E.base 0 + BitVec.ofNat 64 (1160 + 0))).getD 0]) = _
    rw [ofBytes_natCast, BitVec.ofInt_natCast, Nat.add_zero]
    show BitVec.ofNat 64 (Nat.ofBytes [] * 256 + _) = _
    rw [show Nat.ofBytes [] = 0 from rfl, Nat.zero_mul, Nat.zero_add]
  show byteOf (E.load 0 1160 1) 0 = _
  rw [hl]
  apply UInt8.toNat_inj.mp
  simp only [byteOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one, UInt8.toNat_ofNat', BitVec.toNat_ofNat]
  have := ((E.mem0.get? (E.base 0 + BitVec.ofNat 64 1160)).getD 0).toNat_lt
  omega

section
variable [XHost] [AllocModel]

omit [XHost] [AllocModel] in
theorem fwB (m : MachineData) (d : DataMem) (o : Nat) : fw m d o = word d (B0 m + BitVec.ofNat 64 (o + 16)) := by
  unfold fw; rw [G_off]

/-- `lane_major`'s byte above the return address: data memory, as at the entry. -/
theorem lmByte {SX : Nat} {m : MachineData} (hpre : Pre SX m) (hSX : 296 ≤ SX) {d : DataMem}
    (hfr : SameOutside m.dmem d (Xf SX m)) :
    B0 m + BitVec.ofNat 64 1160 = rspOf m + BitVec.ofNat 64 16 ∧
      d.get? (rspOf m + BitVec.ofNat 64 16) = m.dmem.get? (rspOf m + BitVec.ofNat 64 16) ∧
      (m.dmem.get? (rspOf m + BitVec.ofNat 64 16)).isSome := by
  have g := geo hpre (by omega)
  have e1 : B0 m + BitVec.ofNat 64 1160 = rspOf m + BitVec.ofNat 64 16 := by unfold B0; bv_omega
  have hq : (rspOf m + BitVec.ofNat 64 16).toNat = (rspOf m).toNat + 16 :=
    toNat_add_ofNat _ _ (by omega_only [g.w0, g.hW, g.sp])
  have e2 : W SX m + BitVec.ofNat 64 (SX + 1144) = rspOf m + BitVec.ofNat 64 16 := by
    apply BitVec.eq_of_toNat_eq
    rw [hq, toNat_add_ofNat _ _ (by omega_only [g.w0, g.hW, g.sp]), g.hW]
    omega_only [g.sp]
  have hs : (m.dmem.get? (rspOf m + BitVec.ofNat 64 16)).isSome := by
    rw [← e2]; exact hpre.wMap _ (by omega)
  refine ⟨e1, hfr _ fun hx => ?_, hs⟩
  rcases hx with hx | hx | hx
  · rw [inW hpre (by omega), hq] at hx
    omega_only [hx, g.hW, g.sp]
  · rw [inRange_iff g.b0, hq] at hx
    omega_only [hx, g.wG, g.hW, g.sp, g.w0]
  · rw [hx] at hs; exact absurd hs (by decide)

/-- **The end of a step**: the next head, or after the last step the division. -/
theorem pcClose {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) {m : MachineData} (hpre : Pre SX m) {i : Nat}
    {st : MachineState} (hA : A187 SX k m i st) :
    Eventually stepX (fun st' => T120 SX k m (i + 1) st' ∨ D206 SX k m st') st := by
  have g := geo hpre (by omega)
  have hk := hA.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hA.rsp.trans (G_B0 m)
  have hld := (ld_le hpre).1
  have hlt := hA.lt
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E S187 st.data := by match_with using [S187] [hrsp] [hz0]
  have heq := regEq_eval E (a := .r13) (b := .r10) hA.r13 hA.r10 (by omega) (by omega)
  ok_split v187_ok with k0 rbp0 r120 r140 rsp0 mem0 rg0 rax1 rdx1 rsi1 rdi1 r81 rsp1 w216 w152 w136 w128 w144 w23
    ww1 rg1
  wc_open hp v187 hwf hA.pc hm [] as st1 hm1 hc1 hpc1
  · -- the next head
    have h1 : (SBool.not (.cmp .eq .W64 (.reg .r13) (.reg .r10))).eval E = true := hc1.1
    rw [SBool.eval, heq] at h1
    have h1' : ¬(i + 1 = (argsOf m).ld) := by simpa using h1
    have ww0 : writesWithin v187.S0 [] = true := by unfold writesWithin; rw [mem0]; rfl
    obtain ⟨hfx1, hf1⟩ := Fx.walk hpre (by omega) hA.fx hm1 hwf ww0 rfl rfl rfl rfl rfl
    obtain ⟨hn1, hrw1, -⟩ := frameKeep hpre (by omega) hA.nf hf1 (hm1.kept hwf) rfl
    have kw : ∀ o, o + 8 ≤ 1152 → fw m st1.data.dmem o = fw m st.data.dmem o := fun o ho => fw_lim hBn hf1 ho rfl
    have hkp : ∀ r, r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r15] →
        st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k0 hr
    refine .done _ (.inl ⟨hpc1, hfx1, hn1, by omega, ?_, ?_, ?_, fun j hj => ?_,
      fun i' hi' => hrw1 i' (by omega) (hA.rows i' (by omega)), (hkp .r13 (by simp)).trans hA.r13, ?_, ?_, ?_,
      (hkp .r15 (by simp)).trans hA.r15⟩)
    · exact (reg_of hm1 rsp0).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)
    · rw [kw 40 (by omega), kw 24 (by omega)]; exact hA.rp
    · rw [kw 104 (by omega)]; exact hA.rn
    · rw [kw _ (by omega)]; exact hA.s j hj
    · rw [reg_of hm1 r120, add8_eval]
      show BitVec.ofNat 64 8 + st.data.regs.get64 .r12 = _
      rw [hA.r12, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 344 + 8 * i + 8 = 344 + 8 * (i + 1) by omega]
    · rw [reg_of hm1 rbp0, sub1_eval]
      show st.data.regs.get64 .rbp - _ = _
      rw [hA.rbp, sub_sub1]
      rfl
    · rw [reg_of hm1 r140, sub1_eval]
      show st.data.regs.get64 .r14 - _ = _
      rw [hA.r14, ofNat_sub1 (by omega) (by omega)]
      congr 1
  · -- the division
    have h1 : (SBool.not (.cmp .eq .W64 (.reg .r13) (.reg .r10))).eval E = false := hc1.1
    rw [SBool.eval, heq] at h1
    have h1' : i + 1 = (argsOf m).ld := by simpa using h1
    obtain ⟨hfx1, hf1⟩ := Fx.walk hpre (by omega) hA.fx hm1 hwf ww1 rfl rfl rfl rfl rfl
    obtain ⟨hn1, hrw1, -⟩ := frameKeep hpre (by omega) hA.nf hf1 (hm1.kept hwf) rfl
    have hW : ∀ o, o + 8 ≤ 1168 → word st1.data.dmem (B0 m + BitVec.ofNat 64 o) =
        (loadSym v187.S1.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1168) (by rw [rg1]; rfl) rfl ho
    have hL : ∀ o, o + 8 ≤ 1168 → (Sym.load 0 o 8).eval E = word st.data.dmem (B0 m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq rfl hBm ho
    have e72 : word st.data.dmem (B0 m + BitVec.ofNat 64 88) = reg m .rdx := by
      rw [show (88 : Nat) = 72 + 16 from rfl, ← G_off]
      exact hA.fx.ew (72, _) (by unfold etbl; exact .tail _ (.tail _ (.head _)))
    have e192 : word st.data.dmem (B0 m + BitVec.ofNat 64 208) = reg m .rcx := by
      rw [show (208 : Nat) = 192 + 16 from rfl, ← G_off]
      exact hA.fx.ew (192, _) (by unfold etbl; exact .tail _ (.tail _ (.tail _ (.head _))))
    have kw : ∀ o, 8 ≤ o → o + 24 ≤ 128 → fw m st1.data.dmem o = fw m st.data.dmem o := fun o h1 h2 =>
      fw_lim hBn hf1 (by omega) (by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        Bool.or_eq_true, decide_eq_true_eq]; omega)
    obtain ⟨eq1, eq2, eq3⟩ := lmByte hpre hSX hA.fx.fr
    have hb := hm1.bytesAt_write (r := 0) (o := 23) (n := 1) (b := B0 m) (sz := 1168) rfl (by omega) (v := bS)
      fun i hi => by rw [show i = 0 by omega]; exact v187_b23
    have hbv : byteOf (bS.eval E) 0 = (m.dmem.get? (rspOf m + BitVec.ofNat 64 16)).getD 0 := by
      show byteOf (UnOp.apply .trunc .W8 (BinOp.apply .merge .W8 (E.regs .rdi)
        (UnOp.apply .trunc .W8 ((Sym.load 0 1160 1).eval E)))) 0 = _
      rw [byte_lm, Env.base_eq rfl]
      show (st.data.dmem.get? _).getD 0 = _
      rw [eq1, eq2]
    refine .done _ (.inr ⟨hpc1, hfx1, hn1, ?_, fun i' hi' => hrw1 i' hi' (hA.rows i' (by omega)),
      ⟨?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · exact (reg_of hm1 rsp1).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)
    · rw [kw 16 (by omega) (by omega), fwB, fwB]
      show word st1.data.dmem (B0 m + BitVec.ofNat 64 128) = word st.data.dmem (B0 m + BitVec.ofNat 64 32)
      rw [hW 128 (by omega), w128]; exact hL 32 (by omega)
    · rw [kw 24 (by omega) (by omega), fwB, fwB]
      show word st1.data.dmem (B0 m + BitVec.ofNat 64 136) = word st.data.dmem (B0 m + BitVec.ofNat 64 40)
      rw [hW 136 (by omega), w136]; exact hL 40 (by omega)
    · rw [kw 32 (by omega) (by omega), fwB, fwB]
      show word st1.data.dmem (B0 m + BitVec.ofNat 64 144) = word st.data.dmem (B0 m + BitVec.ofNat 64 48)
      rw [hW 144 (by omega), w144]; exact hL 48 (by omega)
    · rw [fwB]
      show word st1.data.dmem (B0 m + BitVec.ofNat 64 152) = _
      rw [hW 152 (by omega), w152]; exact hA.r10
    · rw [fwB]
      show word st1.data.dmem (B0 m + BitVec.ofNat 64 216) = _
      rw [hW 216 (by omega), w216, hL 208 (by omega)]; exact e192
    · rw [G_off]
      show st1.data.dmem.get? (B0 m + BitVec.ofNat 64 23) = _
      have h0 := hb 0 (by simp)
      rw [BitVec.add_zero] at h0
      rw [h0]
      simp only [List.getElem_map, List.getElem_range]
      rw [hbv]
      revert eq3
      cases m.dmem.get? (rspOf m + BitVec.ofNat 64 16) <;> simp
    · exact (reg_of hm1 rax1).trans ((hL 88 (by omega)).trans e72)
    · exact (reg_of hm1 rdx1).trans rfl
    · exact (reg_of hm1 rsi1).trans ((hL 208 (by omega)).trans e192)
    · exact (reg_of hm1 r81).trans ((hL 88 (by omega)).trans e72)
    · rw [reg_of hm1 rdi1, ← byte_trunc]
      exact hbv

end

end

end X86.Pilot.WhirCommit
