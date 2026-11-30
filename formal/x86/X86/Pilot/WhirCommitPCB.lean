module

public import X86.Pilot.WhirCommitPCA
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: into the inner loop

`pcEnter`: back from `F64::inv` (`B125 i`), `v125`: after the last step (`i + 1 = dim`) straight to
`.LWhir_commit_words_12` (`A187 i`, nothing to do), else the bounds check `rows.len() - at > dim - 2 - i` (which
`rowAt_succ` and `rowAt_mono` give) and the inner loop's head with no turn done (`I138 i 0`, the inverse in XMM0).
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPCWalks

@[expose] public section

theorem ultN_eval [Labels] (E : Env) {a b : Sym} {x y : Nat} (ha : a.eval E = BitVec.ofNat 64 x)
    (hb : b.eval E = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (SBool.cmp .ult .W64 a b).eval E = decide (x < y) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, ha, hb, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy]

theorem eqN_eval [Labels] (E : Env) {a b : Sym} {x y : Nat} (ha : a.eval E = BitVec.ofNat 64 x)
    (hb : b.eval E = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (SBool.cmp .eq .W64 a b).eval E = decide (x = y) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, ha, hb]
  by_cases h : x = y
  · subst h; simp
  · have hne : BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y := fun he => by
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
      exact h this
    simp [hne, h]

theorem ofNat_subN {x y : Nat} (h : y ≤ x) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem sSt_succ_of {dim i j : Nat} (h : ¬(i < j ∧ j < dim)) : sSt dim (i + 1) j = sSt dim i j := by
  simp only [sSt, h, ite_false]

section
variable [XHost] [AllocModel]

/-- **Into the inner loop**, or past the last step. -/
theorem pcEnter {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) {m : MachineData} (hpre : Pre SX m) {i : Nat}
    {st : MachineState} (hB : B125 SX k m i st) :
    Eventually stepX (fun st' => A187 SX k m i st' ∨ I138 SX k m i 0 st') st := by
  have g := geo hpre (by omega)
  have hk := hB.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hB.rsp.trans (G_B0 m)
  have hld := (ld_le hpre).1
  have hlt := hB.lt
  have hnr := nRows_lt (ld := (argsOf m).ld) (by omega)
  have hra := rowAt_mono (dim := (argsOf m).ld) (i := i + 1) (by omega)
  have hrs := rowAt_succ (dim := (argsOf m).ld) (i := i) hlt
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E S125 st.data := by match_with using [S125] [hrsp] [hz0]
  have hL : ∀ o, o + 8 ≤ 1168 → (Sym.load 0 o 8).eval E = word st.data.dmem (B0 m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl hBm ho
  have hL24 : (Sym.load 0 24 8).eval E = BitVec.ofNat 64 (argsOf m).ld := by
    rw [hL 24 (by omega), show (24 : Nat) = 8 + 16 from rfl, ← G_off,
      hB.fx.ew (8, _) (by unfold etbl; exact .head _)]
    apply BitVec.eq_of_toNat_eq
    simp only [argsOf, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm
  have hL120 : (Sym.load 0 120 8).eval E = BitVec.ofNat 64 (nRows (argsOf m).ld) := by
    rw [hL 120 (by omega), show (120 : Nat) = 104 + 16 from rfl, ← fwB]; exact hB.rn
  have hcL := ultN_eval E (a := .reg .r13) (b := .load 0 24 8) hB.r13 hL24 (by omega) (by omega)
  ok_split v125_ok with k0 rsp0 r100 mem0 k2 rax2 rcx2 rsp2 r102 mem2 vr2
  wc_open hp v125 hwf hB.pc hm [] as st1 hm1 hc1 hpc1
  · -- past the last step
    have h1 : (SBool.not (.cmp .ult .W64 (.reg .r13) (.load 0 24 8))).eval E = true := hc1.1
    rw [SBool.eval, hcL] at h1
    have h1' : i + 1 = (argsOf m).ld := by simp at h1; omega
    have ww0 : writesWithin v125.S0 [] = true := by unfold writesWithin; rw [mem0]; rfl
    obtain ⟨hfx1, hf1⟩ := Fx.walk hpre (by omega) hB.fx hm1 hwf ww0 rfl rfl rfl rfl rfl
    obtain ⟨hn1, hrw1, -⟩ := frameKeep hpre (by omega) hB.nf hf1 (hm1.kept hwf) rfl
    have kw : ∀ o, o + 8 ≤ 1152 → fw m st1.data.dmem o = fw m st.data.dmem o := fun o ho => fw_lim hBn hf1 ho rfl
    have hkp : ∀ r, r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r11, .r12, .r13, .r14, .r15] →
        st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k0 hr
    refine .done _ (.inl ⟨hpc1, hfx1, hn1, hlt, ?_, ?_, ?_, fun j hj => ?_, fun i' hi' => ?_,
      (hkp .r13 (by simp)).trans hB.r13, (hkp .r12 (by simp)).trans hB.r12, (hkp .rbp (by simp)).trans hB.rbp,
      (hkp .r14 (by simp)).trans hB.r14, ?_, (reg_of hm1 r100).trans hL24⟩)
    · exact (reg_of hm1 rsp0).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)
    · rw [kw 40 (by omega), kw 24 (by omega)]; exact hB.rp
    · rw [kw 104 (by omega)]; exact hB.rn
    · rw [kw _ (by omega), sSt_succ_of (by omega)]; exact hB.s j hj
    · rcases Nat.lt_or_ge i' i with h | h
      · exact hrw1 i' (by omega) (hB.rows i' h)
      · intro j h2 h3; omega
    · rw [hkp .r15 (by simp), hB.r15, hrs]
      congr 2
      omega
  · -- the bounds check fails: refuted
    exfalso
    have h2 : (SBool.not (.cmp .ult .W64 (.reg .r13) (.load 0 24 8))).eval E = false := hc1.2.1
    rw [SBool.eval, hcL] at h2
    have h2' : i + 1 < (argsOf m).ld := by simpa using h2
    have hri : rowAt (argsOf m).ld i < 2 ^ 64 := by omega
    have hnr2 : nRows (argsOf m).ld < 2 ^ 64 := by omega
    have hX : (Sym.ite (.not (.cmp .ult .W64 (.load 0 120 8) (.reg .r15)))
        (.bin .sub .W64 (.load 0 120 8) (.reg .r15)) (.lit 0)).eval E =
        BitVec.ofNat 64 (nRows (argsOf m).ld - rowAt (argsOf m).ld i) := by
      rw [Sym.eval, SBool.eval, ultN_eval E hL120 (show (Sym.reg .r15).eval E = _ from hB.r15) hnr2 hri]
      simp only [show ¬(nRows (argsOf m).ld < rowAt (argsOf m).ld i) by omega, decide_false, Bool.not_false,
        ite_true]
      show BinOp.apply .sub .W64 ((Sym.load 0 120 8).eval E) ((Sym.reg .r15).eval E) = _
      rw [hL120, show (Sym.reg .r15).eval E = _ from hB.r15]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact ofNat_subN (by omega) hnr2
    have hbp : (Sym.reg .rbp).eval E = BitVec.ofNat 64 ((argsOf m).ld - (2 + i)) :=
      hB.rbp.trans (ofNat_subN (by omega) (by omega))
    have h1 : (SBool.or (.cmp .ult .W64 (.ite (.not (.cmp .ult .W64 (.load 0 120 8) (.reg .r15)))
        (.bin .sub .W64 (.load 0 120 8) (.reg .r15)) (.lit 0)) (.reg .rbp)) (.cmp .eq .W64
        (.ite (.not (.cmp .ult .W64 (.load 0 120 8) (.reg .r15))) (.bin .sub .W64 (.load 0 120 8) (.reg .r15))
        (.lit 0)) (.reg .rbp))).eval E = true := hc1.1
    rw [SBool.eval, ultN_eval E hX hbp (by omega) (by omega), eqN_eval E hX hbp (by omega) (by omega)] at h1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    omega
  · -- the inner loop's head
    have h2 : (SBool.not (.cmp .ult .W64 (.reg .r13) (.load 0 24 8))).eval E = false := hc1.2.1
    rw [SBool.eval, hcL] at h2
    have h2' : i + 1 < (argsOf m).ld := by simpa using h2
    have ww2 : writesWithin v125.S2 [] = true := by unfold writesWithin; rw [mem2]; rfl
    obtain ⟨hfx1, hf1⟩ := Fx.walk hpre (by omega) hB.fx hm1 hwf ww2 rfl rfl rfl rfl rfl
    obtain ⟨hn1, hrw1, -⟩ := frameKeep hpre (by omega) hB.nf hf1 (hm1.kept hwf) rfl
    have kw : ∀ o, o + 8 ≤ 1152 → fw m st1.data.dmem o = fw m st.data.dmem o := fun o ho => fw_lim hBn hf1 ho rfl
    have hkp : ∀ r, r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15] →
        st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k2 hr
    refine .done _ (.inr ⟨hpc1, hfx1, hn1, by omega, ?_, ?_, ?_, fun j hj => ?_,
      fun i' hi' => hrw1 i' (by omega) (hB.rows i' hi'), fun t' ht' => absurd ht' (by omega),
      (reg_of hm1 rax2).trans rfl, (hkp .rbx (by simp)).trans hB.rbx, ?_, ?_,
      (hkp .r13 (by simp)).trans hB.r13, (hkp .r12 (by simp)).trans hB.r12, (hkp .rbp (by simp)).trans hB.rbp,
      (hkp .r14 (by simp)).trans hB.r14, (hkp .r15 (by simp)).trans hB.r15, (reg_of hm1 r102).trans hL24⟩)
    · exact (reg_of hm1 rsp2).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)
    · rw [kw 40 (by omega), kw 24 (by omega)]; exact hB.rp
    · rw [kw 104 (by omega)]; exact hB.rn
    · rw [kw _ (by omega)]
      by_cases hj' : j < i + 1 + 0
      · simp only [hj', ↓reduceIte]; rw [sSt_succ_of (by omega)]; exact hB.s j hj
      · simp only [hj', ↓reduceIte]; exact hB.s j hj
    · rw [reg_of hm1 rcx2, kw 24 (by omega), ← hB.rp]
      show BinOp.apply .add .W64 ((Sym.load 0 56 8).eval E)
        (BinOp.apply .mul .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 8)) = _
      rw [hL 56 (by omega), show (56 : Nat) = 40 + 16 from rfl, ← fwB, hB.r15]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_mul, Nat.mul_comm (rowAt _ _) 8]
    · rw [hm1.vregs .mm0 _ vr2]
      show _ = x0 _
      rw [← hB.rax]
      rfl

end

end

end X86.Pilot.WhirCommit
