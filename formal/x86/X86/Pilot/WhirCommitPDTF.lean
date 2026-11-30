module

public import X86.Pilot.WhirCommitPDTKit6
public import X86.Pilot.WhirCommitPDTB2
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `commit_words`: a run's entry

`tF`: from `N678 b sb u`, `z678` (`u` stored at `G + 104`; no slab refuted), to slab 0 (`P686 b sb u 0`).
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDTWalks

@[expose] public section

/-- `(n << 4) | 8`: the runs' slot `n`'s length's offset. -/
theorem shl4_or8 {n : Nat} (hn : 16 * n + 8 < 2 ^ 64) :
    BinOp.apply .or .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 8) =
      BitVec.ofNat 64 (16 * n + 8) := by
  rw [shl_eval _ _ (by decide) (by rw [tnl (by decide)]; omega), tnl (by decide)]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_or, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show n * 2 ^ 4 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 8 < 2 ^ 64 by decide),
    Nat.mod_eq_of_lt hn, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by decide), Nat.shiftLeft_eq]
  omega

section
variable [XHost] [AllocModel]

/-- **A run's entry**: `z678`. -/
theorem tF {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) {m : MachineData} (hpre : Pre SX m)
    {p q : BitVec 64} {b : Nat} {sb : BitVec 64} {u : Nat} {st : MachineState} (hN : N678 SX k m p q b sb u st) :
    Eventually stepX (P686 SX k m p q b sb u 0) st := by
  have g := geo hpre (by omega)
  have hn := hN.ln
  have hl := hn.lb
  have hb := hl.tb
  have hk := hb.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hl.rsp.trans (G_B0 m)
  have tn := tnum hpre hb.sl
  obtain ⟨hsl57, hbl57, hcw57⟩ := slab_lt hpre hb.sl
  have hg7 := tn.g7
  have hpg : 2 ^ (argsOf m).tg ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hg7
  have hlen := tn.lenB hl.lt hN.lt (Nat.zero_le _)
  have hrcl := tn.rcl
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E U0 st.data := by match_with using [U0] [hrsp] [hz0]
  have rcxE : E.regs .rcx = BitVec.ofNat 64 (2 ^ (argsOf m).tg) := hN.rcx
  ok_split z678_ok with cs0 k0 rsp0 m0 ww0 rg0 k1 rsp1 r121 r131 m1 ww1 rg1
  wc_open hp z678 hwf hN.pc hm [] as st1 hm1 hc1 hpc1
  · -- no slab: refuted
    exfalso
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx)) (.lit 0)).eval E = true := hc1.1
    simp only [SBool.eval, Sym.eval, rcxE] at h
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    have := congrArg BitVec.toNat h
    rw [tnl (by omega), tnl (by decide)] at this
    have := Nat.two_pow_pos (argsOf m).tg
    omega
  · obtain ⟨hn1, hf1⟩ := LN.walk hpre (by omega) hn hm1 hwf ww1 rfl rfl rfl (by decide)
      ((reg_of hm1 rsp1).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)) (by omega)
    have hkp : ∀ r, r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] →
        st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k1 hr
    have hs := hn.sk
    have hsn := hs.bk.nw
    unfold NoWrap at hsn
    have hsf := blk_out hpre hs.bk (by have := Nat.two_pow_pos (argsOf m).tg; omega)
    have hsl := hN.sl.keep (Nat.le_refl _) hs.bk.nw hf1 fun x ⟨r, hr, h1, h2⟩ hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      rw [inRange_iff hsn] at hi
      dsimp only at h1 h2
      omega_only [h1, h2, hi, hsf, g.hB, g.hW, g.sp, hSX]
    refine .done _ ⟨hpc1, hn1, hN.lt, Nat.two_pow_pos _, ?_, fun s hs' => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [fwB, hm1.word hwf (r := 0) (sz := 1168) (by rw [rg1]; rfl) rfl (by omega), m1]; exact hN.rsi
    · have := hsl s hs'
      simpa only [Nat.not_lt_zero, ↓reduceIte] using this
    · rw [hkp .rax (by simp)]; exact hN.rax
    · rw [hkp .rbx (by simp)]; exact hN.rbx
    · rw [hkp .r8 (by simp)]; exact hN.r8
    · rw [reg_of hm1 r121]; rfl
    · rw [reg_of hm1 r131]
      show BinOp.apply .or .W64 (BinOp.apply .shl .W64 (E.regs .r14) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 8) = _
      rw [show E.regs .r14 = _ from hN.r14, shl4_or8 (by omega)]
      simp only [Nat.add_zero]
    · rw [hkp .r14 (by simp)]; exact hN.r14

/-- **`TopF`**: `tF`. -/
theorem topF {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) : TopF SX k :=
  fun _ _ _ _ _ _ hpre _ hN => tF hp hSX hpre hN

end

end

end X86.Pilot.WhirCommit
